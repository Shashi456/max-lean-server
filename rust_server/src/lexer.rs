use std::collections::{BTreeMap, HashSet};
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use aho_corasick::AhoCorasick;
use memchr::memchr;
use regex::Regex;
use serde::{Deserialize, Serialize};

pub const CANONICAL_MATHLIB_HEADER: &str = "import Mathlib";

const INTROSPECT_TOKENS: &[&str] = &[
    "#min_imports", "#redundant_imports", "#find_home", "minImports",
    "header.imports", "moduleNames", "getEnv", "importModules",
];
const OPT_GUARD_SUFFIX: &str = " section _lean_opt_guard_ end _lean_opt_guard_";

const TACTIC_WEIGHTS: &[(&str, f64)] = &[
    ("nlinarith", 160.0), ("polyrith", 200.0), ("aesop", 140.0), ("decide", 120.0),
    ("native_decide", 120.0), ("norm_num", 95.0), ("field_simp", 90.0), ("ring_nf", 85.0),
    ("linarith", 75.0), ("positivity", 70.0), ("omega", 55.0), ("ring", 50.0),
    ("gcongr", 45.0), ("simp_all", 45.0), ("simp", 25.0), ("rw [", 14.0),
    ("have ", 12.0), ("calc", 22.0),
];

const TOP_LEVEL_CMD_PREFIXES: &[&str] = &[
    "theorem ", "lemma ", "def ", "noncomputable ", "private ", "protected ", "abbrev ",
    "structure ", "class ", "inductive ", "instance ", "example ", "open ", "namespace ",
    "section ", "variable ", "universe ", "set_option ", "attribute ", "local ", "scoped ",
    "notation ", "macro ", "syntax ", "elab ", "mutual", "@[",
];

fn is_blocked_lean_option(key: &str) -> bool {
    matches!(key, "debug" | "warn.sorry" | "linter.sorry" | "interpreter")
        || key.starts_with("debug.")
        || key.starts_with("interpreter.")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RoutingMode {
    CachedHeader,
    EmptyHeader,
    WholeFileFresh,
}

impl RoutingMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::CachedHeader => "cached_header",
            Self::EmptyHeader => "empty_header",
            Self::WholeFileFresh => "whole_file_fresh",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ImportClause {
    pub module: String,
    pub is_public: bool,
    pub is_meta: bool,
    pub is_all: bool,
}

impl ImportClause {
    pub fn is_plain_import(&self) -> bool { !(self.is_public || self.is_meta || self.is_all) }

    pub fn format_canonical(&self) -> String {
        let mut out = String::with_capacity(self.module.len() + 24);
        if self.is_public { out.push_str("public "); }
        if self.is_meta { out.push_str("meta "); }
        out.push_str("import ");
        if self.is_all { out.push_str("all "); }
        out.push_str(&self.module);
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedSnippet {
    pub routing_mode: RoutingMode,
    pub raw_header: String,
    pub canonical_header: String,
    pub import_clauses: Vec<ImportClause>,
    pub body: String,
    pub line_aligned_body: String,
    pub header_line_count: usize,
    pub body_col_offset: usize,
}

impl ParsedSnippet {
    fn unsplit(routing_mode: RoutingMode, raw_header: String, canonical_header: String, import_clauses: Vec<ImportClause>, code: &str) -> Self {
        Self {
            routing_mode, raw_header, canonical_header, import_clauses,
            body: code.to_string(), line_aligned_body: code.to_string(),
            header_line_count: 0, body_col_offset: 0,
        }
    }
    pub fn is_empty_header(&self) -> bool { self.routing_mode == RoutingMode::EmptyHeader }
    pub fn is_whole_file_fresh(&self) -> bool { self.routing_mode == RoutingMode::WholeFileFresh }
    pub fn is_canonical_mathlib(&self) -> bool {
        self.routing_mode == RoutingMode::CachedHeader
            && self.import_clauses.len() == 1
            && self.import_clauses[0].is_plain_import()
            && self.import_clauses[0].module == "Mathlib"
    }

    pub fn is_mathlib_closure_equivalent(&self, mathlib_closure: Option<&HashSet<String>>) -> bool {
        if self.routing_mode != RoutingMode::CachedHeader
            || self.import_clauses.is_empty()
            || !self.import_clauses.iter().all(ImportClause::is_plain_import)
            || self.import_clauses[0].module != "Mathlib"
        {
            return false;
        }
        if self.import_clauses.len() == 1 { return true; }
        let Some(closure) = mathlib_closure.filter(|c| !c.is_empty()) else { return false };
        let stripped = strip_lean_comments_and_strings(&self.body);
        !INTROSPECT_TOKENS.iter().any(|t| stripped.contains(t))
            && !crate::cache::is_effectful_or_tainted_command(&self.body)
            && self.import_clauses[1..].iter().all(|c| closure.contains(&c.module))
    }

    pub fn can_promote_to_mathlib(&self, mathlib_closure: Option<&HashSet<String>>) -> bool {
        self.routing_mode == RoutingMode::CachedHeader
            && !self.import_clauses.is_empty()
            && self.import_clauses.iter().all(ImportClause::is_plain_import)
            && (self.is_canonical_mathlib()
                || mathlib_closure.filter(|c| !c.is_empty()).map_or(false, |c| self.import_clauses.iter().all(|cl| c.contains(&cl.module))))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptionValue {
    Bool(bool),
    Int(u64),
    Str(String),
}

impl OptionValue {
    pub fn format_lean_literal(&self) -> String {
        match self {
            Self::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Self::Int(v) => v.to_string(),
            Self::Str(s) => format!("\"{s}\""),
        }
    }

    pub fn from_json(v: &serde_json::Value) -> Result<Self, String> {
        match v {
            serde_json::Value::Bool(b) => Ok(Self::Bool(*b)),
            serde_json::Value::Number(n) => n.as_u64().filter(|&u| u <= 1_000_000_000_000).map(Self::Int)
                .ok_or_else(|| format!("Invalid integer Lean option value: {v}")),
            serde_json::Value::String(s) if safe_str_option_re().is_match(s) => Ok(Self::Str(s.clone())),
            serde_json::Value::String(s) => Err(format!("Invalid string Lean option value: {s:?}")),
            _ => Err(format!("Unsupported Lean option value type: {v}")),
        }
    }
}

fn option_name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z_][A-Za-z0-9_.]*$").expect("valid regex"))
}
fn safe_str_option_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_./:-]{1,128}$").expect("valid regex"))
}
fn header_line_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^(?:module\b|prelude\b|(?:public\s+)?(?:meta\s+)?import\b)").expect("valid regex"))
}

#[inline]
fn is_ascii_start(ch: char) -> bool { ch.is_ascii_alphabetic() || ch == '_' }

#[inline]
fn is_ident_cont(ch: char) -> bool {
    is_ascii_start(ch) || ch.is_ascii_digit() || matches!(ch, '\'' | '!' | '?')
        || ((ch as u32) > 127 && ch != '«' && ch != '»')
}

fn skip_nested_block_comment(bytes: &[u8], start: usize, reject_isolated_cr: bool) -> Result<usize, &'static str> {
    let (n, mut pos, mut depth) = (bytes.len(), start + 2, 1usize);
    while pos < n && depth > 0 {
        if pos + 1 < n && bytes[pos] == b'/' && bytes[pos + 1] == b'-' {
            depth += 1; pos += 2;
        } else if pos + 1 < n && bytes[pos] == b'-' && bytes[pos + 1] == b'/' {
            depth -= 1; pos += 2;
        } else if reject_isolated_cr && bytes[pos] == b'\r' {
            if pos + 1 < n && bytes[pos + 1] == b'\n' { pos += 2; }
            else { return Err("Isolated carriage return in header block comment"); }
        } else {
            pos += 1;
        }
    }
    if depth == 0 { Ok(pos) } else { Err("Unclosed block comment in header") }
}

fn skip_trivia(code: &str, mut pos: usize) -> Result<usize, &'static str> {
    let (bytes, n) = (code.as_bytes(), code.len());
    if pos == 0 && bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        return Err("Leading UTF-8 BOM in header");
    }
    while pos < n {
        match bytes[pos] {
            b' ' | b'\n' => pos += 1,
            b'\r' => if pos + 1 < n && bytes[pos + 1] == b'\n' { pos += 2; } else { return Err("Isolated carriage return in header"); },
            b'\t' => return Err("Tab character in header"),
            b'-' if pos + 1 < n && bytes[pos + 1] == b'-' => {
                let end = memchr(b'\n', &bytes[pos + 2..]).map_or(n, |off| pos + 2 + off);
                let slice = &bytes[pos + 2..end];
                let check = if end < n && slice.last() == Some(&b'\r') { &slice[..slice.len() - 1] } else { slice };
                if memchr(b'\r', check).is_some() { return Err("Isolated carriage return in header line comment"); }
                pos = if end < n { end + 1 } else { n };
            }
            b'/' if pos + 1 < n && bytes[pos + 1] == b'-' => {
                if pos + 2 < n && matches!(bytes[pos + 2], b'-' | b'!') { break; }
                pos = skip_nested_block_comment(bytes, pos, true)?;
            }
            _ => break,
        }
    }
    Ok(pos)
}

fn read_kw(code: &str, pos: usize, kw: &str) -> Option<usize> {
    if !code.get(pos..)?.starts_with(kw) { return None; }
    let end = pos + kw.len();
    (end == code.len() || !is_ident_cont(code[end..].chars().next()?)).then_some(end)
}

fn read_module_name(code: &str, mut pos: usize) -> Result<Option<(String, usize)>, &'static str> {
    let (start, n) = (pos, code.len());
    if pos >= n { return Ok(None); }
    loop {
        let Some(ch) = code.get(pos..).and_then(|s| s.chars().next()) else { return Ok(None) };
        if ch == '«' {
            let after = pos + '«'.len_utf8();
            let Some(rel) = code[after..].find('»') else { return Err("Malformed guillemet identifier") };
            let inner = &code[after..after + rel];
            if rel == 0 || inner.contains('\n') || inner.contains('\r') { return Err("Malformed guillemet identifier"); }
            pos = after + rel + '»'.len_utf8();
        } else if is_ascii_start(ch) {
            pos += 1;
            let bytes = code.as_bytes();
            while pos < n && (bytes[pos].is_ascii_alphanumeric() || matches!(bytes[pos], b'_' | b'\'')) { pos += 1; }
            if code.get(pos..).and_then(|s| s.chars().next()).map_or(false, |c| (c as u32) > 127 && c != '«' && c != '»') {
                return Err("Non-ASCII unescaped module identifier");
            }
        } else if (ch as u32) > 127 {
            return Err("Non-ASCII unescaped module identifier");
        } else {
            return Ok(None);
        }
        if code.as_bytes().get(pos) == Some(&b'.') {
            pos += 1;
            if pos >= n { return Err("Trailing dot in module identifier"); }
            continue;
        }
        break;
    }
    Ok(Some((code[start..pos].to_string(), pos)))
}

fn try_read_import_clause(code: &str, mut p: usize) -> Result<Option<(ImportClause, usize)>, &'static str> {
    let is_public = if let Some(e) = read_kw(code, p, "public") { p = skip_trivia(code, e)?; true } else { false };
    let is_meta = if let Some(e) = read_kw(code, p, "meta") { p = skip_trivia(code, e)?; true } else { false };
    let Some(imp_end) = read_kw(code, p, "import") else { return Ok(None) };
    let mut p2 = skip_trivia(code, imp_end)?;
    let mut is_all = false;
    if let Some(all_end) = read_kw(code, p2, "all") {
        let p3 = skip_trivia(code, all_end)?;
        if code.get(p3..).and_then(|s| s.chars().next()).map_or(false, |ch| ch == '«' || is_ascii_start(ch) || (ch as u32) > 127) {
            is_all = true;
            p2 = p3;
        }
    }
    let Some((module, end)) = read_module_name(code, p2)? else { return Err("Malformed import module identifier") };
    Ok(Some((ImportClause { module, is_public, is_meta, is_all }, end)))
}

pub fn parse_lean_snippet(code: &str) -> ParsedSnippet {
    let (mut pos, mut last_end, mut has_mod, mut has_pre, mut clauses) = (0, 0, false, false, Vec::new());
    let parse_res: Result<Option<usize>, &'static str> = (|| {
        let mut p = skip_trivia(code, 0)?;
        if let Some(e) = read_kw(code, p, "module") { has_mod = true; pos = e; last_end = e; p = skip_trivia(code, pos)?; }
        if let Some(e) = read_kw(code, p, "prelude") { has_pre = true; pos = e; last_end = e; }
        while let Some((clause, end)) = try_read_import_clause(code, skip_trivia(code, pos)?)? {
            clauses.push(clause); pos = end; last_end = end;
        }
        if clauses.is_empty() && !has_pre && !has_mod { return Ok(None); }
        Ok(Some(skip_trivia(code, last_end)?))
    })();

    let after_trivia = match parse_res {
        Ok(None) => return ParsedSnippet::unsplit(RoutingMode::EmptyHeader, String::new(), String::new(), Vec::new(), code),
        Err(_) => return ParsedSnippet::unsplit(RoutingMode::WholeFileFresh, String::new(), String::new(), Vec::new(), code),
        Ok(Some(a)) => a,
    };

    let mut seen_mods = HashSet::with_capacity(clauses.len());
    let has_dup = clauses.iter().any(|c| !seen_mods.insert(&c.module));
    let raw_hdr = &code[..after_trivia];
    if has_mod || has_pre || has_dup || clauses.iter().any(|c| !c.is_plain_import()) {
        let mut parts = Vec::with_capacity(clauses.len() + 2);
        if has_mod { parts.push("module".to_string()); }
        if has_pre { parts.push("prelude".to_string()); }
        parts.extend(clauses.iter().map(ImportClause::format_canonical));
        return ParsedSnippet::unsplit(RoutingMode::WholeFileFresh, raw_hdr.to_string(), parts.join("\n"), clauses, code);
    }

    let h_lines = memchr::memchr_iter(b'\n', raw_hdr.as_bytes()).count();
    let col_off = if after_trivia < code.len() {
        let line_start = memchr::memrchr(b'\n', raw_hdr.as_bytes()).map_or(0, |idx| idx + 1);
        code[line_start..after_trivia].chars().count()
    } else {
        0
    };
    let body = format!("{}{}", " ".repeat(col_off), &code[after_trivia..]);
    let line_aligned_body = format!("{}{body}", "\n".repeat(h_lines));
    let canonical_header = clauses.iter().map(ImportClause::format_canonical).collect::<Vec<_>>().join("\n");

    ParsedSnippet {
        routing_mode: RoutingMode::CachedHeader, raw_header: raw_hdr.to_string(),
        canonical_header, import_clauses: clauses, body, line_aligned_body,
        header_line_count: h_lines, body_col_offset: col_off,
    }
}

fn consume_lean_str_segment(
    text: &str, bytes: &[u8], i: &mut usize, out: &mut String,
    interp_stack: &mut Vec<usize>, prev_ch: &mut Option<char>, is_interp: bool,
) {
    let n = bytes.len();
    while *i < n {
        match bytes[*i] {
            b'\\' => {
                *i += 1;
                if *i < n {
                    if bytes[*i] == b'\n' { out.push('\n'); }
                    *i += text[*i..].chars().next().map_or(1, char::len_utf8);
                }
            }
            b'"' => { out.push('"'); *i += 1; *prev_ch = Some('"'); return; }
            b'{' if is_interp => { out.push(' '); interp_stack.push(1); *i += 1; *prev_ch = Some('{'); return; }
            b'\n' => { out.push('\n'); *i += 1; }
            _ => *i += text[*i..].chars().next().map_or(1, char::len_utf8),
        }
    }
    out.push('"');
    *prev_ch = Some('"');
}

#[inline]
fn is_ident_word_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || matches!(ch, '_' | '\'')
        || ((ch as u32) > 127 && ch != '«' && ch != '»')
}

pub fn strip_lean_comments_and_strings(text: &str) -> String {
    let (bytes, n) = (text.as_bytes(), text.len());
    let (mut out, mut i, mut depth, mut interp_stack, mut prev_ch, mut prev_ident_bang) =
        (String::with_capacity(n), 0usize, 0usize, Vec::<usize>::new(), None::<char>, false);

    while i < n {
        if depth > 0 {
            prev_ident_bang = false;
            if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                depth += 1; i += 2; prev_ch = Some('-');
            } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                depth -= 1; i += 2;
                if depth == 0 { out.push(' '); prev_ch = Some(' '); } else { prev_ch = Some('/'); }
            } else {
                if bytes[i] == b'\n' { out.push('\n'); prev_ch = Some('\n'); }
                i += 1;
            }
            continue;
        }
        if bytes[i] == 0xC2 && i + 1 < n && bytes[i + 1] == 0xAB {
            out.push('«');
            i += 2;
            while i < n {
                let ch = text[i..].chars().next().unwrap_or('\0');
                out.push(ch);
                i += ch.len_utf8();
                if ch == '»' { break; }
            }
            prev_ch = Some('»'); prev_ident_bang = false; continue;
        }
        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            depth = 1; i += 2; prev_ch = Some('-'); prev_ident_bang = false; continue;
        }
        if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            match memchr(b'\n', &bytes[i + 2..]) {
                Some(off) => { i += 2 + off; prev_ch = None; prev_ident_bang = false; continue; }
                None => break,
            }
        }
        if bytes[i] == b'r' && prev_ch.map_or(true, |c| !is_ident_word_char(c)) {
            let mut j = i + 1;
            while j < n && bytes[j] == b'#' { j += 1; }
            let hashes = j - (i + 1);
            if j < n && bytes[j] == b'"' {
                out.push_str("\"\"");
                let (mut scan, mut close_end) = (j + 1, None);
                while scan < n {
                    if bytes[scan] == b'\n' { out.push('\n'); scan += 1; }
                    else if bytes[scan] == b'"' && scan + 1 + hashes <= n && bytes[scan + 1..scan + 1 + hashes].iter().all(|&b| b == b'#') {
                        close_end = Some(scan + 1 + hashes); break;
                    } else { scan += 1; }
                }
                i = close_end.unwrap_or(n); prev_ch = Some('"'); prev_ident_bang = false; continue;
            }
        }
        if bytes[i] == b'\'' && prev_ch.map_or(true, |c| !is_ident_cont(c)) {
            let mut it = text[i + 1..].chars();
            match (it.next(), it.next(), it.next()) {
                (Some('\\'), Some(c2), Some('\'')) => { out.push_str("' '"); i += 3 + c2.len_utf8(); }
                (Some(ch), Some('\''), _) if !matches!(ch, '\'' | '\n' | '\\') => { out.push_str("' '"); i += 2 + ch.len_utf8(); }
                _ => { out.push('\''); i += 1; }
            }
            prev_ch = Some('\''); prev_ident_bang = false; continue;
        }
        if bytes[i] == b'"' {
            let is_interp = std::mem::replace(&mut prev_ident_bang, false);
            out.push('"'); i += 1;
            consume_lean_str_segment(text, bytes, &mut i, &mut out, &mut interp_stack, &mut prev_ch, is_interp);
            continue;
        }
        if !interp_stack.is_empty() && bytes[i] == b'{' {
            if let Some(top) = interp_stack.last_mut() { *top += 1; }
            out.push('{'); i += 1; prev_ch = Some('{'); prev_ident_bang = false; continue;
        }
        if !interp_stack.is_empty() && bytes[i] == b'}' {
            let closed = interp_stack.last_mut().map_or(false, |top| { *top = top.saturating_sub(1); *top == 0 });
            i += 1; prev_ident_bang = false;
            if closed {
                interp_stack.pop(); out.push(' ');
                consume_lean_str_segment(text, bytes, &mut i, &mut out, &mut interp_stack, &mut prev_ch, true);
            } else {
                out.push('}'); prev_ch = Some('}');
            }
            continue;
        }
        let ch = text[i..].chars().next().unwrap_or('\0');
        prev_ident_bang = ch == '!' && prev_ch.map_or(false, is_ident_word_char);
        out.push(ch); i += ch.len_utf8(); prev_ch = Some(ch);
    }
    out
}

fn body_starts_with_in_kw(text: &str) -> bool {
    let (bytes, n, mut pos) = (text.as_bytes(), text.len(), 0usize);
    while pos < n {
        match bytes[pos] {
            b' ' | b'\t' | b'\r' | b'\n' => pos += 1,
            b'-' if pos + 1 < n && bytes[pos + 1] == b'-' => pos = memchr(b'\n', &bytes[pos + 2..]).map_or(n, |off| pos + 2 + off + 1),
            b'/' if pos + 1 < n && bytes[pos + 1] == b'-' => {
                if pos + 2 < n && matches!(bytes[pos + 2], b'-' | b'!') { break; }
                match skip_nested_block_comment(bytes, pos, false) { Ok(next) => pos = next, Err(_) => return true }
            }
            _ => break,
        }
    }
    read_kw(text, pos, "in").is_some()
}

fn strip_block_comments_on_line(line: &str, mut depth: usize) -> (String, usize) {
    let (bytes, n, mut rem, mut i) = (line.as_bytes(), line.len(), String::with_capacity(line.len()), 0);
    while i < n {
        if depth > 0 {
            if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' { depth += 1; i += 2; }
            else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'/' { depth -= 1; i += 2; if depth == 0 { rem.push(' '); } }
            else { i += 1; }
        } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            break;
        } else if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' && !(i + 2 < n && matches!(bytes[i + 2], b'-' | b'!')) {
            depth = 1; i += 2;
        } else {
            let ch = line[i..].chars().next().unwrap_or('\0');
            rem.push(ch); i += ch.len_utf8();
        }
    }
    (rem.trim().to_string(), depth)
}

pub fn validate_and_format_lean_options(options: &BTreeMap<String, OptionValue>) -> Result<String, String> {
    if options.is_empty() { return Ok(String::new()); }
    let mut cmds = Vec::with_capacity(options.len());
    for (key, val) in options {
        if !option_name_re().is_match(key) { return Err(format!("Invalid Lean option name: {key:?}")); }
        if is_blocked_lean_option(key) { return Err(format!("Blocked unsafe Lean option: {key:?}")); }
        match val {
            OptionValue::Str(s) if !safe_str_option_re().is_match(s) => return Err(format!("Invalid value for Lean option {key:?}: {s:?}")),
            OptionValue::Int(u) if *u > 1_000_000_000_000 => return Err(format!("Invalid value for Lean option {key:?}: {u}")),
            _ => {}
        }
        cmds.push(format!("set_option {} {}", key, val.format_lean_literal()));
    }
    Ok(cmds.join(" "))
}

pub fn inject_options_into_aligned_body(
    parsed: &ParsedSnippet,
    options: &BTreeMap<String, OptionValue>,
    baked_options: &BTreeMap<String, OptionValue>,
) -> Result<(String, bool), String> {
    let eff: BTreeMap<String, OptionValue> = if baked_options.is_empty() {
        options.clone()
    } else {
        options.iter().filter(|(k, v)| baked_options.get(*k) != Some(*v)).map(|(k, v)| (k.clone(), v.clone())).collect()
    };
    let mut cmd_str = validate_and_format_lean_options(&eff)?;
    if cmd_str.is_empty() { return Ok((parsed.line_aligned_body.clone(), false)); }
    if body_starts_with_in_kw(&parsed.line_aligned_body) { cmd_str.push_str(OPT_GUARD_SUFFIX); }
    if parsed.header_line_count >= 1 && parsed.line_aligned_body.starts_with('\n') {
        return Ok((format!("{cmd_str}{}", parsed.line_aligned_body), false));
    }
    Ok((format!("{cmd_str}\n{}", parsed.line_aligned_body), true))
}

pub fn inject_options_into_whole_file(
    code: &str,
    parsed: &ParsedSnippet,
    options: &BTreeMap<String, OptionValue>,
) -> Result<(String, bool), String> {
    let mut cmd_str = validate_and_format_lean_options(options)?;
    if cmd_str.is_empty() { return Ok((code.to_string(), false)); }
    let (prefix, suffix) = if parsed.routing_mode == RoutingMode::EmptyHeader {
        (String::new(), code.to_string())
    } else if !parsed.raw_header.is_empty() {
        let raw_hdr = parsed.raw_header.as_str();
        let tail_after = &code[raw_hdr.len()..];
        let line_start = memchr::memrchr(b'\n', raw_hdr.as_bytes()).map_or(0, |idx| idx + 1);
        let last_line = &raw_hdr[line_start..];
        let col_off = if parsed.routing_mode == RoutingMode::CachedHeader {
            parsed.body_col_offset
        } else if !tail_after.is_empty() {
            last_line.chars().count()
        } else {
            0
        };
        let pref = if last_line.bytes().all(|b| b == b' ') { &raw_hdr[..line_start] } else { raw_hdr };
        let suff = if col_off > 0 { format!("{}{tail_after}", " ".repeat(col_off)) } else { tail_after.to_string() };
        (pref.to_string(), suff)
    } else {
        let lines: Vec<&str> = code.split_inclusive('\n').collect();
        let (mut insert_after, mut block_depth) = (0usize, 0usize);
        for (idx, ln) in lines.iter().enumerate() {
            let (cleaned, next_depth) = strip_block_comments_on_line(ln, block_depth);
            block_depth = next_depth;
            if block_depth > 0 || cleaned.is_empty() { continue; }
            if !header_line_re().is_match(&cleaned) { break; }
            insert_after = idx + 1;
        }
        (lines[..insert_after].concat(), lines[insert_after..].concat())
    };
    if body_starts_with_in_kw(&suffix) { cmd_str.push_str(OPT_GUARD_SUFFIX); }
    let sep = if prefix.is_empty() || prefix.ends_with('\n') { "" } else { "\n" };
    Ok((format!("{prefix}{sep}{cmd_str}\n{suffix}"), true))
}

const LAKE_LEAN_OPTIONS: &[&str] = &["autoImplicit", "relaxedAutoImplicit", "pp.unicode.fun"];

fn strip_toml_line_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let (mut in_dq, mut in_sq, mut esc, mut i) = (false, false, false, 0usize);
    while i < bytes.len() {
        let b = bytes[i];
        if in_dq {
            if esc { esc = false; }
            else if b == b'\\' { esc = true; }
            else if b == b'"' { in_dq = false; }
        } else if in_sq {
            if b == b'\'' { in_sq = false; }
        } else {
            match b {
                b'"' => in_dq = true,
                b'\'' => in_sq = true,
                b'#' => return &line[..i],
                _ => {}
            }
        }
        i += 1;
    }
    line
}

fn parse_toml_kv_into(kv: &str, out: &mut BTreeMap<String, OptionValue>) {
    let Some((raw_k, raw_v)) = kv.split_once('=') else { return };
    let key = raw_k.trim().trim_matches('"').trim_matches('\'');
    let val = raw_v.trim();
    if LAKE_LEAN_OPTIONS.contains(&key) && (val == "true" || val == "false") {
        out.insert(key.to_string(), OptionValue::Bool(val == "true"));
    }
}

pub fn parse_lakefile_toml_options(txt: &str) -> BTreeMap<String, OptionValue> {
    let mut out = BTreeMap::new();
    let mut in_lean_opts = false;
    for raw_line in txt.lines() {
        let clean = strip_toml_line_comment(raw_line).trim();
        if clean.is_empty() { continue; }
        if clean.starts_with('[') && clean.ends_with(']') {
            let sec = clean.trim_start_matches('[').trim_end_matches(']').trim();
            in_lean_opts = sec == "leanOptions" || sec.ends_with(".leanOptions");
            continue;
        }
        if in_lean_opts {
            parse_toml_kv_into(clean, &mut out);
        } else if let Some((k, v)) = clean.split_once('=') {
            if k.trim() == "leanOptions" {
                let vt = v.trim();
                if let (Some(open), Some(close)) = (vt.find('{'), vt.rfind('}')) {
                    if open < close {
                        for item in vt[open + 1..close].split(',') {
                            parse_toml_kv_into(item, &mut out);
                        }
                    }
                }
            }
        }
    }
    out
}

fn lake_lean_opt_regexes() -> &'static [(&'static str, Regex)] {
    static RES: OnceLock<Vec<(&'static str, Regex)>> = OnceLock::new();
    RES.get_or_init(|| {
        LAKE_LEAN_OPTIONS
            .iter()
            .map(|&name| {
                let esc = regex::escape(name);
                let pat = format!(r"(?:`{esc}\s*,\s*(?:(?:[A-Za-z0-9_.]*\.)?ofBool\s+)?|{esc}\s*=\s*)(true|false)\b");
                (name, Regex::new(&pat).expect("valid lake option regex"))
            })
            .collect()
    })
}

pub fn parse_lakefile_lean_src_options(txt: &str) -> BTreeMap<String, OptionValue> {
    let mut out = BTreeMap::new();
    let stripped = strip_lean_comments_and_strings(txt);
    for (opt_name, re) in lake_lean_opt_regexes() {
        if let Some(m) = re.captures(&stripped).and_then(|c| c.get(1)) {
            out.insert((*opt_name).to_string(), OptionValue::Bool(m.as_str() == "true"));
        }
    }
    out
}

pub fn parse_lakefile_lean_options(project_dir: &Path) -> BTreeMap<String, OptionValue> {
    if let Ok(txt) = std::fs::read_to_string(project_dir.join("lakefile.lean")) {
        return parse_lakefile_lean_src_options(&txt);
    }
    if let Ok(txt) = std::fs::read_to_string(project_dir.join("lakefile.toml")) {
        return parse_lakefile_toml_options(&txt);
    }
    BTreeMap::new()
}

fn module_relpath(module: &str, suffix: &str) -> PathBuf {
    let (mut segs, mut cur, mut in_guil) = (Vec::new(), String::new(), false);
    for ch in module.chars() {
        if ch == '«' || ch == '»' { in_guil = ch == '«'; }
        else if ch == '.' && !in_guil { segs.push(std::mem::take(&mut cur)); }
        else { cur.push(ch); }
    }
    if !cur.is_empty() { segs.push(cur); }
    let Some((last, init)) = segs.split_last() else { return PathBuf::from(format!("{module}{suffix}")) };
    let mut p: PathBuf = init.iter().collect();
    p.push(format!("{last}{suffix}"));
    p
}

pub fn resolve_mathlib_closure_from_disk(project_dir: &Path, lean_path: Option<&str>, lean_sysroot: Option<&str>) -> HashSet<String> {
    if !project_dir.is_dir() { return HashSet::new(); }
    let (mut olean_roots, mut seen_olean) = (Vec::new(), HashSet::new());
    let mut add_olean = |p: PathBuf| {
        if let Some(rp) = p.is_dir().then(|| p.canonicalize().ok()).flatten() {
            if seen_olean.insert(rp.clone()) { olean_roots.push(rp); }
        }
    };

    let lp = lean_path.map(str::to_string).or_else(|| std::env::var("LEAN_PATH").ok()).unwrap_or_default();
    for entry in std::env::split_paths(&lp).filter(|e| !e.as_os_str().is_empty()) { add_olean(entry); }

    let mut pkg_roots = vec![project_dir.to_path_buf()];
    if let Ok(rd) = std::fs::read_dir(project_dir.join(".lake/packages")) {
        let mut sub: Vec<PathBuf> = rd.flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
        sub.sort();
        pkg_roots.extend(sub);
    }
    for base in &pkg_roots {
        for rel in [".lake/build/lib/lean", ".lake/build/lib", "build/lib"] { add_olean(base.join(rel)); }
    }
    let raw_sys = lean_sysroot.map(str::to_string).or_else(|| std::env::var("LEAN_SYSROOT").ok()).unwrap_or_default();
    if !raw_sys.is_empty() { add_olean(PathBuf::from(&raw_sys).join("lib/lean")); }
    if olean_roots.is_empty() { return HashSet::new(); }

    let mut src_roots = pkg_roots;
    if !raw_sys.is_empty() {
        let sys_src = PathBuf::from(&raw_sys).join("src/lean");
        if sys_src.is_dir() { src_roots.push(sys_src); }
    }

    let has_olean = |m: &str| { let rel = module_relpath(m, ".olean"); olean_roots.iter().any(|r| r.join(&rel).is_file()) };
    let find_src = |m: &str| { let rel = module_relpath(m, ".lean"); src_roots.iter().map(|r| r.join(&rel)).find(|p| p.is_file()) };
    if !has_olean("Mathlib") || find_src("Mathlib").is_none() { return HashSet::new(); }

    let mut closure: HashSet<String> = ["Mathlib", "Init"].into_iter().map(String::from).collect();
    let (mut queue, mut visited, mut buf) = (vec!["Mathlib".to_string()], HashSet::new(), vec![0u8; 524_288]);

    while let Some(cur_mod) = queue.pop() {
        if !visited.insert(cur_mod.clone()) { continue; }
        let Some(nread) = find_src(&cur_mod).and_then(|p| File::open(p).ok()).and_then(|mut f| f.read(&mut buf).ok()) else { continue };
        let parsed_mod = parse_lean_snippet(&String::from_utf8_lossy(&buf[..nread]));
        let is_mod_file = parsed_mod.canonical_header == "module" || parsed_mod.canonical_header.starts_with("module\n");
        for clause in parsed_mod.import_clauses {
            if !clause.is_meta && (!is_mod_file || clause.is_public) && !closure.contains(&clause.module) && has_olean(&clause.module) {
                closure.insert(clause.module.clone());
                queue.push(clause.module);
            }
        }
    }
    closure
}

#[derive(Debug, Clone, Copy)]
pub struct CostEstimate {
    pub cost_ms: f64,
    pub is_unbounded: bool,
}

struct CostMatchers {
    tactic_ac: AhoCorasick,
    unbounded_ac: AhoCorasick,
    domain_re: Regex,
    decl_re: Regex,
}

fn cost_matchers() -> &'static CostMatchers {
    static M: OnceLock<CostMatchers> = OnceLock::new();
    M.get_or_init(|| CostMatchers {
        tactic_ac: AhoCorasick::new(TACTIC_WEIGHTS.iter().map(|(p, _)| *p)).expect("valid tactic AC"),
        unbounded_ac: AhoCorasick::new(["maxHeartbeats 0", "maxRecDepth", "while true", "IO.sleep"]).expect("valid unbounded AC"),
        domain_re: Regex::new(
            r"\b(?:MeasureTheory|Topology|CategoryTheory|Polynomial|Matrix|Complex|Analysis|Integral|Deriv|Filter|Finset|MvPolynomial|AlgebraicGeometry)\b|ℝ|ℂ|∑|∫",
        ).expect("valid domain regex"),
        decl_re: Regex::new(
            r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+|local\s+)?(?:theorem|lemma|def|instance|structure|class|inductive|example)\b",
        ).expect("valid decl regex"),
    })
}

pub fn predict_lean_cost_ms(body: &str, timeout_s: f64) -> CostEstimate {
    let m = cost_matchers();
    let stripped = strip_lean_comments_and_strings(body);
    let is_unbounded = m.unbounded_ac.is_match(&stripped);
    let mut score = 40.0 + (stripped.len() as f64) * 0.08;
    for mat in m.tactic_ac.find_iter(&stripped).take(128) {
        score += TACTIC_WEIGHTS[mat.pattern().as_usize()].1;
    }
    score += (m.domain_re.find_iter(&stripped).take(16).count() as f64) * 35.0;
    score += (m.decl_re.find_iter(&stripped).take(32).count() as f64) * 18.0;
    if is_unbounded { score = score.max(timeout_s.max(1.0) * 500.0); }
    CostEstimate { cost_ms: score.min(60_000.0), is_unbounded }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PreambleHashes {
    pub root_anchor: u64,
    pub full_prefix: u64,
    pub prefix_cmds: usize,
    pub prefix_cost_ms: u32,
    pub leaf_cost_ms: u32,
}

fn is_top_level_cmd_start(line: &str) -> bool {
    let trimmed = line.trim_start();
    !trimmed.is_empty() && !trimmed.starts_with("--") && !trimmed.starts_with("/-")
        && !line.as_bytes().first().map_or(false, u8::is_ascii_whitespace)
        && TOP_LEVEL_CMD_PREFIXES.iter().any(|p| trimmed.starts_with(p))
}

fn blake3_nonzero_u64(opts_cmd_key: &str, slice: &str) -> u64 {
    let mut h = blake3::Hasher::new();
    h.update(opts_cmd_key.as_bytes());
    h.update(b"\x00");
    h.update(slice.as_bytes());
    let val = u64::from_le_bytes(h.finalize().as_bytes()[..8].try_into().unwrap());
    if val == 0 { 1 } else { val }
}

pub fn extract_preamble_hashes(aligned_body: &str, opts_cmd_key: &str, timeout_s: f64) -> PreambleHashes {
    let stripped = strip_lean_comments_and_strings(aligned_body);
    let stripped_lines: Vec<&str> = stripped.split_inclusive('\n').collect();
    let (mut cmd_starts, mut offset) = (Vec::new(), 0usize);
    for (idx, raw_line) in aligned_body.split_inclusive('\n').enumerate() {
        if is_top_level_cmd_start(stripped_lines.get(idx).copied().unwrap_or("")) { cmd_starts.push(offset); }
        offset += raw_line.len();
    }
    if cmd_starts.len() < 2 { return PreambleHashes::default(); }
    let last_start = *cmd_starts.last().unwrap_or(&0);
    let prefix_slice = &aligned_body[..last_start];
    if prefix_slice.trim().is_empty() { return PreambleHashes::default(); }
    let leaf_slice = &aligned_body[last_start..];
    PreambleHashes {
        root_anchor: blake3_nonzero_u64(opts_cmd_key, &aligned_body[..cmd_starts[1]]),
        full_prefix: blake3_nonzero_u64(opts_cmd_key, prefix_slice),
        prefix_cmds: cmd_starts.len() - 1,
        prefix_cost_ms: predict_lean_cost_ms(prefix_slice, timeout_s).cost_ms.round() as u32,
        leaf_cost_ms: predict_lean_cost_ms(leaf_slice, timeout_s).cost_ms.round() as u32,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_header_parser_edge_cases() {
        let p = parse_lean_snippet("import Mathlib\n\nopen MeasureTheory\ntheorem t : 1 + 1 = 2 := rfl\n");
        assert_eq!((p.routing_mode, p.canonical_header.as_str(), p.header_line_count, p.body_col_offset), (RoutingMode::CachedHeader, "import Mathlib", 2, 0));
        assert!(p.is_canonical_mathlib());
        assert_eq!(parse_lean_snippet("import\tInit\n#check Nat\n").routing_mode, RoutingMode::WholeFileFresh);

        let p_ml = parse_lean_snippet("import Init /- before\nafter -/ #check Nat");
        assert_eq!((p_ml.routing_mode, p_ml.header_line_count, p_ml.body_col_offset, p_ml.body.as_str()), (RoutingMode::CachedHeader, 1, "after -/ ".len(), "         #check Nat"));

        let p_guil = parse_lean_snippet("import «A B»\n#check Nat\n");
        assert_eq!((p_guil.routing_mode, p_guil.canonical_header.as_str()), (RoutingMode::CachedHeader, "import «A B»"));
        assert_eq!(parse_lean_snippet("import Mathlib.Data.Nat.Basic\nimport Mathlib.Data.Nat.Basic\n#check Nat\n").routing_mode, RoutingMode::WholeFileFresh);
        assert_eq!(parse_lean_snippet("/- unclosed\nimport Mathlib\n").routing_mode, RoutingMode::WholeFileFresh);

        let p_doc = parse_lean_snippet("import Mathlib\n/-! # doc -/\ntheorem t : True := trivial\n");
        assert_eq!(p_doc.routing_mode, RoutingMode::CachedHeader);
        assert!(p_doc.body.starts_with("/-! # doc -/"));
        assert_eq!(parse_lean_snippet("/-- Doc -/\ndef foo := 1\n").routing_mode, RoutingMode::EmptyHeader);

        let p_mod = parse_lean_snippet("module\npublic import Mathlib.Data.Nat.Basic\ntheorem t : True := trivial\n");
        assert_eq!((p_mod.routing_mode, p_mod.canonical_header.as_str()), (RoutingMode::WholeFileFresh, "module\npublic import Mathlib.Data.Nat.Basic"));
    }

    #[test]
    fn test_closure_and_options() {
        let closure: HashSet<String> = ["Mathlib", "Aesop", "Std"].into_iter().map(String::from).collect();
        let p1 = parse_lean_snippet("import Mathlib\nimport Aesop\n\ntheorem t : 1 = 1 := rfl\n");
        assert!(p1.is_mathlib_closure_equivalent(Some(&closure)) && p1.can_promote_to_mathlib(Some(&closure)));
        let p2 = parse_lean_snippet("import Aesop\nimport Mathlib\ntheorem t : 1 = 1 := rfl\n");
        assert!(!p2.is_mathlib_closure_equivalent(Some(&closure)) && p2.can_promote_to_mathlib(Some(&closure)));
        assert!(!parse_lean_snippet("import Mathlib\nimport Aesop\n#min_imports\n").is_mathlib_closure_equivalent(Some(&closure)));

        let opts = BTreeMap::from([("autoImplicit".to_string(), OptionValue::Bool(false)), ("maxHeartbeats".to_string(), OptionValue::Int(400_000))]);
        let (inj, shifted) = inject_options_into_aligned_body(&p1, &opts, &BTreeMap::new()).unwrap();
        assert!(!shifted && inj.starts_with("set_option autoImplicit false set_option maxHeartbeats 400000\n"));
    }

    #[test]
    fn test_strip_comments_and_strings() {
        let stripped = strip_lean_comments_and_strings("def x' : Char := '\"' -- axiom fake\n/- nested /- axiom -/ -/ theorem ok : True := trivial\n");
        assert!(!stripped.contains("axiom") && stripped.contains("theorem ok"));
        assert!(strip_lean_comments_and_strings("def a := s!\"{\"/-\"}\"\naxiom cheat : False\ndef b := s!\"{\"-/\"}\"\ntheorem t : False := cheat\n").contains("axiom cheat"));
        assert!(strip_lean_comments_and_strings("def mask : String := s!\"{\n  -- \"\n  1\n}\"\naxiom cheat2 : False\n-- \"\ntheorem t2 : False := cheat2\n").contains("axiom cheat2"));
    }

    #[test]
    fn test_parity_cr_bom_blocked_options_and_in_guard() {
        assert_eq!(parse_lean_snippet("import Mathlib\r theorem t : True := trivial\n").routing_mode, RoutingMode::WholeFileFresh);
        assert_eq!(parse_lean_snippet("import Mathlib\r\n\r\ntheorem t : True := trivial\r\n").routing_mode, RoutingMode::CachedHeader);
        assert_eq!(parse_lean_snippet("\u{feff}import Mathlib\ntheorem t : True := trivial\n").routing_mode, RoutingMode::WholeFileFresh);
        for bad_opt in ["debug.skipKernelTC", "debug.byAsSorry", "warn.sorry", "linter.sorry"] {
            assert!(validate_and_format_lean_options(&BTreeMap::from([(bad_opt.to_string(), OptionValue::Bool(true))])).is_err());
        }
        let hb = BTreeMap::from([("maxHeartbeats".to_string(), OptionValue::Int(400_000))]);
        let (inj_in, _) = inject_options_into_aligned_body(&parse_lean_snippet("import Mathlib\nin theorem t : True := trivial\n"), &hb, &BTreeMap::new()).unwrap();
        assert!(inj_in.contains("section _lean_opt_guard_ end _lean_opt_guard_\nin theorem"));
        let copy_mod = "/-\nCopyright (c) 2026\n-/\nmodule\npublic import Init\ntheorem t : True := trivial\n";
        let (inj_cm, _) = inject_options_into_whole_file(copy_mod, &parse_lean_snippet(copy_mod), &hb).unwrap();
        let (p_imp, p_opt, p_thm) = (inj_cm.find("public import Init").unwrap(), inj_cm.find("set_option maxHeartbeats 400000").unwrap(), inj_cm.find("theorem t").unwrap());
        assert!(p_imp < p_opt && p_opt < p_thm);

        let indented = "import Init\n  theorem t : True := by\n  trivial";
        let (inj_ind, _) = inject_options_into_whole_file(indented, &parse_lean_snippet(indented), &hb).unwrap();
        assert_eq!(inj_ind, "import Init\nset_option maxHeartbeats 400000\n  theorem t : True := by\n  trivial");

        let same_line = "import Init /- c -/ theorem t : True := by\n  trivial";
        let (inj_sl, _) = inject_options_into_whole_file(same_line, &parse_lean_snippet(same_line), &hb).unwrap();
        assert!(inj_sl.contains("\nset_option maxHeartbeats 400000\n                    theorem t : True := by\n  trivial"));
    }

    #[test]
    fn test_lakefile_comment_skip_and_guillemet_strip() {
        let toml = "name = \"Fixture\"\n\n[leanOptions]\n# autoImplicit = true\nautoImplicit = false # comment\n\"pp.unicode.fun\" = true\n";
        let opts = parse_lakefile_toml_options(toml);
        assert_eq!(opts.get("autoImplicit"), Some(&OptionValue::Bool(false)));
        assert_eq!(opts.get("pp.unicode.fun"), Some(&OptionValue::Bool(true)));

        let lean_src = "-- ⟨`autoImplicit, true⟩\n/- ⟨`pp.unicode.fun, false⟩ -/\nlean_lib F where\n  leanOptions := #[⟨`autoImplicit, .ofBool false⟩, ⟨`pp.unicode.fun, true⟩]\n";
        let lopts = parse_lakefile_lean_src_options(lean_src);
        assert_eq!(lopts.get("autoImplicit"), Some(&OptionValue::Bool(false)));
        assert_eq!(lopts.get("pp.unicode.fun"), Some(&OptionValue::Bool(true)));

        let guil_spoof = "def «/-» := 1\naxiom cheat : False\ndef «-/» := 1\ntheorem t : False := cheat\n";
        assert!(strip_lean_comments_and_strings(guil_spoof).contains("axiom cheat"));

        let closure: HashSet<String> = ["Mathlib", "Fixture"].into_iter().map(String::from).collect();
        let introspect = parse_lean_snippet("import Mathlib\nimport Fixture\nrun_cmd\n  if (← Lean.getEnv).header.imports.any (·.module == `Fixture) then throwError \"x\"\n");
        assert!(!introspect.is_mathlib_closure_equivalent(Some(&closure)));
    }

    #[test]
    fn test_cost_predictor_and_preamble() {
        let cheap = predict_lean_cost_ms("theorem t : 1 = 1 := rfl\n", 30.0);
        let heavy = predict_lean_cost_ms("theorem h (x y : ℝ) : x^2 + y^2 ≥ 0 := by\n  nlinarith [sq_nonneg x, sq_nonneg y]\n", 30.0);
        assert!(heavy.cost_ms > cheap.cost_ms && !heavy.is_unbounded);
        let commented = predict_lean_cost_ms("-- maxHeartbeats 0 nlinarith polyrith IO.sleep\ntheorem t : 1 = 1 := rfl\n", 30.0);
        assert!(!commented.is_unbounded && (commented.cost_ms - cheap.cost_ms).abs() < 5.0);
        let ph = extract_preamble_hashes("def a := 1\nlemma b : a = 1 := rfl\ntheorem c : a + 1 = 2 := rfl\n", "", 30.0);
        assert!(ph.root_anchor != 0 && ph.full_prefix != 0 && ph.prefix_cmds == 2);
    }

    #[test]
    fn test_strip_raw_strings_bang_quote_and_multiline_guillemets() {
        let raw0 = "def a := r\"\\\"\naxiom cheat : False\ndef b := \"end\"\ntheorem t : False := cheat\n";
        assert!(strip_lean_comments_and_strings(raw0).contains("axiom cheat"));

        let raw1 = "def a := r#\"foo \" bar\"#\naxiom cheat_r1 : False\n";
        assert!(strip_lean_comments_and_strings(raw1).contains("axiom cheat_r1"));

        let bang_brace = "def x := !\"{\"\naxiom cheat_bang : False\ndef y := \"}\"\ntheorem t : False := cheat_bang\n";
        assert!(strip_lean_comments_and_strings(bang_brace).contains("axiom cheat_bang"));

        let ml_guil = "def «line1\n/-» := 1\naxiom cheat_guil : False\ndef «-/» := 1\ntheorem t : False := cheat_guil\n";
        assert!(strip_lean_comments_and_strings(ml_guil).contains("axiom cheat_guil"));
    }
}
