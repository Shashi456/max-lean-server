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
    "#min_imports",
    "#redundant_imports",
    "#find_home",
    "minImports",
];
const OPT_GUARD_SUFFIX: &str = " section _lean_opt_guard_ end _lean_opt_guard_";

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
    pub fn is_plain_import(&self) -> bool {
        !(self.is_public || self.is_meta || self.is_all)
    }

    pub fn format_canonical(&self) -> String {
        let mut out = String::with_capacity(self.module.len() + 24);
        if self.is_public {
            out.push_str("public ");
        }
        if self.is_meta {
            out.push_str("meta ");
        }
        out.push_str("import ");
        if self.is_all {
            out.push_str("all ");
        }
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
    pub fn is_empty_header(&self) -> bool {
        self.routing_mode == RoutingMode::EmptyHeader
    }

    pub fn is_whole_file_fresh(&self) -> bool {
        self.routing_mode == RoutingMode::WholeFileFresh
    }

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
        if self.import_clauses.len() == 1 {
            return true;
        }
        let Some(closure) = mathlib_closure else {
            return false;
        };
        if closure.is_empty() {
            return false;
        }
        if INTROSPECT_TOKENS.iter().any(|t| self.body.contains(t)) {
            return false;
        }
        self.import_clauses[1..]
            .iter()
            .all(|c| closure.contains(&c.module))
    }

    pub fn can_promote_to_mathlib(&self, mathlib_closure: Option<&HashSet<String>>) -> bool {
        if self.routing_mode != RoutingMode::CachedHeader
            || self.import_clauses.is_empty()
            || !self.import_clauses.iter().all(ImportClause::is_plain_import)
        {
            return false;
        }
        if self.is_canonical_mathlib() {
            return true;
        }
        match mathlib_closure {
            Some(closure) if !closure.is_empty() => {
                self.import_clauses.iter().all(|c| closure.contains(&c.module))
            }
            _ => false,
        }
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
            Self::Bool(true) => "true".to_string(),
            Self::Bool(false) => "false".to_string(),
            Self::Int(v) => v.to_string(),
            Self::Str(s) => format!("\"{s}\""),
        }
    }

    pub fn from_json(v: &serde_json::Value) -> Result<Self, String> {
        match v {
            serde_json::Value::Bool(b) => Ok(Self::Bool(*b)),
            serde_json::Value::Number(n) => {
                if let Some(u) = n.as_u64() {
                    if u <= 1_000_000_000_000 {
                        return Ok(Self::Int(u));
                    }
                }
                Err(format!("Invalid integer Lean option value: {v}"))
            }
            serde_json::Value::String(s) => {
                if safe_str_option_re().is_match(s) {
                    Ok(Self::Str(s.clone()))
                } else {
                    Err(format!("Invalid string Lean option value: {s:?}"))
                }
            }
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
    RE.get_or_init(|| {
        Regex::new(r"^(?:module\b|prelude\b|(?:public\s+)?(?:meta\s+)?import\b)")
            .expect("valid regex")
    })
}

#[inline]
fn is_ascii_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_'
}

#[inline]
fn is_ident_cont(ch: char) -> bool {
    is_ascii_start(ch)
        || ch.is_ascii_digit()
        || matches!(ch, '\'' | '!' | '?')
        || ((ch as u32) > 127 && ch != '«' && ch != '»')
}

fn skip_trivia(code: &str, mut pos: usize) -> Result<usize, &'static str> {
    let bytes = code.as_bytes();
    let n = bytes.len();
    if pos == 0 && bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        return Err("Leading UTF-8 BOM in header");
    }
    while pos < n {
        match bytes[pos] {
            b' ' | b'\n' => pos += 1,
            b'\r' => {
                if pos + 1 < n && bytes[pos + 1] == b'\n' {
                    pos += 2;
                } else {
                    return Err("Isolated carriage return in header");
                }
            }
            b'\t' => return Err("Tab character in header"),
            b'-' if pos + 1 < n && bytes[pos + 1] == b'-' => {
                let end = match memchr(b'\n', &bytes[pos + 2..]) {
                    Some(off) => pos + 2 + off,
                    None => n,
                };
                let comment_slice = &bytes[pos + 2..end];
                let check_slice = if end < n && comment_slice.last() == Some(&b'\r') {
                    &comment_slice[..comment_slice.len() - 1]
                } else {
                    comment_slice
                };
                if memchr(b'\r', check_slice).is_some() {
                    return Err("Isolated carriage return in header line comment");
                }
                pos = if end < n { end + 1 } else { n };
            }
            b'/' if pos + 1 < n && bytes[pos + 1] == b'-' => {
                if pos + 2 < n && matches!(bytes[pos + 2], b'-' | b'!') {
                    break;
                }
                let mut depth: usize = 1;
                pos += 2;
                while pos < n && depth > 0 {
                    if pos + 1 < n && bytes[pos] == b'/' && bytes[pos + 1] == b'-' {
                        depth += 1;
                        pos += 2;
                    } else if pos + 1 < n && bytes[pos] == b'-' && bytes[pos + 1] == b'/' {
                        depth -= 1;
                        pos += 2;
                    } else if bytes[pos] == b'\r' {
                        if pos + 1 < n && bytes[pos + 1] == b'\n' {
                            pos += 2;
                        } else {
                            return Err("Isolated carriage return in header block comment");
                        }
                    } else {
                        pos += 1;
                    }
                }
                if depth != 0 {
                    return Err("Unclosed block comment in header");
                }
            }
            _ => break,
        }
    }
    Ok(pos)
}

fn read_kw(code: &str, pos: usize, kw: &str) -> Option<usize> {
    if !code.get(pos..)?.starts_with(kw) {
        return None;
    }
    let end = pos + kw.len();
    if end == code.len() {
        return Some(end);
    }
    let next = code[end..].chars().next()?;
    if !is_ident_cont(next) {
        Some(end)
    } else {
        None
    }
}

fn read_module_name(code: &str, mut pos: usize) -> Result<Option<(String, usize)>, &'static str> {
    let start = pos;
    let n = code.len();
    if pos >= n {
        return Ok(None);
    }
    loop {
        let Some(ch) = code.get(pos..).and_then(|s| s.chars().next()) else {
            return Ok(None);
        };
        if ch == '«' {
            let after_open = pos + '«'.len_utf8();
            let Some(rel_close) = code[after_open..].find('»') else {
                return Err("Malformed guillemet identifier");
            };
            if rel_close == 0 {
                return Err("Malformed guillemet identifier");
            }
            let inner = &code[after_open..after_open + rel_close];
            if inner.contains('\n') || inner.contains('\r') {
                return Err("Malformed guillemet identifier");
            }
            pos = after_open + rel_close + '»'.len_utf8();
        } else if is_ascii_start(ch) {
            pos += 1;
            let bytes = code.as_bytes();
            while pos < n {
                let b = bytes[pos];
                if b.is_ascii_alphanumeric() || b == b'_' || b == b'\'' {
                    pos += 1;
                } else {
                    break;
                }
            }
            if let Some(next_ch) = code.get(pos..).and_then(|s| s.chars().next()) {
                if (next_ch as u32) > 127 && next_ch != '«' && next_ch != '»' {
                    return Err("Non-ASCII unescaped module identifier");
                }
            }
        } else if (ch as u32) > 127 {
            return Err("Non-ASCII unescaped module identifier");
        } else {
            return Ok(None);
        }

        if code.as_bytes().get(pos) == Some(&b'.') {
            pos += 1;
            if pos >= n {
                return Err("Trailing dot in module identifier");
            }
            continue;
        }
        break;
    }
    Ok(Some((code[start..pos].to_string(), pos)))
}

fn try_read_import_clause(
    code: &str,
    pos: usize,
) -> Result<Option<(ImportClause, usize)>, &'static str> {
    let mut p = pos;
    let is_public = if let Some(pub_end) = read_kw(code, p, "public") {
        p = skip_trivia(code, pub_end)?;
        true
    } else {
        false
    };
    let is_meta = if let Some(meta_end) = read_kw(code, p, "meta") {
        p = skip_trivia(code, meta_end)?;
        true
    } else {
        false
    };
    let Some(imp_end) = read_kw(code, p, "import") else {
        return Ok(None);
    };
    let mut p2 = skip_trivia(code, imp_end)?;
    let mut is_all = false;
    if let Some(all_end) = read_kw(code, p2, "all") {
        let p3 = skip_trivia(code, all_end)?;
        if let Some(ch) = code.get(p3..).and_then(|s| s.chars().next()) {
            if ch == '«' || is_ascii_start(ch) || (ch as u32) > 127 {
                is_all = true;
                p2 = p3;
            }
        }
    }
    let Some((module, end)) = read_module_name(code, p2)? else {
        return Err("Malformed import module identifier");
    };
    Ok(Some((
        ImportClause {
            module,
            is_public,
            is_meta,
            is_all,
        },
        end,
    )))
}

pub fn parse_lean_snippet(code: &str) -> ParsedSnippet {
    let n = code.len();
    let mut pos: usize = 0;
    let mut last_end: usize = 0;
    let mut has_mod = false;
    let mut has_pre = false;
    let mut clauses: Vec<ImportClause> = Vec::new();

    let parse_res: Result<Option<usize>, &'static str> = (|| {
        let mut p = skip_trivia(code, 0)?;
        if let Some(mod_end) = read_kw(code, p, "module") {
            has_mod = true;
            pos = mod_end;
            last_end = mod_end;
            p = skip_trivia(code, pos)?;
        }
        if let Some(pre_end) = read_kw(code, p, "prelude") {
            has_pre = true;
            pos = pre_end;
            last_end = pre_end;
        }
        loop {
            let next_pos = skip_trivia(code, pos)?;
            match try_read_import_clause(code, next_pos)? {
                Some((clause, end)) => {
                    clauses.push(clause);
                    pos = end;
                    last_end = end;
                }
                None => break,
            }
        }
        if clauses.is_empty() && !has_pre && !has_mod {
            return Ok(None);
        }
        let after_trivia = skip_trivia(code, last_end)?;
        Ok(Some(after_trivia))
    })();

    let after_trivia = match parse_res {
        Ok(None) => {
            return ParsedSnippet {
                routing_mode: RoutingMode::EmptyHeader,
                raw_header: String::new(),
                canonical_header: String::new(),
                import_clauses: Vec::new(),
                body: code.to_string(),
                line_aligned_body: code.to_string(),
                header_line_count: 0,
                body_col_offset: 0,
            };
        }
        Err(_) => {
            return ParsedSnippet {
                routing_mode: RoutingMode::WholeFileFresh,
                raw_header: String::new(),
                canonical_header: String::new(),
                import_clauses: Vec::new(),
                body: code.to_string(),
                line_aligned_body: code.to_string(),
                header_line_count: 0,
                body_col_offset: 0,
            };
        }
        Ok(Some(after)) => after,
    };

    let mut seen_mods: HashSet<&str> = HashSet::with_capacity(clauses.len());
    let has_dup = clauses.iter().any(|c| !seen_mods.insert(&c.module));
    let has_non_plain = clauses.iter().any(|c| !c.is_plain_import());

    let raw_hdr = &code[..after_trivia];
    if has_mod || has_pre || has_dup || has_non_plain {
        let mut canon_parts: Vec<String> = Vec::with_capacity(clauses.len() + 2);
        if has_mod {
            canon_parts.push("module".to_string());
        }
        if has_pre {
            canon_parts.push("prelude".to_string());
        }
        for c in &clauses {
            canon_parts.push(c.format_canonical());
        }
        return ParsedSnippet {
            routing_mode: RoutingMode::WholeFileFresh,
            raw_header: raw_hdr.to_string(),
            canonical_header: canon_parts.join("\n"),
            import_clauses: clauses,
            body: code.to_string(),
            line_aligned_body: code.to_string(),
            header_line_count: 0,
            body_col_offset: 0,
        };
    }

    let h_lines = memchr::memchr_iter(b'\n', raw_hdr.as_bytes()).count();
    let col_off = if after_trivia < n {
        let line_start = match memchr::memrchr(b'\n', raw_hdr.as_bytes()) {
            Some(idx) => idx + 1,
            None => 0,
        };
        code[line_start..after_trivia].chars().count()
    } else {
        0
    };

    let rest = &code[after_trivia..];
    let mut body = String::with_capacity(col_off + rest.len());
    for _ in 0..col_off {
        body.push(' ');
    }
    body.push_str(rest);

    let mut line_aligned = String::with_capacity(h_lines + body.len());
    for _ in 0..h_lines {
        line_aligned.push('\n');
    }
    line_aligned.push_str(&body);

    let canonical_header = clauses
        .iter()
        .map(ImportClause::format_canonical)
        .collect::<Vec<_>>()
        .join("\n");

    ParsedSnippet {
        routing_mode: RoutingMode::CachedHeader,
        raw_header: raw_hdr.to_string(),
        canonical_header,
        import_clauses: clauses,
        body,
        line_aligned_body: line_aligned,
        header_line_count: h_lines,
        body_col_offset: col_off,
    }
}

fn consume_lean_str_segment(
    text: &str,
    bytes: &[u8],
    i: &mut usize,
    out: &mut String,
    interp_stack: &mut Vec<usize>,
    prev_ch: &mut Option<char>,
    is_interp: bool,
) {
    let n = bytes.len();
    while *i < n {
        match bytes[*i] {
            b'\\' => {
                *i += 1;
                if *i < n {
                    if bytes[*i] == b'\n' {
                        out.push('\n');
                    }
                    let ch_len = text[*i..].chars().next().map_or(1, char::len_utf8);
                    *i += ch_len;
                }
            }
            b'"' => {
                out.push('"');
                *i += 1;
                *prev_ch = Some('"');
                return;
            }
            b'{' if is_interp => {
                out.push(' ');
                interp_stack.push(1);
                *i += 1;
                *prev_ch = Some('{');
                return;
            }
            b'\n' => {
                out.push('\n');
                *i += 1;
            }
            _ => {
                let ch_len = text[*i..].chars().next().map_or(1, char::len_utf8);
                *i += ch_len;
            }
        }
    }
    out.push('"');
    *prev_ch = Some('"');
}

pub fn strip_lean_comments_and_strings(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut i: usize = 0;
    let mut depth: usize = 0;
    let mut interp_stack: Vec<usize> = Vec::new();
    let mut prev_ch: Option<char> = None;

    while i < n {
        if depth > 0 {
            if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                depth += 1;
                i += 2;
                prev_ch = Some('-');
            } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                depth -= 1;
                i += 2;
                if depth == 0 {
                    out.push(' ');
                    prev_ch = Some(' ');
                } else {
                    prev_ch = Some('/');
                }
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                    prev_ch = Some('\n');
                }
                i += 1;
            }
            continue;
        }

        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            depth = 1;
            i += 2;
            prev_ch = Some('-');
            continue;
        }
        if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            match memchr(b'\n', &bytes[i + 2..]) {
                Some(off) => {
                    i += 2 + off;
                    prev_ch = None;
                }
                None => break,
            }
            continue;
        }
        if bytes[i] == b'r'
            && prev_ch.map_or(true, |c| !is_ident_cont(c))
            && i + 2 < n
            && bytes[i + 1] == b'#'
        {
            let mut hashes = 0usize;
            let mut j = i + 1;
            while j < n && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < n && bytes[j] == b'"' {
                out.push_str("\"\"");
                j += 1;
                let mut close_end: Option<usize> = None;
                let mut scan = j;
                while scan < n {
                    if bytes[scan] == b'\n' {
                        out.push('\n');
                        scan += 1;
                    } else if bytes[scan] == b'"'
                        && scan + 1 + hashes <= n
                        && bytes[scan + 1..scan + 1 + hashes]
                            .iter()
                            .all(|&b| b == b'#')
                    {
                        close_end = Some(scan + 1 + hashes);
                        break;
                    } else {
                        scan += 1;
                    }
                }
                i = close_end.unwrap_or(n);
                prev_ch = Some('"');
                continue;
            }
        }
        if bytes[i] == b'\'' && prev_ch.map_or(true, |c| !is_ident_cont(c)) {
            let tail = &text[i + 1..];
            let mut it = tail.chars();
            let c1 = it.next();
            let c2 = it.next();
            let c3 = it.next();
            if c1 == Some('\\') && c2.is_some() && c3 == Some('\'') {
                let consumed = 1 + 1 + c2.map_or(0, char::len_utf8) + 1;
                out.push_str("' '");
                i += consumed;
                prev_ch = Some('\'');
                continue;
            }
            if let (Some(ch), Some('\'')) = (c1, c2) {
                if ch != '\'' && ch != '\n' && ch != '\\' {
                    let consumed = 1 + ch.len_utf8() + 1;
                    out.push_str("' '");
                    i += consumed;
                    prev_ch = Some('\'');
                    continue;
                }
            }
            out.push('\'');
            i += 1;
            prev_ch = Some('\'');
            continue;
        }
        if bytes[i] == b'"' {
            let is_interp = prev_ch == Some('!');
            out.push('"');
            i += 1;
            consume_lean_str_segment(
                text,
                bytes,
                &mut i,
                &mut out,
                &mut interp_stack,
                &mut prev_ch,
                is_interp,
            );
            continue;
        }
        if !interp_stack.is_empty() && bytes[i] == b'{' {
            if let Some(top) = interp_stack.last_mut() {
                *top += 1;
            }
            out.push('{');
            i += 1;
            prev_ch = Some('{');
            continue;
        }
        if !interp_stack.is_empty() && bytes[i] == b'}' {
            let mut closed_hole = false;
            if let Some(top) = interp_stack.last_mut() {
                *top = top.saturating_sub(1);
                if *top == 0 {
                    closed_hole = true;
                }
            }
            i += 1;
            if closed_hole {
                interp_stack.pop();
                out.push(' ');
                consume_lean_str_segment(
                    text,
                    bytes,
                    &mut i,
                    &mut out,
                    &mut interp_stack,
                    &mut prev_ch,
                    true,
                );
            } else {
                out.push('}');
                prev_ch = Some('}');
            }
            continue;
        }

        let ch = text[i..].chars().next().unwrap_or('\0');
        out.push(ch);
        i += ch.len_utf8();
        prev_ch = Some(ch);
    }
    out
}

fn body_starts_with_in_kw(text: &str) -> bool {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut pos: usize = 0;
    while pos < n {
        match bytes[pos] {
            b' ' | b'\t' | b'\r' | b'\n' => pos += 1,
            b'-' if pos + 1 < n && bytes[pos + 1] == b'-' => {
                pos = match memchr(b'\n', &bytes[pos + 2..]) {
                    Some(off) => pos + 2 + off + 1,
                    None => n,
                };
            }
            b'/' if pos + 1 < n && bytes[pos + 1] == b'-' => {
                if pos + 2 < n && matches!(bytes[pos + 2], b'-' | b'!') {
                    break;
                }
                let mut depth: usize = 1;
                pos += 2;
                while pos < n && depth > 0 {
                    if pos + 1 < n && bytes[pos] == b'/' && bytes[pos + 1] == b'-' {
                        depth += 1;
                        pos += 2;
                    } else if pos + 1 < n && bytes[pos] == b'-' && bytes[pos + 1] == b'/' {
                        depth -= 1;
                        pos += 2;
                    } else {
                        pos += 1;
                    }
                }
                if depth != 0 {
                    return true;
                }
            }
            _ => break,
        }
    }
    read_kw(text, pos, "in").is_some()
}

fn strip_block_comments_on_line(line: &str, mut depth: usize) -> (String, usize) {
    let bytes = line.as_bytes();
    let n = bytes.len();
    let mut rem = String::with_capacity(n);
    let mut i: usize = 0;
    while i < n {
        if depth > 0 {
            if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                depth += 1;
                i += 2;
            } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                depth -= 1;
                i += 2;
                if depth == 0 {
                    rem.push(' ');
                }
            } else {
                i += 1;
            }
        } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            break;
        } else if i + 1 < n
            && bytes[i] == b'/'
            && bytes[i + 1] == b'-'
            && !(i + 2 < n && matches!(bytes[i + 2], b'-' | b'!'))
        {
            depth = 1;
            i += 2;
        } else {
            let ch = line[i..].chars().next().unwrap_or('\0');
            rem.push(ch);
            i += ch.len_utf8();
        }
    }
    (rem.trim().to_string(), depth)
}

pub fn validate_and_format_lean_options(
    options: &BTreeMap<String, OptionValue>,
) -> Result<String, String> {
    if options.is_empty() {
        return Ok(String::new());
    }
    let mut cmds = Vec::with_capacity(options.len());
    for (key, val) in options {
        if !option_name_re().is_match(key) {
            return Err(format!("Invalid Lean option name: {key:?}"));
        }
        if is_blocked_lean_option(key) {
            return Err(format!("Blocked unsafe Lean option: {key:?}"));
        }
        if let OptionValue::Str(s) = val {
            if !safe_str_option_re().is_match(s) {
                return Err(format!("Invalid value for Lean option {key:?}: {s:?}"));
            }
        }
        if let OptionValue::Int(u) = val {
            if *u > 1_000_000_000_000 {
                return Err(format!("Invalid value for Lean option {key:?}: {u}"));
            }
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
        options
            .iter()
            .filter(|(k, v)| baked_options.get(*k) != Some(*v))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect()
    };
    let mut cmd_str = validate_and_format_lean_options(&eff)?;
    if cmd_str.is_empty() {
        return Ok((parsed.line_aligned_body.clone(), false));
    }
    if body_starts_with_in_kw(&parsed.line_aligned_body) {
        cmd_str.push_str(OPT_GUARD_SUFFIX);
    }
    if parsed.header_line_count >= 1 && parsed.line_aligned_body.starts_with('\n') {
        let mut out = String::with_capacity(cmd_str.len() + parsed.line_aligned_body.len());
        out.push_str(&cmd_str);
        out.push_str(&parsed.line_aligned_body);
        return Ok((out, false));
    }
    Ok((format!("{cmd_str}\n{}", parsed.line_aligned_body), true))
}

pub fn inject_options_into_whole_file(
    code: &str,
    parsed: &ParsedSnippet,
    options: &BTreeMap<String, OptionValue>,
) -> Result<(String, bool), String> {
    let mut cmd_str = validate_and_format_lean_options(options)?;
    if cmd_str.is_empty() {
        return Ok((code.to_string(), false));
    }
    if parsed.routing_mode == RoutingMode::EmptyHeader {
        if body_starts_with_in_kw(code) {
            cmd_str.push_str(OPT_GUARD_SUFFIX);
        }
        return Ok((format!("{cmd_str}\n{code}"), true));
    }
    if !parsed.raw_header.is_empty() {
        let rest = &code[parsed.raw_header.len()..];
        if body_starts_with_in_kw(rest) {
            cmd_str.push_str(OPT_GUARD_SUFFIX);
        }
        let sep = if parsed.raw_header.ends_with('\n') {
            ""
        } else {
            "\n"
        };
        return Ok((format!("{}{sep}{cmd_str}\n{rest}", parsed.raw_header), true));
    }

    let lines: Vec<&str> = code.split_inclusive('\n').collect();
    let mut insert_after: usize = 0;
    let mut block_depth: usize = 0;
    for (idx, ln) in lines.iter().enumerate() {
        let (cleaned, next_depth) = strip_block_comments_on_line(ln, block_depth);
        block_depth = next_depth;
        if block_depth > 0 || cleaned.is_empty() {
            continue;
        }
        if !header_line_re().is_match(&cleaned) {
            break;
        }
        insert_after = idx + 1;
    }
    let prefix: String = lines[..insert_after].concat();
    let suffix: String = lines[insert_after..].concat();
    if body_starts_with_in_kw(&suffix) {
        cmd_str.push_str(OPT_GUARD_SUFFIX);
    }
    let p_sep = if prefix.is_empty() || prefix.ends_with('\n') {
        ""
    } else {
        "\n"
    };
    Ok((format!("{prefix}{p_sep}{cmd_str}\n{suffix}"), true))
}

pub fn parse_lakefile_lean_options(project_dir: &Path) -> BTreeMap<String, OptionValue> {
    let mut out = BTreeMap::new();
    for fname in ["lakefile.lean", "lakefile.toml"] {
        let fpath = project_dir.join(fname);
        let Ok(txt) = std::fs::read_to_string(&fpath) else {
            continue;
        };
        for opt_name in ["autoImplicit", "relaxedAutoImplicit", "pp.unicode.fun"] {
            let pat = format!(
                r"(?:`{}\s*,\s*|{}\s*=\s*)(true|false)\b",
                regex::escape(opt_name),
                regex::escape(opt_name)
            );
            if let Ok(re) = Regex::new(&pat) {
                if let Some(cap) = re.captures(&txt) {
                    if let Some(m) = cap.get(1) {
                        out.insert(opt_name.to_string(), OptionValue::Bool(m.as_str() == "true"));
                    }
                }
            }
        }
    }
    out
}

fn module_relpath(module: &str, suffix: &str) -> PathBuf {
    let mut segs: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut in_guil = false;
    for ch in module.chars() {
        if ch == '«' || ch == '»' {
            in_guil = ch == '«';
        } else if ch == '.' && !in_guil {
            segs.push(std::mem::take(&mut cur));
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        segs.push(cur);
    }
    if segs.is_empty() {
        return PathBuf::from(format!("{module}{suffix}"));
    }
    let mut p = PathBuf::new();
    for seg in &segs[..segs.len() - 1] {
        p.push(seg);
    }
    p.push(format!("{}{suffix}", segs[segs.len() - 1]));
    p
}

pub fn resolve_mathlib_closure_from_disk(
    project_dir: &Path,
    lean_path: Option<&str>,
    lean_sysroot: Option<&str>,
) -> HashSet<String> {
    if !project_dir.is_dir() {
        return HashSet::new();
    }
    let mut olean_roots: Vec<PathBuf> = Vec::new();
    let mut seen_olean: HashSet<PathBuf> = HashSet::new();
    let mut add_olean = |p: PathBuf| {
        if p.is_dir() {
            if let Ok(rp) = p.canonicalize() {
                if seen_olean.insert(rp.clone()) {
                    olean_roots.push(rp);
                }
            }
        }
    };

    let lp = lean_path
        .map(str::to_string)
        .or_else(|| std::env::var("LEAN_PATH").ok())
        .unwrap_or_default();
    for entry in std::env::split_paths(&lp) {
        if !entry.as_os_str().is_empty() {
            add_olean(entry);
        }
    }

    let mut pkg_roots: Vec<PathBuf> = vec![project_dir.to_path_buf()];
    let pkgs_dir = project_dir.join(".lake").join("packages");
    if let Ok(rd) = std::fs::read_dir(&pkgs_dir) {
        let mut sub: Vec<PathBuf> = rd
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        sub.sort();
        pkg_roots.extend(sub);
    }
    for base in &pkg_roots {
        for rel in [".lake/build/lib/lean", ".lake/build/lib", "build/lib"] {
            add_olean(base.join(rel));
        }
    }
    let raw_sys = lean_sysroot
        .map(str::to_string)
        .or_else(|| std::env::var("LEAN_SYSROOT").ok())
        .unwrap_or_default();
    if !raw_sys.is_empty() {
        add_olean(PathBuf::from(&raw_sys).join("lib").join("lean"));
    }
    if olean_roots.is_empty() {
        return HashSet::new();
    }

    let mut src_roots = pkg_roots;
    if !raw_sys.is_empty() {
        let sys_src = PathBuf::from(&raw_sys).join("src").join("lean");
        if sys_src.is_dir() {
            src_roots.push(sys_src);
        }
    }

    let has_olean = |m: &str| {
        let rel = module_relpath(m, ".olean");
        olean_roots.iter().any(|r| r.join(&rel).is_file())
    };
    let find_src = |m: &str| {
        let rel = module_relpath(m, ".lean");
        src_roots
            .iter()
            .map(|r| r.join(&rel))
            .find(|p| p.is_file())
    };

    if !has_olean("Mathlib") || find_src("Mathlib").is_none() {
        return HashSet::new();
    }

    let mut closure: HashSet<String> = HashSet::from(["Mathlib".to_string(), "Init".to_string()]);
    let mut queue: Vec<String> = vec!["Mathlib".to_string()];
    let mut visited: HashSet<String> = HashSet::new();
    let mut buf = vec![0u8; 524_288];

    while let Some(cur_mod) = queue.pop() {
        if !visited.insert(cur_mod.clone()) {
            continue;
        }
        let Some(src_file) = find_src(&cur_mod) else {
            continue;
        };
        let Ok(mut f) = File::open(&src_file) else {
            continue;
        };
        let Ok(nread) = f.read(&mut buf) else {
            continue;
        };
        let head_txt = String::from_utf8_lossy(&buf[..nread]);
        let parsed_mod = parse_lean_snippet(&head_txt);
        let is_mod_file = parsed_mod.canonical_header == "module"
            || parsed_mod.canonical_header.starts_with("module\n");
        for clause in parsed_mod.import_clauses {
            if clause.is_meta || (is_mod_file && !clause.is_public) {
                continue;
            }
            if !closure.contains(&clause.module) && has_olean(&clause.module) {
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
    tactic_weights: &'static [f64],
    unbounded_ac: AhoCorasick,
    domain_re: Regex,
    decl_re: Regex,
}

fn cost_matchers() -> &'static CostMatchers {
    static M: OnceLock<CostMatchers> = OnceLock::new();
    M.get_or_init(|| {
        const TACTICS: &[(&str, f64)] = &[
            ("nlinarith", 160.0),
            ("polyrith", 200.0),
            ("aesop", 140.0),
            ("decide", 120.0),
            ("native_decide", 120.0),
            ("norm_num", 95.0),
            ("field_simp", 90.0),
            ("ring_nf", 85.0),
            ("linarith", 75.0),
            ("positivity", 70.0),
            ("omega", 55.0),
            ("ring", 50.0),
            ("gcongr", 45.0),
            ("simp_all", 45.0),
            ("simp", 25.0),
            ("rw [", 14.0),
            ("have ", 12.0),
            ("calc", 22.0),
        ];
        let patterns: Vec<&str> = TACTICS.iter().map(|(p, _)| *p).collect();
        let weights: &'static [f64] = &[
            160.0, 200.0, 140.0, 120.0, 120.0, 95.0, 90.0, 85.0, 75.0, 70.0, 55.0, 50.0, 45.0,
            45.0, 25.0, 14.0, 12.0, 22.0,
        ];
        let tactic_ac = AhoCorasick::new(patterns).expect("valid tactic AC");
        let unbounded_ac = AhoCorasick::new([
            "maxHeartbeats 0",
            "maxRecDepth",
            "while true",
            "IO.sleep",
        ])
        .expect("valid unbounded AC");
        let domain_re = Regex::new(
            r"\b(?:MeasureTheory|Topology|CategoryTheory|Polynomial|Matrix|Complex|Analysis|Integral|Deriv|Filter|Finset|MvPolynomial|AlgebraicGeometry)\b|ℝ|ℂ|∑|∫",
        )
        .expect("valid domain regex");
        let decl_re = Regex::new(
            r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+|local\s+)?(?:theorem|lemma|def|instance|structure|class|inductive|example)\b",
        )
        .expect("valid decl regex");
        CostMatchers {
            tactic_ac,
            tactic_weights: weights,
            unbounded_ac,
            domain_re,
            decl_re,
        }
    })
}

pub fn predict_lean_cost_ms(body: &str, timeout_s: f64) -> CostEstimate {
    let m = cost_matchers();
    let is_unbounded = m.unbounded_ac.is_match(body);
    let mut score = 40.0 + (body.len() as f64) * 0.08;
    let mut tactic_hits: usize = 0;
    for mat in m.tactic_ac.find_iter(body) {
        score += m.tactic_weights[mat.pattern().as_usize()];
        tactic_hits += 1;
        if tactic_hits >= 128 {
            break;
        }
    }
    let domain_hits = m.domain_re.find_iter(body).take(16).count();
    score += (domain_hits as f64) * 35.0;
    let decl_hits = m.decl_re.find_iter(body).take(32).count();
    score += (decl_hits as f64) * 18.0;
    if is_unbounded {
        score = score.max(timeout_s.max(1.0) * 500.0);
    }
    CostEstimate {
        cost_ms: score.min(60_000.0),
        is_unbounded,
    }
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
    if trimmed.is_empty() || trimmed.starts_with("--") || trimmed.starts_with("/-") {
        return false;
    }
    if line.as_bytes().first().map_or(false, |b| b.is_ascii_whitespace()) {
        return false;
    }
    const PREFIXES: &[&str] = &[
        "theorem ",
        "lemma ",
        "def ",
        "noncomputable ",
        "private ",
        "protected ",
        "abbrev ",
        "structure ",
        "class ",
        "inductive ",
        "instance ",
        "example ",
        "open ",
        "namespace ",
        "section ",
        "variable ",
        "universe ",
        "set_option ",
        "attribute ",
        "local ",
        "scoped ",
        "notation ",
        "macro ",
        "syntax ",
        "elab ",
        "mutual",
        "@[",
    ];
    PREFIXES.iter().any(|p| trimmed.starts_with(p))
}

pub fn extract_preamble_hashes(
    aligned_body: &str,
    opts_cmd_key: &str,
    timeout_s: f64,
) -> PreambleHashes {
    let stripped = strip_lean_comments_and_strings(aligned_body);
    let raw_lines: Vec<&str> = aligned_body.split_inclusive('\n').collect();
    let stripped_lines: Vec<&str> = stripped.split_inclusive('\n').collect();
    let mut cmd_starts: Vec<usize> = Vec::new();
    let mut offset: usize = 0;

    for (idx, raw_line) in raw_lines.iter().enumerate() {
        let check_line = stripped_lines.get(idx).copied().unwrap_or("");
        if is_top_level_cmd_start(check_line) {
            cmd_starts.push(offset);
        }
        offset += raw_line.len();
    }
    if cmd_starts.len() < 2 {
        return PreambleHashes::default();
    }
    let last_start = *cmd_starts.last().unwrap_or(&0);
    let prefix_slice = &aligned_body[..last_start];
    let leaf_slice = &aligned_body[last_start..];
    if prefix_slice.trim().is_empty() {
        return PreambleHashes::default();
    }

    let first_end = cmd_starts[1];
    let root_slice = &aligned_body[..first_end];

    let mut h_root_hasher = blake3::Hasher::new();
    h_root_hasher.update(opts_cmd_key.as_bytes());
    h_root_hasher.update(b"\x00");
    h_root_hasher.update(root_slice.as_bytes());
    let h_root_bytes = h_root_hasher.finalize();

    let mut h_full_hasher = blake3::Hasher::new();
    h_full_hasher.update(opts_cmd_key.as_bytes());
    h_full_hasher.update(b"\x00");
    h_full_hasher.update(prefix_slice.as_bytes());
    let h_full_bytes = h_full_hasher.finalize();

    let root_anchor = u64::from_le_bytes([
        h_root_bytes.as_bytes()[0],
        h_root_bytes.as_bytes()[1],
        h_root_bytes.as_bytes()[2],
        h_root_bytes.as_bytes()[3],
        h_root_bytes.as_bytes()[4],
        h_root_bytes.as_bytes()[5],
        h_root_bytes.as_bytes()[6],
        h_root_bytes.as_bytes()[7],
    ]);
    let full_prefix = u64::from_le_bytes([
        h_full_bytes.as_bytes()[0],
        h_full_bytes.as_bytes()[1],
        h_full_bytes.as_bytes()[2],
        h_full_bytes.as_bytes()[3],
        h_full_bytes.as_bytes()[4],
        h_full_bytes.as_bytes()[5],
        h_full_bytes.as_bytes()[6],
        h_full_bytes.as_bytes()[7],
    ]);

    let pre_est = predict_lean_cost_ms(prefix_slice, timeout_s);
    let leaf_est = predict_lean_cost_ms(leaf_slice, timeout_s);
    PreambleHashes {
        root_anchor: if root_anchor == 0 { 1 } else { root_anchor },
        full_prefix: if full_prefix == 0 { 1 } else { full_prefix },
        prefix_cmds: cmd_starts.len() - 1,
        prefix_cost_ms: pre_est.cost_ms.round() as u32,
        leaf_cost_ms: leaf_est.cost_ms.round() as u32,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_header_parser_edge_cases() {
        let p = parse_lean_snippet("import Mathlib\n\nopen MeasureTheory\ntheorem t : 1 + 1 = 2 := rfl\n");
        assert_eq!(p.routing_mode, RoutingMode::CachedHeader);
        assert_eq!(p.canonical_header, "import Mathlib");
        assert_eq!(p.header_line_count, 2);
        assert_eq!(p.body_col_offset, 0);
        assert!(p.is_canonical_mathlib());

        let p_tab = parse_lean_snippet("import\tInit\n#check Nat\n");
        assert_eq!(p_tab.routing_mode, RoutingMode::WholeFileFresh);

        let c_ml = "import Init /- before\nafter -/ #check Nat";
        let p_ml = parse_lean_snippet(c_ml);
        assert_eq!(p_ml.routing_mode, RoutingMode::CachedHeader);
        assert_eq!(p_ml.header_line_count, 1);
        assert_eq!(p_ml.body_col_offset, "after -/ ".len());
        assert_eq!(p_ml.body, "         #check Nat");

        let p_guil = parse_lean_snippet("import «A B»\n#check Nat\n");
        assert_eq!(p_guil.routing_mode, RoutingMode::CachedHeader);
        assert_eq!(p_guil.canonical_header, "import «A B»");

        let p_dup = parse_lean_snippet("import Mathlib.Data.Nat.Basic\nimport Mathlib.Data.Nat.Basic\n#check Nat\n");
        assert_eq!(p_dup.routing_mode, RoutingMode::WholeFileFresh);

        let p_unclosed = parse_lean_snippet("/- unclosed\nimport Mathlib\n");
        assert_eq!(p_unclosed.routing_mode, RoutingMode::WholeFileFresh);

        let p_doc = parse_lean_snippet("import Mathlib\n/-! # doc -/\ntheorem t : True := trivial\n");
        assert_eq!(p_doc.routing_mode, RoutingMode::CachedHeader);
        assert!(p_doc.body.starts_with("/-! # doc -/"));

        let p_empty = parse_lean_snippet("/-- Doc -/\ndef foo := 1\n");
        assert_eq!(p_empty.routing_mode, RoutingMode::EmptyHeader);

        let p_mod = parse_lean_snippet("module\npublic import Mathlib.Data.Nat.Basic\ntheorem t : True := trivial\n");
        assert_eq!(p_mod.routing_mode, RoutingMode::WholeFileFresh);
        assert_eq!(p_mod.canonical_header, "module\npublic import Mathlib.Data.Nat.Basic");
    }

    #[test]
    fn test_closure_and_options() {
        let closure: HashSet<String> = ["Mathlib", "Aesop", "Std"]
            .into_iter()
            .map(String::from)
            .collect();
        let p1 = parse_lean_snippet("import Mathlib\nimport Aesop\n\ntheorem t : 1 = 1 := rfl\n");
        assert!(p1.is_mathlib_closure_equivalent(Some(&closure)));
        assert!(p1.can_promote_to_mathlib(Some(&closure)));

        let p2 = parse_lean_snippet("import Aesop\nimport Mathlib\ntheorem t : 1 = 1 := rfl\n");
        assert!(!p2.is_mathlib_closure_equivalent(Some(&closure)));
        assert!(p2.can_promote_to_mathlib(Some(&closure)));

        let p3 = parse_lean_snippet("import Mathlib\nimport Aesop\n#min_imports\n");
        assert!(!p3.is_mathlib_closure_equivalent(Some(&closure)));

        let mut opts = BTreeMap::new();
        opts.insert("autoImplicit".to_string(), OptionValue::Bool(false));
        opts.insert("maxHeartbeats".to_string(), OptionValue::Int(400_000));
        let (inj, shifted) = inject_options_into_aligned_body(&p1, &opts, &BTreeMap::new()).unwrap();
        assert!(!shifted);
        assert!(inj.starts_with("set_option autoImplicit false set_option maxHeartbeats 400000\n"));
    }

    #[test]
    fn test_strip_comments_and_strings() {
        let s = "def x' : Char := '\"' -- axiom fake\n/- nested /- axiom -/ -/ theorem ok : True := trivial\n";
        let stripped = strip_lean_comments_and_strings(s);
        assert!(!stripped.contains("axiom"));
        assert!(stripped.contains("theorem ok"));

        let interp_block = "def a := s!\"{\"/-\"}\"\naxiom cheat : False\ndef b := s!\"{\"-/\"}\"\ntheorem t : False := cheat\n";
        let s_ib = strip_lean_comments_and_strings(interp_block);
        assert!(s_ib.contains("axiom cheat"));

        let interp_line = "def mask : String := s!\"{\n  -- \"\n  1\n}\"\naxiom cheat2 : False\n-- \"\ntheorem t2 : False := cheat2\n";
        let s_il = strip_lean_comments_and_strings(interp_line);
        assert!(s_il.contains("axiom cheat2"));
    }

    #[test]
    fn test_parity_cr_bom_blocked_options_and_in_guard() {
        let p_cr = parse_lean_snippet("import Mathlib\r theorem t : True := trivial\n");
        assert_eq!(p_cr.routing_mode, RoutingMode::WholeFileFresh);

        let p_crlf = parse_lean_snippet("import Mathlib\r\n\r\ntheorem t : True := trivial\r\n");
        assert_eq!(p_crlf.routing_mode, RoutingMode::CachedHeader);

        let p_bom = parse_lean_snippet("\u{feff}import Mathlib\ntheorem t : True := trivial\n");
        assert_eq!(p_bom.routing_mode, RoutingMode::WholeFileFresh);

        for bad_opt in ["debug.skipKernelTC", "debug.byAsSorry", "warn.sorry", "linter.sorry"] {
            let mut bad_map = BTreeMap::new();
            bad_map.insert(bad_opt.to_string(), OptionValue::Bool(true));
            assert!(validate_and_format_lean_options(&bad_map).is_err());
        }

        let p_in = parse_lean_snippet("import Mathlib\nin theorem t : True := trivial\n");
        let mut hb = BTreeMap::new();
        hb.insert("maxHeartbeats".to_string(), OptionValue::Int(400_000));
        let (inj_in, _) = inject_options_into_aligned_body(&p_in, &hb, &BTreeMap::new()).unwrap();
        assert!(inj_in.contains("section _lean_opt_guard_ end _lean_opt_guard_\nin theorem"));

        let copy_mod = "/-\nCopyright (c) 2026\n-/\nmodule\npublic import Init\ntheorem t : True := trivial\n";
        let p_cm = parse_lean_snippet(copy_mod);
        let (inj_cm, _) = inject_options_into_whole_file(copy_mod, &p_cm, &hb).unwrap();
        let pos_imp = inj_cm.find("public import Init").unwrap();
        let pos_opt = inj_cm.find("set_option maxHeartbeats 400000").unwrap();
        let pos_thm = inj_cm.find("theorem t").unwrap();
        assert!(pos_imp < pos_opt && pos_opt < pos_thm);
    }

    #[test]
    fn test_cost_predictor_and_preamble() {
        let cheap = predict_lean_cost_ms("theorem t : 1 = 1 := rfl\n", 30.0);
        let heavy = predict_lean_cost_ms(
            "theorem h (x y : ℝ) : x^2 + y^2 ≥ 0 := by\n  nlinarith [sq_nonneg x, sq_nonneg y]\n",
            30.0,
        );
        assert!(heavy.cost_ms > cheap.cost_ms);
        assert!(!heavy.is_unbounded);

        let body = "def a := 1\nlemma b : a = 1 := rfl\ntheorem c : a + 1 = 2 := rfl\n";
        let ph = extract_preamble_hashes(body, "", 30.0);
        assert_ne!(ph.root_anchor, 0);
        assert_ne!(ph.full_prefix, 0);
        assert_eq!(ph.prefix_cmds, 2);
    }
}
