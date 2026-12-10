import Lake
open Lake DSL System

package «lean_rl» where

target kernel_hb_reset.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "kernel_hb_reset.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "kernel_hb_reset.c"
  let leanInclude := (← getLeanIncludeDir).toString
  let weakArgs := #["-I", leanInclude, "-O2", "-DNDEBUG", "-fPIC"]
  buildO oFile srcJob weakArgs #[] "cc" getLeanTrace

target kernel_hb_reset_cpp.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "kernel_hb_reset_cpp.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "kernel_hb_reset_cpp.cpp"
  let weakArgs := #["-O2", "-DNDEBUG", "-fPIC"]
  let compiler := if System.Platform.isOSX then "clang++" else "c++"
  buildO oFile srcJob weakArgs #[] compiler getLeanTrace

extern_lib libleanrl_hb pkg := do
  let name := nameToStaticLib "leanrl_hb"
  let oJob1 ← kernel_hb_reset.o.fetch
  let oJob2 ← kernel_hb_reset_cpp.o.fetch
  buildStaticLib (pkg.staticLibDir / name) #[oJob1, oJob2]

lean_lib «LeanRL» where

@[default_target]
lean_exe «leancheck_tier1» where
  root := `LeanRL.Tier1
  supportInterpreter := true
  moreLinkArgs :=
    if !System.Platform.isOSX && !System.Platform.isWindows then
      #["-Wl,--emit-relocs", "-Wl,-z,max-page-size=0x200000"]
    else
      #[]

@[default_target]
lean_exe «leancheck_tier2» where
  root := `LeanRL.Tier2
  supportInterpreter := false
  moreLinkArgs :=
    if !System.Platform.isOSX && !System.Platform.isWindows then
      #["-Wl,-z,max-page-size=0x200000"]
    else
      #[]

@[default_target]
lean_exe «leancheck_register» where
  root := `LeanRL.Register
  supportInterpreter := true
  moreLinkArgs :=
    if !System.Platform.isOSX && !System.Platform.isWindows then
      #["-Wl,-z,max-page-size=0x200000"]
    else
      #[]
