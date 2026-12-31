/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
import Lean

/-!
# Axiom sweep: whole-library kernel-level axiom and `sorry` accounting

For each declaration under the selected module roots, the sweep computes the axioms its
type and value depend on. It follows dependencies through the compiled environment,
including cycles among mutually defined declarations. The default root is `PolyFun`.

Because this reads elaborated `.olean` data rather than source text, it sees exactly what
the kernel accepted: private declarations and instances are reported, compiler-generated
auxiliaries are traversed (their taint surfaces on the parent declaration), and no
source-level heuristics are involved. The sweep covers what the root modules transitively
import — pair it with the repo's import-completeness gate so every
source file is actually in scope; an unimported file is invisible to any kernel-level
census.

Known blind spots, shared with `#print axioms` (all environment-walking tools):
* structure-field **default values** and autoparams (`:= by sorry`) are re-elaborated at
  each use site and attach to no swept constant of the defining module;
* `example`s never enter the environment;
* files not transitively imported by the swept roots are invisible (pair with the repo's
  import-completeness gate).
A source-level `sorry` grep is the complementary check for the first two.

Modes (run after `lake build`):

```
lake exe polyfun-axiomsweep                     # summary only
lake exe polyfun-axiomsweep --out report.json   # also write the full per-declaration report
lake exe polyfun-axiomsweep --declarations FILE # write a review inventory from current output
lake exe polyfun-axiomsweep --check             # fail on taint or out-of-date build output
```

`--check` is a zero-debt gate: it fails on every declaration
that depends on `sorryAx` or a non-standard axiom (anything beyond `propext`,
`Classical.choice`, and `Quot.sound`). Native trust axioms surface here too:
`native_decide`-style tactics mint per-declaration
`…._native.<tactic>.ax_<number>_<number>` axioms, recorded under their owning
declaration. There is no baseline or allowlist, so no committed file can pre-authorize taint.

The sweep also checks that it reads current build output. A failed build keeps the last
successful `.olean` of every module it skips. An umbrella `.olean` older than its source can
therefore omit a module that the source now imports. Before importing the roots, the sweep runs
`lake build --no-build` on them as module targets (`+Root`), with the Lake that `LAKE`
names, which `lake exe` sets. Lake applies its rebuild check to each root and to every
module it imports, including modules outside the roots. The check covers a module's source,
the traces of its imports, its options and the toolchain. When a build would rebuild a
module, Lake exits with status 3. The sweep then prints Lake's report and records
`buildCurrent: false` in its report. `--check` exits with status 3, because taint counts read
from stale output may be wrong. Any other failure of this check is an error. Lake runs in the
current directory, so run the sweep from the workspace root.
-/

open Lean

namespace AxiomSweep

/-- Root modules swept when no `--root` is given. -/
def defaultRoots : Array Name := #[`PolyFun]

/-- Axioms that carry no extra trust assumptions beyond Lean's standard foundation. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Phase 1: DFS. Compute, for every constant reachable from the work list, an
under-approximation of the set of axioms it transitively depends on, memoised across
roots via `memo`. Also records the finalisation order — a topological order of the
dependency graph except inside mutual-inductive cycles.

`gray` marks constants whose dependencies are still being expanded. Back-edges (cycles,
which the kernel only permits inside mutual inductive families) contribute nothing in
this phase; `repair` below propagates to the true fixpoint. An axiom contributes itself
plus anything reachable through its *type* (matching Lean's own `CollectAxioms`). -/
partial def collect (env : Environment) (stack : List Name) (gray : Std.HashSet Name)
    (memo : Std.HashMap Name (Array Name)) (order : Array Name) :
    Std.HashMap Name (Array Name) × Array Name :=
  match stack with
  | [] => (memo, order)
  | n :: rest =>
    if memo.contains n then
      collect env rest gray memo order
    else match env.find? n with
      | none => collect env rest gray (memo.insert n #[]) order
      | some ci =>
        let deps := ci.getUsedConstantsAsSet.toList
        if gray.contains n then
          let seed : Array Name := if ci matches .axiomInfo _ then #[n] else #[]
          let axs := deps.foldl (init := seed) fun acc d =>
            match memo[d]? with
            | some as => as.foldl (init := acc) fun acc a =>
                if acc.contains a then acc else acc.push a
            | none => acc
          collect env rest gray (memo.insert n axs) (order.push n)
        else
          let pending := deps.filter fun d => !memo.contains d && !gray.contains d
          collect env (pending ++ stack) (gray.insert n) memo order

/-- Phase 2: propagate to fixpoint. The DFS under-approximates inside mutual-inductive
cycles (a member's taint may not reach its siblings), and — because `memo` persists
across roots — anything finalised after reading such a member inherits the error.
Re-deriving every set in finalisation order until nothing changes computes the least
fixpoint of the closure equations: the true kernel-level axiom dependency set. This is
strictly more accurate than `#print axioms`, whose `CollectAxioms` has the same
mutual-family blind spot this phase repairs. Sets grow monotonically and are bounded,
so termination is immediate; in practice one or two passes suffice. -/
partial def repair (env : Environment) (order : Array Name)
    (memo : Std.HashMap Name (Array Name)) : Std.HashMap Name (Array Name) :=
  let (memo', changed) := order.foldl (init := (memo, false)) fun (memo, changed) n =>
    match env.find? n with
    | none => (memo, changed)
    | some ci =>
      let deps := ci.getUsedConstantsAsSet.toList
      let seed : Array Name := if ci matches .axiomInfo _ then #[n] else #[]
      let axs := deps.foldl (init := seed) fun acc d =>
        match memo[d]? with
        | some as => as.foldl (init := acc) fun acc a =>
            if acc.contains a then acc else acc.push a
        | none => acc
      let old := (memo[n]?.getD #[]).size
      if axs.size == old then (memo, changed)
      else (memo.insert n axs, true)
  if changed then repair env order memo' else memo'

/-- One row of the per-declaration report. -/
structure Entry where
  name : String
  module : String
  kind : String
  line : Option Nat
  axioms : Array String
  deriving ToJson

/-- The kernel dependency graph restricted to declarations with `sorryAx` taint.
Internal auxiliaries are retained so consumers can distinguish direct admissions
from inherited debt without guessing from declaration names or source text. -/
structure SorryDependency where
  name : String
  kind : String
  type : String
  direct : Bool
  dependencies : Array String
  deriving ToJson

/-- A declaration depending on axioms beyond the standard foundation (and `sorryAx`,
which is tracked separately). -/
structure NonstandardEntry where
  name : String
  axioms : Array String
  deriving FromJson, ToJson

/-- The tainted declarations of a sweep, which the zero-debt policy requires to be empty. -/
structure Taint where
  «sorry» : Array String
  nonstandard : Array NonstandardEntry

/-- Whether `s` is a nonempty string of ASCII decimal digits. -/
def isDecimal (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => '0' ≤ c && c ≤ '9'

/-- Collapse exactly the generated counter suffix of native trust axioms
(`Foo._native.native_decide.ax_1_1` → `Foo._native.native_decide`). Names that merely
contain `._native.` or resemble a generated suffix are preserved. -/
def normalizeAxiomName (s : String) : String :=
  match s.splitOn "._native." with
  | [owner, tail] =>
    match tail.splitOn "." with
    | [tactic, counter] =>
      match counter.splitOn "_" with
      | ["ax", major, minor] =>
        if !owner.isEmpty && !tactic.isEmpty && isDecimal major && isDecimal minor then
          owner ++ "._native." ++ tactic
        else
          s
      | _ => s
    | _ => s
  | _ => s

/-- Sort and deduplicate (normalisation can identify adjacent names). -/
def dedupSort (a : Array String) : Array String :=
  (a.qsort (· < ·)).foldl (init := #[]) fun acc x =>
    if acc.back? == some x then acc else acc.push x

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Whether to report a constant: skip compiler-internal auxiliaries (`_proof_*`,
`match_*`, numbered equation lemmas, …), whose axiom footprint is inherited by their
parent declaration, but keep `private` declarations (checked under their user-facing
name, since the `_private` mangling would otherwise look internal). On-demand aux
lemmas with symbolic names (`.eq_def`, `.congr_simp`) are reported. -/
def isReportable (n : Name) : Bool :=
  !n.hasMacroScopes && !((privateToUserName? n).getD n).isInternalDetail

/-- Review metadata for declarations that have a source location. The axiom check uses
all entries, including generated constants. Only the optional inventory needs this view. -/
private def writeDeclarations (path : String) (targets : Array (Name × Name))
    (memo : Std.HashMap Name (Array Name)) : CoreM Unit := do
  let env ← getEnv
  let simpSet ← Meta.getSimpTheorems
  let mut rows := #[]
  for (c, mod) in targets do
    let some ci := env.find? c | continue
    let some loc ← findDeclarationRanges? c | continue
    let signature ← Core.withCurrHeartbeats <| Meta.MetaM.run' (PrettyPrinter.ppSignature c)
    let rflLemma ← if ci.isTheorem then Meta.isRflTheorem c else pure false
    let body := if ci.isTheorem then none else (ci.value? true).map (toString ·.hash)
    rows := rows.push (c.toString, Json.mkObj [
      ("module", toJson mod.toString), ("line", toJson loc.selectionRange.pos.line),
      ("private", toJson (isPrivateName c)), ("kind", toJson (kindOf ci)),
      ("signature", toJson (signature.fmt.pretty 1000)), ("type", toJson (toString ci.type.hash)),
      ("body", toJson body), ("rfl", toJson rflLemma),
      ("instance", toJson (← Meta.getInstancePriority? c)), ("simp", toJson (simpSet.isLemma (.decl c))),
      ("reducibility", toJson (reprStr (← getReducibilityStatus c))),
      ("noncomputable", toJson (isNoncomputable env c)),
      ("axioms", toJson (dedupSort ((memo[c]?.getD #[]).map (·.toString))))])
  IO.FS.writeFile path (Json.mkObj rows.toList).compress

/-- Enumerate the reportable declarations of every module under one of `roots` and
compute their axiom closures. -/
def buildEntries (roots : Array Name) (includeGraph : Bool)
    (inventory : Option String) : CoreM (Array Entry × Nat × Array SorryDependency) := do
  let env ← getEnv
  let mut targets : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut moduleCount := 0
  for (mname, mdata) in env.header.moduleNames.zip env.header.moduleData do
    if roots.any (·.isPrefixOf mname) then
      moduleCount := moduleCount + 1
      for c in mdata.constNames do
        -- A realised constant (e.g. `.congr_simp`) can appear in several modules'
        -- `constNames`; report it once, under the first module that carries it.
        if isReportable c && !seen.contains c then
          seen := seen.insert c
          targets := targets.push (c, mname)
  let (memo0, order) :=
    targets.foldl (init := (({} : Std.HashMap Name (Array Name)), (#[] : Array Name)))
      fun (memo, order) (c, _) => collect env [c] {} memo order
  let memo := repair env order memo0
  if let some path := inventory then writeDeclarations path targets memo
  let mut entries : Array Entry := #[]
  for (c, mname) in targets do
    let some ci := env.find? c | continue
    let line := (← findDeclarationRanges? c).map (·.range.pos.line)
    entries := entries.push {
      name := c.toString
      module := mname.toString
      kind := kindOf ci
      line := line
      axioms := dedupSort ((memo[c]?.getD #[]).map (normalizeAxiomName ·.toString)) }
  let mut graph : Array SorryDependency := #[]
  if includeGraph then
    for c in order do
      if c == ``sorryAx || !(memo[c]?.getD #[]).contains ``sorryAx then continue
      let some ci := env.find? c | continue
      let deps := ci.getUsedConstantsAsSet.toList.toArray
      let type ← Meta.MetaM.run' (Meta.ppExpr ci.type)
      graph := graph.push {
        name := c.toString
        kind := kindOf ci
        type := type.pretty
        direct := deps.contains ``sorryAx
        dependencies := dedupSort ((deps.filter fun d => d != ``sorryAx &&
          (memo[d]?.getD #[]).contains ``sorryAx).map (·.toString)) }
  return (entries.qsort (fun a b => a.name < b.name), moduleCount,
    graph.qsort (fun a b => a.name < b.name))

def isStandard (a : String) : Bool :=
  standardAxioms.any (toString · == a)

def sorryAxName : String := "sorryAx"

/-- Non-standard axioms of an entry: everything beyond the standard foundation, with
`sorryAx` tracked separately. -/
def nonstandardOf (e : Entry) : Array String :=
  e.axioms.filter fun a => !isStandard a && a != sorryAxName

/-- The current build's taint sets (deterministically sorted, since `entries` is sorted
by name). -/
def taintOf (entries : Array Entry) : Taint where
  «sorry» := (entries.filter (·.axioms.contains sorryAxName)).map (·.name)
  nonstandard := entries.filterMap fun e =>
    let bad := nonstandardOf e
    if bad.isEmpty then none else some { name := e.name, axioms := bad }

/-! ## Out-of-date build output -/

/-- The exit status of `--check` on out-of-date build output. It is the status that
`lake build --no-build` returns when a target needs a rebuild. -/
def staleStatus : UInt32 := 3

/-- Whether Lake reports the build output of `roots` up to date. Runs
`lake build --no-build +R₁ +R₂ …` in the current directory, with the Lake that `LAKE` names.
Lake returns 0 when neither a root nor a module it imports needs a rebuild. It returns
`staleStatus` when one does, and Lake's report is then copied to standard error. Any other
outcome throws, since it leaves the answer unknown. -/
def lakeBuildCurrent (roots : Array Name) : IO Bool := do
  let some lake ← IO.getEnv "LAKE"
    | throw <| .userError "cannot check the build output: LAKE is not set; \
        run the sweep with `lake exe`, which sets it"
  let out ← IO.Process.output {
    cmd := lake
    args := #["build", "--no-build", "--log-level", "error"] ++ roots.map fun r => s!"+{r}" }
  if out.exitCode == 0 then return true
  if out.exitCode == staleStatus then
    IO.eprintln "axiomsweep: Lake reports that build output of the roots is out of date, so \
      the sweep may read stale `.olean` files. Run `lake build` for the roots, fix any build \
      errors, and sweep again. Lake's report:"
    IO.eprint out.stdout
    IO.eprint out.stderr
    return false
  throw <| .userError s!"cannot check the build output: `{lake} build --no-build` exited \
    with status {out.exitCode}:\n{out.stdout}{out.stderr}"

/-- Check the current taint sets against PolyFun's zero-debt policy. Returns `1` for a taint
finding on current build output. Returns `staleStatus` for out-of-date output, tainted or not,
since its taint sets may be wrong. -/
def runCheck (cur : Taint) (current : Bool) : IO UInt32 := do
  if !cur.«sorry».isEmpty then
    IO.eprintln s!"axiomsweep: {cur.«sorry».size} declaration(s) depend on sorryAx:"
    for n in cur.«sorry» do IO.eprintln s!"  {n}"
  if !cur.nonstandard.isEmpty then
    IO.eprintln s!"axiomsweep: {cur.nonstandard.size} declaration(s) depend on \
      non-standard axioms:"
    for e in cur.nonstandard do IO.eprintln s!"  {e.name} : {e.axioms}"
  if !current then
    IO.eprintln "axiomsweep: check failed; the build output is out of date, so the counts \
      above may be wrong"
    return staleStatus
  if !cur.«sorry».isEmpty || !cur.nonstandard.isEmpty then
    IO.eprintln "axiomsweep: check failed; remove all axiom and sorry taint"
    return 1
  IO.println "axiomsweep: check passed (zero axiom/sorry taint)."
  return 0

structure Config where
  roots : Array Name := #[]
  out? : Option String := none
  inventory : Option String := none
  check : Bool := false

def parseArgs : List String → Config → Except String Config
  | [], cfg => .ok cfg
  | "--check" :: rest, cfg => parseArgs rest { cfg with check := true }
  | "--declarations" :: path :: rest, cfg => parseArgs rest { cfg with inventory := some path }
  | "--out" :: path :: rest, cfg => parseArgs rest { cfg with out? := some path }
  | "--root" :: mod :: rest, cfg =>
    parseArgs rest { cfg with roots := cfg.roots.push mod.toName }
  | arg :: _, _ => .error s!"axiomsweep: unknown or incomplete argument: {arg}\n\
      usage: lake exe polyfun-axiomsweep [--out FILE] [--declarations FILE] [--check] [--root MOD]*"

end AxiomSweep

open AxiomSweep in
private unsafe def runSweep (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args {} with
    | .ok cfg => pure cfg
    | .error e => IO.eprintln e; return 2
  let roots := if cfg.roots.isEmpty then defaultRoots else cfg.roots
  let current ← lakeBuildCurrent roots
  if cfg.inventory.isSome && !current then return staleStatus
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← try
      importModules (roots.map ({ module := · })) {} (trustLevel := 1024)
        (loadExts := true)
    catch e =>
      IO.eprintln s!"axiomsweep: cannot import root modules {roots}: {e.toString}\n\
        (roots must be importable modules — glob-based libs without an umbrella \
        module cannot be swept by library name)"
      return (2 : UInt32)
  let ((entries, moduleCount, sorryGraph), _) ← (buildEntries roots cfg.out?.isSome cfg.inventory).toIO
    { fileName := "<axiomsweep>", fileMap := default } { env }
  let cur := taintOf entries
  let distinctNonstd := cur.nonstandard.foldl (init := (#[] : Array String)) fun acc e =>
    e.axioms.foldl (init := acc) fun acc a => if acc.contains a then acc else acc.push a
  IO.println s!"axiomsweep: {entries.size} declarations across {moduleCount} modules \
    under {roots}"
  IO.println s!"  sorryAx-tainted: {cur.«sorry».size}"
  IO.println s!"  non-standard-axiom-tainted: {cur.nonstandard.size} \
    (axioms: {distinctNonstd})"
  if let some out := cfg.out? then
    let report := Json.mkObj [
      ("roots", toJson (roots.map (·.toString))),
      ("declarationCount", toJson entries.size),
      ("buildCurrent", toJson current),
      ("sorryGraph", toJson sorryGraph),
      ("declarations", toJson entries)]
    IO.FS.writeFile out (report.pretty ++ "\n")
    IO.println s!"axiomsweep: wrote report to {out}"
  if cfg.check then
    return (← runCheck cur current)
  return 0

/-- Under `--check`, exit status 1 denotes axiom debt and 3 (`staleStatus`) out-of-date build
output. Argument, import, and I/O errors return 2, as does a build-output check that cannot
run. -/
unsafe def main (args : List String) : IO UInt32 := do
  try
    runSweep args
  catch e =>
    IO.eprintln s!"axiomsweep: {e}"
    return 2
