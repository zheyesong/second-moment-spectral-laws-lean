import EllipticLaw
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
Check the import closure against the library on disk. Attribute constants to
their defining modules so the audit includes generated and private declarations.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root := `EllipticLaw
  let mut expected : NameSet := ({} : NameSet).insert root
  for path in ← (System.FilePath.mk "EllipticLaw").walkDir do
    if path.extension == some "lean" then
      let mod := (path.withExtension "").components.foldl Name.str Name.anonymous
      expected := expected.insert mod
  let mut loaded : Nat := 0
  let mut missing := expected
  for mod in env.header.moduleNames do
    if root.isPrefixOf mod then
      unless expected.contains mod do throwError "No source for module {mod}"
      missing := missing.erase mod
      loaded := loaded + 1
  unless missing.isEmpty do throwError "Missing imports {missing.toList}"

  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless expected.contains env.header.moduleNames[idx.toNat]! do continue
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError "Open type for {name}"
    for dep in ← Lean.collectAxioms name do
      unless allowed.contains dep do throwError "{name} depends on unexpected axiom {dep}"
    checked := checked + 1
  if checked == 0 then throwError "No library constants found"
  logInfo m!"Checked {checked} constants in {loaded} loaded modules."
