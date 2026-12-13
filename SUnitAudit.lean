module

import Lean
import all SUnitSolution

/-!
# Kernel and axiom checks

Check every local theorem body and compare Lean's axiom collector with a
separate walk from the public result through private dependencies.
-/

open Lean

private meta def permitted := #[`propext, `Classical.choice, `Quot.sound]

run_meta do
  let root := ``EffectiveSUnit.effective_s_unit_equation
  let env ← getEnv
  for mod in #[`SUnitChallenge, `Challenge] do
    if (env.getModuleIdx? mod).isSome then throwError "unexpected import {mod}"
  let some idx := env.getModuleIdx? `SUnitSolution | throwError "missing solution"
  let decls := env.header.moduleData[idx.toNat]!.constants
  let mut checked : Nat := 0
  for c in decls do
    for ax in ← collectAxioms c.name do
      unless permitted.contains ax do throwError "unexpected axiom {ax} in {c.name}"
    if let .thmInfo t := c then
      let .ok ty := Kernel.check env {} t.value | throwError "kernel rejected {t.name}"
      unless Kernel.isDefEqGuarded env {} ty t.type do throwError "wrong type for {t.name}"
      checked := checked + 1
  let axs ← collectAxioms root
  unless axs == permitted do throwError "unexpected axioms for {root} {axs}"
  logInfo m!"SUnitSolution checked {decls.size} declarations and {checked} proofs. {root} uses {axs}"

  -- Load full bodies for dependencies hidden by module visibility.
  let full ← importModules #[{module := `SUnitSolution}] {} (level := .private)
  let mut pending := #[root]
  let mut seen : NameHashSet := {}
  let mut found : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := full.checked.get.find? n | throwError "missing dependency {n}"
    if let .axiomInfo _ := c then found := found.insert n
    pending := pending ++ c.type.getUsedConstants
    if let some value := c.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
    if let .inductInfo i := c then pending := pending ++ i.ctors.toArray
    if let .recInfo r := c then
      pending := pending ++ r.all.toArray
      for rule in r.rules do pending := pending ++ rule.rhs.getUsedConstants
  let actual := found.toArray.qsort Name.lt
  unless actual == permitted do throwError "unexpected recursive dependencies {actual}"
  logInfo m!"Full traversal of {seen.size} declarations found exactly {actual}"
