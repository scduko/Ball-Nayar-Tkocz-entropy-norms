import BNT

/-!
# Axiom audit

Run with `lake env lean scripts/AxiomAudit.lean` after `lake build`.

Compares the root import closure with the source tree, then checks each project declaration, including compiler-generated ones.
It fails if any declaration depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/

open MeasureTheory in
/-- The Shannon statement, with the density hypotheses and marginal integrals written out. -/
example (F : ℝ × ℝ → ℝ) (hnonneg : ∀ x, 0 ≤ F x)
    (hlc : ∀ x y : ℝ × ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      F x ^ (1 - t) * F y ^ t ≤ F ((1 - t) • x + t • y))
    (hInt : Integrable F) (hMass : ∫ x, F x = 1) (hEven : ∀ x, F (-x) = F x) :
    Real.exp (∫ s, Real.negMulLog (∫ y, F (s - y, y))) ≤
      Real.exp (∫ z, Real.negMulLog (∫ y, F (z, y))) +
        Real.exp (∫ y, Real.negMulLog (∫ z, F (z, y))) :=
  BNT.bnt_conjecture ⟨⟨hnonneg, hlc⟩, hInt, hMass, hEven⟩

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root : System.FilePath := "BNT"
  let mut sources : NameSet := {}
  for path in (← root.walkDir).push "BNT.lean" do
    if path.extension == some "lean" then
      sources := sources.insert (← moduleNameOfFileName path none)
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`BNT).isPrefixOf mod then
      unless sources.contains mod do throwError "imported BNT module without source: {mod}"
      sources := sources.erase mod
      modules := modules + 1
      for name in env.header.moduleData[i]!.constNames do
        for ax in (← collectAxioms name) do
          unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
            throwError "unexpected axiom {ax} in {name}"
        count := count + 1
  unless sources.isEmpty do throwError "BNT.lean omits source modules: {sources.toList}"
  IO.println s!"PASS: {count} constants in {modules} BNT modules depend only on \
    propext, Classical.choice and Quot.sound."
