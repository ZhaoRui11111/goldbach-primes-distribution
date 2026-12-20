import G29Distribution
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open GoldbachReview Finset Filter Real MeasureTheory
open scoped Classical

/- 直接展开目标。错误界 E 在余类和两个区间之前选定，平方在模数求和之外。
   完整证明和精简版分别用同一份展开式检查主定理。 -/
example :
    ∀ θ : ℝ, 0 < θ → θ < 1/2 →
    ∀ A b : ℝ, 0 < A → 0 ≤ b → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, 1 < X ∧ ∃ E : ℕ → ℕ → ℝ,
      (∀ N ∈ (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even, ∀ q ∈ Icc 1 ⌊X^θ⌋₊,
        0 ≤ E N q ∧
        ∀ a : ℕ, (a < q ∧ a.Coprime q ∧ (N+q-a).Coprime q) →
        ∀ I J : Set ℝ, (I.OrdConnected ∧ I ⊆ Set.Ioc 0 (2*X)) →
          (J.OrdConnected ∧ J ⊆ Set.Ioc 0 (2*X)) →
          |(∑ p ∈ Icc 1 N,
              if p.Prime ∧ (N-p).Prime ∧ Nat.ModEq q p a ∧
                (p:ℝ) ∈ I ∧ ((N-p:ℕ):ℝ) ∈ J
              then log p * log (N-p : ℕ) else 0) -
            ((∏' p : Nat.Primes, (1 - (if p.val ∣ N then 1 else 2)/(p.val:ℝ)) /
              (1-1/(p.val:ℝ))^2) /
              (q * ∏ p ∈ q.primeFactors, (1 - (if p ∣ N then 1 else 2)/(p:ℝ)))) *
             volume.real (I ∩ (fun t : ℝ => (N:ℝ)-t) ⁻¹' J)| ≤ E N q) ∧
      (∑ N ∈ (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even,
        (∑ q ∈ Icc 1 ⌊X^θ⌋₊, (q.divisors.card:ℝ)^b * E N q)^2)
        ≤ X * (C*X/(log X)^A)^2 :=
  improved_distribution

#print axioms GoldbachReview.improved_distribution

open Lean

/- 从展开后的证明项出发，沿项目内引用前进。包括 Lean 自动生成的辅助声明。 -/
run_cmd do
  let env ← getEnv
  let root := ``GoldbachReview.improved_distribution
  let ci ← getConstInfo root
  unless ci.isTheorem && ci.type.isConstOf ``GoldbachReview.ImprovedGoal do
    throwError "Unexpected target type"
  let modules := env.header.moduleData.filter fun md =>
    md.constants.any (fun c => (`GoldbachReview).isPrefixOf c.name)
  unless modules.size == 29 do throwError m!"Expected 29 proof modules, got {modules.size}"
  let mut names : NameSet := {}
  for md in modules do
    for c in md.constants do
      names := names.insert c.name
  let mut visited : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if !visited.contains n then
      visited := visited.insert n
      for d in (← getConstInfo n).getUsedConstantsAsSet do
        if names.contains d then todo := d :: todo
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut missed := #[]
  let mut output := ""
  for line in (← IO.FS.readFile "Reading/names.txt").splitOn "\n" do
    let name := line.trimAscii.toString
    if !name.isEmpty then
      let n := name.toName
      unless (← getConstInfo n).isTheorem do throwError m!"Not a theorem: {n}"
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError m!"Unexpected axiom {a} in {n}"
      unless visited.contains n do missed := missed.push n
      count := count + 1
  unless count == 1291 do throwError m!"Checked {count} explicit theorems"
  -- simp uses this rfl lemma in chapter 20. It disappears after elaboration.
  unless missed == #[``GoldbachReview.mainArcDelta_apply] do
    throwError m!"Unexpected source-only lemmas: {missed}"
  for md in modules do
    for c in md.constants do
      let mut deps := #[]
      for d in c.getUsedConstantsAsSet do
        if names.contains d then deps := deps.push d.toString
      output := output ++ c.name.toString ++ "\t" ++ String.intercalate "\t" deps.toList ++ "\n"
  IO.FS.writeFile ".lake/core.tsv" output
  logInfo m!"PASS: {count} audited, {count - missed.size} in the theorem closure, {missed.size} simp lemma. CLOSED {ci.name} : {ci.type}"
