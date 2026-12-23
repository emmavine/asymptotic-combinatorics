module

public import RuskeySavage.Levels.Main
public import Tests.PerfectMatchings
public import Tests.UniformWeight

@[expose] public section

/-!
# Systems of levels exist for every number of levels

* `stepLevels` has the type `StepLevels` of `RuskeySavage/Statements/Levels.lean`.
* `levelData_large`: systems of levels exist for every `k ≥ 3` and every large `n`, with exponents that do not depend
  on `k`. So the hypotheses of `StepMix` and `StepPaths` are not vacuous for large `n`.
-/

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined

example : Combined.StepLevels := Combined.stepLevels

theorem levelData_large : ∃ a B C : ℝ, 0 < a ∧ 1 ≤ B ∧ 1 ≤ C ∧ ∀ k : ℕ, 3 ≤ k → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (M P : Finset (Sym2 (V n))) (Lk : Finset (Sym2 (Place n))) (ι : Type) (_ : Fintype ι) (inn out : ι → Place n)
      (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l : ℕ), IsPerfectMatchingOf (Q n) M ∧
        LevelData a B C k M none P Lk inn out lev W l := by
  obtain ⟨a, B, C, ha, n₁, h1⟩ := finalData_perfect
  obtain ⟨a', B', C', ha', hB', hC', H⟩ := stepLevels a B C ha
  refine ⟨a', B', C', ha', hB', hC', fun k hk => ?_⟩
  obtain ⟨n₂, h2⟩ := H k hk
  refine ⟨n₁ + n₂ + 3, fun n hn => ?_⟩
  obtain ⟨M, hM, hc⟩ := exists_perfect_inCase n (by omega)
  obtain ⟨P', Lk, ι, hι, inn, out, lev, W, l, -, hD⟩ :=
    h2 n (by omega) M none M (maximal_of_perfect hM) hc (h1 n (by omega) M hM hc)
  exact ⟨M, P', Lk, ι, hι, inn, out, lev, W, l, hM, hD⟩

end Combined.Lev
