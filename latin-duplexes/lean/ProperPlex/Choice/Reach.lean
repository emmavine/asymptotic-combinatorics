module

public import ProperPlex.Choice.High
public import ProperPlex.Choice.Transfer

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι E : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    {S : Submodule ℝ (E → ℝ)} {F : (E → ℝ) →ₗ[ℝ] (ι → ℝ)}
    {d ε U : ℝ}

theorem point_dot_bound {a : ι → ℤ} {y z : ι → ℝ} {ν : ℝ}
    (ha : ∀ i, |(a i : ℝ)| ≤ U) (hu : 0 ≤ U) (hy : ∀ i, |z i - y i| ≤ ν) :
    |dot a z - dot a y| ≤ (Fintype.card ι : ℝ) * U * ν := by
  rw [dot, dot, ← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, U * ν := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (ha i) (hy i) (abs_nonneg _) hu
    _ = _ := by simp [mul_assoc]

theorem low_step (hd : 0 ≤ d) (he : 0 ≤ ε) (hu : 0 < U)
    (heM : 1 / (2 * M : ℝ) ≤ ε) (hM : (Fintype.card ι : ℝ) * U * (1/(2*M : ℝ)) ≤ 1/4)
    (a : Grid ι M) (ha : ∀ i, |(lift a i : ℝ)| ≤ U)
    (hw : ∃ w ∈ S, (∀ e, |w e| ≤ d) ∧ dot (lift a) (F w) = 1/2) :
    ∃ t, (shifts M S F d ε hd he).mem 1 t ∧ ((gridChars ι M).phase a t).re ≤ 0 := by
  obtain ⟨w, hw, hw', hw''⟩ := hw
  obtain ⟨b,hb⟩ := approx_point M (F w)
  refine ⟨gridPoint M b, ⟨w,hw, ?_, b,rfl,?_⟩, ?_⟩
  · simpa using hw'
  · intro i
    simpa using (hb i).trans heM
  · rw [grid_phase]
    apply wave_half
    rw [← hw'']
    exact (point_dot_bound ha hu.le hb).trans hM

/-- All short integer tests that give a nonintegral value on the target
have a small admissible displacement with pairing exactly one half. -/
def Detected (S : Submodule ℝ (E → ℝ)) (F : (E → ℝ) →ₗ[ℝ] (ι → ℝ))
    (d U : ℝ) (u : ι → ℝ) : Prop :=
  ∀ a : ι → ℤ, (∀ i, |(a i : ℝ)| ≤ U) → (¬ ∃ j : ℤ, dot a u = j) →
    ∃ w ∈ S, (∀ e, |w e| ≤ d) ∧ dot a (F w) = 1 / 2

theorem grid_reach {l : ℕ} {u : ι → ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ ε) (hu : 0 < U) (heU : 1/U ≤ ε)
    (heM : 1 / (2 * M : ℝ) ≤ ε) (hM : (Fintype.card ι : ℝ) * U * (1/(2*M : ℝ)) ≤ 1/4)
    (hsize : M ^ Fintype.card ι < 2 ^ l) (v : ι → ℤ) (hv : u = point M v)
    (hdet : Detected S F d U u) :
    (shifts M S F d ε hd he).mem (8*l*l) (gridPoint M v) := by
  apply finite_transfer _ (gridChars ι M)
  · simpa [Grid, Fintype.card_fun, ZMod.card] using hsize
  intro a ha
  by_cases hh : ∃ i, U ≤ |(lift a i : ℝ)|
  · obtain ⟨i,hi⟩ := hh
    exact high_step hd he hu heU a i hi
  have hn : ∀ i, |(lift a i : ℝ)| ≤ U :=
    fun i => le_of_not_ge (fun h => hh ⟨i,h⟩)
  apply low_step hd he hu heM hM a hn
  apply hdet _ hn
  rintro ⟨j,hj⟩
  apply ha
  rw [grid_phase]
  rw [hv] at hj
  exact (congrArg wave hj).trans (wave_int _)

end

end ProperPlex.Transfer
