module

public import NearTransversals.Incidence
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Marginal probabilities for repeated letters, including large multiplicities. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]
    {A : I → Finset L} {i : I}

theorem old_sum (A : I → Finset L) (σ : Ranking I) (i : I) :
    ((old A σ i).card:ℝ) = ∑ x ∈ common A i, (1 - flag (First σ i (owners A x))) := by
  have he : old A σ i = (common A i).filter (fun x => ¬First σ i (owners A x)) := by
    ext x
    rw [mem_filter, ← mem_seen]
    exact ⟨fun h => ⟨old_common _ _ _ h, (mem_inter.mp h).2⟩,
      fun h => mem_inter.mpr ⟨common_subset _ _ h.1,h.2⟩⟩
  rw [he]
  rw [← show ∑ _ ∈ (common A i).filter (fun x => ¬First σ i (owners A x)), (1:ℝ) =
    (((common A i).filter (fun x => ¬First σ i (owners A x))).card:ℝ) by simp, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hh : First σ i (owners A x) <;> simp [flag, hh]

theorem old_mean (A : I → Finset L) (i : I) :
    (𝔼 σ : Ranking I, ((old A σ i).card:ℝ)) =
      ∑ x ∈ common A i, (1 - 1/(owners A x).card:ℝ) := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  simp only [old_sum, expect_sum_comm, expect_sub_distrib, Fintype.expect_const]
  exact sum_congr rfl fun _ hx => by rw [mean_first (mem_owners.mpr (common_subset _ _ hx))]

theorem old_lower (A : I → Finset L) (i : I) :
    ((common A i).card:ℝ) / 2 ≤ 𝔼 σ : Ranking I, ((old A σ i).card:ℝ) := by
  rw [old_mean, show ((common A i).card:ℝ)/2 = ∑ _ ∈ common A i, (1:ℝ)/2
    by rw [sum_const, nsmul_eq_mul, mul_one_div]]
  refine sum_le_sum fun x hx => ?_
  have hc : (2:ℝ) ≤ (owners A x).card := by exact_mod_cast (mem_common.mp hx).2
  have hu := one_div_le_one_div_of_le (by norm_num) hc
  linarith

theorem old_heavy (h : Heavy A i) :
    ((common A i).card:ℝ) / 2 + 1/6 ≤ 𝔼 σ : Ranking I, ((old A σ i).card:ℝ) := by
  obtain ⟨x,hx,hc⟩ := h
  have hp := mem_common.mpr (show x ∈ A i ∧ 2 ≤ (owners A x).card from ⟨hx,by omega⟩)
  have he : ((common A i).card:ℝ)/2 + 1/6 =
      ∑ y ∈ common A i, ((1:ℝ)/2 + if y=x then 1/6 else 0) := by
    rw [sum_add_distrib, sum_ite_eq', if_pos hp, sum_const, nsmul_eq_mul, mul_one_div]
  rw [old_mean, he]
  refine sum_le_sum fun y hy => ?_
  split
  · rename_i e
    subst y
    have hu : (3:ℝ) ≤ (owners A x).card := by exact_mod_cast hc
    linarith [one_div_le_one_div_of_le (by norm_num) hu]
  · have hu : (2:ℝ) ≤ (owners A y).card := by exact_mod_cast (mem_common.mp hy).2
    linarith [one_div_le_one_div_of_le (by norm_num) hu]

theorem none_mean (h : (A i).Nonempty) :
    (𝔼 σ : Ranking I, flag ((old A σ i).card = 0)) = 1/(touch A i).card := by
  simp only [old_zero, mean_first (self_touch h)]

theorem full_mean (h : (A i).Nonempty) (hl : ¬Heavy A i) :
    (𝔼 σ : Ranking I, flag ((old A σ i).card = (A i).card)) ≤ 1/(touch A i).card := by
  rw [← mean_last (self_touch h)]
  exact expect_le_expect fun _ _ => flag_mono (late_of_full hl)

theorem mean_ge {f g : Ranking I → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    (𝔼 σ, f σ) ≤ 𝔼 σ, g σ := expect_le_expect fun σ _ => h σ

theorem mean_ge_const {f : Ranking I → ℝ} {a : ℝ} (h : ∀ σ, a ≤ f σ) :
    a ≤ 𝔼 σ, f σ := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  exact le_expect univ_nonempty fun σ _ => h σ

end

end NearTransversals.Reveal
