module

public import Duplex.Weights.Moment

@[expose] public section

/-!
# The density of the Perron weight on a smaller domain

A domain may lose all cells without hot letter: there the density of the Perron weight is very small. If few other cells are
lost at each active letter, this density is a reference for the domain, and its relative correction satisfies `Core.Density`
with a positive minimum.
-/

namespace Duplex.Weights
open Finset ProperPlex Duplex.Dense Duplex.Closure

noncomputable section

variable {n : ℕ} {L : Square n} {P D : Finset (Cell n)} {act : Finset (Letter n)} {w : Cell n → ℝ} {Λ : ℝ}

namespace Perron

/-- The loss of weight at a letter: few cells with a hot letter, and any number of other cells. -/
theorem loss_le (h : Perron L P w Λ) (hL : Duplex.IsLatin L) (hn : 0 < n) (hP : NearHalf P) {v : Letter n}
    (hv : 10 ^ 32 * (#{e | v ∈ latin L e ∧ e ∉ D ∧ ¬ Disjoint (latin L e) (hotSet L w)} : ℝ) ≤ n) :
    ∑ e with v ∈ latin L e ∧ e ∉ D, half L w e ≤ 2 / 10 ^ 30 * n := by
  rw [← sum_filter_add_sum_filter_not _ fun e => Disjoint (latin L e) (hotSet L w), filter_filter, filter_filter]
  have h1 : ∑ e with (v ∈ latin L e ∧ e ∉ D) ∧ Disjoint (latin L e) (hotSet L w), half L w e ≤ n * (1.5 / 10 ^ 30) := by
    refine (sum_le_sum fun e he => h.half_cold hn (mem_filter.mp he).2.2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    have h2 := card_le_card (s := ({e | (v ∈ latin L e ∧ e ∉ D) ∧ Disjoint (latin L e) (hotSet L w)} : Finset (Cell n)))
      (t := {e | v ∈ latin L e}) fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1.1⟩
    rw [card_star hL v] at h2
    exact_mod_cast h2
  have h2 : ∑ e with (v ∈ latin L e ∧ e ∉ D) ∧ ¬ Disjoint (latin L e) (hotSet L w), half L w e ≤
      #{e | v ∈ latin L e ∧ e ∉ D ∧ ¬ Disjoint (latin L e) (hotSet L w)} * 6.01 := by
    refine (sum_le_sum fun e _ => h.half_le hL hn hP e).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    simp only [and_assoc]
  norm_num at h1 hv ⊢
  linarith

variable (h : Perron L P w Λ) (hL : Duplex.IsLatin L) (hn : 0 < n) (hP : NearHalf P) (inside : ∀ e ∈ D, latin L e ⊆ act)
  (many : ∀ i, (n : ℝ) / 2 ≤ #{v ∈ act | v.1 = i})
  (loss : ∀ v ∈ act, 10 ^ 32 * (#{e | v ∈ latin L e ∧ e ∉ D ∧ ¬ Disjoint (latin L e) (hotSet L w)} : ℝ) ≤ n)
include h hL hn hP inside many loss

/-- The fields `dense` and `room` of `Core.Base`, with the reference `half L w`. -/
theorem dense_half : Duplex.Dense L act D (half L w) refGap ∧
    ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, half L w e ≤ refGap * n / 20 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, half L w e ≤ refGap * n / 20 := fun v hv =>
    (h.loss_le hL hn hP (loss v hv)).trans (by
      rw [refGap]
      norm_num
      linarith)
  exact ⟨(h.profile hL hn hP).dense hL hn inside many fun v hv => (h1 v hv).trans (by
    rw [refGap]
    linarith), h1⟩

/-- **The density of the case with a reserve.** All cells of the domain contain a hot letter. -/
theorem exists_reserve_density (heven : Even act) (hact : 10 ^ 30 * (#actᶜ : ℝ) ≤ n)
    (warm : ∀ e ∈ D, ¬ Disjoint (latin L e) (hotSet L w)) :
    ∃ ρ, Density L act D ρ ∧ ∀ e ∈ D, 1 / (8 * 10 ^ 30) ≤ ρ e := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ρ, h1, h2⟩ := (h.profile hL hn hP).exists_density hL hn (κ := 2 / 10 ^ 30) (by norm_num) (by norm_num) inside many
    heven (fun v hv => h.loss_le hL hn hP (loss v hv)) (by
      norm_num at hact ⊢
      linarith)
  refine ⟨ρ, h1, fun e he => ?_⟩
  have h3 := (abs_le.mp (h2 e he)).1
  have h4 := h.half_hot hL hn hP (warm e he)
  norm_num at h3 h4 ⊢
  linarith

end Perron

end

end Duplex.Weights
