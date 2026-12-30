module

public import Decomp.Mask.Theorem
public import Decomp.Host

@[expose] public section

/-!
# Several restrictions of one sector (Corollary 8.2 of the article), and links with the other parts

* `transfer_to_slow`, `transfer_from_slow`: thin graphs of one restriction are thin in the other ones.
* `delete_thin`: deleting a thin graph from the sector of a restriction and restoring the degrees.
* `mean_of_transport`: the hypothesis (M1) from the defects of `Decomp.TransportRows`, one for the rows and one for the columns.
* `maskData_univ`: the hypotheses are satisfied if all places are active.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Mask

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Witness Decomp.Sector
open Realization.Slicing hiding ind

noncomputable section

section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ}
  {p₀ pₛ : ℝ} {S : Finset (α ⊕ β)}

/-- **Transfer (i).** A graph which is thin in the sector `Z` of a restriction has energy `O(p₀)` on the slow functions of `Y`. -/
theorem transfer_to_slow (hY : IsSector a B D F nn n Y) (H : Restricted a B D F nn n Y p₀ pₛ S) (hp : 0 < p₀)
    (hsmall : (n : ℝ) ^ (-a / 3) ≤ p₀ ^ 2) {Z M : α → β → ℝ} (hZ : ∀ x y, |Z x y - cut Y S x y / p₀| ≤ cut Y S x y / p₀) {C : ℝ} (C0 : 0 ≤ C)
    (hM : ∀ f, En M f ≤ C * En Z f) : ∀ g ∈ slowSpace (placeWalk Y) (pₛ / 4), En M g ≤ 4 * C * p₀ * En Y g := by
  intro g hg
  have E0 := En_nonneg hY.bisto.nonneg g
  have h1 : En Z g ≤ 2 / p₀ * En (cut Y S) g := by
    rw [← En_smul]
    refine En_mono (fun x y => ?_) g
    have h2 := (abs_le.1 (hZ x y)).2
    have e : 2 / p₀ * cut Y S x y = cut Y S x y / p₀ + cut Y S x y / p₀ := by ring
    rw [e]; linarith
  have h2 : En (cut Y S) g ≤ 2 * p₀ ^ 2 * En Y g := by
    have h3 := (abs_le.1 (H.slow g hg)).2
    have h4 := mul_le_mul_of_nonneg_right hsmall E0
    linarith
  calc En M g ≤ C * (2 / p₀ * (2 * p₀ ^ 2 * En Y g)) :=
        (hM g).trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) C0)
    _ = _ := by field_simp; ring

/-- **Transfer (ii).** The edges with two active ends of a graph of bounded degree, whose energy on the slow functions is `O(pₛ)`, form a
thin graph in the restriction. -/
theorem transfer_from_slow (hY : IsSector a B D F nn n Y) (H : Restricted a B D F nn n Y p₀ pₛ S) (hsp : pₛ ≤ p₀) {M : α → β → ℝ}
    (hM : ∀ x y, 0 ≤ M x y) {C : ℝ} (C0 : 0 ≤ C) (hr : ∀ x, ∑ y, M x y ≤ C) (hc : ∀ y, ∑ x, M x y ≤ C)
    (hg : ∀ g ∈ slowSpace (placeWalk Y) (pₛ / 4), En M g ≤ C * pₛ * En Y g) (f : α ⊕ β → ℝ) :
    En (cut M S) f ≤ 32 * C / p₀ * En (cut Y S) f := by
  refine H.thin (cut M S) C (cut_nonneg hM S) (fun x y h => ?_) (fun x => (sum_le_sum fun y _ => cut_le hM S x y).trans (hr x))
    (fun y => (sum_le_sum fun x _ => cut_le hM S x y).trans (hc y)) (fun g hg' => ?_) f
  · by_contra c; exact h (if_neg c)
  · refine (En_mono (cut_le hM S) g).trans ((hg g (slowSpace_anti Y (by linarith) hg')).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp C0) (En_nonneg hY.bisto.nonneg g)

open Classical in
/-- **Deleting a thin graph** from the sector `Z` of a restriction: if the entries of `Z` are at most `b`, the degrees are restored by a
relative change of at most `128 C b`. -/
theorem delete_thin (hY : Bistochastic₂ Y) (hp : 0 < p₀) {Z M : α → β → ℝ} (hZ : ∀ x y, |Z x y - cut Y S x y / p₀| ≤ 1 / 2 * (cut Y S x y / p₀))
    (hM01 : ∀ x y, M x y = 0 ∨ M x y = 1) {C b : ℝ} (C0 : 0 ≤ C) (b0 : 0 ≤ b) (hM : ∀ f, En M f ≤ 32 * C / p₀ * En (cut Y S) f)
    (hb : ∀ x y, Z x y ≤ b) (hsmall : 64 * C * b ≤ 1 / 2) :
    ∃ Z' : α → β → ℝ, (∀ x y, M x y = 1 → Z' x y = 0) ∧ (∀ x y, M x y = 0 → |Z' x y - Z x y| ≤ 128 * C * b * Z x y) ∧
      (∀ x, ∑ y, Z' x y = ∑ y, Z x y) ∧ ∀ y, ∑ x, Z' x y = ∑ x, Z x y := by
  have c0 : ∀ x y, 0 ≤ cut Y S x y / p₀ := fun x y => div_nonneg (cut_nonneg hY.nonneg S x y) hp.le
  have lo : ∀ x y, 1 / 2 * (cut Y S x y / p₀) ≤ Z x y := fun x y => by have := (abs_le.1 (hZ x y)).1; linarith
  have Z0 : ∀ x y, 0 ≤ Z x y := fun x y => (mul_nonneg (by norm_num) (c0 x y)).trans (lo x y)
  set W : α → β → ℝ := fun x y => M x y * Z x y with hW
  have W0 : ∀ x y, 0 ≤ W x y := fun x y => by rcases hM01 x y with h | h <;> simp [hW, h, Z0]
  have WZ : ∀ x y, W x y ≤ Z x y := fun x y => by rcases hM01 x y with h | h <;> simp [hW, h, Z0]
  have M0 : ∀ x y, 0 ≤ M x y := fun x y => by rcases hM01 x y with h | h <;> rw [h]; norm_num
  have cost : ∀ f, En W f ≤ 64 * C * b * En Z f := by
    intro f
    have h1 : En W f ≤ b * En M f := by
      rw [← En_smul]
      exact En_mono (fun x y => by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (hb x y) (M0 x y)) f
    have h2 : 1 / (2 * p₀) * En (cut Y S) f ≤ En Z f := by
      rw [← En_smul]
      exact En_mono (fun x y => le_trans (le_of_eq (by field_simp)) (lo x y)) f
    calc En W f ≤ b * (32 * C / p₀ * En (cut Y S) f) := h1.trans (mul_le_mul_of_nonneg_left (hM f) b0)
      _ = 64 * C * b * (1 / (2 * p₀) * En (cut Y S) f) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have η0 : 0 ≤ 64 * C * b := by positivity
  obtain ⟨Z', h1, h2, h3⟩ := deletion W0 WZ η0 (by linarith) cost
  have ratio : 64 * C * b / (1 - 64 * C * b) ≤ 128 * C * b := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨Z', fun x y h => ?_, fun x y h => ?_, h2, h3⟩
  · have := h1 x y
    rw [hW] at this
    simp only [h, one_mul, sub_self, sub_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  · have := h1 x y
    rw [hW] at this
    simp only [h, zero_mul, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right ratio (Z0 x y))

/-! ## The hypotheses on the initial draw -/

/-- **(M1) from transportable defects**, for the block `I × J` of the walk of a host: `u` on the rows and `v` on the columns are carried by
flows of relative size `s / 2`. -/
lemma mean_of_transport {V : Type} [Fintype V] [DecidableEq V] {W : V → V → ℝ} {I J : Finset V} {s : ℝ} {u v : V → ℝ}
    (h1 : TransportRows W I J (s / 2) u) (h2 : TransportRows (fun y x => W x y) J I (s / 2) v) (q r₀ : I ⊕ J → ℝ)
    (hr : ∀ x : I, q (.inl x) = u x + r₀ (.inl x)) (hc : ∀ y : J, q (.inr y) = v y - r₀ (.inr y)) :
    ∃ F₀ : I → J → ℝ, (∀ x, sg x * q x = dv F₀ x + r₀ x) ∧ ∀ x y, |F₀ x y| ≤ s * W x y := by
  obtain ⟨F, a1, a2, a3⟩ := h1
  obtain ⟨F', b1, b2, b3⟩ := h2
  refine ⟨fun x y => F x y + F' y x, fun z => ?_, fun x y => ?_⟩
  · rcases z with x | y
    · simp only [sg, dv, Sum.elim_inl, sum_add_distrib, one_mul]
      rw [sum_coe_sort J (fun y => F x y), sum_coe_sort J (fun y => F' y x), a2 x x.2, b3 x x.2, hr]; ring
    · simp only [sg, dv, Sum.elim_inr, sum_add_distrib]
      rw [sum_coe_sort I (fun x => F x y), sum_coe_sort I (fun x => F' y x), a3 y y.2, b2 y y.2, hc]; ring
  · have h1 := a1 x x.2 y y.2
    have h2 := b1 y y.2 x x.2
    refine (abs_add_le _ _).trans ?_
    linarith

/-- The hypotheses are satisfied if all places are always active. -/
lemma maskData_univ {A E ρ₁ : ℝ} (hY : Bistochastic₂ Y) (hn : 1 ≤ n) (P : FinProd) :
    MaskData a A E ρ₁ n Y P (fun _ => univ) (fun _ => ∅) 1 := by
  have one : ∀ x : α ⊕ β, ind univ x = 1 := fun x => (ind_one_iff _ _).2 (mem_univ x)
  have ex : P.expect (fun _ => (1 : ℝ)) = 1 := expect_const' P 1
  refine ⟨fun x ω ω' _ => rfl, ⟨fun x => ?_, fun i => ?_⟩, ⟨fun _ _ => 0, fun _ => 0, fun x => ?_, fun x y => ?_, fun x => ?_⟩, fun x y _ _ => ?_, fun x => ?_⟩
  · simpa using (rpow_pos hn E).le
  · simpa using (rpow_pos hn E).le
  · rcases x with x | x <;> simp [one, ex, dv]
  · simpa using mul_nonneg (rpow_pos hn (-a)).le (hY.nonneg x y)
  · simpa using (rpow_pos hn (-A)).le
  · simp only [one, mul_one, ex, one_pow, sub_self, abs_zero]; exact (rpow_pos hn _).le
  · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
    rw [← FinProd.prob_false P]
    congr 1
    funext ω
    simp only [one, mul_one, pw_sum hY, sub_self, abs_zero, eq_iff_iff, iff_false, not_lt]
    exact (rpow_pos hn _).le

end

/-- The numerical condition of `transfer_to_slow` holds for large `n`. -/
lemma ev_small {a : ℝ} (ha : 0 < a) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p : ℝ, (n : ℝ) ^ (-a / 1000) ≤ p → (n : ℝ) ^ (-a / 3) ≤ p ^ 2 := by
  refine ⟨1, fun n hn p hp => ?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ (rpow_pos hn _).le hp 2)
  rw [rpow_pow]
  exact rpow_mono hn (by push_cast; linarith)

end

end Decomp.Mask
