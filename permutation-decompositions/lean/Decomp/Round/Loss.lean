module

public import Decomp.Thin.Result

@[expose] public section

/-!
# Loss of energy after the removal of few places

* `loss`: `∑_z η_z f_z ^ 2 ≤ C |R| n ^ (-a) En_Y f` for centred `f`, where `η = P 1_R`.
* `removal_core`: if as many rows as columns are removed, the degrees can be restored by a small relative change.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Matrix Realization Realization.Slicing Decomp.Sector

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ}

/-- The eigenvalues of the walk are at least `-1`. -/
lemma lam_ge (hY : Bistochastic₂ Y) (E : Basis Y) (i : α ⊕ β) : -1 ≤ E.lam i := by
  set u := E.U *ᵥ Pi.single i 1 with hu
  have h1 : ∑ x, u x ^ 2 = 1 := by
    rw [hu, E.norm, sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
  have h2 : En Y u = 1 - E.lam i := by
    rw [← Q1_eq_En, hu, E.quad hY, sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
  have h3 : 0 ≤ En Y fun z => sg z * u z := En_nonneg hY.nonneg _
  have h4 : En Y (fun z => sg z * u z) + En Y u = 2 * ∑ x, u x ^ 2 := by
    have e : En Y (fun z => sg z * u z) + En Y u = 2 * (∑ x, ∑ y, Y x y * u (.inl x) ^ 2 + ∑ x, ∑ y, Y x y * u (.inr y) ^ 2) := by
      simp only [En, sg, Sum.elim_inl, Sum.elim_inr, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e, sum_comm (f := fun x y => Y x y * u (.inr y) ^ 2), Fintype.sum_sum_type]
    simp only [← sum_mul, hY.row, hY.col, one_mul]
  rw [h1, h2] at h4
  linarith

lemma pow_gap {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) (j : ℕ) : (1 - x ^ j) ^ 2 ≤ 2 * (j : ℝ) ^ 2 * (1 - x) := by
  have e : 1 - x ^ j = (1 - x) * ∑ i ∈ range j, x ^ i := by have := mul_neg_geom_sum x j; linarith
  have b : |∑ i ∈ range j, x ^ i| ≤ j := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp))
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨h1, h2⟩)
  have b2 : (∑ i ∈ range j, x ^ i) ^ 2 ≤ (j : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [e, mul_pow]
  calc (1 - x) ^ 2 * (∑ i ∈ range j, x ^ i) ^ 2 ≤ (1 - x) ^ 2 * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_left b2 (sq_nonneg _)
    _ ≤ (2 * (1 - x)) * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = _ := by ring

/-- `‖f - P ^ j f‖² ≤ 2 j² En f`. -/
lemma smooth_diff (hY : Bistochastic₂ Y) (j : ℕ) (f : α ⊕ β → ℝ) : ∑ x, (f x - ((Mw Y ^ j) *ᵥ f) x) ^ 2 ≤ 2 * (j : ℝ) ^ 2 * En Y f := by
  obtain ⟨E⟩ := exists_basis Y
  set c := star E.U *ᵥ f with hc
  have hf : E.U *ᵥ c = f := by rw [hc, mulVec_mulVec, E.right, one_mulVec]
  have e : (fun x => f x - ((Mw Y ^ j) *ᵥ f) x) = E.U *ᵥ fun i => (1 - E.lam i ^ j) * c i := by
    conv_lhs => rw [← hf]
    rw [E.walk_pow]
    have := (mulVec_sub E.U c fun i => E.lam i ^ j * c i).symm
    refine Eq.trans this ?_
    congr 1; funext i; simp only [Pi.sub_apply]; ring
  have h1 : ∑ x, (f x - ((Mw Y ^ j) *ᵥ f) x) ^ 2 = ∑ i, ((1 - E.lam i ^ j) * c i) ^ 2 := by
    refine Eq.trans (sum_congr rfl fun x _ => ?_) (E.norm fun i => (1 - E.lam i ^ j) * c i)
    rw [← e]
  have h2 : En Y f = ∑ i, (1 - E.lam i) * c i ^ 2 := by rw [← Q1_eq_En, ← E.quad hY, hf]
  rw [h1, h2, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_gap (lam_ge hY E i) (E.lam_le_one hY i) j) (sq_nonneg _)

/-- The radius for the removals. -/
def radR (a B : ℝ) : ℕ := ⌈B / a⌉₊

/-- The constant for the removals. -/
def constR (a B : ℝ) : ℝ := 4 * (radR a B : ℝ) ^ 2 + 2

/-- The weight between a place and the removed set. -/
def eta (Y : α → β → ℝ) (R : Finset (α ⊕ β)) (z : α ⊕ β) : ℝ := ∑ v ∈ R, placeWalk Y z v

lemma eta_nonneg (hY : Bistochastic₂ Y) (R : Finset (α ⊕ β)) (z : α ⊕ β) : 0 ≤ eta Y R z := sum_nonneg fun _ _ => pw_nonneg hY _ _

/-- **Loss of energy.** -/
theorem loss (hY : IsSector a B D F nn n Y) (hn : 2 ≤ n) (ha : 0 < a) (hF : 0 ≤ F) (h0 : nn 0 ≤ n) (hnn : nn ⌈(F + 1) * (radR a B + 1 : ℕ)⌉₊ ≤ n)
    (R : Finset (α ⊕ β)) {f : α ⊕ β → ℝ} (f0 : ∑ x, f x = 0) :
    ∑ z, eta Y R z * f z ^ 2 ≤ constR a B * (#R * (n : ℝ) ^ (-a)) * En Y f := by
  have n1 : 1 ≤ n := by omega
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have r0 : (0 : ℝ) < n := by linarith
  set j := radR a B with hj
  set H := (#R : ℝ) * (n : ℝ) ^ (-a) with hH
  have H0 : 0 ≤ H := mul_nonneg (Nat.cast_nonneg _) (rpow_pos n1 _).le
  have E0 := En_nonneg hY.bisto.nonneg f
  have e0 := eta_nonneg hY.bisto R
  have h1 : ∀ z, eta Y R z ≤ H := fun z =>
    (sum_le_card_nsmul _ _ _ fun v _ => hY.pw_le n1 h0 z v).trans_eq (nsmul_eq_mul _ _)
  have h2 : ∀ z, ((Mw Y ^ j) *ᵥ eta Y R) z ≤ #R * (n : ℝ) ^ (-a - B) := fun z => by
    have e : ((Mw Y ^ j) *ᵥ eta Y R) z = ∑ v ∈ R, (Mw Y ^ (j + 1)) z v := by
      change ∑ w, (Mw Y ^ j) z w * ∑ v ∈ R, placeWalk Y w v = _
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [pow_succ, Matrix.mul_apply]; rfl
    rw [e]
    refine (sum_le_card_nsmul _ _ _ fun v _ => ?_).trans_eq (nsmul_eq_mul _ _)
    refine (hY.Mpow_le hn hF (j + 1) hnn z v).trans ?_
    rw [rpow_pow]
    refine rpow_mono n1 ?_
    have := (div_le_iff₀ ha).1 (Nat.le_ceil (B / a))
    have hj' : B ≤ j * a := this
    push_cast; linarith
  have split : ∑ z, eta Y R z * f z ^ 2 ≤ 2 * ∑ z, eta Y R z * (f z - ((Mw Y ^ j) *ᵥ f) z) ^ 2 + 2 * ∑ z, eta Y R z * ((Mw Y ^ j) *ᵥ f) z ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have := mul_nonneg (e0 z) (sq_nonneg ((f z - ((Mw Y ^ j) *ᵥ f) z) - ((Mw Y ^ j) *ᵥ f) z))
    nlinarith
  have p1 : ∑ z, eta Y R z * (f z - ((Mw Y ^ j) *ᵥ f) z) ^ 2 ≤ H * (2 * (j : ℝ) ^ 2 * En Y f) := by
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (h1 z) (sq_nonneg _)).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (smooth_diff hY.bisto j f) H0
  have p2 : ∑ z, eta Y R z * ((Mw Y ^ j) *ᵥ f) z ^ 2 ≤ H * En Y f := by
    refine (mass_le hY.bisto j (eta Y R) f e0 h2).trans ?_
    refine (mul_le_mul_of_nonneg_left (hY.centred n1 f0) (mul_nonneg (Nat.cast_nonneg _) (rpow_pos n1 _).le)).trans (le_of_eq ?_)
    rw [← mul_assoc, mul_assoc (#R : ℝ), rpow_mul_rpow n1, hH]; congr 3; ring
  unfold constR
  linarith

/-- The matrix without the rows of `S` and the columns of `T`. -/
def rest (Y : α → β → ℝ) (S : Finset α) (T : Finset β) (x : α) (y : β) : ℝ := if x ∉ S ∧ y ∉ T then Y x y else 0

/-- The set of the removed places. -/
def gone (S : Finset α) (T : Finset β) : Finset (α ⊕ β) := S.disjSum T

lemma mem_gone_inl {S : Finset α} {T : Finset β} {x : α} : (.inl x : α ⊕ β) ∈ gone S T ↔ x ∈ S := inl_mem_disjSum
lemma mem_gone_inr {S : Finset α} {T : Finset β} {y : β} : (.inr y : α ⊕ β) ∈ gone S T ↔ y ∈ T := inr_mem_disjSum
lemma card_gone (S : Finset α) (T : Finset β) : #(gone S T) = #S + #T := card_disjSum S T

lemma eta_inl (S : Finset α) (T : Finset β) (x : α) : eta Y (gone S T) (.inl x) = ∑ y ∈ T, Y x y := by
  unfold eta gone; rw [sum_disjSum]; simp [placeWalk]

lemma eta_inr (S : Finset α) (T : Finset β) (y : β) : eta Y (gone S T) (.inr y) = ∑ x ∈ S, Y x y := by
  unfold eta gone; rw [sum_disjSum]; simp [placeWalk]

lemma rest_nonneg (hY : ∀ x y, 0 ≤ Y x y) (S : Finset α) (T : Finset β) (x : α) (y : β) : 0 ≤ rest Y S T x y := by
  unfold rest; split_ifs; exacts [hY _ _, le_rfl]

lemma rest_le (hY : ∀ x y, 0 ≤ Y x y) (S : Finset α) (T : Finset β) (x : α) (y : β) : rest Y S T x y ≤ Y x y := by
  unfold rest; split_ifs; exacts [le_rfl, hY _ _]

/-- The energy of a function which vanishes on the removed places. -/
lemma En_rest (S : Finset α) (T : Finset β) {f : α ⊕ β → ℝ} (hf : ∀ z ∈ gone S T, f z = 0) :
    En Y f = En (rest Y S T) f + ∑ z, eta Y (gone S T) z * f z ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [eta_inl, eta_inr, sum_mul]
  have a1 : ∀ x, ∑ y ∈ T, Y x y * f (.inl x) ^ 2 = ∑ y, if y ∈ T then Y x y * f (.inl x) ^ 2 else 0 := fun x => by rw [sum_ite_mem, univ_inter]
  have a2 : ∀ y, ∑ x ∈ S, Y x y * f (.inr y) ^ 2 = ∑ x, if x ∈ S then Y x y * f (.inr y) ^ 2 else 0 := fun y => by rw [sum_ite_mem, univ_inter]
  simp only [a1, a2]
  rw [sum_comm (s := (univ : Finset β))]
  simp only [En, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hx : x ∈ S → f (.inl x) = 0 := fun h => hf _ (mem_gone_inl.2 h)
  have hy : y ∈ T → f (.inr y) = 0 := fun h => hf _ (mem_gone_inr.2 h)
  unfold rest
  by_cases c1 : x ∈ S <;> by_cases c2 : y ∈ T <;> simp [c1, c2, hx, hy]

/-- Two functions which differ by a constant on the remaining places have the same energy. -/
lemma En_rest_congr (S : Finset α) (T : Finset β) {f g : α ⊕ β → ℝ} {m : ℝ} (h : ∀ z ∉ gone S T, f z = g z - m) {M : α → β → ℝ}
    (hM : ∀ x y, M x y ≠ 0 → x ∉ S ∧ y ∉ T) : En M f = En M g := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases c : M x y = 0
  · rw [c]; ring
  · obtain ⟨c1, c2⟩ := hM x y c
    rw [h _ fun h => c1 (mem_gone_inl.1 h), h _ fun h => c2 (mem_gone_inr.1 h)]; ring

lemma rest_ne {S : Finset α} {T : Finset β} {x : α} {y : β} (h : rest Y S T x y ≠ 0) : x ∉ S ∧ y ∉ T := by
  by_contra c; exact h (if_neg c)

/-- The bound `δ` for the loss, as a property. -/
def LossLE (Y : α → β → ℝ) (R : Finset (α ⊕ β)) (δ : ℝ) : Prop :=
  ∀ f : α ⊕ β → ℝ, ∑ x, f x = 0 → ∑ z, eta Y R z * f z ^ 2 ≤ δ * En Y f

/-- The weight between a small set of places and the removed set. -/
lemma cut_small (hY : Bistochastic₂ Y) {S : Finset α} {T : Finset β} {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2) (hL : LossLE Y (gone S T) δ)
    {U : Finset (α ⊕ β)} (hU : Disjoint U (gone S T)) (hc : 2 * #U ≤ #(univ \ gone S T)) :
    ∑ z ∈ U, eta Y (gone S T) z ≤ 8 * δ * En (rest Y S T) (ind U) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]; exact mul_nonneg (by linarith) (En_nonneg (rest_nonneg hY.nonneg S T) _)
  set V := univ \ gone S T with hV
  have sub : U ⊆ V := fun z hz => mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 hU hz⟩
  have V0 : (0 : ℝ) < #V := by exact_mod_cast (card_pos.2 hne).trans_le (card_le_card sub)
  set c : ℝ := #U / #V with hcdef
  have c1 : c ≤ 1 / 2 := by
    rw [hcdef, div_le_iff₀ V0]
    have : (2 * #U : ℝ) ≤ #V := by exact_mod_cast hc
    linarith
  set f : α ⊕ β → ℝ := fun z => if z ∈ V then ind U z - c else 0 with hf
  have f0 : ∑ z, f z = 0 := by
    simp only [hf]
    rw [sum_ite_mem, univ_inter, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have : ∑ z ∈ V, ind U z = #U := by
      simp only [Sector.ind]
      rw [sum_ite_mem, inter_eq_right.2 sub]; simp
    rw [this, hcdef, mul_div_cancel₀ _ V0.ne']; ring
  have fz : ∀ z ∈ gone S T, f z = 0 := fun z hz => if_neg fun h => (mem_sdiff.1 h).2 hz
  have fU : ∀ z ∈ U, 1 / 4 ≤ f z ^ 2 := fun z hz => by
    simp only [hf, if_pos (sub hz), Sector.ind, if_pos hz]; nlinarith
  have e0 := eta_nonneg hY (gone S T)
  have h1 := hL f f0
  have h2 := En_rest (Y := Y) S T fz
  have h3 : En (rest Y S T) f = En (rest Y S T) (ind U) :=
    En_rest_congr S T (m := c) (fun z hz => if_pos (mem_sdiff.2 ⟨mem_univ _, hz⟩)) fun x y h => rest_ne h
  set X := ∑ z, eta Y (gone S T) z * f z ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun z _ => mul_nonneg (e0 z) (sq_nonneg _)
  have h4 : ∑ z ∈ U, eta Y (gone S T) z ≤ 4 * X := by
    calc ∑ z ∈ U, eta Y (gone S T) z ≤ ∑ z ∈ U, 4 * (eta Y (gone S T) z * f z ^ 2) := sum_le_sum fun z hz => by
          have := mul_le_mul_of_nonneg_left (fU z hz) (e0 z); linarith
      _ ≤ ∑ z, 4 * (eta Y (gone S T) z * f z ^ 2) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => by
          have := mul_nonneg (e0 z) (sq_nonneg (f z)); linarith
      _ = _ := by rw [← mul_sum]
  rw [h2, h3] at h1
  have h5 : δ * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right δ1 X0
  nlinarith

lemma sum_off {γ : Type} [Fintype γ] [DecidableEq γ] (S : Finset γ) (φ : γ → ℝ) : ∑ x, (if x ∈ S then 0 else φ x) = ∑ x, φ x - ∑ x ∈ S, φ x := by
  rw [← sum_add_sum_compl S φ, add_sub_cancel_left, ← sum_add_sum_compl S fun x => if x ∈ S then 0 else φ x, sum_eq_zero fun x hx => if_pos hx, zero_add]
  exact sum_congr rfl fun x hx => if_neg (mem_compl.1 hx)

/-- **Removal of as many rows as columns**, on the original types: the new matrix vanishes at the removed places. -/
theorem removal_core (hY : Bistochastic₂ Y) {S : Finset α} {T : Finset β} (hST : #S = #T) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2)
    (hL : LossLE Y (gone S T) δ) :
    ∃ Z : α → β → ℝ, (∀ x y, |Z x y - rest Y S T x y| ≤ 8 * δ * rest Y S T x y) ∧ (∀ x ∉ S, ∑ y, Z x y = 1) ∧ (∀ y ∉ T, ∑ x, Z x y = 1) := by
  set R := gone S T with hR
  set W := rest Y S T with hW
  have W0 := rest_nonneg hY.nonneg S T
  have e0 := eta_nonneg hY R
  set b : α ⊕ β → ℝ := fun z => if z ∈ R then 0 else sg z * eta Y R z with hb
  -- the total defect is zero
  have b0 : ∑ z, b z = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [hb, hR, mem_gone_inl, mem_gone_inr, sg, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, eta_inl, eta_inr]
    have a1 : ∑ x, (if x ∈ S then 0 else ∑ y ∈ T, Y x y) = #T - ∑ x ∈ S, ∑ y ∈ T, Y x y := by
      have : ∑ x, ∑ y ∈ T, Y x y = #T := by rw [sum_comm]; simp [hY.col]
      rw [sum_off, this]
    have a2 : ∑ y, (if y ∈ T then 0 else -∑ x ∈ S, Y x y) = -(#S - ∑ x ∈ S, ∑ y ∈ T, Y x y) := by
      have : ∑ y, ∑ x ∈ S, Y x y = #S := by rw [sum_comm]; simp [hY.row]
      rw [sum_off, sum_neg_distrib, this, sum_neg_distrib, sum_comm (s := T)]; ring
    rw [a1, a2, hST]; ring
  have absb : ∀ U : Finset (α ⊕ β), Disjoint U R → |∑ z ∈ U, b z| ≤ ∑ z ∈ U, eta Y R z := fun U hU =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => by
      simp only [hb, if_neg (disjoint_left.1 hU hz), abs_mul, abs_sg, one_mul, abs_of_nonneg (e0 z)]; exact le_rfl)
  have indb : ∀ U : Finset (α ⊕ β), ∑ z, ind U z * b z = ∑ z ∈ U \ R, b z := fun U => by
    simp only [Sector.ind, ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
    refine (sum_subset sdiff_subset fun z hz hz' => ?_).symm
    have : z ∈ R := by by_contra c; exact hz' (mem_sdiff.2 ⟨hz, c⟩)
    exact if_pos this
  obtain ⟨Fl, hF1, hF2⟩ := flow_of_cuts (M := W) W0 b0 (t := 8 * δ) (by linarith) fun U => by
    rw [indb]
    set U0 := U \ R with hU0
    have d0 : Disjoint U0 R := sdiff_disjoint
    have e1 : En W (ind U0) = En W (ind U) := En_rest_congr S T (m := 0) (fun z hz => by
      simp only [Sector.ind, hU0, mem_sdiff, sub_zero]; simp only [show z ∉ R from hz, not_false_eq_true, and_true]) fun x y h => rest_ne h
    rw [← e1]
    by_cases c : 2 * #U0 ≤ #(univ \ R)
    · exact (absb U0 d0).trans (cut_small hY δ0 δ1 hL d0 c)
    · set U1 := (univ \ R) \ U0 with hU1
      have d1 : Disjoint U1 R := disjoint_left.2 fun z hz hz' => (mem_sdiff.1 (mem_sdiff.1 hz).1).2 hz'
      have sub : U0 ⊆ univ \ R := fun z hz => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩
      have card : #U1 + #U0 = #(univ \ R) := card_sdiff_add_card_eq_card sub
      have s1 : ∑ z ∈ U1, b z + ∑ z ∈ U0, b z = 0 := by
        rw [sum_sdiff sub, ← b0]
        refine sum_subset (subset_univ _) fun z _ hz => ?_
        have : z ∈ R := by by_contra c; exact hz (mem_sdiff.2 ⟨mem_univ _, c⟩)
        exact if_pos this
      have e2 : En W (ind U1) = En W (ind U0) := by
        have h1 : En W (ind U1) = En W fun z => -ind U0 z := En_rest_congr S T (m := -1) (fun z hz => by
          have hz' : z ∉ R := hz
          simp only [Sector.ind, hU1, mem_sdiff, mem_univ, true_and, hz', not_false_eq_true]
          split_ifs <;> norm_num) fun x y h => rest_ne h
        rw [h1]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      rw [show ∑ z ∈ U0, b z = -∑ z ∈ U1, b z by linarith, abs_neg, ← e2]
      exact (absb U1 d1).trans (cut_small hY δ0 δ1 hL d1 (by rw [← hR]; omega))
  refine ⟨fun x y => W x y + Fl x y, fun x y => by rw [add_sub_cancel_left]; exact hF1 x y, fun x hx => ?_, fun y hy => ?_⟩
  · have h := hF2 (.inl x)
    have hx' : (.inl x : α ⊕ β) ∉ R := fun h => hx (mem_gone_inl.1 h)
    simp only [dv, Sum.elim_inl, hb, if_neg hx', sg, one_mul] at h
    rw [sum_add_distrib, h, hR, eta_inl, ← hY.row x, ← sum_add_sum_compl T (fun y => Y x y), add_comm]
    congr 1
    rw [← sum_add_sum_compl T, sum_eq_zero fun y hy => show rest Y S T x y = 0 from if_neg fun h => h.2 hy, zero_add]
    exact sum_congr rfl fun y hy => if_pos ⟨hx, mem_compl.1 hy⟩
  · have h := hF2 (.inr y)
    have hy' : (.inr y : α ⊕ β) ∉ R := fun h => hy (mem_gone_inr.1 h)
    simp only [dv, Sum.elim_inr, hb, if_neg hy', sg, neg_one_mul, neg_inj] at h
    rw [sum_add_distrib, h, hR, eta_inr, ← hY.col y, ← sum_add_sum_compl S (fun x => Y x y), add_comm]
    congr 1
    rw [← sum_add_sum_compl S, sum_eq_zero fun x hx => show rest Y S T x y = 0 from if_neg fun h => h.1 hx, zero_add]
    exact sum_congr rfl fun x hx => if_pos ⟨mem_compl.1 hx, hy⟩

end

end Decomp.Thin
