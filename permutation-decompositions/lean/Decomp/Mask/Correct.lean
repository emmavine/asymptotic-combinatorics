module

public import Decomp.Mask.Means

@[expose] public section

/-!
# The correction of the degrees

* `meanDefect_eq`: the initial mean of the defect is the divergence of two small flows, up to a very small error.
* `defect_flow`: the defect is the divergence of a small flow on the whole sector.
* `correct`: with the extension of cuts, it is the divergence of a small flow on the active places.
* `sector_of_close`: the corrected matrix is a sector on the active places, with the same threshold function.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Mask

open Finset Matrix Filter Topology ArcMarginals Realization Realization.Witness Decomp.Sector
open Realization.Slicing hiding ind

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {P : FinProd}
  {act : P.Outcome → Finset (α ⊕ β)} {reads : α ⊕ β → Finset P.ι}

/-- The flow of the correlations. -/
def corrFlow (Y : α → β → ℝ) (P : FinProd) (act : P.Outcome → Finset (α ⊕ β)) (p : ℝ) (x : α) (y : β) : ℝ :=
  Y x y * ((p ^ 2 - P.expect fun ω => ind (act ω) (.inl x) * ind (act ω) (.inr y)) / p)

lemma dv_corrFlow (p : ℝ) (x : α ⊕ β) :
    dv (corrFlow Y P act p) x = sg x * ∑ v, placeWalk Y x v * ((p ^ 2 - P.expect fun ω => ind (act ω) x * ind (act ω) v) / p) := by
  rcases x with x | y
  · rw [Fintype.sum_sum_type]
    simp only [dv, sg, Sum.elim_inl, one_mul, placeWalk, symW_ll, symW_lr, zero_mul, sum_const_zero, zero_add]
    rfl
  · rw [Fintype.sum_sum_type]
    simp only [dv, sg, Sum.elim_inr, neg_one_mul, placeWalk, symW_rr, symW_rl, zero_mul, sum_const_zero, add_zero]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold corrFlow
    congr 3
    exact P.expect_congr fun ω => mul_comm _ _

/-- **The mean of the defect.** -/
lemma meanDefect_eq (hY : Bistochastic₂ Y) {p : ℝ} (hp : 0 < p) (x : α ⊕ β) :
    meanDefect Y P act p x = sg x * (P.expect (fun ω => ind (act ω) x) - p) + dv (corrFlow Y P act p) x := by
  have e1 : meanDefect Y P act p x = sg x * (P.expect (fun ω => ind (act ω) x) - ∑ v, placeWalk Y x v * (P.expect (fun ω => ind (act ω) x * ind (act ω) v) / p)) := by
    unfold meanDefect
    have : (fun ω => defect Y p (act ω) x) = fun ω => sg x * (ind (act ω) x - ∑ v, placeWalk Y x v / p * (ind (act ω) x * ind (act ω) v)) := by
      funext ω
      unfold defect dg
      have : ∑ v, placeWalk Y x v / p * (ind (act ω) x * ind (act ω) v) = ind (act ω) x * ((∑ v, placeWalk Y x v * ind (act ω) v) / p) := by
        rw [sum_div, mul_sum]; exact sum_congr rfl fun v _ => by ring
      rw [this]; ring
    rw [this, expect_cmul, expect_sub', expect_sum]
    congr 2
    exact sum_congr rfl fun v _ => by rw [expect_cmul]; ring
  have e2 : ∑ v, placeWalk Y x v * ((p ^ 2 - P.expect fun ω => ind (act ω) x * ind (act ω) v) / p)
      = p - ∑ v, placeWalk Y x v * (P.expect (fun ω => ind (act ω) x * ind (act ω) v) / p) := by
    have : ∑ v, placeWalk Y x v * p = p := by rw [← sum_mul, pw_sum hY, one_mul]
    refine Eq.trans ?_ (congrArg (· - ∑ v, placeWalk Y x v * (P.expect (fun ω => ind (act ω) x * ind (act ω) v) / p)) this)
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by field_simp
  rw [e1, dv_corrFlow, e2]; ring

lemma corrFlow_le {a A E ρ₁ p : ℝ} {n : ℕ} (H : MaskData a A E ρ₁ n Y P act reads p) (hY : Bistochastic₂ Y) (hp : 0 < p) (x : α) (y : β) :
    |corrFlow Y P act p x y| ≤ (n : ℝ) ^ (-a / 2) / p * Y x y := by
  unfold corrFlow
  rw [abs_mul, abs_of_nonneg (hY.nonneg x y), mul_comm]
  by_cases c : Y x y = 0
  · rw [c, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right ?_ (hY.nonneg x y)
    rw [abs_div, abs_of_pos hp, abs_sub_comm]
    exact div_le_div_of_nonneg_right (H.pair _ _ (by simp) (Or.inl c)) hp.le

/-- The defect of a balanced set has sum zero. -/
lemma sum_defect (p : ℝ) {S : Finset (α ⊕ β)} (hS : Fintype.card (Rows S) = Fintype.card (Cols S)) : ∑ x, defect Y p S x = 0 := by
  have c1 : ∑ x : α, ind S (.inl x) = Fintype.card (Rows S) := by
    rw [Fintype.card_subtype]; simp [ind]
  have c2 : ∑ y : β, ind S (.inr y) = Fintype.card (Cols S) := by
    rw [Fintype.card_subtype]; simp [ind]
  have d : ∑ x : α, ind S (.inl x) * dg Y S (.inl x) = ∑ y : β, ind S (.inr y) * dg Y S (.inr y) := by
    unfold dg
    rw [sum_congr rfl fun x _ => (cut_row Y S x).symm, sum_congr rfl fun y _ => (cut_col Y S y).symm, sum_comm]
  have e1 : ∑ x : α, defect Y p S (.inl x) = Fintype.card (Rows S) - (∑ x : α, ind S (.inl x) * dg Y S (.inl x)) / p := by
    rw [← c1, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by simp only [defect, sg, Sum.elim_inl]; ring
  have e2 : ∑ y : β, defect Y p S (.inr y) = -(Fintype.card (Cols S) - (∑ y : β, ind S (.inr y) * dg Y S (.inr y)) / p) := by
    rw [← c2, sum_div, ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by simp only [defect, sg, Sum.elim_inr]; ring
  rw [Fintype.sum_sum_type, e1, e2, hS, d]; ring

/-- **Back to the active places**: the extension of cuts transforms a flow on the whole sector into a flow on the active places. -/
theorem correct (hY : Bistochastic₂ Y) {p t K : ℝ} (t0 : 0 ≤ t) (K0 : 0 ≤ K) {S : Finset (α ⊕ β)}
    (hext : ∀ U ⊆ S, ∃ U' : Finset (α ⊕ β), U' ∩ S = U ∧ En Y (ind U') ≤ K * En (cut Y S) (ind U)) {F₂ : α → β → ℝ}
    (h1 : ∀ x y, |F₂ x y| ≤ t * Y x y) (h2 : ∀ x, dv F₂ x = defect Y p S x) :
    ∃ F₃ : α → β → ℝ, (∀ x y, |F₃ x y| ≤ t * K * cut Y S x y) ∧ ∀ x, dv F₃ x = defect Y p S x := by
  refine flow_of_cuts (cut_nonneg hY.nonneg S) ?_ (mul_nonneg t0 K0) fun U => ?_
  · rw [← sum_dv_zero F₂]; exact sum_congr rfl fun x _ => (h2 x).symm
  obtain ⟨U', hU, hE⟩ := hext (U ∩ S) inter_subset_right
  have off : ∀ x ∉ S, defect Y p S x = 0 := fun x hx => by unfold defect; rw [(ind_zero_iff S x).2 hx]; ring
  have on : ∀ x ∈ S, ind U' x = ind U x := by
    intro x hx
    unfold ind
    refine if_congr ?_ rfl rfl
    have : x ∈ U' ∩ S ↔ x ∈ U ∩ S := by rw [hU]
    simpa [hx] using this
  have e1 : ∑ x, ind U x * defect Y p S x = ∑ x, ind U' x * dv F₂ x := by
    refine sum_congr rfl fun x _ => ?_
    rw [h2]
    by_cases hx : x ∈ S
    · rw [on x hx]
    · rw [off x hx, mul_zero, mul_zero]
  have e2 : En (cut Y S) (ind (U ∩ S)) = En (cut Y S) (ind U) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases c : (.inl x : α ⊕ β) ∈ S ∧ (.inr y : α ⊕ β) ∈ S
    · have a1 : ind (U ∩ S) (.inl x) = ind U (.inl x) := by unfold ind; exact if_congr (by simp [c.1]) rfl rfl
      have a2 : ind (U ∩ S) (.inr y) = ind U (.inr y) := by unfold ind; exact if_congr (by simp [c.2]) rfl rfl
      rw [a1, a2]
    · have : cut Y S x y = 0 := if_neg c
      rw [this, zero_mul, zero_mul]
  rw [e2] at hE
  rw [e1]
  calc _ ≤ t * En Y (ind U') := cut_of_flow h1 U'
    _ ≤ t * (K * En (cut Y S) (ind U)) := mul_le_mul_of_nonneg_left hE t0
    _ = _ := by ring

/-! ## The new sector -/

lemma sum_rows {S : Finset (α ⊕ β)} (φ : α → ℝ) (h : ∀ x, (.inl x : α ⊕ β) ∉ S → φ x = 0) : ∑ x : Rows S, φ x = ∑ x, φ x := by
  rw [← sum_subtype (univ.filter fun x => (.inl x : α ⊕ β) ∈ S) (by simp) φ]
  exact sum_filter_of_ne fun x _ hx => Classical.byContradiction fun c => hx (h x c)

lemma sum_cols {S : Finset (α ⊕ β)} (φ : β → ℝ) (h : ∀ y, (.inr y : α ⊕ β) ∉ S → φ y = 0) : ∑ y : Cols S, φ y = ∑ y, φ y := by
  rw [← sum_subtype (univ.filter fun y => (.inr y : α ⊕ β) ∈ S) (by simp) φ]
  exact sum_filter_of_ne fun x _ hx => Classical.byContradiction fun c => hx (h x c)

/-- **The corrected matrix is a sector on the active places.** -/
theorem sector_of_close {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ} (hY : IsSector a B D F nn n Y) (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (n1 : (n : ℝ) ^ (-a / 100) ≤ p / 32) (n2 : 2 / p * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2))) {S : Finset (α ⊕ β)}
    (hgap : ∀ f : α ⊕ β → ℝ, ∃ m : ℝ, p ^ 2 / 16 * (n : ℝ) ^ (-B) * ∑ x ∈ S, (f x - m) ^ 2 ≤ En (cut Y S) f) {Z : α → β → ℝ}
    (hZ : ∀ x y, |Z x y - cut Y S x y / p| ≤ 1 / 2 * (cut Y S x y / p)) (hr : ∀ x, .inl x ∈ S → ∑ y, Z x y = 1)
    (hc : ∀ y, .inr y ∈ S → ∑ x, Z x y = 1) : IsSector (a / 2) (B + a / 100) D (F + 1) nn n fun (x : Rows S) (y : Cols S) => Z x y := by
  have hn1 : 1 ≤ n := by omega
  have c0 : ∀ x y, 0 ≤ cut Y S x y / p := fun x y => div_nonneg (cut_nonneg hY.bisto.nonneg S x y) hp.le
  have lo : ∀ x y, 1 / 2 * (cut Y S x y / p) ≤ Z x y := fun x y => by have := (abs_le.1 (hZ x y)).1; linarith
  have hi : ∀ x y, Z x y ≤ 2 * (cut Y S x y / p) := fun x y => by have := (abs_le.1 (hZ x y)).2; linarith [c0 x y]
  have Z0 : ∀ x y, 0 ≤ Z x y := fun x y => (mul_nonneg (by norm_num) (c0 x y)).trans (lo x y)
  have offc : ∀ x y, ¬(.inl x ∈ S ∧ .inr y ∈ S) → Z x y = 0 := fun x y h => by
    have e : cut Y S x y = 0 := if_neg h
    have h1 := hi x y
    rw [e] at h1
    exact le_antisymm (by simpa using h1) (Z0 x y)
  have energy : ∀ f : Rows S ⊕ Cols S → ℝ, ∃ f' : α ⊕ β → ℝ, (∀ x : Rows S, f' (.inl x) = f (.inl x)) ∧ (∀ y : Cols S, f' (.inr y) = f (.inr y)) := by
    classical
    intro f
    refine ⟨Sum.elim (fun x => if h : (.inl x : α ⊕ β) ∈ S then f (.inl ⟨x, h⟩) else 0) (fun y => if h : (.inr y : α ⊕ β) ∈ S then f (.inr ⟨y, h⟩) else 0),
      fun x => ?_, fun y => ?_⟩
    · simp only [Sum.elim_inl, dif_pos x.2]
    · simp only [Sum.elim_inr, dif_pos y.2]
  refine ⟨⟨⟨fun x y => Z0 _ _, fun x => ?_, fun y => ?_⟩, fun f => ?_, ?_, fun C hC S' T' hS hT f g => ?_⟩, fun x y hxy => ?_⟩
  · rw [sum_cols (S := S) (fun y => Z x y) fun y h => offc _ _ fun c => h c.2]; exact hr x x.2
  · rw [sum_rows (S := S) (fun x => Z x y) fun x h => offc _ _ fun c => h c.1]; exact hc y y.2
  · obtain ⟨f', h1, h2⟩ := energy f
    obtain ⟨m, hm⟩ := hgap f'
    refine ⟨m, ?_⟩
    have e1 : ∑ x : Rows S ⊕ Cols S, (f x - m) ^ 2 = ∑ x ∈ S, (f' x - m) ^ 2 := by
      have e : ∑ x ∈ S, (f' x - m) ^ 2 = ∑ x, ind S x * (f' x - m) ^ 2 := by simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
      rw [e, Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_rows (S := S) (fun x => ind S (.inl x) * (f' (.inl x) - m) ^ 2) (fun x h => by
          rw [(ind_zero_iff S _).2 h, zero_mul]), ← sum_cols (S := S) (fun y => ind S (.inr y) * (f' (.inr y) - m) ^ 2) (fun y h => by
          rw [(ind_zero_iff S _).2 h, zero_mul])]
      congr 1
      · exact sum_congr rfl fun x _ => by rw [(ind_one_iff S _).2 x.2, one_mul, h1]
      · exact sum_congr rfl fun y _ => by rw [(ind_one_iff S _).2 y.2, one_mul, h2]
    have e2 : En (fun (x : Rows S) (y : Cols S) => Z x y) f = En Z f' := by
      unfold En
      rw [← sum_rows (S := S) (fun x => ∑ y, Z x y * (f' (.inl x) - f' (.inr y)) ^ 2) fun x h => sum_eq_zero fun y _ => by
        rw [offc x y fun c => h c.1, zero_mul]]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_cols (S := S) (fun y => Z x y * (f' (.inl x) - f' (.inr y)) ^ 2) fun y h => by rw [offc _ y fun c => h c.2, zero_mul]]
      exact sum_congr rfl fun y _ => by rw [h1, h2]
    have e3 : 1 / (2 * p) * En (cut Y S) f' ≤ En Z f' := by
      rw [← En_smul]
      exact En_mono (fun x y => le_trans (le_of_eq (by field_simp)) (lo x y)) f'
    rw [e1, e2]
    have T0 : 0 ≤ ∑ x ∈ S, (f' x - m) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have pB := (rpow_pos hn1 (-B)).le
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm (by positivity)).trans e3)
    rw [neg_add, ← rpow_mul_rpow hn1, show -(a / 100) = -a / 100 by ring]
    calc (n : ℝ) ^ (-B) * (n : ℝ) ^ (-a / 100) * ∑ x ∈ S, (f' x - m) ^ 2 ≤ (n : ℝ) ^ (-B) * (p / 32) * ∑ x ∈ S, (f' x - m) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  · refine le_trans (Nat.cast_le.2 ?_) hY.size
    rw [Fintype.card_sum, Fintype.card_sum]
    exact add_le_add (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)
  · classical
    set f' : α → ℝ := fun x => if h : (.inl x : α ⊕ β) ∈ S then |f ⟨x, h⟩| else 0 with hf'
    set g' : β → ℝ := fun y => if h : (.inr y : α ⊕ β) ∈ S then |g ⟨y, h⟩| else 0 with hg'
    have ef : ∀ x : Rows S, f' x = |f x| := fun x => dif_pos x.2
    have eg : ∀ y : Cols S, g' y = |g y| := fun y => dif_pos y.2
    have inj1 : Function.Injective (Subtype.val : Rows S → α) := Subtype.val_injective
    have inj2 : Function.Injective (Subtype.val : Cols S → β) := Subtype.val_injective
    have key := hY.dispersion C hC (S'.image Subtype.val) (T'.image Subtype.val) (by rwa [card_image_of_injective _ inj1])
      (by rwa [card_image_of_injective _ inj2]) f' g'
    rw [sum_image fun _ _ _ _ h => inj1 h, sum_image fun _ _ _ _ h => inj1 h, sum_image fun _ _ _ _ h => inj2 h] at key
    simp only [sum_image fun _ _ _ _ h => inj2 h, ef, eg, sq_abs] at key
    set X := ∑ x ∈ S', ∑ y ∈ T', Y x y * |f x| * |g y| with hX
    have X0 : 0 ≤ X := sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hY.bisto.nonneg _ _) (abs_nonneg _)) (abs_nonneg _)
    have b1 : |∑ x ∈ S', ∑ y ∈ T', Z x y * f x * g y| ≤ 2 / p * X := by
      rw [hX, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Z0 _ _)]
      have h1 : Z x y ≤ 2 / p * Y x y := (hi x y).trans (by
        have := div_le_div_of_nonneg_right (cut_le hY.bisto.nonneg S x y) hp.le
        calc 2 * (cut Y S x y / p) ≤ 2 * (Y x y / p) := by linarith
          _ = _ := by ring)
      calc Z x y * |f x| * |g y| ≤ 2 / p * Y x y * |f x| * |g y| := by gcongr
        _ = _ := by ring
    have T1 : 0 ≤ (∑ x ∈ S', f x ^ 2) * ∑ y ∈ T', g y ^ 2 := mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    calc (∑ x ∈ S', ∑ y ∈ T', Z x y * f x * g y) ^ 2 = |∑ x ∈ S', ∑ y ∈ T', Z x y * f x * g y| ^ 2 := (sq_abs _).symm
      _ ≤ (2 / p * X) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) b1 2
      _ = (2 / p) ^ 2 * X ^ 2 := by ring
      _ ≤ (2 / p) ^ 2 * (((n : ℝ) ^ (-a)) ^ 2 * (∑ x ∈ S', f x ^ 2) * ∑ y ∈ T', g y ^ 2) := mul_le_mul_of_nonneg_left key (sq_nonneg _)
      _ = (2 / p * (n : ℝ) ^ (-a)) ^ 2 * ((∑ x ∈ S', f x ^ 2) * ∑ y ∈ T', g y ^ 2) := by ring
      _ ≤ ((n : ℝ) ^ (-(a / 2))) ^ 2 * ((∑ x ∈ S', f x ^ 2) * ∑ y ∈ T', g y ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (by positivity) (rpow_pos hn1 _).le) n2 2) T1
      _ = _ := by ring
  · have h1 : cut Y S x y ≠ 0 := fun c => hxy (by
      have := hi x y
      rw [c] at this
      exact le_antisymm (by simpa using this) (Z0 _ _))
    have e : cut Y S x y = Y x y := if_pos ⟨x.2, y.2⟩
    have h2 := hY.floor x y (by rwa [e] at h1)
    refine le_trans ?_ (lo x y)
    have pF := (rpow_pos hn1 (-F)).le
    have r2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (n : ℝ) ^ (-(F + 1)) * 2 ≤ (n : ℝ) ^ (-F) := by
      have : (n : ℝ) ^ (-F) = (n : ℝ) ^ (-(F + 1)) * n := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ), Real.rpow_one, ← Real.rpow_add_one (by positivity)]
        congr 1; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left r2 (rpow_pos hn1 _).le
    have h4 : Y x y ≤ Y x y / p := by
      rw [le_div_iff₀ hp]; exact mul_le_of_le_one_right (hY.bisto.nonneg _ _) hp1
    rw [e]; linarith

end

end Decomp.Mask
