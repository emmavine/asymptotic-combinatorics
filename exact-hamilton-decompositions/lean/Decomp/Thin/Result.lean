module

public import Decomp.Thin.Defs
public import Decomp.Thin.Energy
public import Decomp.Thin.Norm

@[expose] public section

/-!
# From the tests to the sparse sector (deterministic part)

`sparse_of`: small degrees, smooth defect, rectangles and slow functions give the structure `Sparse`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Matrix Realization Realization.Slicing Decomp.Sector

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-! ## Local norms -/

lemma localNorm_abs {V : α → β → ℝ} {S : Finset α} {T : Finset β} {b : ℝ} (b0 : 0 ≤ b) (h : LocalNormLE V S T b) (f : α → ℝ) (k : β → ℝ) :
    |∑ x ∈ S, ∑ y ∈ T, V x y * f x * k y| ≤ b * (√(∑ x ∈ S, f x ^ 2) * √(∑ y ∈ T, k y ^ 2)) := by
  refine abs_le_of_sq_le_sq ((h f k).trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), mul_assoc]

lemma localNorm_of_abs {V : α → β → ℝ} {S : Finset α} {T : Finset β} {b : ℝ}
    (h : ∀ (f : α → ℝ) (k : β → ℝ), |∑ x ∈ S, ∑ y ∈ T, V x y * f x * k y| ≤ b * (√(∑ x ∈ S, f x ^ 2) * √(∑ y ∈ T, k y ^ 2))) : LocalNormLE V S T b := by
  intro f k
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h f k) 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h1
  rw [mul_assoc]; exact h1

lemma localNorm_sub {V : α → β → ℝ} {b : ℝ} (h : LocalNormLE V univ univ b) (S : Finset α) (T : Finset β) : LocalNormLE V S T b := by
  intro f k
  have h1 := h (fun x => if x ∈ S then f x else 0) fun y => if y ∈ T then k y else 0
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_mem, univ_inter] at h1
  have e : ∑ x ∈ S, ∑ y ∈ T, V x y * f x * k y = ∑ x, ∑ y ∈ T, if x ∈ S then V x y * f x * k y else 0 := by
    rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
    rw [sum_eq_zero (s := univ.filter fun x => ¬ x ∈ S) fun x hx => sum_eq_zero fun y _ => if_neg (mem_filter.1 hx).2, add_zero,
      filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun x hx => sum_congr rfl fun y _ => (if_pos hx).symm
  rw [e]; exact h1

/-- A nonnegative matrix which is entrywise at most `c (V₁ + V₂)`. -/
lemma localNorm_dom {V V₁ V₂ : α → β → ℝ} {S : Finset α} {T : Finset β} {b₁ b₂ c : ℝ} (h1 : LocalNormLE V₁ S T b₁) (h2 : LocalNormLE V₂ S T b₂)
    (b1 : 0 ≤ b₁) (b2 : 0 ≤ b₂) (c0 : 0 ≤ c) (V0 : ∀ x y, 0 ≤ V x y) (hV : ∀ x y, V x y ≤ c * (V₁ x y + V₂ x y)) : LocalNormLE V S T (c * (b₁ + b₂)) := by
  refine localNorm_of_abs fun f k => ?_
  have a1 := localNorm_abs b1 h1 (fun x => |f x|) fun y => |k y|
  have a2 := localNorm_abs b2 h2 (fun x => |f x|) fun y => |k y|
  simp only [sq_abs] at a1 a2
  calc |∑ x ∈ S, ∑ y ∈ T, V x y * f x * k y| ≤ ∑ x ∈ S, ∑ y ∈ T, c * (V₁ x y + V₂ x y) * |f x| * |k y| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
        rw [abs_mul, abs_mul, abs_of_nonneg (V0 x y)]
        gcongr; exact hV x y
    _ = c * (∑ x ∈ S, ∑ y ∈ T, V₁ x y * |f x| * |k y| + ∑ x ∈ S, ∑ y ∈ T, V₂ x y * |f x| * |k y|) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ c * (b₁ * (√(∑ x ∈ S, f x ^ 2) * √(∑ y ∈ T, k y ^ 2)) + b₂ * (√(∑ x ∈ S, f x ^ 2) * √(∑ y ∈ T, k y ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans a1) ((le_abs_self _).trans a2)) c0
    _ = _ := by ring

lemma dv_sub (F F' : α → β → ℝ) (x : α ⊕ β) : dv (fun x y => F x y - F' x y) x = dv F x - dv F' x := by
  rcases x with x | y <;> simp only [dv, Sum.elim_inl, Sum.elim_inr, sum_sub_distrib]
  ring

lemma En_sub (M M' : α → β → ℝ) (f : α ⊕ β → ℝ) : En (fun x y => M x y - M' x y) f = En M f - En M' f := by
  simp only [En, sub_mul, sum_sub_distrib]

/-! ## The conclusion -/

/-- **From the tests to the sparse sector.** -/
theorem sparse_of {a B D F a' : ℝ} (hB : 0 ≤ B) (hD : 0 < D) {nn : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n) {Y : α → β → ℝ} (hY : IsSector a B D F nn n Y) {g : ℝ}
    (g1 : 1 ≤ g) {A : α → β → Prop} (hA : ∀ x y, A x y → Y x y ≠ 0) {j : ℕ} {s K : ℝ}
    (hK : K = 2 * (16 * (2 : ℝ) ^ (B / D) * (j + 1))) (s0 : 0 ≤ s) (hs : (n : ℝ) ^ (B + D) * s ≤ g ^ (-(1 / 4) : ℝ))
    (deg : ∀ z, |dv (fun x y => scaled A g x y - Y x y) z| ≤ g ^ (-(1 / 4) : ℝ))
    (smooth : ∀ z, |((Mw Y ^ j) *ᵥ dv fun x y => scaled A g x y - Y x y) z| ≤ s)
    (rect : ∀ (S : Finset α) (T : Finset β), |∑ x ∈ S, ∑ y ∈ T, (scaled A g x y - Y x y)| ≤ g ^ (-(1 / 4) : ℝ) * (#S + #T))
    (hF : (n : ℝ) ^ (-F) ≤ 1 / g)
    (slow : ∀ u ∈ slowSpace (placeWalk Y) (1 / 2), ∑ x, u x = 0 → |En (fun x y => scaled A g x y - Y x y) u| ≤ (n : ℝ) ^ (-F) * En Y u ∧
      ∑ z, lap (fun x y => scaled A g x y - Y x y) u z ^ 2 ≤ (2 / g + (n : ℝ) ^ (-F)) * En Y u)
    (k1 : K * g ^ (-(1 / 4) : ℝ) ≤ 1 / 4) (k2 : 40 * g ^ (-(1 / 8) : ℝ) ≤ 1 / 4) (k3 : 2 * ((n : ℝ) ^ (-a) + 16 * g ^ (-(1 / 8) : ℝ)) ≤ (n : ℝ) ^ (-a')) :
    Sparse K a' (B + 1) D (F + 1) nn n g Y A := by
  have g0 : 0 < g := by linarith
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have r0 : (0 : ℝ) < n := by linarith
  set τ := g ^ (-(1 / 4) : ℝ) with hτ
  set σ := g ^ (-(1 / 8) : ℝ) with hσ
  set M : α → β → ℝ := fun x y => scaled A g x y - Y x y with hM
  have τ0 : 0 < τ := Real.rpow_pos_of_pos g0 _
  have σ0 : 0 < σ := Real.rpow_pos_of_pos g0 _
  have τ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos g1 (by norm_num)
  have sq : √τ = σ := by rw [Real.sqrt_eq_rpow, hτ, hσ, ← Real.rpow_mul g0.le]; norm_num
  have τσ : τ ≤ σ := Real.rpow_le_rpow_of_exponent_le g1 (by norm_num)
  have K0 : 0 < K := by rw [hK]; positivity
  have R0 : ∀ x y, 0 ≤ scaled A g x y := fun x y => by unfold scaled ones; split_ifs <;> positivity
  have Y0 := hY.bisto.nonneg
  -- degrees
  have row : ∀ x, |∑ y, scaled A g x y - 1| ≤ τ := fun x => by
    have := deg (.inl x)
    simpa only [hM, dv, Sum.elim_inl, sum_sub_distrib, hY.bisto.row] using this
  have col : ∀ y, |∑ x, scaled A g x y - 1| ≤ τ := fun y => by
    have := deg (.inr y)
    simpa only [hM, dv, Sum.elim_inr, sum_sub_distrib, hY.bisto.col, abs_neg] using this
  have rowM : ∀ x, |∑ y, M x y| ≤ τ := fun x => by have := row x; rwa [← hY.bisto.row x, ← sum_sub_distrib] at this
  have colM : ∀ y, |∑ x, M x y| ≤ τ := fun y => by have := col y; rwa [← hY.bisto.col y, ← sum_sub_distrib] at this
  have absM : ∀ x y, |M x y| ≤ scaled A g x y + Y x y := fun x y => abs_le.2 ⟨by simp only [hM]; linarith [R0 x y, Y0 x y], by simp only [hM]; linarith [R0 x y, Y0 x y]⟩
  -- the norm
  have norm : LocalNormLE M univ univ (16 * σ) := by
    rw [← sq]
    refine norm_of_rect τ0 rect (fun x => ?_) fun y => ?_
    · refine (sum_le_sum fun y _ => absM x y).trans ?_
      rw [sum_add_distrib, hY.bisto.row]; linarith [(abs_le.1 (row x)).2]
    · refine (sum_le_sum fun x _ => absM x y).trans ?_
      rw [sum_add_distrib, hY.bisto.col]; linarith [(abs_le.1 (col y)).2]
  -- the energy
  have g8 : 1 / g ≤ σ := by
    rw [hσ, one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le g1 (by norm_num)
  have energy : ∀ f, |En (scaled A g) f - En Y f| ≤ 40 * σ * En Y f := by
    intro f
    set l := 2 * g ^ (-(1 / 2) : ℝ) with hl
    have l0 : 0 < l := by rw [hl]; exact mul_pos two_pos (Real.rpow_pos_of_pos g0 _)
    have l2 : l ^ 2 = 4 / g := by
      have p : (g ^ (-(1 / 2) : ℝ)) ^ 2 = g⁻¹ := by
        rw [← Real.rpow_natCast (g ^ (-(1 / 2) : ℝ)) 2, ← Real.rpow_mul g0.le, show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hl, mul_pow, p, div_eq_mul_inv]; norm_num
    have l1 : l ≤ 2 * σ := by
      rw [hl]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le g1 (by norm_num)) zero_le_two
    have h := energy_compare (M := M) hY.bisto (b := 16 * σ) (d := τ) (e₁ := 1 / g) (l := l) (by positivity) τ0.le (by positivity) l0 norm rowM colM
      (fun u hu u0 => (slow u hu u0).1.trans (mul_le_mul_of_nonneg_right hF (En_nonneg Y0 u)))
      (fun u hu u0 => (slow u hu u0).2.trans (mul_le_mul_of_nonneg_right (by rw [l2]; have : 4 / g = 2 / g + 2 * (1 / g) := by ring
                                                                             have : 0 < 1 / g := by positivity
                                                                             linarith) (En_nonneg Y0 u))) f
    rw [← En_sub]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (En_nonneg Y0 f))
    linarith
  -- the flow
  obtain ⟨Fl, hF1, hF2⟩ := flow_of_walk hB hD n1 hY.toIsWeakSector (b := dv M) (sum_dv_zero M) j deg smooth τ0.le s0
  have two0 : (0 : ℝ) < (2 : ℝ) ^ (B / D) := Real.rpow_pos_of_pos two_pos _
  have hF3 : ∀ x y, |Fl x y| ≤ K / 2 * τ * Y x y := fun x y => by
    refine (hF1 x y).trans (mul_le_mul_of_nonneg_right ?_ (Y0 x y))
    rw [hK]
    calc 16 * (2 : ℝ) ^ (B / D) * (j * τ + (n : ℝ) ^ (B + D) * s) ≤ 16 * (2 : ℝ) ^ (B / D) * (j * τ + τ) := by gcongr
      _ = _ := by ring
  have cuts : ∀ U : Finset (α ⊕ β), |∑ x, ind U x * dv M x| ≤ K / 2 * τ * En Y (ind U) := fun U => by
    have := cut_of_flow hF3 U
    rwa [sum_congr rfl fun x _ => by rw [hF2 x]] at this
  have half : ∀ f, 3 / 4 * En Y f ≤ En (scaled A g) f := fun f => by
    have h1 := (abs_le.1 (energy f)).1
    have h2 := mul_le_mul_of_nonneg_right k2 (En_nonneg Y0 f)
    linarith
  -- correction of the degrees
  obtain ⟨F', hF4, hF5⟩ := flow_of_cuts (M := scaled A g) R0 (b := fun x => -dv M x) (by rw [sum_neg_distrib, sum_dv_zero, neg_zero])
    (t := K * τ) (by positivity) fun U => by
      have e : ∑ x, ind U x * -dv M x = -∑ x, ind U x * dv M x := by rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [e, abs_neg]
      refine (cuts U).trans ?_
      have h1 := half (ind U)
      have h2 := En_nonneg Y0 (ind U)
      have h3 : 1 / 2 * En Y (ind U) ≤ En (scaled A g) (ind U) := by linarith
      calc K / 2 * τ * En Y (ind U) = K * τ * (1 / 2 * En Y (ind U)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  set Y' : α → β → ℝ := fun x y => scaled A g x y + F' x y with hY'
  have near : ∀ x y, |Y' x y - scaled A g x y| ≤ K * τ * scaled A g x y := fun x y => by simp only [hY', add_sub_cancel_left]; exact hF4 x y
  have low : ∀ x y, 3 / 4 * scaled A g x y ≤ Y' x y := fun x y => by
    have h1 := (abs_le.1 (near x y)).1
    have h2 := mul_le_mul_of_nonneg_right k1 (R0 x y)
    linarith
  have up : ∀ x y, Y' x y ≤ 2 * scaled A g x y := fun x y => by
    have h1 := (abs_le.1 (near x y)).2
    have h2 := mul_le_mul_of_nonneg_right k1 (R0 x y)
    linarith [R0 x y]
  have dvY : ∀ z, dv Y' z = dv Y z := fun z => by
    have h1 := dv_add (scaled A g) F' z
    have h2 := dv_sub (scaled A g) Y z
    have h3 := hF5 z
    change dv (fun x y => scaled A g x y + F' x y) z = _
    rw [h1, h3]
    change dv M z = _ at h2
    linarith
  have Een : ∀ f, En Y f ≤ 2 * En Y' f := fun f => by
    have h1 := En_mono (M := fun x y => 3 / 4 * scaled A g x y) low f
    rw [En_smul] at h1
    linarith [half f, En_nonneg Y0 f]
  refine ⟨hA, row, col, norm, energy, fun U => ?_, Y', near, ?_, Een⟩
  · refine (cuts U).trans (mul_le_mul_of_nonneg_right ?_ (En_nonneg Y0 _))
    have : 0 < K * τ := by positivity
    linarith
  refine ⟨⟨⟨fun x y => (mul_nonneg (by norm_num) (R0 x y)).trans (low x y), fun x => ?_, fun y => ?_⟩, fun f => ?_, hY.size, fun C hC S T hS hT => ?_⟩, fun x y hxy => ?_⟩
  · have := dvY (.inl x)
    simp only [dv, Sum.elim_inl] at this
    rw [this, hY.bisto.row]
  · have := dvY (.inr y)
    simp only [dv, Sum.elim_inr, neg_inj] at this
    rw [this, hY.bisto.col]
  · obtain ⟨m, hm⟩ := hY.gap f
    refine ⟨m, ?_⟩
    have h1 : 2 * (n : ℝ) ^ (-(B + 1)) ≤ (n : ℝ) ^ (-B) := by
      rw [show -B = -(B + 1) + 1 by ring, Real.rpow_add r0, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left r2 (Real.rpow_nonneg r0.le _)
    have h2 := mul_le_mul_of_nonneg_right h1 (sum_nonneg fun x (_ : x ∈ (univ : Finset (α ⊕ β))) => sq_nonneg (f x - m))
    linarith [Een f]
  · have h1 := hY.dispersion C hC S T hS hT
    have h2 := localNorm_sub norm S T
    have h3 := localNorm_dom (V := Y') (c := 2) h1 h2 (Real.rpow_nonneg r0.le _) (by positivity) zero_le_two
      (fun x y => (mul_nonneg (by norm_num) (R0 x y)).trans (low x y)) fun x y => (up x y).trans (le_of_eq (by simp only [hM]; ring))
    intro f k
    refine (h3 f k).trans ?_
    have h4 := pow_le_pow_left₀ (by positivity) k3 2
    gcongr
  · have hAxy : A x y := by
      by_contra c
      refine hxy ?_
      have e : scaled A g x y = 0 := by simp [scaled, ones, c]
      have h1 := low x y
      have h2 := up x y
      rw [e] at h1 h2; linarith
    have e : scaled A g x y = 1 / g := by simp [scaled, ones, hAxy]
    have h1 := low x y
    rw [e] at h1
    refine le_trans ?_ h1
    rw [neg_add, Real.rpow_add r0, Real.rpow_neg_one]
    have h3 : (n : ℝ)⁻¹ ≤ 3 / 4 := (inv_anti₀ two_pos r2).trans (by norm_num)
    calc (n : ℝ) ^ (-F) * (n : ℝ)⁻¹ ≤ 1 / g * (3 / 4) := mul_le_mul hF h3 (by positivity) (by positivity)
      _ = _ := by ring

end Decomp.Thin
