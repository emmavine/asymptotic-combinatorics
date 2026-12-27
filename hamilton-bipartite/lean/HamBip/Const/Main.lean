module

public import HamBip.Const.Form
public import HamBip.Const.Rigid
public import HamBip.Zero.HamCount

/-!
# `RatioDense`

* `value_top`: `log (n ϱ_n) - 1 = O(n⁻²)`; the number of permutations without fixed points;
* `form`: `log (n ϱ_j) - 1` is a polynomial in `n / j` up to `O(n⁻²)`, for `n ≤ 3 j`;
* `ratioDense`, `stepRatio`. The error is in fact `O(n⁻²)`. No coefficient is computed: the symmetry `ϱ_j = ϱ_{n+2-j}` is sufficient.
-/

@[expose] public section

namespace HamBip.Const

open Finset Equiv Filter Polynomial
open LatinSeq (Bip regs Emu zbar Z pdens CentredMoments Ptaylor mem_regs)
open LatinSeq.Counting (regs_card_pos)
open scoped Classical Topology

noncomputable section

/-! ## The complete graph -/

/-- The number of the perfect matchings of an `(n - 1)`-regular graph. -/
theorem Z_pred {n : ℕ} (hn : 1 ≤ n) {G : Bip n} (hG : G ∈ regs n (n - 1)) : Z G = numDerangements n := by
  have hc : Gᶜ ∈ regs n 1 := by
    have := LatinSeq.compl_mem_regs hG
    rwa [show n - (n - 1) = 1 by omega] at this
  obtain ⟨h1, h2⟩ := mem_regs.1 hc
  have a1 : ∀ u, ∃ v, ∀ w, Gᶜ u w ↔ w = v := fun u => by
    obtain ⟨v, hv⟩ := card_eq_one.1 (h1 u)
    refine ⟨v, fun w => ?_⟩
    have : w ∈ univ.filter (Gᶜ u) ↔ w ∈ ({v} : Finset (Fin n)) := by rw [hv]
    rw [mem_filter, mem_singleton] at this
    exact ⟨fun h => this.1 ⟨mem_univ _, h⟩, fun h => (this.2 h).2⟩
  choose f hf using a1
  have fi : Function.Injective f := by
    intro u u' e
    obtain ⟨x, hx⟩ := card_eq_one.1 (h2 (f u))
    have m : ∀ y, Gᶜ y (f u) → y = x := fun y hy => by
      have : y ∈ univ.filter fun y => Gᶜ y (f u) := mem_filter.2 ⟨mem_univ _, hy⟩
      rw [hx, mem_singleton] at this; exact this
    rw [m u ((hf u _).2 rfl), m u' ((hf u' _).2 e)]
  let σ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi)
  have hσ : ∀ u v, G u v ↔ v ≠ σ u := fun u v => by
    have h : ¬G u v ↔ v = f u := hf u v
    exact ⟨fun g e => h.2 e g, fun ne => by_contra fun g => ne (h.1 g)⟩
  rw [← card_derangements_fin_eq_numDerangements, Fintype.card_subtype]
  unfold Z
  refine card_bij (fun τ _ => σ⁻¹ * τ) (fun τ hτ => mem_filter.2 ⟨mem_univ _, fun c e => ?_⟩) (fun τ _ τ' _ e => mul_left_cancel e) fun ρ hρ => ?_
  · refine (hσ _ _).1 ((mem_filter.1 hτ).2 c) ?_
    have : σ (σ.symm (τ c)) = σ c := congrArg σ e
    rwa [σ.apply_symm_apply] at this
  · refine ⟨σ * ρ, mem_filter.2 ⟨mem_univ _, fun c => (hσ _ _).2 fun e => ?_⟩, by rw [inv_mul_cancel_left]⟩
    exact (mem_filter.1 hρ).2 c (σ.injective (by rwa [Perm.mul_apply] at e))

theorem zbar_pred {n : ℕ} (hn : 1 ≤ n) : zbar n (n - 1) = numDerangements n := by
  have pos : (0 : ℝ) < (regs n (n - 1)).card := by exact_mod_cast regs_card_pos (n := n) (j := n - 1) (by omega)
  unfold zbar Emu
  have e : ∀ G ∈ regs n (n - 1), ((Z G : ℕ) : ℝ) = (numDerangements n : ℝ) := fun G hG => by rw [Z_pred hn hG]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  field_simp

theorem hbar_top {n : ℕ} (hn : 1 ≤ n) : hbar n n = n.factorial * (n - 1).factorial := by
  unfold hbar Emu
  rw [LatinSeq.Lower.regs_top, sum_singleton, card_singleton, Nat.cast_one, div_one]
  have full : ∀ G : Bip n, (∀ c s, G c s) → HP G = (hp n).card := by
    intro G hG
    unfold HP hpIn
    rw [filter_true_of_mem fun p _ c s _ => hG c s]
  rw [full ⊤ fun _ _ => trivial, Zero.hamCount n hn]; push_cast; rfl

/-- The number of permutations without fixed points. -/
theorem derangements_close {n : ℕ} (hn : 2 ≤ n) : |(numDerangements n : ℝ) / n.factorial - Real.exp (-1)| ≤ 2 / (n : ℝ) ^ 2 := by
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have s : (numDerangements n : ℝ) / n.factorial = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / k.factorial := by
    rw [← Int.cast_natCast, numDerangements_sum]
    push_cast
    rw [Finset.sum_div]
    refine sum_congr rfl fun k hk => ?_
    have h_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
    rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le h_le]
    push_cast [Nat.factorial_dvd_factorial h_le]
    field_simp
  have h := Real.exp_bound (x := -1) (by norm_num) (n := n + 1) (by omega)
  rw [s, abs_sub_comm]
  refine h.trans ?_
  rw [abs_neg, abs_one, one_pow, one_mul]
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have big : (n : ℝ) ^ 2 ≤ (n + 1).factorial := by
    have h1 : (n + 1).factorial = (n + 1) * (n * (n - 1).factorial) := by rw [Nat.factorial_succ, Nat.mul_factorial_pred (by omega)]
    have h2 : 1 ≤ (n - 1).factorial := (n - 1).factorial_pos
    have : n ^ 2 ≤ (n + 1).factorial := by rw [h1]; nlinarith
    exact_mod_cast this
  have F0 : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast (n + 1).factorial_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have e : ((n : ℝ) + 1 + 1) * (n : ℝ) ^ 2 ≤ (2 * (n + 1)) * (n + 1).factorial := mul_le_mul (by linarith) big (by positivity) (by positivity)
  linarith

/-- `log (n ϱ_n) - 1 = O(n⁻²)`. -/
theorem value_top {n : ℕ} (hn : 4 ≤ n) : |Real.log (n * rat n n) - 1| ≤ 12 / (n : ℝ) ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have g0 : (0 : ℝ) < (n - 1).factorial := by exact_mod_cast (n - 1).factorial_pos
  have e0 := Real.exp_pos (-1)
  set r : ℝ := (numDerangements n : ℝ) / n.factorial with hr
  have cl := derangements_close (by omega : 2 ≤ n)
  rw [← hr] at cl
  set δ : ℝ := r * Real.exp 1 - 1 with hδ
  have ee : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have δs : |δ| ≤ 6 / (n : ℝ) ^ 2 := by
    have : δ = (r - Real.exp (-1)) * Real.exp 1 := by rw [hδ, sub_mul, ee]
    rw [this, abs_mul, abs_of_pos (Real.exp_pos 1)]
    calc |r - Real.exp (-1)| * Real.exp 1 ≤ 2 / (n : ℝ) ^ 2 * 3 := mul_le_mul cl Real.exp_one_lt_three.le (Real.exp_pos 1).le (by positivity)
      _ = _ := by ring
  have δh : |δ| ≤ 1 / 2 := δs.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have r0 : 0 < r := by
    have h1 : 0 < 1 + δ := by linarith [(abs_le.1 δh).1]
    have h2 : r * Real.exp 1 = 1 + δ := by rw [hδ]; ring
    exact pos_of_mul_pos_left (h2 ▸ h1) (Real.exp_pos 1).le
  have val : n * rat n n = r⁻¹ := by
    unfold rat
    rw [hbar_top (by omega), zbar_self, zbar_pred (by omega), hr, inv_div]
    have : (n.factorial : ℝ) = n * (n - 1).factorial := by exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    have d0 : (numDerangements n : ℝ) ≠ 0 := by
      intro h; rw [hr, h, zero_div] at r0; exact lt_irrefl _ r0
    rw [this]; field_simp
  have lg : Real.log (n * rat n n) - 1 = -Real.log (1 + δ) := by
    have h2 : 1 + δ = r * Real.exp 1 := by rw [hδ]; ring
    rw [val, h2, Real.log_mul r0.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_inv]; ring
  rw [lg, abs_neg]
  have h := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; linarith) 0
  rw [sum_range_zero, zero_add, sub_neg_eq_add, abs_neg, zero_add, pow_one] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  calc |δ| ≤ 6 / (n : ℝ) ^ 2 := δs
    _ = 12 / (n : ℝ) ^ 2 * (1 / 2) := by ring
    _ ≤ 12 / (n : ℝ) ^ 2 * (1 - |δ|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## The form -/

theorem rat_pos {n j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ n) : 0 < rat n j := by
  unfold rat
  exact div_pos (hbar_pos h2 hj) (mul_pos (LatinSeq.zbar_pos (by omega) hj) (LatinSeq.zbar_pos (by omega) (by omega)))

theorem form (cm : CentredMoments) (hT : TaylorFormH) (hD : DenseMainH) (hDz : LatinSeq.DenseMain) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Ap 3 d C n fun j => Real.log (n * rat n j) - 1 := by
  obtain ⟨L₁, hD⟩ := hD
  obtain ⟨L₂, hDz⟩ := hDz
  set L := max L₁ L₂ with hL
  obtain ⟨C₁, hD⟩ := hD L (le_max_left _ _)
  obtain ⟨C₂, hDz⟩ := hDz L (le_max_right _ _)
  obtain ⟨d₁, K₁, hK₁, a1⟩ := PA_taylorH cm hT L
  obtain ⟨d₂, K₂, hK₂, a2⟩ := PA_taylor cm L
  set K₃ : ℝ := K₂ + (1 + d₂ + 144 * ((d₂ : ℝ) ^ 2 * 4 ^ d₂) + 36 * (d₂ * 4 ^ d₂)) * ((d₂ + 1 : ℕ) * K₂) with hK₃
  set E : ℝ := |C₁| + 2 * |C₂| with hE
  have E0 : 0 ≤ E := by positivity
  refine ⟨max (max (max (max 2 0) d₁) (max d₂ (d₂ + 1))) 0, 54 + 1 + K₁ + (|(-1 : ℝ)| * K₂ + |(-1 : ℝ)| * K₃) + E, by positivity, ?_⟩
  filter_upwards [hD, hDz, a1, a2, eventually_ge_atTop 12] with n hD hDz a1 a2 hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  -- the terms
  have t1 := Ap_log hn
  have t0 : Ap 3 0 1 n fun _ => -1 := Ap.congr (Ap.poly (q := Polynomial.C (-1)) (by rw [natDegree_C]) fun k => by
    rw [coeff_C]; split_ifs <;> norm_num) fun j _ _ => by rw [eval_C]
  have t2 := a1.restrict (r' := 3) (by omega)
  have t3 := (a2.restrict (r' := 3) (by omega)).smul (-1)
  have t4 := (a2.shift hn).smul (-1)
  have sumT := ((t1.add t0).add t2).add (t3.add t4)
  -- the error
  have err : Ap 3 0 E n fun j => (Real.log (n * rat n j) - 1) - (((n * (Real.log j - Real.log (j - 1 : ℕ)) + -1) + Emu n j (TaylorH L n j)) +
      (-1 * Emu n j (Ptaylor L n j) + -1 * Emu n (j - 1) (Ptaylor L n (j - 1)))) := by
    refine ⟨0, by rw [natDegree_zero], fun k => by rw [coeff_zero, abs_zero]; exact E0, fun j h1 h2 => ?_⟩
    obtain ⟨b1, b2, _⟩ := shift_x hn h1 h2
    have e1 := (hD j (by omega) h2).2
    have e2 := (hDz j (by omega) h2).2
    have e3 := (hDz (j - 1) b1 b2).2
    have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have i0 : (0 : ℝ) < (j - 1 : ℕ) := by exact_mod_cast (by omega : 0 < j - 1)
    have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have g0 : (0 : ℝ) < (n - 1).factorial := by exact_mod_cast (n - 1).factorial_pos
    have p0 : 0 < pdens n j := div_pos j0 n0
    have p1 : 0 < pdens n (j - 1) := div_pos i0 n0
    have y0 := hbar_pos (n := n) (j := j) (by omega) h2
    have z0 := LatinSeq.zbar_pos (n := n) (j := j) (by omega) h2
    have z1 := LatinSeq.zbar_pos (n := n) (j := j - 1) (by omega) b2
    have l0 : Real.log (n * rat n j) = Real.log n + Real.log (hbar n j) - Real.log (zbar n j) - Real.log (zbar n (j - 1)) := by
      unfold rat
      rw [Real.log_mul n0.ne' (div_pos y0 (mul_pos z0 z1)).ne', Real.log_div y0.ne' (mul_pos z0 z1).ne', Real.log_mul z0.ne' z1.ne']; ring
    have l1 : Real.log ((n.factorial : ℝ) * (n - 1).factorial * pdens n j ^ (2 * n)) =
        Real.log n.factorial + Real.log (n - 1).factorial + 2 * n * (Real.log j - Real.log n) := by
      rw [Real.log_mul (mul_pos f0 g0).ne' (pow_pos p0 _).ne', Real.log_mul f0.ne' g0.ne', Real.log_pow]
      unfold pdens; rw [Real.log_div j0.ne' n0.ne']; push_cast; ring
    have l2 : Real.log ((n.factorial : ℝ) * pdens n j ^ n) = Real.log n.factorial + n * (Real.log j - Real.log n) := by
      rw [Real.log_mul f0.ne' (pow_pos p0 _).ne', Real.log_pow]; unfold pdens; rw [Real.log_div j0.ne' n0.ne']
    have l3 : Real.log ((n.factorial : ℝ) * pdens n (j - 1) ^ n) = Real.log n.factorial + n * (Real.log (j - 1 : ℕ) - Real.log n) := by
      rw [Real.log_mul f0.ne' (pow_pos p1 _).ne', Real.log_pow]; unfold pdens; rw [Real.log_div i0.ne' n0.ne']
    have l4 : Real.log n.factorial = Real.log n + Real.log (n - 1).factorial := by
      rw [← Real.log_mul n0.ne' g0.ne']
      congr 1
      exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    rw [l1] at e1; rw [l2] at e2; rw [l3] at e3
    dsimp only
    rw [eval_zero, sub_zero, l0]
    set y := Real.log (hbar n j)
    set z := Real.log (zbar n j)
    set z' := Real.log (zbar n (j - 1))
    set T := Emu n j (TaylorH L n j)
    set P := Emu n j (Ptaylor L n j)
    set P' := Emu n (j - 1) (Ptaylor L n (j - 1))
    set lf := Real.log n.factorial
    set lg := Real.log ((n - 1).factorial : ℝ)
    set ln := Real.log (n : ℝ)
    set lj := Real.log (j : ℝ)
    set li := Real.log ((j - 1 : ℕ) : ℝ)
    have e : ln + y - z - z' - 1 - ((n * (lj - li) + -1 + T) + (-1 * P + -1 * P')) =
        (y - (lf + lg + 2 * n * (lj - ln) + T)) - (z - (lf + n * (lj - ln) + P)) - (z' - (lf + n * (li - ln) + P')) := by
      rw [l4]; ring
    rw [e]
    have cube : ((n : ℝ) ^ 3)⁻¹ ≤ 1 / (n : ℝ) ^ 2 := by
      rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ n1 (by norm_num))
    have c0 : (0 : ℝ) ≤ ((n : ℝ) ^ 3)⁻¹ := by positivity
    have w1 : ∀ c : ℝ, c * ((n : ℝ) ^ 3)⁻¹ ≤ |c| * (1 / (n : ℝ) ^ 2) := fun c =>
      (mul_le_mul_of_nonneg_right (le_abs_self c) c0).trans (mul_le_mul_of_nonneg_left cube (abs_nonneg c))
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (e1.trans (w1 _)) (e2.trans (w1 _)))) (e3.trans (w1 _))).trans (le_of_eq ?_))
    rw [hE]; ring
  exact (sumT.add err).congr fun j _ _ => by ring

/-! ## The theorem -/

/-- **`ϱ_j = (e / n) (1 + O(n⁻²))` for `n ≤ 2 j`.** -/
theorem ratio (cm : CentredMoments) (hT : TaylorFormH) (hD : DenseMainH) (hDz : LatinSeq.DenseMain) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j ≤ n → |rat n j * (n / Real.exp 1) - 1| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨d, C, hC, hf⟩ := form cm hT hD hDz
  obtain ⟨C', hC', hr⟩ := rigid d hC
  refine ⟨2 * (C' + 12), by positivity, ?_⟩
  filter_upwards [hf, hr, eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually_ge_atTop (C' + 12)] with n hf hr hn hnC j h1 h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 := hr _ hf (fun j j2 jn => by rw [rat_symm j2 jn]) j h1 h2
  have a2 := value_top hn
  set f := Real.log (n * rat n j) - 1 with hfd
  have a3 : |f| ≤ (C' + 12) / (n : ℝ) ^ 2 := by
    have : f = (f - (Real.log (n * rat n n) - 1)) + (Real.log (n * rat n n) - 1) := by ring
    rw [this, add_div]
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  have a4 : |f| ≤ 1 := a3.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have pos : 0 < n * rat n j := mul_pos n0 (rat_pos (by omega) h2)
  have e : rat n j * (n / Real.exp 1) = Real.exp f := by
    rw [hfd, Real.exp_sub, Real.exp_log pos]; ring
  rw [e]
  calc |Real.exp f - 1| ≤ 2 * |f| := Real.abs_exp_sub_one_le a4
    _ ≤ 2 * ((C' + 12) / (n : ℝ) ^ 2) := by linarith
    _ = _ := by ring

/-- **Lemma 10.2 (weaker error).** Of the hypotheses only `TaylorFormH` and `DenseMainH` are used. -/
theorem stepRatio : StepRatio := by
  intro _ _ hT hD
  have cm : CentredMoments := LatinSeq.results.moments LatinSeq.results.normExp
  have hDz : LatinSeq.DenseMain := LatinSeq.results.dense LatinSeq.results.normExp LatinSeq.results.zeroFree LatinSeq.results.templates
    (LatinSeq.results.taylorVariance (LatinSeq.results.countVariance cm) LatinSeq.results.templates)
  obtain ⟨C, hC, h⟩ := ratio cm hT hD hDz
  intro ε hε
  filter_upwards [h, eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (C / ε)] with n h hn hnC j h1 h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (h j h1 h2).trans ?_
  rw [div_le_div_iff₀ (by positivity) n0]
  rw [div_le_iff₀ hε] at hnC
  nlinarith

end

end HamBip.Const
