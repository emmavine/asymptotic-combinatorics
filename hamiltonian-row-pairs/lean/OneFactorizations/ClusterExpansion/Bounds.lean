module

public import OneFactorizations.ClusterExpansion.Hafnian
public import OneFactorizations.SaddlePoint.Main

@[expose] public section

/-!
# Derivative of the moments in the covariance, and the bound by the operator norm
-/

namespace OneFactorizations.ClusterExpansion

open Finset MvPolynomial
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- `|tᵀ W t| ≤ δ ‖t‖²`. -/
def Bd (W : Fin N → Fin N → ℂ) (δ : ℝ) : Prop :=
  ∀ t : Fin N → ℂ, ‖∑ a, ∑ b, W a b * (t a * t b)‖ ≤ δ * ∑ a, ‖t a‖ ^ 2

lemma eval_Qf (W : Fin N → Fin N → ℂ) (t : Fin N → ℂ) :
    eval t (Qf W) = (∑ a, ∑ b, W a b * (t a * t b)) / 2 := by
  simp only [Qf, map_sum, map_mul, eval_C, eval_X, sum_div]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- Cauchy's estimate on a polydisc. -/
lemma coeff_bound : ∀ {N : ℕ} (p : MvPolynomial (Fin N) ℂ) (n : Fin N → ℕ) (ρ : Fin N → ℝ),
    (∀ a, 0 ≤ ρ a) → (∀ a, n a ≠ 0 → 0 < ρ a) → ∀ M : ℝ,
    (∀ t : Fin N → ℂ, (∀ a, ‖t a‖ ≤ ρ a) → ‖eval t p‖ ≤ M) →
    ‖p.coeff (ex n)‖ * ∏ a, ρ a ^ n a ≤ M := by
  intro N
  induction N with
  | zero =>
    intro p n ρ _ _ M h
    have h1 := h 0 (fun a => a.elim0)
    rw [p.eq_C_of_isEmpty] at h1 ⊢
    rw [eval_C] at h1
    have : ex n = 0 := Subsingleton.elim _ _
    simpa [this] using h1
  | succ N ih =>
    intro p n ρ hρ hn M h
    set f := finSuccEquiv ℂ N p with hf
    have hco : p.coeff (ex n) = (f.coeff (n 0)).coeff (ex (Fin.tail n)) := by
      have e : ex n = Finsupp.cons (n 0) (ex (Fin.tail n)) := by
        ext a
        refine Fin.cases ?_ (fun i => ?_) a
        · simp [ex]
        · simp [ex, Fin.tail]
      rw [e, hf, finSuccEquiv_coeff_coeff]
    have hstep : ∀ s : Fin N → ℂ, (∀ a, ‖s a‖ ≤ ρ a.succ) →
        ‖eval s (f.coeff (n 0))‖ ≤ M / ρ 0 ^ n 0 := by
      intro s hs
      set q := Polynomial.map (eval s) f with hq
      have hqM : ∀ y : ℂ, ‖y‖ ≤ ρ 0 → ‖q.eval y‖ ≤ M := by
        intro y hy
        rw [hq, hf, ← eval_eq_eval_mv_eval']
        refine h _ fun a => ?_
        refine Fin.cases ?_ (fun i => ?_) a
        · simpa using hy
        · simpa using hs i
      have hqc : q.coeff (n 0) = eval s (f.coeff (n 0)) := by rw [hq, Polynomial.coeff_map]
      rw [← hqc]
      rcases eq_or_ne (n 0) 0 with h0 | h0
      · rw [h0, pow_zero, div_one, Polynomial.coeff_zero_eq_eval_zero]
        exact hqM 0 (by simpa using hρ 0)
      · exact norm_coeff_le q _ _ _ (hn 0 h0) fun z hz =>
          hqM z (mem_sphere_zero_iff_norm.1 hz).le
    have h2 := ih (f.coeff (n 0)) (Fin.tail n) (fun a => ρ a.succ) (fun a => hρ _)
      (fun a ha => hn _ ha) _ hstep
    have hpos : 0 < ρ 0 ^ n 0 := by
      rcases eq_or_ne (n 0) 0 with h0 | h0
      · simp [h0]
      · exact pow_pos (hn 0 h0) _
    rw [le_div_iff₀ hpos] at h2
    rw [hco, Fin.prod_univ_succ]
    refine le_trans (le_of_eq ?_) h2
    simp only [Fin.tail]
    ring

/-- The weight of a site of exponent `m`. -/
def beta (ρ : ℝ) (m : ℕ) : ℝ := Real.sqrt m.factorial * ρ ^ m

lemma beta_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) : 0 ≤ beta ρ m := by unfold beta; positivity

lemma beta_zero (ρ : ℝ) : beta ρ 0 = 1 := by simp [beta]

lemma beta_succ (ρ : ℝ) (m : ℕ) : beta ρ (m + 1) = Real.sqrt (m + 1) * ρ * beta ρ m := by
  unfold beta
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), pow_succ]
  push_cast
  ring

/-- The single site estimate. -/
lemma site_bound {δ ρ : ℝ} (hδ : 0 < δ) (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (k : ℕ) :
    (k.factorial : ℝ) * Real.sqrt (Real.exp 1) ^ k ≤ beta ρ k * Real.sqrt (k / δ) ^ k := by
  have h1 : Real.sqrt k.factorial ≤ Real.sqrt k ^ k := by
    have h : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have e : Real.sqrt ((k : ℝ) ^ k) = Real.sqrt k ^ k := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact e ▸ Real.sqrt_le_sqrt h
  have h2 : Real.sqrt (Real.exp 1) ≤ ρ * Real.sqrt (1 / δ) := by
    have h3 : Real.sqrt (Real.exp 1 * δ) * Real.sqrt (1 / δ) = Real.sqrt (Real.exp 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    exact h3 ▸ mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  have h4 : Real.sqrt (k / δ) = Real.sqrt k * Real.sqrt (1 / δ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_one_div]
  have hf : (k.factorial : ℝ) = Real.sqrt k.factorial * Real.sqrt k.factorial :=
    (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have hρ0 : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hρ
  calc (k.factorial : ℝ) * Real.sqrt (Real.exp 1) ^ k
      ≤ (Real.sqrt k.factorial * Real.sqrt k ^ k) * (ρ * Real.sqrt (1 / δ)) ^ k := by
        refine mul_le_mul ?_ (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 k) (by positivity)
          (by positivity)
        conv_lhs => rw [hf]
        exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = beta ρ k * Real.sqrt (k / δ) ^ k := by
        rw [h4, beta, mul_pow, mul_pow]; ring

/-- Gaussian domination: the moments are controlled by the operator norm. -/
lemma haf_bound {W : Fin N → Fin N → ℂ} {δ ρ : ℝ} (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (n : Fin N → ℕ) :
    ‖haf W n‖ ≤ ∏ a, beta ρ (n a) := by
  have hρ0 : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hρ
  unfold haf
  split_ifs with hpar
  swap
  · rw [norm_zero]; exact prod_nonneg fun a _ => beta_nonneg hρ0 _
  set r := sz n / 2 with hr
  have hsz : sz n = 2 * r := by omega
  set s : Fin N → ℝ := fun a => Real.sqrt (n a / δ) with hs
  have hs0 : ∀ a, 0 ≤ s a := fun a => Real.sqrt_nonneg _
  have hspos : ∀ a, n a ≠ 0 → 0 < s a := fun a ha => by
    have : (0 : ℝ) < n a := by exact_mod_cast Nat.pos_of_ne_zero ha
    exact Real.sqrt_pos.2 (by positivity)
  have hM : ∀ t : Fin N → ℂ, (∀ a, ‖t a‖ ≤ s a) → ‖eval t (Qf W ^ r)‖ ≤ (r : ℝ) ^ r := by
    intro t ht
    rw [map_pow, norm_pow, eval_Qf]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ r
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    refine (hW t).trans ?_
    have h1 : ∑ a, ‖t a‖ ^ 2 ≤ ∑ a, (n a : ℝ) / δ := sum_le_sum fun a _ => by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (ht a) 2
      rwa [hs, Real.sq_sqrt (by positivity)] at h2
    refine (mul_le_mul_of_nonneg_left h1 hδ.le).trans_eq ?_
    have h3 : ∑ a, (n a : ℝ) = 2 * r := by exact_mod_cast hsz
    rw [← sum_div, h3]
    field_simp
  have h1 := coeff_bound (Qf W ^ r) n s hs0 hspos _ hM
  have hP : 0 < ∏ a, s a ^ n a := prod_pos fun a _ => by
    rcases eq_or_ne (n a) 0 with h0 | h0
    · simp [h0]
    · exact pow_pos (hspos a h0) _
  have hrf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have h2 : (r : ℝ) ^ r / r.factorial ≤ ∏ a, Real.sqrt (Real.exp 1) ^ n a := by
    refine (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) r).trans_eq ?_
    have e1' : Real.sqrt (Real.exp 1) ^ 2 = Real.exp 1 := Real.sq_sqrt (Real.exp_nonneg _)
    rw [prod_pow_eq_pow_sum]
    change _ = Real.sqrt (Real.exp 1) ^ sz n
    rw [hsz, pow_mul, e1', ← Real.exp_nat_mul, mul_one]
  have h3 : (∏ a, ((n a).factorial : ℝ)) * ∏ a, Real.sqrt (Real.exp 1) ^ n a ≤
      (∏ a, beta ρ (n a)) * ∏ a, s a ^ n a := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun a _ => by positivity) fun a _ => site_bound hδ hρ (n a)
  have hn : ‖fct n‖ = ∏ a, ((n a).factorial : ℝ) := by
    simp [fct, norm_prod]
  rw [norm_div, norm_mul, hn, Complex.norm_natCast, div_le_iff₀ hrf]
  refine le_of_mul_le_mul_right ?_ hP
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [div_le_iff₀ hrf] at h2
  calc (∏ a, ((n a).factorial : ℝ)) * (r : ℝ) ^ r
      ≤ (∏ a, ((n a).factorial : ℝ)) * ((∏ a, Real.sqrt (Real.exp 1) ^ n a) * r.factorial) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((∏ a, ((n a).factorial : ℝ)) * ∏ a, Real.sqrt (Real.exp 1) ^ n a) * r.factorial := by
        ring
    _ ≤ ((∏ a, beta ρ (n a)) * ∏ a, s a ^ n a) * r.factorial :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (∏ a, beta ρ (n a)) * r.factorial * ∏ a, s a ^ n a := by ring

/-! ## The derivative in the covariance -/

lemma hasDerivAt_coeff_pow (A B : MvPolynomial (Fin N) ℂ) (s : ℝ) (r : ℕ) (m : Fin N →₀ ℕ) :
    HasDerivAt (fun s : ℝ => ((A + C (s : ℂ) * B) ^ r).coeff m)
      ((r : ℂ) * (B * (A + C (s : ℂ) * B) ^ (r - 1)).coeff m) s := by
  have hlin : ∀ m : Fin N →₀ ℕ,
      HasDerivAt (fun s : ℝ => (A + C (s : ℂ) * B).coeff m) (B.coeff m) s := by
    intro m
    have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (B.coeff m)).const_add (A.coeff m)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
    simpa [coeff_C_mul] using h
  induction r generalizing m with
  | zero => simpa using hasDerivAt_const s ((1 : MvPolynomial (Fin N) ℂ).coeff m)
  | succ r ih =>
    set P := A + C (s : ℂ) * B with hP
    have h : HasDerivAt (fun s : ℝ => ∑ x ∈ antidiagonal m,
          ((A + C (s : ℂ) * B) ^ r).coeff x.1 * (A + C (s : ℂ) * B).coeff x.2)
        (∑ x ∈ antidiagonal m, ((r : ℂ) * (B * P ^ (r - 1)).coeff x.1 * P.coeff x.2 +
          (P ^ r).coeff x.1 * B.coeff x.2)) s :=
      HasDerivAt.fun_sum fun x _ => (ih x.1).mul (hlin x.2)
    have ef : (fun s : ℝ => ((A + C (s : ℂ) * B) ^ (r + 1)).coeff m) =
        fun s : ℝ => ∑ x ∈ antidiagonal m,
          ((A + C (s : ℂ) * B) ^ r).coeff x.1 * (A + C (s : ℂ) * B).coeff x.2 := by
      funext u; rw [pow_succ, coeff_mul]
    rw [ef]
    refine h.congr_deriv ?_
    rw [sum_add_distrib]
    have e1' : ∑ x ∈ antidiagonal m, (r : ℂ) * (B * P ^ (r - 1)).coeff x.1 * P.coeff x.2 =
        r * (B * P ^ (r - 1) * P).coeff m := by
      rw [coeff_mul, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [e1', ← coeff_mul, Nat.add_sub_cancel]
    have e2 : (r : ℂ) * (B * P ^ (r - 1) * P).coeff m = r * (B * P ^ r).coeff m := by
      rcases r with _ | k
      · simp
      · rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
    rw [e2, mul_comm (P ^ r) B]
    push_cast
    ring

/-- Multiply by `s` the couplings between `T` and its complement. -/
def Ws (W : Fin N → Fin N → ℂ) (T : Finset (Fin N)) (s : ℝ) : Fin N → Fin N → ℂ :=
  fun a b => (if (a ∈ T ↔ b ∈ T) then 1 else (s : ℂ)) * W a b

/-- The couplings between `T` and its complement. -/
def Wx (W : Fin N → Fin N → ℂ) (T : Finset (Fin N)) : Fin N → Fin N → ℂ :=
  fun a b => if (a ∈ T ↔ b ∈ T) then 0 else W a b

lemma Ws_symm {W : Fin N → Fin N → ℂ} (hW : ∀ a b, W a b = W b a) (T : Finset (Fin N)) (s : ℝ) :
    ∀ a b, Ws W T s a b = Ws W T s b a := fun a b => by
  unfold Ws; rw [hW a b]; simp only [Iff.comm]

lemma Ws_one (W : Fin N → Fin N → ℂ) (T : Finset (Fin N)) : Ws W T 1 = W := by
  funext a b; simp [Ws]

lemma Qf_Ws (W : Fin N → Fin N → ℂ) (T : Finset (Fin N)) (s : ℝ) :
    Qf (Ws W T s) = Qf (Ws W T 0) + C (s : ℂ) * Qf (Wx W T) := by
  unfold Qf
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have e : Ws W T s a b / 2 = Ws W T 0 a b / 2 + s * (Wx W T a b / 2) := by
    unfold Ws Wx; split_ifs <;> push_cast <;> ring
  rw [e, map_add, map_mul]
  ring

lemma Qf_Wx (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) (T : Finset (Fin N)) :
    Qf (Wx W T) = ∑ c ∈ Tᶜ, ∑ d ∈ T, C (W c d) * (X c * X d) := by
  have h : ∀ a b : Fin N, C (Wx W T a b / 2) * (X a * X b) =
      (if a ∈ Tᶜ then (if b ∈ T then C (W a b / 2) * (X a * X b) else 0) else 0) +
      (if a ∈ T then (if b ∈ Tᶜ then C (W a b / 2) * (X a * X b) else 0) else 0) := by
    intro a b
    unfold Wx
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [ha, hb, mem_compl]
  unfold Qf
  simp only [h, sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  rw [sum_comm (s := T), ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  have e : C (W c d / 2) + C (W c d / 2) = (C (W c d) : MvPolynomial (Fin N) ℂ) := by
    rw [← map_add, add_halves]
  rw [hW d c, mul_comm (X d), ← add_mul, e]

lemma coeff_XX (p : MvPolynomial (Fin N) ℂ) {c d : Fin N} (hcd : c ≠ d) (n : Fin N → ℕ) :
    (X c * X d * p).coeff (ex n) =
      if n c = 0 ∨ n d = 0 then 0 else p.coeff (ex (n - e1 c - e1 d)) := by
  rw [mul_assoc, coeff_X_mul_ex]
  by_cases hc : n c = 0
  · simp [hc]
  · have : (n - e1 c) d = n d := by simp [e1, Pi.single_eq_of_ne hcd.symm]
    rw [if_neg hc, coeff_X_mul_ex, this]
    simp [hc]

/-- The derivative of a moment in the coupling parameter. -/
lemma hasDerivAt_haf {W : Fin N → Fin N → ℂ} (hW : ∀ a b, W a b = W b a) (T : Finset (Fin N))
    (n : Fin N → ℕ) (s : ℝ) :
    HasDerivAt (fun s => haf (Ws W T s) n)
      (∑ c ∈ Tᶜ, ∑ d ∈ T, W c d * n c * n d * haf (Ws W T s) (n - e1 c - e1 d)) s := by
  have hne : ∀ c ∈ Tᶜ, ∀ d ∈ T, c ≠ d := fun c hc d hd e => mem_compl.1 hc (e ▸ hd)
  have hsz : ∀ c ∈ Tᶜ, ∀ d ∈ T, n c ≠ 0 → n d ≠ 0 → sz (n - e1 c - e1 d) + 2 = sz n := by
    intro c hc d hd h1 h2
    have h3 : (n - e1 c) d ≠ 0 := by
      simpa [e1, Pi.single_eq_of_ne (hne c hc d hd).symm] using h2
    have := sz_sub_e1 h3
    have := sz_sub_e1 h1
    omega
  have hz : ∀ c ∈ Tᶜ, ∀ d ∈ T, (n c = 0 ∨ n d = 0) →
      W c d * n c * n d * haf (Ws W T s) (n - e1 c - e1 d) = 0 := by
    rintro c - d - (h | h) <;> simp [h]
  by_cases hpar : sz n % 2 = 0
  swap
  · have e : (fun s => haf (Ws W T s) n) = fun _ => 0 := by
      funext u; rw [haf, if_neg hpar]
    rw [e]
    refine (hasDerivAt_const s (0 : ℂ)).congr_deriv (Eq.symm ?_)
    refine sum_eq_zero fun c hc => sum_eq_zero fun d hd => ?_
    by_cases h : n c = 0 ∨ n d = 0
    · exact hz c hc d hd h
    · rw [not_or] at h
      have := hsz c hc d hd h.1 h.2
      rw [haf, if_neg (by omega), mul_zero]
  · set r := sz n / 2 with hr
    have e : (fun s => haf (Ws W T s) n) = fun s : ℝ =>
        fct n / (r.factorial : ℂ) * ((Qf (Ws W T 0) + C (s : ℂ) * Qf (Wx W T)) ^ r).coeff (ex n) := by
      funext u
      rw [haf, if_pos hpar, ← Qf_Ws, ← hr]
      ring
    rw [e]
    refine ((hasDerivAt_coeff_pow _ _ s r (ex n)).const_mul _).congr_deriv ?_
    rw [← Qf_Ws, Qf_Wx W hW, sum_mul, coeff_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [sum_mul, coeff_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [mul_assoc (C (W c d)), coeff_C_mul, coeff_XX _ (hne c hc d hd)]
    by_cases h : n c = 0 ∨ n d = 0
    · rw [if_pos h, hz c hc d hd h]; ring
    rw [if_neg h]
    rw [not_or] at h
    have h2 := hsz c hc d hd h.1 h.2
    have h3 : (n - e1 c) d ≠ 0 := by
      simpa [e1, Pi.single_eq_of_ne (hne c hc d hd).symm] using h.2
    have h4 : sz (n - e1 c - e1 d) / 2 = r - 1 := by omega
    have h5 : sz (n - e1 c - e1 d) % 2 = 0 := by omega
    have h6 : (n - e1 c) d = n d := by simp [e1, Pi.single_eq_of_ne (hne c hc d hd).symm]
    have h7 : r = (r - 1) + 1 := by omega
    have h8 : fct n = fct (n - e1 c - e1 d) * n d * n c := by
      rw [fct_eq_sub h.1, fct_eq_sub h3, h6]
    have h9 : (r.factorial : ℂ) = ((r - 1 : ℕ) + 1) * ((r - 1).factorial : ℂ) := by
      conv_lhs => rw [h7]
      rw [Nat.factorial_succ]; push_cast; ring
    have h10 : (r : ℂ) = ((r - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast h7
    rw [haf, if_pos h5, h4, h8, h9, h10]
    have : ((r - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (r - 1).factorial_ne_zero
    have : (((r - 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (r - 1).succ_ne_zero
    field_simp

end

end OneFactorizations.ClusterExpansion
