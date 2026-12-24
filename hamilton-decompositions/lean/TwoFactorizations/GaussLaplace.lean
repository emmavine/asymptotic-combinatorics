module

public import TwoFactorizations.GaussForm

/-!
# Laplace method for `Ik`, with explicit errors

The integrand is the one of the library `OneFactorizations` for matrices of size `2k`, restricted to the doubled matrices `x ⊗ J₂`. The
exponent `N` is odd in the application: the integrand has no sign outside the good balls, where only its absolute value
is bounded.
-/

@[expose] public section

namespace TwoFactorizations.Gauss

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate
open scoped Nat

set_option maxRecDepth 20000

noncomputable section

variable {k N : ℕ} {a : ℝ}

/-- `exp (N F₂)`: the weight of the library at the doubled matrix. -/
def w2 (N : ℕ) (x : Mat k) : ℝ := wt N (dbl x)

lemma w2_eq (hk : 0 < k) (x : Mat k) : w2 N x =
    (per (dbl x) / (k * 2)!) ^ N * Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / k)) := by
  have kR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold w2 wt
  rw [sq_dbl, cast2]
  congr 2
  field_simp
  ring

lemma continuous_w2 : Continuous (w2 (k := k) N) := continuous_wt.comp continuous_dbl

lemma per_dbl_nonneg {x : Mat k} (hx : ∀ p, 0 ≤ x p) : 0 ≤ per (dbl x) :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hx _

lemma w2_nonneg {x : Mat k} (hx : ∀ p, 0 ≤ x p) : 0 ≤ w2 N x :=
  mul_nonneg (pow_nonneg (div_nonneg (per_dbl_nonneg hx) (Nat.cast_nonneg _)) _) (Real.exp_nonneg _)

/-! ## Signs -/

lemma per_dbl_pat (e d : Fin k → Bool) (x : Mat k) : per (dbl (sg (pat e d) * x)) = per (dbl x) := by
  have s : ∀ a b : Bool, (if (a == b) = true then (1:ℝ) else -1) =
      (if a = true then 1 else -1) * (if b = true then 1 else -1) := by
    intro a b; cases a <;> cases b <;> norm_num
  have one : ∀ b : Fin k → Bool, (∏ i, if b i = true then (1:ℝ) else -1) ^ 2 = 1 := by
    intro b
    rw [← prod_pow]
    exact prod_eq_one fun i _ => by split_ifs <;> norm_num
  unfold per
  refine sum_congr rfl fun σ _ => ?_
  have h : tp (dbl (sg (pat e d) * x)) σ =
      (∏ r : Fin (k * 2), if e (hb r) = true then (1:ℝ) else -1) *
        (∏ r : Fin (k * 2), if d (hb r) = true then (1:ℝ) else -1) * tp (dbl x) σ := by
    unfold tp
    rw [← Equiv.prod_comp σ (fun r => if d (hb r) = true then (1:ℝ) else -1), ← prod_mul_distrib,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← s]
    rfl
  rw [h, prod_hb fun i => if e i = true then (1:ℝ) else -1, prod_hb fun i => if d i = true then (1:ℝ) else -1,
    one, one, one_mul, one_mul]

/-- On a good box, `w2` only depends on the absolute values. -/
lemma setIntegral_good2 {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : 0 ≤ ρ) (e d : Fin k → Bool) :
    ∫ x in box ρ (pat e d), w2 N x = ∫ x in box1 k ρ, w2 N x := by
  rw [← setIntegral_box hρ1 hρ (pat e d) (w2 N)]
  refine setIntegral_congr_fun (measurableSet_box _ _) fun x hx => ?_
  have h1 : sg (pat e d) * x ∈ box1 k ρ := by
    have := sq_flip (pat e d) (sg (pat e d) * x)
    have e1 : sg (pat e d) * (sg (pat e d) * x) = x := (flipE (pat e d)).left_inv x
    rw [e1] at this
    change sq (sg (pat e d) * x - 1) < ρ ^ 2
    rw [← this]; exact hx
  have e2 : (fun p => |x p|) = sg (pat e d) * x := by
    funext p
    have := pos_of_box1 hρ1 hρ h1 p
    rw [← abs_of_pos this, Pi.mul_apply, abs_mul, abs_sg, one_mul]
  change w2 N x = w2 N (fun p => |x p|)
  unfold w2 wt
  rw [sq_dbl, sq_dbl, sq_abs', e2, per_dbl_pat]

/-- The pattern of a doubled matrix in a good box is a doubled pattern. -/
lemma not_mem_box {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : 2 * ρ ≤ 1) {x : Mat k}
    (hx : ∀ e d : Fin k → Bool, x ∉ box ρ (pat e d)) (e d : Fin (k * 2) → Bool) :
    dbl x ∉ box (2 * ρ) (pat e d) := by
  intro h
  have h' : sq (dbl x - sg (pat e d)) < (2 * ρ) ^ 2 := h
  have ent : ∀ p, |dbl x p - sg (pat e d) p| < 1 := by
    intro p
    have h1 : (dbl x p - sg (pat e d) p) ^ 2 < (2 * ρ) ^ 2 :=
      lt_of_le_of_lt (single_le_sum (f := fun p => (dbl x - sg (pat e d)) p ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ p)) h'
    exact (abs_lt_of_sq_lt_sq h1 (by linarith)).trans_le hρ1
  have sgn : ∀ p, pat e d p = decide (0 < dbl x p) := by
    intro p
    have := abs_lt.1 (ent p)
    unfold sg at this
    cases hs : pat e d p <;> simp [hs] at this <;> symm <;> simp <;> linarith [this.1, this.2]
  set z : Fin k → Fin (k * 2) := fun i => finProdFinEquiv (i, 0) with hz
  have bz : ∀ i, hb (z i) = i := fun i => by simp [hb, hz]
  refine hx (fun i => e (z i)) (fun j => d (z j)) ?_
  have eq : sg (pat e d) = dbl (sg (pat (fun i => e (z i)) fun j => d (z j))) := by
    funext p
    have h1 := sgn p
    have h2 := sgn (z (hb p.1), z (hb p.2))
    have h3 : dbl x (z (hb p.1), z (hb p.2)) = dbl x p := by
      unfold dbl; rw [bz, bz]
    rw [h3, ← h1] at h2
    change (if pat e d p = true then (1:ℝ) else -1) =
      if pat e d (z (hb p.1), z (hb p.2)) = true then (1:ℝ) else -1
    rw [h2]
  rw [eq, sq_dbl_sub] at h'
  change sq (x - sg (pat (fun i => e (z i)) fun j => d (z j))) < ρ ^ 2
  linarith

/-! ## Scaling -/

lemma scale2 (hN0 : 0 < N) (hk : 0 < k) (f : Mat k → ℝ) (hf : ∀ (c : ℝ) x, f (c • x) = c ^ (k * (2 * N)) * f x) :
    ∫ x : Mat k, f x * gw x =
      Real.sqrt (2 * N / k) ^ (k * (2 * N) + k * k) * Real.exp (-((N : ℝ) * k)) *
        ∫ x : Mat k, f x * Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / k)) := by
  have h := integral_scale (N := 2 * N) (k := k) (even_two_mul N) (by omega) hk f hf
  have kR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have e1 : -(((2 * N : ℕ) : ℝ) * k / 2) = -((N : ℝ) * k) := by push_cast; ring
  have e2 : ∀ x : Mat k, -((2 * N : ℕ) : ℝ) * ((sq x - k ^ 2) / (2 * k)) = -(N : ℝ) * ((sq x - k ^ 2) / k) := by
    intro x
    push_cast
    field_simp
  have e3 : ((2 * N : ℕ) : ℝ) / k = 2 * N / k := by push_cast; ring
  rw [e1, e3] at h
  simp only [e2] at h
  exact h

lemma phi_wt (hk : 0 < k) (N : ℕ) (x : Mat k) :
    (((4 : ℝ) ^ k)⁻¹ * per (dbl x)) ^ N * Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / k)) =
      (((k * 2)! : ℝ) / 4 ^ k) ^ N * w2 N x := by
  have F0 : ((k * 2)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [w2_eq hk, ← mul_assoc, ← mul_pow]
  congr 2
  field_simp

lemma phi_hom (c : ℝ) (x : Mat k) :
    (((4 : ℝ) ^ k)⁻¹ * per (dbl (c • x))) ^ N = c ^ (k * (2 * N)) * (((4 : ℝ) ^ k)⁻¹ * per (dbl x)) ^ N := by
  rw [dbl_smul, per_smul, ← mul_assoc k 2 N, pow_mul c (k * 2) N, ← mul_pow]
  congr 1
  ring

/-- `I_k` as the integral of `w2`. -/
lemma Ik_eq2 (hN0 : 0 < N) (hk : 0 < k) :
    Real.sqrt (2 * Real.pi) ^ (k * k) * Ik N k =
      Real.sqrt (2 * N / k) ^ (k * (2 * N) + k * k) * Real.exp (-((N : ℝ) * k)) * (((k * 2)! : ℝ) / 4 ^ k) ^ N *
        ∫ x : Mat k, w2 N x := by
  rw [← integral_phi_pow, scale2 hN0 hk (fun x => (((4 : ℝ) ^ k)⁻¹ * per (dbl x)) ^ N) fun c x => phi_hom c x]
  simp only [phi_wt hk, integral_const_mul]
  ring

lemma integrable_w2 (hN0 : 0 < N) (hk : 0 < k) : Integrable (w2 (k := k) N) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have F0 : (0 : ℝ) < ((k * 2)! : ℝ) / 4 ^ k := div_pos (by exact_mod_cast Nat.factorial_pos _) (by positivity)
  set c := Real.sqrt (2 * N / k) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (div_pos (by positivity) kR)
  have c2 : c ^ 2 = 2 * N / k := Real.sq_sqrt (div_pos (by positivity) kR).le
  have h := (integrable_phi_pow (k := k) N).comp_smul c0.ne'
  refine (h.const_mul (Real.exp ((N : ℝ) * k) / ((((k * 2)! : ℝ) / 4 ^ k) ^ N * c ^ (k * (2 * N))))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  have ex : Real.exp ((N : ℝ) * k) * gw (c • x) = Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / k)) := by
    unfold gw
    rw [sq_smul, c2, ← Real.exp_add]
    congr 1
    field_simp
    ring
  dsimp only
  have P0 : (((k * 2)! : ℝ) / 4 ^ k) ^ N ≠ 0 := (pow_pos F0 _).ne'
  have C0 : c ^ (k * (2 * N)) ≠ 0 := (pow_pos c0 _).ne'
  have w := phi_wt hk N x
  rw [← ex] at w
  rw [phi_hom, ← mul_right_inj' P0, ← w]
  field_simp

/-! ## Rest of the space -/

/-- The bound by `restDom` holds for the absolute value, whatever the parity of `N`. -/
lemma abs_wt_le_restDom (hk : 3 ≤ k) (hN0 : 0 < N) {ρ : ℝ} {x : Mat k}
    (h : |per x| ≤ k ! * Real.exp ((sq x - k ^ 2) / (2 * k) - ρ ^ 2 / (256 * k)))
    (q : |per x| ≤ k ! * Real.exp (sq x / (4 * k))) : |wt N x| ≤ restDom N k ρ x := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set A := (sq x - (k : ℝ) ^ 2) / (2 * k) with hA
  set g := ρ ^ 2 / (256 * (k : ℝ)) with hg
  have h' : |per x / k !| ≤ Real.exp (A - g) := by
    rw [abs_div, abs_of_pos F0, div_le_iff₀ F0, mul_comm]; exact h
  have q' : |per x / k !| ≤ Real.exp (sq x / (4 * k)) := by
    rw [abs_div, abs_of_pos F0, div_le_iff₀ F0, mul_comm]; exact q
  have : |(per x / k !) ^ (M + 1)| ≤ Real.exp (M * (A - g)) * Real.exp (sq x / (4 * k)) := by
    rw [abs_pow, pow_succ, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h' M) q' (abs_nonneg _) (by positivity)
  unfold wt restDom
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), ← hA, ← hg]
  refine (mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  rw [hA]
  field_simp
  ring

/-- The dominating function outside the good boxes. -/
def dom2 (N k : ℕ) (ρ : ℝ) (x : Mat k) : ℝ := restDom N (k * 2) (2 * ρ) (dbl x)

lemma dom2_eq (hk : 0 < k) (ρ : ℝ) (x : Mat k) : dom2 N k ρ x =
    Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (128 * k)) + k) * Real.exp (-(1 / (2 * k)) * sq x) := by
  have kR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold dom2 restDom
  rw [sq_dbl, cast2]
  congr 2
  · field_simp
    ring
  · field_simp

lemma dom2_nonneg (ρ : ℝ) (x : Mat k) : 0 ≤ dom2 N k ρ x :=
  mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

lemma integrable_dom2 (hk : 0 < k) (ρ : ℝ) : Integrable (dom2 N k ρ) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have e : dom2 N k ρ = fun x =>
    Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (128 * k)) + k) * Real.exp (-(1 / (2 * k)) * sq x) :=
    funext fun x => dom2_eq hk ρ x
  rw [e]
  exact (integrable_exp_sq (k := k) (b := 1 / (2 * k)) (by positivity)).const_mul _

/-- The integral of the dominating function. -/
def restE (N k : ℕ) (ρ : ℝ) : ℝ :=
  Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (128 * k)) + k) * Real.sqrt (2 * Real.pi * k) ^ (k * k)

lemma integral_dom2 (hk : 0 < k) (ρ : ℝ) : ∫ x : Mat k, dom2 N k ρ x = restE N k ρ := by
  have e : dom2 N k ρ = fun x =>
    Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (128 * k)) + k) * Real.exp (-(1 / (2 * k)) * sq x) :=
    funext fun x => dom2_eq hk ρ x
  unfold restE
  rw [e, integral_const_mul, integral_exp_sq]
  congr 3
  rw [div_div_eq_mul_div, div_one]
  ring

/-- Outside the good boxes. -/
lemma abs_w2_le (hk : 3 ≤ k) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) (h : 640 * ((k * 2 : ℕ) : ℝ) ^ 3 * (2 * ρ) ≤ 1)
    {x : Mat k} (hx : ∀ e d : Fin k → Bool, x ∉ box ρ (pat e d)) : |w2 N x| ≤ dom2 N k ρ x := by
  have hk3 : 3 ≤ k * 2 := by omega
  have ρ1 : 2 * ρ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 640 * ((k * 2 : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ ((k * 2 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k * 2))
      linarith
    exact (le_mul_of_one_le_left (by positivity) h1).trans h
  refine abs_wt_le_restDom hk3 hN0 (rest_per hk3 (by positivity) h (not_mem_box hρ.le ρ1 hx)) ?_
  have q := per_le_quarter (k := k * 2) hk3 (x := fun p => |dbl x p|) (fun p => abs_nonneg _)
  rw [sq_abs'] at q
  exact (abs_per_le (dbl x)).trans q

end

end TwoFactorizations.Gauss
