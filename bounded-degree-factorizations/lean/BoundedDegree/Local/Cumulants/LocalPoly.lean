module

public import BoundedDegree.Local.Cumulants.Values

@[expose] public section

/-!
# The local polynomial `S` on a disk, its derivatives, and the moments at `0`
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

variable {N j a n r v Δ L : ℕ} {G : SimpleGraph (Fin N)} {K R : ℝ}

/-- The standing assumptions. -/
structure Ctx (Δ N j a : ℕ) (G : SimpleGraph (Fin N)) (K R : ℝ) : Prop where
  hG : IsRegular G j
  ha1 : 1 ≤ a
  haΔ : a ≤ Δ
  hj : 4 * Δ ≤ j
  hjN : j ≤ N - 1
  hK : 1 ≤ K
  hR : 0 < R
  mom : ∀ x : ℂ, ‖x‖ ≤ R → ‖psi j a x - 1‖ ≤ 1 / 2 ∧ psi j a x ≠ 0
    ∧ ∀ q, ‖mu j a x q‖ ≤ K * (4 * (Δ : ℝ) + 1) ^ q

namespace Ctx

variable (h : Ctx Δ N j a G K R)
include h

lemma j4 : 4 ≤ j := by have := h.ha1; have := h.haΔ; have := h.hj; omega
lemma N5 : 5 ≤ N := by have := h.j4; have := h.hjN; omega
lemma hjN' : j ≤ N := by have := h.hjN; omega
lemma two_a : 2 * a < j := by have := h.ha1; have := h.haΔ; have := h.hj; omega
lemma jpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by have := h.j4; omega)
lemma Npos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := h.N5; omega)
lemma jleN : (j : ℝ) ≤ N := by exact_mod_cast h.hjN'
lemma p_lt : (a : ℝ) / j < 1 / 2 := by
  rw [div_lt_iff₀ h.jpos]
  have : ((2 * a : ℕ) : ℝ) < j := by exact_mod_cast h.two_a
  push_cast at this
  linarith
lemma zero_mem : ‖(0 : ℂ)‖ ≤ R := by simpa using h.hR.le
lemma psi0_ne : psi j a 0 ≠ 0 := (h.mom 0 h.zero_mem).2.1

end Ctx

/-! ## Moments at `0` -/

lemma mom_zero' (ha1 : 1 ≤ a) (ha : 2 * a < j) : mom j a 0 = 1 := by
  rw [mom_falling ha1 ha (Nat.zero_le _)]
  simp

lemma momx_at_zero (q : ℕ) : momx j a q 0 = mom j a q := by
  simp [momx, mom]

lemma psi_zero (ha1 : 1 ≤ a) (ha : 2 * a < j) : psi j a 0 = 1 := by
  rw [← momx_zero, momx_at_zero, mom_zero' ha1 ha]

lemma mu_at_zero (ha1 : 1 ≤ a) (ha : 2 * a < j) (q : ℕ) : mu j a 0 q = mom j a q := by
  unfold mu
  rw [momx_at_zero, psi_zero ha1 ha, div_one]

/-- The real moments. -/
def m2 (j : ℕ) : ℝ := -(j : ℝ) / (j - 1)

def m3 (j a : ℕ) : ℝ := Real.sqrt (j * (a / j) * (1 - a / j))
  * (2 * ((j : ℝ) - 2 * a) * j / ((j - 1) * (j - 2) * a * (1 - a / j)))

def m4 (j a : ℕ) : ℝ := (3 * (j : ℝ) ^ 4 - 6 * (j : ℝ) ^ 4 / (a * (1 - a / j)) + 18 * (j : ℝ) ^ 3)
  / (j * (j - 1) * (j - 2) * (j - 3))

lemma Ctx.mu1 (h : Ctx Δ N j a G K R) : mu j a 0 1 = 0 := by
  rw [mu_at_zero h.ha1 h.two_a, mom_one h.ha1 h.two_a]

lemma Ctx.mu2 (h : Ctx Δ N j a G K R) : mu j a 0 2 = (m2 j : ℂ) := by
  rw [mu_at_zero h.ha1 h.two_a, mom_two h.ha1 h.two_a, m2]
  push_cast; ring

lemma Ctx.mu3 (h : Ctx Δ N j a G K R) : mu j a 0 3 = (m3 j a : ℂ) := by
  rw [mu_at_zero h.ha1 h.two_a, mom_three h.ha1 h.two_a (by have := h.j4; omega), m3]
  push_cast; ring

lemma Ctx.mu4 (h : Ctx Δ N j a G K R) : mu j a 0 4 = (m4 j a : ℂ) := by
  rw [mu_at_zero h.ha1 h.two_a, mom_four h.ha1 h.two_a h.j4, m4]
  push_cast; ring

/-- The moment estimates, with constants depending only on `Δ`. -/
lemma moment_est (Δ : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ j a : ℕ, 1 ≤ a → a ≤ Δ → 4 * Δ ≤ j →
    |m2 j + 1| ≤ C / j ∧ |m3 j a - 2 / Real.sqrt a| ≤ C / j ∧ |m4 j a - (3 - 6 / a)| ≤ C / j := by
  refine ⟨2000 + 200 * Δ, by have := Nat.cast_nonneg (α := ℝ) Δ; linarith, fun j a ha1 haΔ hj => ?_⟩
  have hΔ : (1 : ℝ) ≤ Δ := by exact_mod_cast (show 1 ≤ Δ by omega)
  have hA1 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hAΔ : (a : ℝ) ≤ Δ := by exact_mod_cast haΔ
  have hJ4 : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have hJΔ : 4 * (Δ : ℝ) ≤ j := by exact_mod_cast hj
  set J : ℝ := (j : ℝ) with hJ
  set A : ℝ := (a : ℝ) with hA
  have hJ0 : 0 < J := by linarith
  have hA0 : 0 < A := by linarith
  set p : ℝ := A / J with hp
  have hp0 : 0 ≤ p := by positivity
  have hp4 : p ≤ 1 / 4 := by
    rw [hp, div_le_iff₀ hJ0]; linarith
  have hpΔ : p ≤ Δ / J := div_le_div_of_nonneg_right hAΔ hJ0.le
  have h1 : 0 < J - 1 := by linarith
  have h2 : 0 < J - 2 := by linarith
  have h3 : 0 < J - 3 := by linarith
  have hq : 0 < 1 - p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have e : m2 j + 1 = -(1 / (J - 1)) := by
      unfold m2
      rw [← hJ]; field_simp; ring
    rw [e, abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ h1 hJ0]
    nlinarith
  · -- the third moment
    set R' : ℝ := (J - 2 * A) * J / ((J - 1) * (J - 2)) with hR'
    set t : ℝ := 1 / Real.sqrt (1 - p) with ht
    have hs0 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.2 hq
    have ht1 : 1 ≤ t := by
      rw [ht, le_div_iff₀ hs0, one_mul]
      exact Real.sqrt_le_one.2 (by linarith)
    have ht2 : t ≤ 1 + p := by
      rw [ht, div_le_iff₀ hs0]
      have h4 : 1 ≤ ((1 + p) * Real.sqrt (1 - p)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hq.le]
        nlinarith [mul_nonneg hp0 (show (0 : ℝ) ≤ 1 - p - p ^ 2 by nlinarith)]
      exact (one_le_sq_iff₀ (by positivity)).1 h4
    have hRb : |R' - 1| ≤ (8 + 6 * Δ) / J := by
      have e : R' - 1 = (3 * J - 2 * A * J - 2) / ((J - 1) * (J - 2)) := by
        rw [hR']; field_simp; ring
      have hden : 3 * J ^ 2 / 8 ≤ (J - 1) * (J - 2) := by nlinarith
      have hnum : |3 * J - 2 * A * J - 2| ≤ (3 + 2 * Δ) * J := by
        rw [abs_le]; constructor <;> nlinarith
      rw [e, abs_div, abs_of_pos (mul_pos h1 h2), div_le_div_iff₀ (mul_pos h1 h2) hJ0]
      calc |3 * J - 2 * A * J - 2| * J ≤ (3 + 2 * Δ) * J * J := by
            exact mul_le_mul_of_nonneg_right hnum hJ0.le
        _ ≤ (8 + 6 * Δ) * (3 * J ^ 2 / 8) := by nlinarith [sq_nonneg J]
        _ ≤ (8 + 6 * Δ) * ((J - 1) * (J - 2)) := mul_le_mul_of_nonneg_left hden (by positivity)
    have e : m3 j a = 2 / Real.sqrt A * (t * R') := by
      unfold m3
      rw [← hJ, ← hA]
      have e1 : J * (A / J) * (1 - A / J) = A * (1 - p) := by rw [hp]; field_simp
      rw [e1, Real.sqrt_mul hA0.le]
      have e2 : 1 - A / J = Real.sqrt (1 - p) ^ 2 := by rw [Real.sq_sqrt hq.le]
      have e3 : A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA0.le).symm
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
      rw [e2, ht, hR']
      generalize Real.sqrt (1 - p) = w at hs0 ⊢
      generalize hz : Real.sqrt A = z at hsA e3 ⊢
      rw [e3]
      field_simp
      rw [Real.sqrt_sq hs0.le]
    have hsA : 1 ≤ Real.sqrt A := Real.one_le_sqrt.2 hA1
    have h2A : |2 / Real.sqrt A| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self (by norm_num) hsA
    have htR : |t * R' - 1| ≤ (2 * (8 + 6 * Δ) + Δ) / J := by
      have e4 : t * R' - 1 = t * (R' - 1) + (t - 1) := by ring
      have htb : |t| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      rw [e4, add_div, mul_div_assoc]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul htb hRb (abs_nonneg _) (by norm_num)
      · rw [abs_of_nonneg (by linarith)]; linarith
    have e5 : m3 j a - 2 / Real.sqrt A = 2 / Real.sqrt A * (t * R' - 1) := by rw [e]; ring
    rw [e5, abs_mul]
    refine (mul_le_mul h2A htR (abs_nonneg _) (by norm_num)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hJ0.le
  · -- the fourth moment
    set X : ℝ := 3 - 6 / (A * (1 - p)) + 18 / J with hX
    set Q : ℝ := J ^ 4 / (J * (J - 1) * (J - 2) * (J - 3)) with hQ
    have e : m4 j a = X * Q := by
      unfold m4
      rw [← hJ, ← hA, ← hp, hX, hQ]
      field_simp
    have hpq : p / (1 - p) ≤ 2 * Δ / J := by
      rw [div_le_iff₀ hq]
      have : Δ / J ≤ 2 * Δ / J * (1 - p) := by
        have : 2 * Δ / J * (1 - p) = Δ / J * (2 - 2 * p) := by ring
        rw [this]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      exact hpΔ.trans this
    have e2 : X - (3 - 6 / A) = -(6 / A) * (p / (1 - p)) + 18 / J := by
      rw [hX]; field_simp; ring
    have h6A : 6 / A ≤ 6 := div_le_self (by norm_num) hA1
    have hX1 : |X - (3 - 6 / A)| ≤ (12 * Δ + 18) / J := by
      rw [e2, add_div]
      refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg (by positivity))))
      rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg hp0 hq.le))]
      refine (mul_le_mul h6A hpq (div_nonneg hp0 hq.le) (by norm_num)).trans (le_of_eq (by ring))
    have hXb : |X| ≤ 30 := by
      have a1 : |3 - 6 / A| ≤ 3 := by
        have : 0 ≤ 6 / A := by positivity
        rw [abs_le]; constructor <;> linarith
      have a2 : (12 * (Δ : ℝ) + 18) / J ≤ 3 + 18 / 4 := by
        rw [add_div]
        refine add_le_add ?_ (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hJ4)
        rw [div_le_iff₀ hJ0]; linarith
      have a3 := abs_sub_abs_le_abs_sub X (3 - 6 / A)
      linarith
    have hQ1 : |Q - 1| ≤ 64 / J := by
      have e3 : Q - 1 = (6 * J ^ 2 - 11 * J + 6) / ((J - 1) * (J - 2) * (J - 3)) := by
        rw [hQ]; field_simp; ring
      have d0 : 0 < (J - 1) * (J - 2) * (J - 3) := mul_pos (mul_pos h1 h2) h3
      have d1 : 3 * J ^ 3 / 32 ≤ (J - 1) * (J - 2) * (J - 3) := by
        have x1 : 3 * J / 4 ≤ J - 1 := by linarith
        have x2 : J / 2 ≤ J - 2 := by linarith
        have x3 : J / 4 ≤ J - 3 := by linarith
        have := mul_le_mul (mul_le_mul x1 x2 (by positivity) h1.le) x3 (by positivity)
          (mul_nonneg h1.le h2.le)
        refine le_trans (le_of_eq (by ring)) this
      have n0 : 0 ≤ 6 * J ^ 2 - 11 * J + 6 := by nlinarith
      rw [e3, abs_of_nonneg (div_nonneg n0 d0.le), div_le_div_iff₀ d0 hJ0]
      nlinarith [pow_pos hJ0 3]
    have e4 : m4 j a - (3 - 6 / A) = X * (Q - 1) + (X - (3 - 6 / A)) := by rw [e]; ring
    rw [e4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul hXb hQ1 (abs_nonneg _) (by norm_num)) hX1).trans ?_
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hJ0.le

/-! ## The local polynomial and its derivatives -/

/-- Derivatives of `log ψ`. -/
def Lg (j a r : ℕ) (x : ℂ) : ℂ :=
  match r with
  | 0 => log (psi j a x)
  | 1 => mu j a x 1
  | 2 => mu j a x 2 - mu j a x 1 ^ 2
  | 3 => mu j a x 3 - 3 * mu j a x 1 * mu j a x 2 + 2 * mu j a x 1 ^ 3
  | _ => mu j a x 4 - 4 * mu j a x 1 * mu j a x 3 - 3 * mu j a x 2 ^ 2
      + 12 * mu j a x 1 ^ 2 * mu j a x 2 - 6 * mu j a x 1 ^ 4

lemma hasDerivAt_mu' (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : psi j a x ≠ 0) (q : ℕ) :
    HasDerivAt (fun y => mu j a y q) (mu j a x (q + 1) - mu j a x q * mu j a x 1) x := by
  have h0 : HasDerivAt (psi j a) (momx j a 1 x) x := by
    have e : momx j a 0 = psi j a := funext fun y => momx_zero j a y
    have := hasDerivAt_momx hp2 0 x
    rwa [e] at this
  have h := (hasDerivAt_momx hp2 q x).div h0 hψ
  refine h.congr_deriv ?_
  unfold mu
  field_simp

lemma hasDerivAt_Lg (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : ‖psi j a x - 1‖ ≤ 1 / 2)
    (hψ0 : psi j a x ≠ 0) (hr : r ≤ 3) : HasDerivAt (Lg j a r) (Lg j a (r + 1) x) x := by
  have d := fun q => hasDerivAt_mu' hp2 hψ0 q
  interval_cases r
  · have h0 : HasDerivAt (psi j a) (momx j a 1 x) x := by
      have e : momx j a 0 = psi j a := funext fun y => momx_zero j a y
      have := hasDerivAt_momx hp2 0 x
      rwa [e] at this
    have hs : psi j a x ∈ slitPlane := by
      refine mem_slitPlane_iff.2 (Or.inl ?_)
      have h1 := (abs_re_le_norm (psi j a x - 1)).trans hψ
      rw [sub_re, one_re, abs_le] at h1
      linarith [h1.1]
    exact h0.clog hs
  · exact (d 1).congr_deriv (by simp only [Lg]; ring)
  · exact ((d 2).sub ((d 1).pow 2)).congr_deriv (by simp only [Lg]; push_cast; ring)
  · exact (((d 3).sub (((d 1).const_mul 3).mul (d 2))).add (((d 1).pow 3).const_mul 2)).congr_deriv
      (by simp only [Lg]; push_cast; ring)

/-- The single term: the shapes with `n` links, `v` vertices and `r` marks. -/
def Ev (G : SimpleGraph (Fin N)) (j a n r v : ℕ) (x : ℂ) : ℂ :=
  Tv j a N n r v x (fun τ s => (NT G j n v τ s : ℂ))

/-- The `r`-th derivative of the local polynomial. -/
def Sr (L : ℕ) (G : SimpleGraph (Fin N)) (j a r : ℕ) (x : ℂ) : ℂ :=
  N * Lg j a r x + ∑ k ∈ range L, ((k + 1).factorial : ℂ)⁻¹
    * ∑ v ∈ range (2 * (k + 1) + 1), Ev G j a (k + 1) r v x

lemma Strunc_eq_Sr (h : Ctx Δ N j a G K R) {x : ℂ} (hx : ‖x‖ ≤ R) :
    Strunc L G j a x = Sr L G j a 0 x := by
  have hψ := (h.mom x hx).2.1
  rw [Strunc_eq G L h.p_lt hψ]
  unfold Sr Lg
  refine congrArg _ (sum_congr rfl fun k _ => ?_)
  rw [Kcoef_eq (G := G) (j := j) (a := a) (show 0 < N by have := h.N5; omega)
    (show 0 < j by have := h.j4; omega) hψ, div_eq_inv_mul]
  unfold shapeSum Ev
  refine congrArg _ (sum_congr rfl fun v _ => ?_)
  rw [Tv_zero hψ]
  rfl

lemma hasDerivAt_Sr (h : Ctx Δ N j a G K R) {x : ℂ} (hx : ‖x‖ ≤ R) (hr : r ≤ 3) :
    HasDerivAt (Sr L G j a r) (Sr L G j a (r + 1) x) x := by
  obtain ⟨h1, hψ, _⟩ := h.mom x hx
  unfold Sr
  refine ((hasDerivAt_Lg h.p_lt h1 hψ hr).const_mul _).add
    (HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun v _ => ?_))
  exact hasDerivAt_Tv h.p_lt hψ (Nat.succ_pos k) _

end

end BoundedDegree.Local
