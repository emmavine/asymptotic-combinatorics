module

public import CircularSchedules.Spec.Walks

/-!
# Moments of the spectral measures, and test vectors

For a symmetric 0-1 matrix with zero diagonal and row sums at most `Δ`: the closed walks of even length `L` with a repetition have
weight at most `L² Δ tr A^(L-2)`, and `tr A^L` is at least, up to a factor `1 + ρ`, the sum of the powers `L` of the values of the
quadratic form at two almost orthogonal vectors of norm at most one.
-/

@[expose] public section

namespace CircularSchedules.Spec
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral decomposition, with real numbers only. -/
structure Dec (A : Matrix V V ℝ) (l : V → ℝ) (P : V → V → ℝ) : Prop where
  pow : ∀ (a : ℕ) (u w : V), (A ^ a) u w = ∑ i, l i ^ a * (P i u * P i w)
  row : ∀ i, ∑ u, P i u ^ 2 = 1

lemma exists_dec {A : Matrix V V ℝ} (hA : A.IsHermitian) : ∃ l P, Dec A l P := by
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ) with hU
  have h1 : U * star U = 1 := Unitary.coe_mul_star_self _
  have h2 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hs : A = U * diagonal hA.eigenvalues * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hp : ∀ a : ℕ, A ^ a = U * diagonal (fun i => hA.eigenvalues i ^ a) * star U := by
    intro a
    induction a with
    | zero => simp [h1]
    | succ a ih =>
      rw [pow_succ, ih]
      nth_rewrite 2 [hs]
      calc _ = U * diagonal (fun i => hA.eigenvalues i ^ a) * (star U * U) * diagonal hA.eigenvalues * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => hA.eigenvalues i ^ a) * diagonal hA.eigenvalues) * star U := by
            rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [diagonal_mul_diagonal]; simp only [pow_succ]
  refine ⟨hA.eigenvalues, fun i u => U u i, fun a u w => ?_, fun i => ?_⟩
  · rw [hp a, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, star_apply, star_trivial]; ring
  · have := congrFun (congrFun h2 i) i
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [← this]
    exact sum_congr rfl fun u _ => by rw [star_apply, star_trivial]; ring

variable {A : Matrix V V ℝ} {l : V → ℝ} {P : V → V → ℝ}

lemma Dec.trace (h : Dec A l P) (a : ℕ) : (A ^ a).trace = ∑ i, l i ^ a := by
  unfold Matrix.trace
  simp only [Matrix.diag, h.pow]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  have : ∑ u, P i u * P i u = 1 := by rw [← h.row i]; exact sum_congr rfl fun _ _ => by ring
  rw [this, mul_one]

lemma rearr {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℕ) :
    x ^ (a + 2) * y ^ (b + 2) + x ^ (b + 2) * y ^ (a + 2) ≤ x ^ 2 * y ^ (a + b + 2) + x ^ (a + b + 2) * y ^ 2 := by
  have h : 0 ≤ (x ^ a - y ^ a) * (x ^ b - y ^ b) := by
    rcases le_total x y with q | q
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hx q _)) (sub_nonpos.2 (pow_le_pow_left₀ hx q _))
    · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hy q _)) (sub_nonneg.2 (pow_le_pow_left₀ hy q _))
  have h2 := mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y)) h
  have e : x ^ 2 * y ^ (a + b + 2) + x ^ (a + b + 2) * y ^ 2 - (x ^ (a + 2) * y ^ (b + 2) + x ^ (b + 2) * y ^ (a + 2)) =
      x ^ 2 * y ^ 2 * ((x ^ a - y ^ a) * (x ^ b - y ^ b)) := by ring
  linarith

/-- Log-convexity of the moments of a spectral measure. -/
lemma Dec.moments (h : Dec A l P) (a b : ℕ) (hb : Even (a + b)) (u : V) :
    (A ^ (a + 2)) u u * (A ^ (b + 2)) u u ≤ (A ^ 2) u u * (A ^ (a + b + 2)) u u := by
  set p : V → ℝ := fun i => P i u * P i u with hp
  have p0 : ∀ i, 0 ≤ p i := fun i => mul_self_nonneg _
  simp only [h.pow]
  have S : ∀ f g : V → ℝ, (∑ i, f i * p i) * ∑ j, g j * p j = ∑ i, ∑ j, f i * g j * (p i * p j) := fun f g => by
    rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have T : ∀ f g : V → ℝ, 2 * ((∑ i, f i * p i) * ∑ j, g j * p j) = ∑ i, ∑ j, (f i * g j + g i * f j) * (p i * p j) := fun f g => by
    have : (∑ i, f i * p i) * ∑ j, g j * p j = ∑ i, ∑ j, g i * f j * (p i * p j) := by rw [mul_comm, S]
    rw [two_mul]; nth_rewrite 2 [this]
    rw [S, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have key : 2 * ((∑ i, l i ^ (a + 2) * p i) * ∑ j, l j ^ (b + 2) * p j) ≤
      2 * ((∑ i, l i ^ 2 * p i) * ∑ j, l j ^ (a + b + 2) * p j) := by
    rw [T, T]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (p0 i) (p0 j))
    have r := rearr (abs_nonneg (l i)) (abs_nonneg (l j)) a b
    have ev : Even (a + b + 2) := hb.add even_two
    rw [ev.pow_abs, ev.pow_abs, sq_abs, sq_abs] at r
    refine le_trans (add_le_add ?_ ?_) r
    · rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
    · rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
  linarith

/-- **Closed walks with a repetition**, with the trace of order `L - 2`. -/
theorem Dec.trace_le_inj (h : Dec A l P) (h0 : ∀ u v, 0 ≤ A u v) (hd : ∀ u, A u u = 0) {Δ : ℝ} (hΔ : ∀ u, (A ^ 2) u u ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (r : ℕ) : (A ^ (2 * r + 4)).trace ≤
      ∑ w : Fin (2 * r + 4) → V, (if Function.Injective w then cyc A w else 0) + (2 * r + 4 : ℝ) ^ 2 * (Δ * (A ^ (2 * r + 2)).trace) := by
  have ev : Even (2 * r + 2) := ⟨r + 1, by ring⟩
  have diag0 : ∀ u, 0 ≤ (A ^ (2 * r + 2)) u u := fun u => by
    rw [h.pow]; exact sum_nonneg fun i _ => mul_nonneg (ev.pow_nonneg _) (mul_self_nonneg _)
  have tr0 : 0 ≤ (A ^ (2 * r + 2)).trace := sum_nonneg fun u _ => diag0 u
  have := trace_le A (m := 2 * r + 3) h0 (B := Δ * (A ^ (2 * r + 2)).trace) (fun k => ?_) (mul_nonneg hΔ0 tr0)
  · refine this.trans (le_of_eq ?_); push_cast; ring
  · unfold Matrix.trace
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    have rhs0 : 0 ≤ Δ * (A ^ (2 * r + 2)) u u := mul_nonneg hΔ0 (diag0 u)
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · rw [hk, zero_add, pow_one, hd, zero_mul]; exact rhs0
    have hk2 := k.2
    rcases Nat.lt_or_ge (2 * r + 3 - k) 2 with hk3 | hk3
    · rw [show 2 * r + 3 - (k : ℕ) = 1 by omega, pow_one, hd, mul_zero]; exact rhs0
    obtain ⟨a, ha⟩ : ∃ a, (k : ℕ) + 1 = a + 2 := ⟨k - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, 2 * r + 3 - (k : ℕ) = b + 2 := ⟨2 * r + 3 - k - 2, by omega⟩
    have hab : a + b = 2 * r := by omega
    rw [ha, hb]
    refine (h.moments a b (by rw [hab]; exact even_two_mul r) u).trans ?_
    rw [hab]
    exact mul_le_mul_of_nonneg_right (hΔ u) (diag0 u)

/-- The trace of order `L - 2` against the one of order `L`. -/
lemma Dec.trace_lower (h : Dec A l P) (r : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    (A ^ (2 * r + 2)).trace ≤ (A ^ (2 * r + 4)).trace / τ ^ 2 + Fintype.card V * τ ^ (2 * r + 2) := by
  rw [h.trace, h.trace, sum_div, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ev : Even (2 * r + 2) := ⟨r + 1, by ring⟩
  have a0 : 0 ≤ l i ^ (2 * r + 2) := ev.pow_nonneg _
  have e : l i ^ (2 * r + 4) = l i ^ (2 * r + 2) * l i ^ 2 := by ring
  rw [e]
  rcases le_total (τ ^ 2) (l i ^ 2) with q | q
  · have : l i ^ (2 * r + 2) ≤ l i ^ (2 * r + 2) * l i ^ 2 / τ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left q a0
    have : 0 ≤ τ ^ (2 * r + 2) := by positivity
    linarith
  · have h1 : l i ^ (2 * r + 2) ≤ τ ^ (2 * r + 2) := by
      rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) q _
    have : 0 ≤ l i ^ (2 * r + 2) * l i ^ 2 / τ ^ 2 := by positivity
    linarith

/-- Quadratic form. -/
def qf (A : Matrix V V ℝ) (x : V → ℝ) : ℝ := ∑ u, ∑ v, A u v * x u * x v

/-- Even powers and sub-probability weights. -/
lemma pow_sum_le (L : ℕ) (hL : Even L) (hL0 : L ≠ 0) {w : V → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i ≤ 1) (l : V → ℝ) :
    (∑ i, l i * w i) ^ L ≤ ∑ i, l i ^ L * w i := by
  have R0 : 0 ≤ ∑ i, l i ^ L * w i := sum_nonneg fun i _ => mul_nonneg (hL.pow_nonneg _) (w0 i)
  rcases (sum_nonneg fun i (_ : i ∈ univ) => w0 i).eq_or_lt with z | pos
  · have : ∀ i, w i = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => w0 i).1 z.symm i (mem_univ i)
    simp [this, hL0]
  set s := ∑ i, w i
  have j := Real.pow_arith_mean_le_arith_mean_pow_of_even univ (fun i => w i / s) l (fun i _ => div_nonneg (w0 i) pos.le)
    (by rw [← sum_div, div_self pos.ne']) hL
  have e1 : ∑ i, w i / s * l i = (∑ i, l i * w i) / s := by rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, w i / s * l i ^ L = (∑ i, l i ^ L * w i) / s := by rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [e1, e2, div_pow, div_le_div_iff₀ (by positivity) pos] at j
  have sp : s ^ L ≤ s := pow_le_of_le_one pos.le w1 hL0
  have : (∑ i, l i * w i) ^ L * s ≤ (∑ i, l i ^ L * w i) * s := j.trans (mul_le_mul_of_nonneg_left sp R0)
  exact le_of_mul_le_mul_right this pos

/-- **Two test vectors.** -/
theorem Dec.two_tests (h : Dec A l P) (L : ℕ) (hL : Even L) (hL0 : L ≠ 0) {x y : V → ℝ} (hx : ∑ u, x u ^ 2 ≤ 1)
    (hy : ∑ u, y u ^ 2 ≤ 1) {ρ : ℝ} (hρ : |∑ u, x u * y u| ≤ ρ) :
    qf A x ^ L + qf A y ^ L ≤ (1 + ρ) * (A ^ L).trace := by
  -- coordinates in the spectral basis
  let co : (V → ℝ) → V → ℝ := fun x i => ∑ u, P i u * x u
  have co_sq : ∀ x, ∑ i, co x i ^ 2 = ∑ u, x u ^ 2 := by
    intro x
    have h1 : ∀ u w, ∑ i, P i u * P i w = if u = w then 1 else 0 := fun u w => by
      have := h.pow 0 u w
      simp only [pow_zero, one_mul, Matrix.one_apply] at this
      exact this.symm
    calc _ = ∑ i, ∑ u, ∑ w, (P i u * P i w) * (x u * x w) := sum_congr rfl fun i _ => by
          simp only [co]; rw [sq, sum_mul_sum]; exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by ring
      _ = ∑ u, ∑ w, (∑ i, P i u * P i w) * (x u * x w) := by
          rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun w _ => by rw [sum_mul]
      _ = _ := by
          refine sum_congr rfl fun u _ => ?_
          simp only [h1, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]; ring
  have qf_eq : ∀ x, qf A x = ∑ i, l i * co x i ^ 2 := by
    intro x
    unfold qf
    have : ∀ u v, A u v = ∑ i, l i * (P i u * P i v) := fun u v => by
      have := h.pow 1 u v; simpa using this
    calc _ = ∑ u, ∑ v, ∑ i, l i * ((P i u * x u) * (P i v * x v)) := sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
          rw [this, sum_mul, sum_mul]; exact sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ u, ∑ v, l i * ((P i u * x u) * (P i v * x v)) := by
          rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
      _ = _ := sum_congr rfl fun i _ => by
          simp only [co]; rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun u _ => by rw [mul_sum]
  have a1 := pow_sum_le L hL hL0 (w := fun i => co x i ^ 2) (fun i => sq_nonneg _) (by rw [co_sq]; exact hx) l
  have a2 := pow_sum_le L hL hL0 (w := fun i => co y i ^ 2) (fun i => sq_nonneg _) (by rw [co_sq]; exact hy) l
  have ρ0 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have wt : ∀ i, co x i ^ 2 + co y i ^ 2 ≤ 1 + ρ := by
    intro i
    set a := co x i
    set b := co y i
    set s := a ^ 2 + b ^ 2 with hs
    have s0 : 0 ≤ s := by positivity
    have e : s = ∑ u, P i u * (a * x u + b * y u) := by
      rw [hs, sq, sq]
      nth_rewrite 2 [show a = ∑ u, P i u * x u from rfl]
      nth_rewrite 2 [show b = ∑ u, P i u * y u from rfl]
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun u _ => by ring
    have c1 : s ^ 2 ≤ ∑ u, (a * x u + b * y u) ^ 2 := by
      calc s ^ 2 ≤ (∑ u, P i u ^ 2) * ∑ u, (a * x u + b * y u) ^ 2 := by
            nth_rewrite 1 [e]; exact sum_mul_sq_le_sq_mul_sq _ _ _
        _ = _ := by rw [h.row, one_mul]
    have c2 : ∑ u, (a * x u + b * y u) ^ 2 = a ^ 2 * ∑ u, x u ^ 2 + b ^ 2 * ∑ u, y u ^ 2 + 2 * (a * b) * ∑ u, x u * y u := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun u _ => by ring
    have c3 : 2 * (a * b) * ∑ u, x u * y u ≤ s * ρ := by
      calc _ ≤ |2 * (a * b) * ∑ u, x u * y u| := le_abs_self _
        _ = |2 * (a * b)| * |∑ u, x u * y u| := abs_mul _ _
        _ ≤ s * ρ := mul_le_mul (abs_le.2 ⟨by nlinarith [sq_nonneg (a + b)], by nlinarith [sq_nonneg (a - b)]⟩) hρ (abs_nonneg _) s0
    have c4 : s ^ 2 ≤ s * (1 + ρ) := by
      rw [c2] at c1
      nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg a), mul_le_mul_of_nonneg_left hy (sq_nonneg b)]
    rcases s0.eq_or_lt with z | pos
    · rw [← z]; linarith
    · rw [sq] at c4; exact le_of_mul_le_mul_left c4 pos
  rw [qf_eq, qf_eq, h.trace]
  calc _ ≤ ∑ i, l i ^ L * co x i ^ 2 + ∑ i, l i ^ L * co y i ^ 2 := add_le_add a1 a2
    _ = ∑ i, l i ^ L * (co x i ^ 2 + co y i ^ 2) := by rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, l i ^ L * (1 + ρ) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (wt i) (hL.pow_nonneg _)
    _ = _ := by rw [← sum_mul, mul_comm]

end CircularSchedules.Spec
