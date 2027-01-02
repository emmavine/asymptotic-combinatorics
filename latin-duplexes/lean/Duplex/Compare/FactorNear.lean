module

public import Duplex.Points.Matrix

@[expose] public section

/-!
# The common factor depends continuously on the matrix

For matrices of operator norm at most one, a coefficient of the factor moves by at most a constant times the Hilbert-Schmidt norm of the
difference. The constant depends on the coefficient and on the energy, not on the dimension.
-/

namespace Duplex.Compare
open Finset Duplex.Pairs Duplex.Points
open scoped BigOperators Classical

noncomputable section

variable {σ : Type} [Fintype σ] {A B B₀ R X Y : Matrix σ σ ℂ} {E : ℝ}

/-- The Hilbert-Schmidt norm. -/
def hs (X : Matrix σ σ ℂ) : ℝ := √(Pairs.energy X)

lemma hs_nonneg (X : Matrix σ σ ℂ) : 0 ≤ hs X := Real.sqrt_nonneg _

lemma energy_flat (X : Matrix σ σ ℂ) : Pairs.energy X = mass fun p : σ × σ => X p.1 p.2 := by
  rw [Pairs.energy, mass, Fintype.sum_prod_type]; rfl

lemma energy_transpose (X : Matrix σ σ ℂ) : Pairs.energy X.transpose = Pairs.energy X := by
  simp only [Pairs.energy, mass, Matrix.transpose_apply]; exact sum_comm

lemma hs_add (X Y : Matrix σ σ ℂ) : hs (X + Y) ≤ hs X + hs Y := by
  have := mass_add_le (fun p : σ × σ => X p.1 p.2) fun p => Y p.1 p.2
  rw [hs, hs, hs, energy_flat, energy_flat, energy_flat]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, this⟩

lemma hs_mul_left (hA : Small 1 A) (R : Matrix σ σ ℂ) : hs (A * R) ≤ hs R := by
  refine Real.sqrt_le_sqrt ?_
  rw [← energy_transpose, ← energy_transpose R]
  refine sum_le_sum fun w _ => ?_
  have := hA (R.transpose w)
  rw [one_pow, one_mul] at this
  exact this

lemma hs_mul_right (hA : Small 1 A) (hs' : A.IsSymm) (R : Matrix σ σ ℂ) : hs (R * A) ≤ hs R := by
  have e : hs (R * A) = hs (A * R.transpose) := by
    rw [hs, hs, ← energy_transpose (R * A), Matrix.transpose_mul, hs'.eq]
  rw [e]
  refine (hs_mul_left hA _).trans_eq ?_
  rw [hs, hs, energy_transpose]

lemma trace_mul_le (X Y : Matrix σ σ ℂ) : ‖(X * Y).trace‖ ≤ hs X * hs Y := by
  have h := dot_le (fun p : σ × σ => X p.1 p.2) fun p => Y.transpose p.1 p.2
  rw [← energy_flat X, ← energy_flat Y.transpose, energy_transpose, Fintype.sum_prod_type] at h
  exact h

lemma small_pow (hA : Small 1 A) (q : ℕ) : Small 1 (A ^ q) := fun x => by simpa using hA.pow q x

/-- Powers of near matrices. -/
lemma hs_pow_sub (hB : Small 1 B) (h0 : Small 1 B₀) (s0 : B₀.IsSymm) (q : ℕ) : hs (B ^ q - B₀ ^ q) ≤ q * hs (B - B₀) := by
  induction q with
  | zero => simp [hs, Pairs.energy, mass]
  | succ q ih =>
    have e : B ^ (q + 1) - B₀ ^ (q + 1) = B * (B ^ q - B₀ ^ q) + (B - B₀) * B₀ ^ q := by
      rw [pow_succ', pow_succ', Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    refine (hs_add _ _).trans ((add_le_add ((hs_mul_left hB _).trans ih) (hs_mul_right (small_pow h0 q) (s0.pow q) _)).trans_eq ?_)
    push_cast; ring

lemma trace_pow_sub (hB : Small 1 B) (h0 : Small 1 B₀) (s0 : B₀.IsSymm) (eB : Pairs.energy B ≤ E) (e0 : Pairs.energy B₀ ≤ E) (q : ℕ) :
    ‖(B ^ (q + 2)).trace - (B₀ ^ (q + 2)).trace‖ ≤ (q + 2) * √E * hs (B - B₀) := by
  have n1 : hs (B ^ (q + 1)) ≤ √E := by
    rw [pow_succ]
    exact (hs_mul_left (small_pow hB q) _).trans (Real.sqrt_le_sqrt eB)
  have n2 : hs B₀ ≤ √E := Real.sqrt_le_sqrt e0
  have e : (B ^ (q + 2)).trace - (B₀ ^ (q + 2)).trace =
      (B ^ (q + 1) * (B - B₀)).trace + ((B ^ (q + 1) - B₀ ^ (q + 1)) * B₀).trace := by
    rw [← Matrix.trace_sub, ← Matrix.trace_add]; congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, ← pow_succ, ← pow_succ]; abel
  have d0 := hs_nonneg (B - B₀)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (trace_mul_le _ _) (trace_mul_le _ _)).trans ?_)
  have h1 := mul_le_mul_of_nonneg_right n1 d0
  have h2 := mul_le_mul (hs_pow_sub hB h0 s0 (q + 1)) n2 (hs_nonneg _) (by positivity)
  push_cast at h2
  nlinarith

/-- The pairs of matrices under comparison. -/
structure Close (E : ℝ) (B B₀ : Matrix σ σ ℂ) : Prop where
  small : Small 1 B
  small' : Small 1 B₀
  symm : B.IsSymm
  symm' : B₀.IsSymm
  trace : B.trace = 0
  trace' : B₀.trace = 0
  energy : Pairs.energy B ≤ E
  energy' : Pairs.energy B₀ ≤ E

lemma coeff_step (hB : B.IsSymm) (tr : B.trace = 0) (n : ℕ) : 2 * ((n : ℂ) + 1) * PowerSeries.coeff (n + 1) (factor B) =
    ∑ z ∈ antidiagonal n, PowerSeries.coeff z.1 (Pairs.drift B) * PowerSeries.coeff z.2 (factor B) := by
  have h := congrArg (PowerSeries.coeff n) (equation B hB tr)
  rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat _ 2).symm, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h
  rw [← h]; ring

/-- **Continuity of the coefficients.** -/
theorem factor_near (E : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : Type) [Fintype σ] (B B₀ : Matrix σ σ ℂ), Close E B B₀ →
    ‖PowerSeries.coeff n (factor B₀)‖ ≤ C ∧ ‖PowerSeries.coeff n (factor B) - PowerSeries.coeff n (factor B₀)‖ ≤ C * hs (B - B₀) := by
  have F0 : 0 ≤ |E| := abs_nonneg E
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · refine ⟨1, zero_le_one, fun σ _ B B₀ _ => ?_⟩
      have z (B : Matrix σ σ ℂ) : PowerSeries.coeff 0 (factor B) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, factor_zero]
      rw [z, z, sub_self, norm_zero, norm_one]
      exact ⟨le_rfl, by have := hs_nonneg (B - B₀); positivity⟩
    choose! C hC0 hC using fun k (hk : k < n + 1) => ih k hk
    set T := ∑ z ∈ antidiagonal n, (|E| * C z.2 + (z.1 + 1) * √|E| * C z.2) with hT
    have lt : ∀ z ∈ antidiagonal n, z.2 < n + 1 := fun z hz => by have := mem_antidiagonal.1 hz; omega
    have T0 : 0 ≤ T := sum_nonneg fun z hz => by have := hC0 z.2 (lt z hz); positivity
    refine ⟨T, T0, fun σ _ B B₀ c => ?_⟩
    have d0 := hs_nonneg (B - B₀)
    have EE : E ≤ |E| := le_abs_self E
    have a1 (B : Matrix σ σ ℂ) (hB : Small 1 B) (s : B.IsSymm) (e : Pairs.energy B ≤ E) (q : ℕ) : ‖PowerSeries.coeff q (Pairs.drift B)‖ ≤ |E| := by
      rw [Pairs.drift, PowerSeries.coeff_mk]
      split_ifs with h
      · rw [norm_zero]; exact F0
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have := hB.trace s zero_le_one q
        rw [one_pow, mul_one] at this
        exact this.trans (e.trans EE)
    have a2 (q : ℕ) : ‖PowerSeries.coeff q (Pairs.drift B) - PowerSeries.coeff q (Pairs.drift B₀)‖ ≤ (q + 1) * √|E| * hs (B - B₀) := by
      rw [Pairs.drift, Pairs.drift, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split_ifs with h
      · rw [sub_zero, norm_zero]; positivity
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        refine (trace_pow_sub c.small c.small' c.symm' (c.energy.trans EE) (c.energy'.trans EE) q).trans_eq ?_
        push_cast; ring
    have half (w : ℂ) : ‖w‖ ≤ ‖2 * ((n : ℂ) + 1) * w‖ := by
      rw [norm_mul]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      have : 2 * ((n : ℂ) + 1) = ((2 * (n + 1) : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; exact_mod_cast (show 1 ≤ 2 * (n + 1) by omega)
    constructor
    · refine (half _).trans ?_
      rw [coeff_step c.symm' c.trace']
      refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
      have h0 := hC0 z.2 (lt z hz)
      rw [norm_mul]
      refine (mul_le_mul (a1 B₀ c.small' c.symm' c.energy' _) (hC z.2 (lt z hz) σ B B₀ c).1 (norm_nonneg _) F0).trans ?_
      have : 0 ≤ (z.1 + 1) * √|E| * C z.2 := by positivity
      linarith
    · refine (half _).trans ?_
      rw [mul_sub, coeff_step c.symm c.trace, coeff_step c.symm' c.trace', ← sum_sub_distrib, hT, sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
      have h0 := hC0 z.2 (lt z hz)
      obtain ⟨h1, h2⟩ := hC z.2 (lt z hz) σ B B₀ c
      have e : PowerSeries.coeff z.1 (Pairs.drift B) * PowerSeries.coeff z.2 (factor B) -
          PowerSeries.coeff z.1 (Pairs.drift B₀) * PowerSeries.coeff z.2 (factor B₀) =
          PowerSeries.coeff z.1 (Pairs.drift B) * (PowerSeries.coeff z.2 (factor B) - PowerSeries.coeff z.2 (factor B₀)) +
            (PowerSeries.coeff z.1 (Pairs.drift B) - PowerSeries.coeff z.1 (Pairs.drift B₀)) * PowerSeries.coeff z.2 (factor B₀) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      refine (add_le_add (mul_le_mul (a1 B c.small c.symm c.energy _) h2 (norm_nonneg _) F0)
        (mul_le_mul (a2 z.1) h1 (norm_nonneg _) (by positivity))).trans_eq ?_
      ring

end

end Duplex.Compare
