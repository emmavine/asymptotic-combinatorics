module

public import Mathlib

/-! # A potential for symmetric matrices

`pot T = ∑ exp (eigenvalues of T)`. Its change under a small perturbation is controlled to second order by an inequality
of Klein type, which only uses two orthonormal eigenbases. -/

@[expose] public section

namespace Jackson
open Finset Real Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma exp_second (a b : ℝ) : exp a ≤ exp b + (a - b) * exp b + (a - b) ^ 2 * (exp a + exp b) := by
  set t := a - b with ht
  have key : exp t ≤ 1 + t + t ^ 2 * (exp t + 1) := by
    have e0 := exp_pos t
    rcases le_total |t| 1 with h | h
    · have := (abs_le.1 (abs_exp_sub_one_sub_id_le h)).2
      nlinarith [sq_nonneg t]
    · have h2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h
      rcases le_total 0 t with h0 | h0
      · nlinarith
      · rw [abs_of_nonpos h0] at h
        have : exp t ≤ 1 := exp_le_one_iff.2 h0
        nlinarith
  have e : exp a = exp t * exp b := by rw [← exp_add]; congr 1; rw [ht]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right key (exp_pos b).le
  linarith

/-- Sum of the exponentials of the eigenvalues. -/
noncomputable def pot (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) : ℝ := ∑ i, exp (hT.eigenvalues rfl i)

variable {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)

lemma pot_nonneg : 0 ≤ pot A hA := sum_nonneg fun _ _ => (exp_pos _).le

lemma parseval {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (x : E) : ∑ i, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have := b.sum_sq_norm_inner_right x
  simpa [Real.norm_eq_abs, sq_abs] using this

lemma apply_basis (i : Fin (finrank ℝ E)) :
    A (hA.eigenvectorBasis rfl i) = hA.eigenvalues rfl i • hA.eigenvectorBasis rfl i := by
  simpa using hA.apply_eigenvectorBasis rfl i

/-- Quadratic form in the eigenbasis. -/
lemma quad (x : E) : ⟪x, A x⟫_ℝ = ∑ i, hA.eigenvalues rfl i * ⟪hA.eigenvectorBasis rfl i, x⟫_ℝ ^ 2 := by
  rw [← (hA.eigenvectorBasis rfl).sum_inner_mul_inner x (A x)]
  refine sum_congr rfl fun i _ => ?_
  rw [← hA (hA.eigenvectorBasis rfl i) x, apply_basis, inner_smul_left, real_inner_comm]
  simp; ring

/-- Second order Klein inequality. -/
theorem klein {β : ℝ} (h : ∀ x, ‖A x - B x‖ ^ 2 ≤ β ^ 2 * ‖x‖ ^ 2) :
    (1 - β ^ 2) * pot A hA ≤ (1 + β ^ 2) * pot B hB +
      ∑ j, exp (hB.eigenvalues rfl j) * ⟪hB.eigenvectorBasis rfl j, A (hB.eigenvectorBasis rfl j) - B (hB.eigenvectorBasis rfl j)⟫_ℝ := by
  set v := hA.eigenvectorBasis rfl with hv
  set w := hB.eigenvectorBasis rfl with hw
  set a := hA.eigenvalues rfl with ha
  set b := hB.eigenvalues rfl with hb
  let c : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ := fun i j => ⟪v i, w j⟫_ℝ ^ 2
  have c0 : ∀ i j, 0 ≤ c i j := fun i j => sq_nonneg _
  have c1 : ∀ j, ∑ i, c i j = 1 := fun j => by simp only [c]; rw [parseval]; simp
  have c2 : ∀ i, ∑ j, c i j = 1 := fun i => by
    simp only [c]; simp_rw [real_inner_comm (w _) (v i)]
    have := parseval w (v i)
    simp_rw [real_inner_comm (v i) (w _)] at this ⊢
    rw [this]; simp
  have cross : ∀ i j, ⟪A (v i) - B (v i), w j⟫_ℝ = (a i - b j) * ⟪v i, w j⟫_ℝ := fun i j => by
    rw [inner_sub_left, hB (v i) (w j), hv, hw, apply_basis, apply_basis, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have cross' : ∀ i j, ⟪v i, A (w j) - B (w j)⟫_ℝ = (a i - b j) * ⟪v i, w j⟫_ℝ := fun i j => by
    rw [inner_sub_right, ← hA (v i) (w j), hv, hw, apply_basis, apply_basis, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have s1 : ∀ i, ∑ j, c i j * (a i - b j) ^ 2 ≤ β ^ 2 := fun i => by
    have e : ∑ j, c i j * (a i - b j) ^ 2 = ‖A (v i) - B (v i)‖ ^ 2 := by
      rw [← parseval w]
      refine sum_congr rfl fun j _ => ?_
      rw [real_inner_comm, cross]; ring
    rw [e]; refine (h _).trans ?_; simp
  have s2 : ∀ j, ∑ i, c i j * (a i - b j) ^ 2 ≤ β ^ 2 := fun j => by
    have e : ∑ i, c i j * (a i - b j) ^ 2 = ‖A (w j) - B (w j)‖ ^ 2 := by
      rw [← parseval v]
      refine sum_congr rfl fun i _ => ?_
      rw [cross']; ring
    rw [e]; refine (h _).trans ?_; simp
  have s3 : ∀ j, ∑ i, c i j * (a i - b j) = ⟪w j, A (w j) - B (w j)⟫_ℝ := fun j => by
    rw [← v.sum_inner_mul_inner (w j)]
    refine sum_congr rfl fun i _ => ?_
    rw [cross', real_inner_comm]; ring
  have p1 : pot A hA = ∑ j, ∑ i, c i j * exp (a i) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [← sum_mul, c2, one_mul]
  have p2 : pot B hB = ∑ j, ∑ i, c i j * exp (b j) := sum_congr rfl fun j _ => by rw [← sum_mul, c1, one_mul]
  have p3 : ∑ j, ∑ i, c i j * ((a i - b j) * exp (b j)) = ∑ j, exp (b j) * ⟪w j, A (w j) - B (w j)⟫_ℝ :=
    sum_congr rfl fun j _ => by rw [← s3, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have p4 : ∑ j, ∑ i, c i j * ((a i - b j) ^ 2 * exp (a i)) ≤ β ^ 2 * pot A hA := by
    rw [sum_comm, pot, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (s1 i) (exp_pos (a i)).le
    rw [sum_mul] at this
    exact le_trans (le_of_eq (sum_congr rfl fun j _ => by ring)) this
  have p5 : ∑ j, ∑ i, c i j * ((a i - b j) ^ 2 * exp (b j)) ≤ β ^ 2 * pot B hB := by
    rw [pot, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_right (s2 j) (exp_pos (b j)).le
    rw [sum_mul] at this
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => by ring)) this
  have main : ∑ j, ∑ i, c i j * exp (a i) ≤ ∑ j, ∑ i, (c i j * exp (b j) + c i j * ((a i - b j) * exp (b j)) +
      (c i j * ((a i - b j) ^ 2 * exp (a i)) + c i j * ((a i - b j) ^ 2 * exp (b j)))) :=
    sum_le_sum fun j _ => sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (exp_second (a i) (b j)) (c0 i j)
      refine this.trans (le_of_eq (by ring))
  simp only [sum_add_distrib] at main
  rw [← p1, ← p2, p3] at main
  linarith

omit [FiniteDimensional ℝ E] in
theorem negs {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) : (-T).IsSymmetric := fun x y => by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hT x y]

/-- The two-sided potential. -/
noncomputable def pot2 (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) : ℝ := pot T hT + pot (-T) (negs hT)

omit [FiniteDimensional ℝ E] in
lemma neg_sub_apply (x : E) : (-A) x - (-B) x = -(A x - B x) := by simp; abel

/-- **One averaging step.** -/
theorem pot2_step {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (μ0 : ∀ ω, 0 ≤ μ ω) (μ1 : ∑ ω, μ ω = 1)
    (T : Ω → E →ₗ[ℝ] E) (hT : ∀ ω, (T ω).IsSymmetric) {β ε : ℝ} (hβ : β ^ 2 ≤ 1)
    (h1 : ∀ ω, μ ω ≠ 0 → ∀ x, ‖T ω x - B x‖ ^ 2 ≤ β ^ 2 * ‖x‖ ^ 2)
    (h2 : ∀ x, |∑ ω, μ ω * ⟪x, T ω x - B x⟫_ℝ| ≤ ε * ‖x‖ ^ 2) :
    ∃ ω, μ ω ≠ 0 ∧ (1 - β ^ 2) * pot2 (T ω) (hT ω) ≤ (1 + β ^ 2 + ε) * pot2 B hB := by
  by_contra hc
  push Not at hc
  have sgn : ∀ (S : E →ₗ[ℝ] E) (hS : S.IsSymmetric), (∀ x, |∑ ω, μ ω * ⟪x, T ω x - B x⟫_ℝ| ≤ ε * ‖x‖ ^ 2) →
      ∀ s : ℝ, |s| = 1 → ∑ ω, μ ω * ∑ j, exp (hS.eigenvalues rfl j) *
        (s * ⟪hS.eigenvectorBasis rfl j, T ω (hS.eigenvectorBasis rfl j) - B (hS.eigenvectorBasis rfl j)⟫_ℝ) ≤ ε * pot S hS := by
    intro S hS h s hs
    simp_rw [mul_sum]
    rw [sum_comm, pot, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have e : ∑ ω, μ ω * (exp (hS.eigenvalues rfl j) * (s * ⟪hS.eigenvectorBasis rfl j, T ω (hS.eigenvectorBasis rfl j) - B (hS.eigenvectorBasis rfl j)⟫_ℝ))
        = exp (hS.eigenvalues rfl j) * (s * ∑ ω, μ ω * ⟪hS.eigenvectorBasis rfl j, T ω (hS.eigenvectorBasis rfl j) - B (hS.eigenvectorBasis rfl j)⟫_ℝ) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun ω _ => by ring
    rw [e, mul_comm ε]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have := h (hS.eigenvectorBasis rfl j)
    simp only [OrthonormalBasis.norm_eq_one, one_pow, mul_one] at this
    exact (le_abs_self _).trans (by rw [abs_mul, hs, one_mul]; exact this)
  have a1 := sgn B hB h2 1 (by simp)
  have a2 := sgn (-B) (negs hB) h2 (-1) (by simp)
  have k1 : ∀ ω, μ ω ≠ 0 → (1 - β ^ 2) * pot2 (T ω) (hT ω) ≤ (1 + β ^ 2) * pot2 B hB +
      ((∑ j, exp (hB.eigenvalues rfl j) * (1 * ⟪hB.eigenvectorBasis rfl j, T ω (hB.eigenvectorBasis rfl j) - B (hB.eigenvectorBasis rfl j)⟫_ℝ))
      + ∑ j, exp ((negs hB).eigenvalues rfl j) * (-1 * ⟪(negs hB).eigenvectorBasis rfl j, T ω ((negs hB).eigenvectorBasis rfl j) - B ((negs hB).eigenvectorBasis rfl j)⟫_ℝ)) := by
    intro ω hω
    have b1 := klein (hT ω) hB (h1 ω hω)
    have b2 := klein (negs (hT ω)) (negs hB) (β := β) (fun x => by rw [neg_sub_apply, norm_neg]; exact h1 ω hω x)
    simp only [neg_sub_apply, inner_neg_right] at b2
    simp only [one_mul, neg_mul, pot2]
    simp only [mul_neg] at b2 ⊢
    linarith
  have s1 : ∑ ω, μ ω * ((1 - β ^ 2) * pot2 (T ω) (hT ω)) ≤ (1 + β ^ 2 + ε) * pot2 B hB := by
    have : ∑ ω, μ ω * ((1 - β ^ 2) * pot2 (T ω) (hT ω)) ≤ ∑ ω, (μ ω * ((1 + β ^ 2) * pot2 B hB) + (μ ω *
      (∑ j, exp (hB.eigenvalues rfl j) * (1 * ⟪hB.eigenvectorBasis rfl j, T ω (hB.eigenvectorBasis rfl j) - B (hB.eigenvectorBasis rfl j)⟫_ℝ))
      + μ ω * ∑ j, exp ((negs hB).eigenvalues rfl j) * (-1 * ⟪(negs hB).eigenvectorBasis rfl j, T ω ((negs hB).eigenvectorBasis rfl j) - B ((negs hB).eigenvectorBasis rfl j)⟫_ℝ))) := by
      refine sum_le_sum fun ω _ => ?_
      by_cases h : μ ω = 0
      · simp [h]
      · have := mul_le_mul_of_nonneg_left (k1 ω h) (μ0 ω); linarith
    refine this.trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, μ1]
    simp only [pot2] at *
    linarith
  obtain ⟨ω₀, -, hω₀⟩ := exists_ne_zero_of_sum_ne_zero (μ1.trans_ne one_ne_zero)
  have s2 : ∑ ω, μ ω * ((1 + β ^ 2 + ε) * pot2 B hB) < ∑ ω, μ ω * ((1 - β ^ 2) * pot2 (T ω) (hT ω)) := by
    refine sum_lt_sum (fun ω _ => ?_) ⟨ω₀, mem_univ _, mul_lt_mul_of_pos_left (hc ω₀ hω₀) (lt_of_le_of_ne (μ0 _) hω₀.symm)⟩
    by_cases h : μ ω = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hc ω h).le (μ0 ω)
  rw [← sum_mul, μ1, one_mul] at s2
  linarith

lemma pot_le {κ : ℝ} (h : ∀ x, ⟪x, A x⟫_ℝ ≤ κ * ‖x‖ ^ 2) : pot A hA ≤ finrank ℝ E * exp κ := by
  have : ∀ i, hA.eigenvalues rfl i ≤ κ := fun i => by
    have := h (hA.eigenvectorBasis rfl i)
    rw [apply_basis, inner_smul_right] at this
    simpa using this
  refine (sum_le_sum fun i _ => exp_le_exp.2 (this i)).trans (by simp)

lemma le_pot (x : E) : ⟪x, A x⟫_ℝ ≤ log (pot A hA) * ‖x‖ ^ 2 := by
  rw [quad hA, ← parseval (hA.eigenvectorBasis rfl) x, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : exp (hA.eigenvalues rfl i) ≤ pot A hA :=
    single_le_sum (f := fun i => exp (hA.eigenvalues rfl i)) (fun _ _ => (exp_pos _).le) (mem_univ i)
  rw [le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) h1)]
  exact h1

lemma pot2_le {κ : ℝ} (h : ∀ x, |⟪x, A x⟫_ℝ| ≤ κ * ‖x‖ ^ 2) : pot2 A hA ≤ 2 * (finrank ℝ E * exp κ) := by
  have h1 := pot_le hA fun x => (le_abs_self _).trans (h x)
  have h2 := pot_le (negs hA) (κ := κ) fun x => by
    simp only [LinearMap.neg_apply, inner_neg_right]
    exact (neg_le_abs _).trans (h x)
  rw [pot2]; linarith

lemma le_pot2 (x : E) (hE : 0 < finrank ℝ E) : |⟪x, A x⟫_ℝ| ≤ log (pot2 A hA) * ‖x‖ ^ 2 := by
  have pos : ∀ (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric), 0 < pot T hT := fun T hT =>
    sum_pos (fun _ _ => exp_pos _) ⟨⟨0, hE⟩, mem_univ _⟩
  have p1 := pos A hA
  have p2 := pos _ (negs hA)
  have h1 := le_pot hA x
  have h2 := le_pot (negs hA) x
  simp only [LinearMap.neg_apply, inner_neg_right] at h2
  have l1 : log (pot A hA) ≤ log (pot2 A hA) := log_le_log p1 (by rw [pot2]; linarith)
  have l2 : log (pot (-A) (negs hA)) ≤ log (pot2 A hA) := log_le_log p2 (by rw [pot2]; linarith)
  have n0 := sq_nonneg ‖x‖
  rw [abs_le]
  constructor <;> nlinarith

end Jackson
