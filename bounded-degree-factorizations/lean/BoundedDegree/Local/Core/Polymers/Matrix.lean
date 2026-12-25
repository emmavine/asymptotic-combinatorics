module

public import BoundedDegree.Local.Polymers.Theorem
public import BoundedDegree.Local.Core.Defs

@[expose] public section

/-!
# The matrix `B_C = A_CC/j - 1_C 1_Cᵀ/N` on the kept set `C = Sᶜ`
-/

namespace BoundedDegree.Local.Core.Poly

open Finset Complex MeasureTheory BoundedDegree.Local BoundedDegree.Local.Polymers Matrix
open BoundedDegree.Local.Boundary (GC)
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ)

/-- The indicator of the kept set. -/
def ic (v : Fin N) : ℝ := if v ∈ S then 0 else 1

def BC : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun u v => ic S u * ic S v * (G.adjMatrix ℝ u v / j - 1 / N)

lemma BC_herm : (BC G S j).IsHermitian := by
  refine Matrix.IsHermitian.ext fun u v => ?_
  simp only [BC, Matrix.of_apply, star_trivial, SimpleGraph.adjMatrix_apply, G.adj_comm u v,
    mul_comm (ic S v)]

def bbC : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) := (BC_herm G S j).eigenvectorBasis
def muuC : Fin N → ℝ := (BC_herm G S j).eigenvalues

lemma BC_eig (k u : Fin N) : ∑ v, BC G S j u v * bbC G S j k v = muuC G S j k * bbC G S j k u := by
  have := congrFun ((BC_herm G S j).mulVec_eigenvectorBasis k) u
  simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, bbC, muuC] using this

/-- `∑ μ_kⁿ b_k b_kᵀ`. -/
def PwC (n : ℕ) (u v : Fin N) : ℝ := ∑ k, muuC G S j k ^ n * bbC G S j k u * bbC G S j k v

lemma BC_spec (u v : Fin N) : BC G S j u v = ∑ k, muuC G S j k * bbC G S j k u * bbC G S j k v := by
  have : ∑ k, muuC G S j k * bbC G S j k u * bbC G S j k v = ∑ w, BC G S j u w * ∑ k, bbC G S j k w * bbC G S j k v := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← BC_eig, sum_mul]
    exact sum_congr rfl fun w _ => by ring
  rw [this]
  simp only [completeness, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

lemma PwC_succ (n : ℕ) (u v : Fin N) : PwC G S j (n + 1) u v = ∑ w, BC G S j u w * PwC G S j n w v := by
  unfold PwC
  have : ∀ w, BC G S j u w * ∑ k, muuC G S j k ^ n * bbC G S j k w * bbC G S j k v
      = ∑ k, muuC G S j k ^ n * bbC G S j k v * (BC G S j u w * bbC G S j k w) := by
    intro w
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, BC_eig, pow_succ]
  ring

variable {G S j}

lemma muuC_le (hn : SmallNorm j rho0 G Sᶜ) (k : Fin N) : |muuC G S j k| ≤ (j:ℝ) ^ (-rho0) := by
  have h := hn (fun u => bbC G S j k u) (fun u => bbC G S j k u)
  have n1 : ∑ u, bbC G S j k u ^ 2 = 1 := by
    have := ortho (bbC G S j) k k
    simpa only [sq, if_true] using this
  have le1 : ∑ u ∈ Sᶜ, bbC G S j k u ^ 2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans n1.le
  have e : ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, bbC G S j k u * (G.adjMatrix ℝ u v / j - 1 / N) * bbC G S j k v
      = muuC G S j k := by
    have inner : ∀ u, bbC G S j k u * (muuC G S j k * bbC G S j k u)
        = ∑ v, bbC G S j k u * BC G S j u v * bbC G S j k v := by
      intro u
      rw [← BC_eig, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    have t : ∑ u, ∑ v, bbC G S j k u * BC G S j u v * bbC G S j k v = muuC G S j k := by
      simp only [← inner]
      have : ∀ u, bbC G S j k u * (muuC G S j k * bbC G S j k u) = muuC G S j k * bbC G S j k u ^ 2 :=
        fun u => by ring
      simp only [this, ← mul_sum, n1, mul_one]
    refine Eq.trans ?_ t
    symm
    rw [← sum_subset (subset_univ Sᶜ)]
    · refine sum_congr rfl fun u hu => ?_
      rw [← sum_subset (subset_univ Sᶜ)]
      · refine sum_congr rfl fun v hv => ?_
        rw [mem_compl] at hu hv
        simp only [BC, Matrix.of_apply, ic, if_neg hu, if_neg hv, one_mul]
      · intro v _ hv
        rw [mem_compl, not_not] at hv
        simp [BC, ic, hv]
    · intro u _ hu
      rw [mem_compl, not_not] at hu
      simp [BC, ic, hu]
  rw [e] at h
  refine h.trans ?_
  have s1 : Real.sqrt (∑ u ∈ Sᶜ, bbC G S j k u ^ 2) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt le1
  have r0 := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) (-rho0)
  calc (j:ℝ) ^ (-rho0) * Real.sqrt (∑ u ∈ Sᶜ, bbC G S j k u ^ 2)
        * Real.sqrt (∑ u ∈ Sᶜ, bbC G S j k u ^ 2)
      ≤ (j:ℝ) ^ (-rho0) * 1 * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left s1 r0) s1 (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

variable (S)

lemma BC_abs_row (hG : IsRegular G j) (hj : 0 < j) (hN : 0 < N) (u : Fin N) : ∑ v, |BC G S j u v| ≤ 2 := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have : ∀ v, |BC G S j u v| ≤ G.adjMatrix ℝ u v / j + 1 / N := by
    intro v
    have a0 : 0 ≤ G.adjMatrix ℝ u v / j := by
      refine div_nonneg ?_ (Nat.cast_nonneg _)
      rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    have b0 : (0:ℝ) ≤ 1 / N := by positivity
    have c : |G.adjMatrix ℝ u v / j - 1 / N| ≤ G.adjMatrix ℝ u v / j + 1 / N := by
      rw [abs_le]; constructor <;> linarith
    simp only [BC, Matrix.of_apply, ic]
    split_ifs <;> simp only [zero_mul, mul_zero, one_mul, abs_zero] <;> first | exact c | linarith
  refine (sum_le_sum fun v _ => this v).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_div, adj_row hG, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma PwC_row (hG : IsRegular G j) (hj : 0 < j) (hN : 0 < N) (n : ℕ) (u : Fin N) :
    ∑ v, |PwC G S j (n + 1) u v| ≤ 2 ^ (n + 1) := by
  induction n generalizing u with
  | zero =>
    have : ∀ v, PwC G S j 1 u v = BC G S j u v := fun v => by
      rw [BC_spec]; simp only [PwC, pow_one]
    simp only [zero_add, this, pow_one]
    exact BC_abs_row S hG hj hN u
  | succ n ih =>
    have : ∀ v, |PwC G S j (n + 2) u v| ≤ ∑ w, |BC G S j u w| * |PwC G S j (n + 1) w v| := by
      intro v
      rw [PwC_succ]
      exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun w _ => abs_mul _ _))
    refine (sum_le_sum fun v _ => this v).trans ?_
    rw [sum_comm]
    simp only [← mul_sum]
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (abs_nonneg _)).trans ?_
    rw [← sum_mul, pow_succ' 2 (n + 1)]
    exact mul_le_mul_of_nonneg_right (BC_abs_row S hG hj hN u) (by positivity)

/-- `B_C 1_C` is small. -/
lemma BC_one (hG : IsRegular G j) (hj : 1 ≤ j) (hN : 0 < N) (hc : Clean j rho0 G S) (u : Fin N) :
    |∑ v, BC G S j u v * ic S v| ≤ 2 * (j:ℝ) ^ (-(6 * rho0)) := by
  have j0 : (0:ℝ) < j := by exact_mod_cast hj
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have p0 := Real.rpow_nonneg j0.le (-(6 * rho0))
  by_cases hu : u ∈ S
  · have : ∑ v, BC G S j u v * ic S v = 0 := sum_eq_zero fun v _ => by simp [BC, ic, hu]
    rw [this, abs_zero]; positivity
  have adj : ∑ v, G.adjMatrix ℝ u v * ic S v = (j:ℝ) - rdeg G S u := by
    have e : ∀ v, G.adjMatrix ℝ u v * ic S v
        = G.adjMatrix ℝ u v - (if v ∈ S then G.adjMatrix ℝ u v else 0) := by
      intro v; unfold ic; split_ifs <;> ring
    have r : ∑ v, (if v ∈ S then G.adjMatrix ℝ u v else 0) = rdeg G S u := by
      rw [sum_ite_mem, univ_inter]
      simp only [SimpleGraph.adjMatrix_apply, sum_boole]
      rfl
    simp only [e, sum_sub_distrib]
    rw [adj_row hG, r]
  have cs : ∑ v, ic S v = (N:ℝ) - S.card := by
    have e : ∀ v, ic S v = 1 - (if v ∈ S then (1:ℝ) else 0) := by
      intro v; unfold ic; split_ifs <;> ring
    simp only [e, sum_sub_distrib]
    rw [sum_ite_mem, univ_inter]
    simp
  have val : ∑ v, BC G S j u v * ic S v = -(rdeg G S u : ℝ) / j + S.card / N := by
    have e : ∀ v, BC G S j u v * ic S v
        = (G.adjMatrix ℝ u v * ic S v) / j - ic S v / N := by
      intro v
      simp only [BC, Matrix.of_apply, ic, if_neg hu]
      split_ifs <;> ring
    simp only [e, sum_sub_distrib, ← sum_div]
    rw [adj, cs]
    field_simp
    ring
  have h1 : (rdeg G S u : ℝ) / j ≤ (j:ℝ) ^ (-(6 * rho0)) := by
    rw [div_le_iff₀ j0]
    refine (hc.deg u hu).trans (le_of_eq ?_)
    rw [sub_eq_add_neg, Real.rpow_add j0, Real.rpow_one, mul_comm]
  have h2 : (S.card : ℝ) / N ≤ (j:ℝ) ^ (-(6 * rho0)) := by
    rw [div_le_iff₀ N0, mul_comm]
    refine hc.card.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le j1 ?_) N0.le)
    unfold rho0; norm_num
  rw [val, neg_div, abs_le]
  have a0 : 0 ≤ (rdeg G S u : ℝ) / j := by positivity
  have b0 : 0 ≤ (S.card : ℝ) / N := by positivity
  constructor <;> linarith

lemma PwC_one (hG : IsRegular G j) (hj : 1 ≤ j) (hN : 0 < N) (hc : Clean j rho0 G S) (n : ℕ)
    (u : Fin N) : |∑ v, PwC G S j (n + 1) u v * ic S v| ≤ 2 ^ n * (2 * (j:ℝ) ^ (-(6 * rho0))) := by
  induction n generalizing u with
  | zero =>
    have : ∀ v, PwC G S j 1 u v = BC G S j u v := fun v => by
      rw [BC_spec]; simp only [PwC, pow_one]
    simp only [zero_add, this, pow_zero, one_mul]
    exact BC_one S hG hj hN hc u
  | succ n ih =>
    have e : ∑ v, PwC G S j (n + 1 + 1) u v * ic S v
        = ∑ w, BC G S j u w * ∑ v, PwC G S j (n + 1) w v * ic S v := by
      simp only [PwC_succ G S j (n + 1), sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (abs_nonneg _)).trans ?_
    rw [← sum_mul, pow_succ' (2:ℝ) n, mul_assoc]
    exact mul_le_mul_of_nonneg_right (BC_abs_row S hG (by omega) hN u)
      (by have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) (-(6 * rho0)); positivity)

variable (G j)

def lamC (x : ℝ) (t : ℂ) (k : Fin N) : ℂ := t * muuC G S j k / (1 - t * VV j a x * muuC G S j k)

def SmC (x : ℝ) (t : ℂ) : Fin N → Fin N → ℂ := specMat (bbC G S j) (lamC G S j a x t)

/-- `Σ_t` vanishes on the rows of `S`. -/
lemma SmC_out (x : ℝ) (t : ℂ) {u : Fin N} (hu : u ∈ S) (v : Fin N) : SmC G S j a x t u v = 0 := by
  unfold SmC specMat
  refine sum_eq_zero fun k _ => ?_
  have : muuC G S j k * bbC G S j k u = 0 := by
    rw [← BC_eig]
    exact sum_eq_zero fun w _ => by simp [BC, ic, hu]
  rcases mul_eq_zero.1 this with h | h
  · simp [lamC, h]
  · simp [h]

variable {G j a S}
variable {Δ : ℕ} {x : ℝ}

lemma thetaC_le (h : Loc0 Δ j a x) (hn : SmallNorm j rho0 G Sᶜ) {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T)
    (k : Fin N) : ‖t * VV j a x * muuC G S j k‖ ≤ T * K0 Δ * (j:ℝ) ^ (-rho0) := by
  have T0 : 0 ≤ T := le_trans (norm_nonneg _) ht
  have K00 : 0 ≤ K0 Δ := le_trans zero_le_one (K0_ge Δ)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul ht (VV_le h) (norm_nonneg _) T0) (muuC_le hn k) (abs_nonneg _)
    (mul_nonneg T0 K00)

lemma lamC_le (hn : SmallNorm j rho0 G Sᶜ) {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) (k : Fin N)
    (hz : ‖t * VV j a x * muuC G S j k‖ ≤ 1 / 2) : ‖lamC G S j a x t k‖ ≤ 2 * T * (j:ℝ) ^ (-rho0) := by
  have T0 : 0 ≤ T := le_trans (norm_nonneg _) ht
  have d : 1 / 2 ≤ ‖1 - t * VV j a x * muuC G S j k‖ := by
    have := norm_sub_norm_le (1:ℂ) (t * VV j a x * muuC G S j k)
    rw [norm_one] at this
    linarith
  have nu : ‖t * muuC G S j k‖ ≤ T * (j:ℝ) ^ (-rho0) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ht (muuC_le hn k) (abs_nonneg _) T0
  unfold lamC
  rw [norm_div, div_le_iff₀ (by linarith)]
  have p : 0 ≤ T * (j:ℝ) ^ (-rho0) := mul_nonneg T0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have := mul_le_mul_of_nonneg_left d (show 0 ≤ 2 * T * (j:ℝ) ^ (-rho0) by linarith)
  linarith

lemma bbC_abs_le (u v : Fin N) : ∑ k, |bbC G S j k u * bbC G S j k v| ≤ 1 := by
  have s : ∀ u : Fin N, ∑ k, bbC G S j k u ^ 2 = 1 := fun u => by
    have := completeness (bbC G S j) u u
    simpa only [sq, if_true] using this
  have : ∀ k, |bbC G S j k u * bbC G S j k v| ≤ (bbC G S j k u ^ 2 + bbC G S j k v ^ 2) / 2 := fun k => by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (bbC G S j k u - bbC G S j k v),
      sq_nonneg (bbC G S j k u + bbC G S j k v)]
  refine (sum_le_sum fun k _ => this k).trans (le_of_eq ?_)
  rw [← sum_div, sum_add_distrib, s, s]
  norm_num

/-- The rows of the covariance. -/
lemma SmC_row (h : Loc0 Δ j a x) (hG : IsRegular G j) (hN : 0 < N) (hn : SmallNorm j rho0 G Sᶜ)
    {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) (T1 : 1 ≤ T) (K : ℕ) {θ : ℝ} (θ0 : 0 ≤ θ)
    (hθ : ∀ k, ‖t * VV j a x * muuC G S j k‖ ≤ θ) (hθ2 : θ ≤ 1 / 2) (u : Fin N) :
    ∑ v, ‖SmC G S j a x t u v‖ ≤ K * (2 * T * K0 Δ) ^ K + N * (θ ^ K * (2 * T * (j:ℝ) ^ (-rho0))) := by
  have T0 : 0 ≤ T := by linarith
  have hj := j_pos h
  have K01 := K0_ge Δ
  have K00 : 0 ≤ K0 Δ := by linarith
  set z : Fin N → ℂ := fun k => t * VV j a x * muuC G S j k with hz
  have dec : ∀ k, lamC G S j a x t k
      = (∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (muuC G S j k : ℂ) ^ (i + 1)) + z k ^ K * lamC G S j a x t k := by
    intro k
    have ne := one_sub_ne ((hθ k).trans hθ2)
    have e : ∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (muuC G S j k : ℂ) ^ (i + 1)
        = t * muuC G S j k * ∑ i ∈ range K, z k ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [hz]; ring
    have gs : (∑ i ∈ range K, z k ^ i) * (1 - z k) = 1 - z k ^ K := geom_sum_mul_neg (z k) K
    have l : lamC G S j a x t k * (1 - z k) = t * muuC G S j k := by
      unfold lamC
      exact div_mul_cancel₀ _ ne
    rw [e]
    refine mul_right_cancel₀ (show 1 - z k ≠ 0 from ne) ?_
    rw [add_mul, mul_assoc (t * muuC G S j k), gs, mul_assoc (z k ^ K), l]
    ring
  have sm : ∀ v, SmC G S j a x t u v
      = (∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (PwC G S j (i + 1) u v : ℂ))
        + ∑ k, z k ^ K * lamC G S j a x t k * ((bbC G S j k u * bbC G S j k v : ℝ) : ℂ) := by
    intro v
    have s1 : SmC G S j a x t u v = ∑ k, lamC G S j a x t k * ((bbC G S j k u * bbC G S j k v : ℝ) : ℂ) := by
      unfold SmC specMat
      exact sum_congr rfl fun k _ => by push_cast; ring
    have s2 : ∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (PwC G S j (i + 1) u v : ℂ)
        = ∑ k, (∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (muuC G S j k : ℂ) ^ (i + 1))
            * ((bbC G S j k u * bbC G S j k v : ℝ) : ℂ) := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      unfold PwC
      push_cast
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [s1, s2, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← add_mul, ← dec k]
  set δ := 2 * T * (j:ℝ) ^ (-rho0) with hδ
  have δ0 : 0 ≤ δ := by
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) (-rho0)
    positivity
  have b1 : ∀ v, ‖SmC G S j a x t u v‖
      ≤ (∑ i ∈ range K, T ^ (i + 1) * K0 Δ ^ i * |PwC G S j (i + 1) u v|) + θ ^ K * δ := by
    intro v
    rw [sm v]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht _)
        (pow_le_pow_left₀ (norm_nonneg _) (VV_le h) _) (by positivity) (by positivity)) (abs_nonneg _)
    · refine (norm_sum_le _ _).trans ?_
      have e : ∀ k, ‖z k ^ K * lamC G S j a x t k * ((bbC G S j k u * bbC G S j k v : ℝ) : ℂ)‖
          ≤ θ ^ K * δ * |bbC G S j k u * bbC G S j k v| := by
        intro k
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hθ k) _)
          (lamC_le hn ht k ((hθ k).trans hθ2)) (norm_nonneg _) (pow_nonneg θ0 _)) (abs_nonneg _)
      refine (sum_le_sum fun k _ => e k).trans ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg θ0 _) δ0) (bbC_abs_le u v)
  refine (sum_le_sum fun v _ => b1 v).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  rw [sum_comm]
  have one : (1:ℝ) ≤ 2 * T * K0 Δ := by
    have := mul_le_mul T1 K01 zero_le_one T0
    linarith
  have each : ∀ i ∈ range K, ∑ v, T ^ (i + 1) * K0 Δ ^ i * |PwC G S j (i + 1) u v| ≤ (2 * T * K0 Δ) ^ K := by
    intro i hi
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (PwC_row S hG hj hN i u) (by positivity)).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ one (mem_range.1 hi))
    rw [mul_pow, mul_pow, Nat.succ_eq_add_one, pow_succ (K0 Δ)]
    have : T ^ (i + 1) * K0 Δ ^ i * 2 ^ (i + 1) * 1 ≤ T ^ (i + 1) * K0 Δ ^ i * 2 ^ (i + 1) * K0 Δ :=
      mul_le_mul_of_nonneg_left K01 (by positivity)
    nlinarith
  refine (sum_le_sum each).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-- `‖Σ_t 1_C‖_∞` is small. -/
lemma SmC_one (h : Loc0 Δ j a x) (hG : IsRegular G j) (hN : 0 < N) (hc : Clean j rho0 G S)
    {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) (T1 : 1 ≤ T) (K : ℕ) {θ : ℝ} (θ0 : 0 ≤ θ)
    (hθ : ∀ k, ‖t * VV j a x * muuC G S j k‖ ≤ θ) (hθ2 : θ ≤ 1 / 2) (hK : (N:ℝ) * θ ^ K ≤ 1)
    (u : Fin N) : ‖∑ v, SmC G S j a x t u v * (ic S v : ℂ)‖
      ≤ K * (2 * T * K0 Δ) ^ K * (2 * (j:ℝ) ^ (-(6 * rho0))) + 2 * T * (j:ℝ) ^ (-rho0) := by
  have T0 : 0 ≤ T := by linarith
  have hj := j_pos h
  have K01 := K0_ge Δ
  have K00 : 0 ≤ K0 Δ := by linarith
  have hn := hc.norm
  set z : Fin N → ℂ := fun k => t * VV j a x * muuC G S j k with hz
  have dec : ∀ k, lamC G S j a x t k
      = (∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (muuC G S j k : ℂ) ^ (i + 1))
        + z k ^ K * lamC G S j a x t k := by
    intro k
    have ne := one_sub_ne ((hθ k).trans hθ2)
    have e : ∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (muuC G S j k : ℂ) ^ (i + 1)
        = t * muuC G S j k * ∑ i ∈ range K, z k ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [hz]; ring
    have gs : (∑ i ∈ range K, z k ^ i) * (1 - z k) = 1 - z k ^ K := geom_sum_mul_neg (z k) K
    have l : lamC G S j a x t k * (1 - z k) = t * muuC G S j k := by
      unfold lamC
      exact div_mul_cancel₀ _ ne
    rw [e]
    refine mul_right_cancel₀ (show 1 - z k ≠ 0 from ne) ?_
    rw [add_mul, mul_assoc (t * muuC G S j k), gs, mul_assoc (z k ^ K), l]
    ring
  set c : Fin N → ℝ := fun k => ∑ v, bbC G S j k v * ic S v with hcdef
  have ic01 : ∀ v, ic S v ^ 2 ≤ 1 := fun v => by unfold ic; split_ifs <;> norm_num
  have sumc : ∑ k, c k ^ 2 ≤ N := by
    have p := parseval_col (bbC G S j) (fun v => (ic S v : ℂ))
    have e : ∀ k, ‖∑ v, (bbC G S j k v : ℂ) * (ic S v : ℂ)‖ ^ 2 = c k ^ 2 := by
      intro k
      have : ∑ v, (bbC G S j k v : ℂ) * (ic S v : ℂ) = ((c k : ℝ) : ℂ) := by
        simp only [hcdef]; push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at p
    rw [p]
    refine (sum_le_sum fun v _ => ic01 v).trans ?_
    simp
  have sm : ∑ v, SmC G S j a x t u v * (ic S v : ℂ)
      = (∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i
            * ((∑ v, PwC G S j (i + 1) u v * ic S v : ℝ) : ℂ))
        + ∑ k, z k ^ K * lamC G S j a x t k * ((bbC G S j k u * c k : ℝ) : ℂ) := by
    have s1 : ∑ v, SmC G S j a x t u v * (ic S v : ℂ)
        = ∑ k, lamC G S j a x t k * ((bbC G S j k u * c k : ℝ) : ℂ) := by
      simp only [SmC, specMat, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simp only [hcdef]
      push_cast
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    have s2 : ∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i
          * ((∑ v, PwC G S j (i + 1) u v * ic S v : ℝ) : ℂ)
        = ∑ k, (∑ i ∈ range K, t ^ (i + 1) * VV j a x ^ i * (muuC G S j k : ℂ) ^ (i + 1))
            * ((bbC G S j k u * c k : ℝ) : ℂ) := by
      simp only [sum_mul]
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun i _ => ?_
      have : ∑ v, PwC G S j (i + 1) u v * ic S v
          = ∑ k, muuC G S j k ^ (i + 1) * (bbC G S j k u * c k) := by
        simp only [PwC, sum_mul, hcdef, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun v _ => by ring
      rw [this]
      push_cast
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [s1, s2, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← add_mul, ← dec k]
  set δ := 2 * T * (j:ℝ) ^ (-rho0) with hδ
  have δ0 : 0 ≤ δ := by
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) (-rho0)
    positivity
  set ε := 2 * (j:ℝ) ^ (-(6 * rho0)) with hε
  have ε0 : 0 ≤ ε := by
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) (-(6 * rho0))
    positivity
  have one : (1:ℝ) ≤ 2 * T * K0 Δ := by
    have := mul_le_mul T1 K01 zero_le_one T0
    linarith
  rw [sm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have each : ∀ i ∈ range K, ‖t ^ (i + 1) * VV j a x ^ i
        * ((∑ v, PwC G S j (i + 1) u v * ic S v : ℝ) : ℂ)‖ ≤ (2 * T * K0 Δ) ^ K * ε := by
      intro i hi
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have b := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht (i + 1))
        (pow_le_pow_left₀ (norm_nonneg _) (VV_le h) i) (by positivity) (by positivity))
        (PwC_one S hG (by omega) hN hc i u) (abs_nonneg _) (by positivity)
      refine b.trans ?_
      rw [← hε, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ one (mem_range.1 hi))) ε0
      rw [mul_pow, mul_pow, Nat.succ_eq_add_one, pow_succ (K0 Δ)]
      have a1 : T ^ (i + 1) * K0 Δ ^ i * 2 ^ i ≤ T ^ (i + 1) * K0 Δ ^ i * 2 ^ (i + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
      have a2 : T ^ (i + 1) * K0 Δ ^ i * 2 ^ (i + 1) * 1 ≤ T ^ (i + 1) * K0 Δ ^ i * 2 ^ (i + 1) * K0 Δ :=
        mul_le_mul_of_nonneg_left K01 (by positivity)
      refine a1.trans ((mul_one _).symm.le.trans (a2.trans (le_of_eq (by ring))))
    refine (norm_sum_le _ _).trans ((sum_le_sum each).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  · have e : ∀ k, ‖z k ^ K * lamC G S j a x t k * ((bbC G S j k u * c k : ℝ) : ℂ)‖
        ≤ θ ^ K * δ * (|bbC G S j k u| * |c k|) := by
      intro k
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hθ k) _)
        (lamC_le hn ht k ((hθ k).trans hθ2)) (norm_nonneg _) (pow_nonneg θ0 _)) (by positivity)
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => e k).trans ?_)
    rw [← mul_sum]
    have cs : ∑ k, |bbC G S j k u| * |c k| ≤ N := by
      have s1 : ∑ k, bbC G S j k u ^ 2 = 1 := by
        have := completeness (bbC G S j) u u
        simpa only [sq, if_true] using this
      have b := sum_mul_sq_le_sq_mul_sq univ (fun k => |bbC G S j k u|) (fun k => |c k|)
      simp only [sq_abs, s1, one_mul] at b
      have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      have b2 : (∑ k, |bbC G S j k u| * |c k|) ^ 2 ≤ (N:ℝ) ^ 2 :=
        b.trans (sumc.trans (by nlinarith))
      exact (sq_le_sq₀ (sum_nonneg fun _ _ => by positivity) (by positivity)).1 b2
    refine (mul_le_mul_of_nonneg_left cs (mul_nonneg (pow_nonneg θ0 _) δ0)).trans ?_
    have := mul_le_mul_of_nonneg_right hK δ0
    rw [one_mul] at this
    refine le_trans (le_of_eq (by ring)) this

end

end BoundedDegree.Local.Core.Poly
