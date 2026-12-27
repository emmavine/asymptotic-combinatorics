module

public import HamiltonDecompositions.Steps
public import HamiltonDecompositions.HamForest
public import TwoFactorizations.ZeroFreeReduction

/-!
# `ZeroFree`: the four statements which give it

* `IdentityStep`: `W_G(t)` is the sum over the linear forests (the coefficients of `Lpoly`) plus the term of the
  Hamilton cycles themselves.
* `RemainderStep`: the bound of the latter from the norm of `Y`.
* `ClusterStep`: `Lpoly = exp F` with `F = o(N)` on the disc of radius `j^(2η)`.
* `SaddleStep`: the saddle point, for any polynomial with such a logarithm, with an exponentially small extra term.

`zeroFree_of_steps` deduces `ZeroFree`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Filter Polynomial
open OneFactorizations (regs Ymat)
open TwoFactorizations (bsize NormBound edgePairs pdens)
open scoped Classical Topology

noncomputable section

/-! ## The polynomial of the linear forests -/

/-- The graph of a set of pairs. -/
def grS {N : ℕ} (S : Finset (Fin N × Fin N)) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u v => (u, v) ∈ S

/-- The sets of edges which form a linear forest. -/
def LF (N : ℕ) : Finset (Finset (Fin N × Fin N)) :=
  (edgePairs (⊤ : SimpleGraph (Fin N))).powerset.filter fun S =>
    (grS S).IsAcyclic ∧ ∀ v, Forest.dg (grS S) v ≤ 2

/-- The number of nontrivial paths. -/
def pathsS {N : ℕ} (S : Finset (Fin N × Fin N)) : ℕ := (Forest.V (grS S) 1).card / 2

/-- `L(z) = ∑_S 2^{P(S)} ∏_{e ∈ S} B_e z^{|S|}`, over the linear forests `S`. -/
def Lpoly {N : ℕ} (B : Fin N → Fin N → ℂ) : ℂ[X] :=
  ∑ S ∈ LF N, C (2 ^ pathsS S * ∏ q ∈ S, B q.1 q.2) * X ^ S.card

/-- `B = Y / N`. -/
def Bm {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) : Fin N → Fin N → ℂ := fun u v => ((Ymat G p u v / N : ℝ) : ℂ)

/-! ## The statements -/

def etaZ : ℝ := 1 / 100000

def IdentityStep : Prop :=
  ∀ N, 3 ≤ N → ∀ (G : SimpleGraph (Fin N)) (p : ℝ), (Lpoly (Bm G p)).natDegree ≤ N - 1 ∧ ∀ t : ℂ,
    aeval t (Wpoly G p) =
      (∑ s ∈ range N, (Lpoly (Bm G p)).coeff s * ((N : ℂ) * t) ^ s * ((N - 1 - s).factorial : ℂ) /
        ((N - 1).factorial : ℂ)) +
      t ^ N * ((hams N).card : ℂ)⁻¹ * ∑ F ∈ hams N, ∏ q ∈ edgePairs F, (Ymat G p q.1 q.2 : ℂ)

def RemainderStep : Prop :=
  ∀ n j, 1 ≤ n → ∀ G : SimpleGraph (Fin (2 * n + 1)), NormBound 2 n j G →
    2 * |∑ F ∈ hams (2 * n + 1), ∏ q ∈ edgePairs F, Ymat G (pdens n j) q.1 q.2| ≤
      (2 * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * n + 1 : ℕ))) ^ (2 * n + 1)

def ClusterStep : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs (2 * n + 1) (2 * j), NormBound 2 n j G →
    ∃ F : ℂ → ℂ, ∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ (2 * etaZ) → DifferentiableAt ℂ F z ∧
      (Lpoly (Bm G (pdens n j))).eval z = Complex.exp (F z) ∧ ‖F z‖ ≤ δ * (2 * n + 1 : ℕ)

def SaddleStep : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ (l : ℂ[X]) (F : ℂ → ℂ) (R : ℝ) (t : ℂ), l.natDegree ≤ N - 1 →
    4 * ‖t‖ ≤ R → (∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ F z ∧ l.eval z = Complex.exp (F z) ∧ ‖F z‖ ≤ δ * N) →
    ∀ r : ℂ, ‖r‖ ≤ Real.exp (-(2 * N)) →
      (∑ s ∈ range N, l.coeff s * t ^ s * ((N - 1 - s).factorial : ℂ) / (N : ℂ) ^ (N - s)) + r ≠ 0

/-! ## The zero-free disc -/

def HamZeroFreeDisc : Prop :=
  ∃ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    ∀ G ∈ regs (2 * n + 1) (2 * j), NormBound 2 n j G →
      ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → aeval t (Wpoly G (pdens n j)) ≠ 0

set_option maxHeartbeats 1000000 in
/-- The disc for one graph. -/
lemma disc_core (hI : IdentityStep) {N j : ℕ} (hN3 : 3 ≤ N) (G : SimpleGraph (Fin N)) (p : ℝ) (t : ℂ) (F : ℂ → ℂ)
    (δ : ℝ) (hSn : ∀ (l : ℂ[X]) (F : ℂ → ℂ) (R : ℝ) (t : ℂ), l.natDegree ≤ N - 1 →
      4 * ‖t‖ ≤ R → (∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ F z ∧ l.eval z = Complex.exp (F z) ∧ ‖F z‖ ≤ δ * N) →
      ∀ r : ℂ, ‖r‖ ≤ Real.exp (-(2 * N)) →
        (∑ s ∈ range N, l.coeff s * t ^ s * ((N - 1 - s).factorial : ℂ) / (N : ℂ) ^ (N - s)) + r ≠ 0)
    (hF : ∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ (2 * etaZ) → DifferentiableAt ℂ F z ∧
      (Lpoly (Bm G p)).eval z = Complex.exp (F z) ∧ ‖F z‖ ≤ δ * N)
    (hrem : 2 * |∑ F ∈ hams N, ∏ q ∈ edgePairs F, Ymat G p q.1 q.2| ≤
      (2 * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) * N)) ^ N)
    (hj1 : (1 : ℝ) ≤ j) (hje : (4 : ℝ) ≤ (j : ℝ) ^ etaZ)
    (h7 : 4 * Real.exp 2 ≤ (j : ℝ) ^ (1 / 3 - etaZ)) (ht : ‖t‖ ≤ (j : ℝ) ^ etaZ) :
    aeval t (Wpoly G p) ≠ 0 := by
  obtain ⟨hdeg, hid⟩ := hI N hN3 G p
  have hj0 : (0 : ℝ) < j := by linarith
  have htR : 4 * ‖t‖ ≤ (j : ℝ) ^ (2 * etaZ) := by
    rw [two_mul etaZ, Real.rpow_add hj0]
    exact mul_le_mul hje ht (norm_nonneg _) (by positivity)
  set l := Lpoly (Bm G p) with hl
  set Q : ℂ := ∑ F ∈ hams N, ∏ q ∈ edgePairs F, (Ymat G p q.1 q.2 : ℂ) with hQ
  set r : ℂ := t ^ N * (2 * Q) / (N : ℂ) ^ N with hr
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hQn : 2 * ‖Q‖ ≤ (2 * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) * N)) ^ N := by
    have e : Q = ((∑ F ∈ hams N, ∏ q ∈ edgePairs F, Ymat G p q.1 q.2 : ℝ) : ℂ) := by
      rw [hQ]; push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hrem
  have hrn : ‖r‖ ≤ Real.exp (-(2 * N)) := by
    have e1 : ‖r‖ = ‖t‖ ^ N * (2 * ‖Q‖) / (N : ℝ) ^ N := by
      rw [hr, norm_div, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_two, Complex.norm_natCast]
    have e2 : ‖t‖ ^ N * (2 * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) * N)) ^ N / (N : ℝ) ^ N =
        (‖t‖ * (4 * (j : ℝ) ^ (-(1 / 3 : ℝ)))) ^ N := by
      rw [← mul_pow, ← div_pow]
      congr 1
      field_simp
      ring
    have h6 : ‖t‖ * (4 * (j : ℝ) ^ (-(1 / 3 : ℝ))) ≤ Real.exp (-2) := by
      have h8 : (j : ℝ) ^ etaZ * (j : ℝ) ^ (-(1 / 3 : ℝ)) = ((j : ℝ) ^ (1 / 3 - etaZ))⁻¹ := by
        rw [← Real.rpow_add hj0, ← Real.rpow_neg hj0.le]
        congr 1
        ring
      have h9 : ((j : ℝ) ^ (1 / 3 - etaZ))⁻¹ ≤ (4 * Real.exp 2)⁻¹ := inv_anti₀ (by positivity) h7
      have h10 := mul_le_mul_of_nonneg_right ht
        (show (0 : ℝ) ≤ 4 * (j : ℝ) ^ (-(1 / 3 : ℝ)) by positivity)
      refine h10.trans ?_
      rw [mul_left_comm, h8, Real.exp_neg]
      refine (mul_le_mul_of_nonneg_left h9 (by norm_num)).trans_eq ?_
      field_simp
    rw [e1]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQn (by positivity))
      (by positivity)).trans ?_
    rw [e2]
    refine (pow_le_pow_left₀ (by positivity) h6 N).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have key := hSn l F _ t hdeg htR hF r hrn
  have hfac : ((N - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hcard : ((hams N).card : ℂ) = ((N - 1).factorial : ℂ) / 2 := by
    have h := hamCount N hN3
    have h' := congrArg (fun m : ℕ => (m : ℂ)) h
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h'
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact h'
  have hW : aeval t (Wpoly G p) * (((N - 1).factorial : ℂ) / (N : ℂ) ^ N) =
      (∑ s ∈ range N, l.coeff s * t ^ s * ((N - 1 - s).factorial : ℂ) / (N : ℂ) ^ (N - s)) + r := by
    rw [hid t, add_mul, sum_mul]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · refine sum_congr rfl fun s hs => ?_
      rw [mem_range] at hs
      have e : (N : ℂ) ^ N = (N : ℂ) ^ (N - s) * (N : ℂ) ^ s := by rw [← pow_add]; congr 1; omega
      rw [e, mul_pow]
      field_simp
    · rw [hcard, hr]
      field_simp
  intro h0
  rw [h0, zero_mul] at hW
  exact key hW.symm

theorem disc_of_steps (hI : IdentityStep) (hR : RemainderStep) (hC : ClusterStep) (hS : SaddleStep) :
    HamZeroFreeDisc := by
  obtain ⟨δ, hδ, hS⟩ := hS
  have hη : (0 : ℝ) < etaZ := by norm_num [etaZ]
  refine ⟨etaZ, hη, ?_⟩
  have hb : Tendsto (fun n => (bsize n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp TwoFactorizations.tendsto_bsize
  have h1 : Tendsto (fun n => (bsize n : ℝ) ^ etaZ) atTop atTop := (tendsto_rpow_atTop hη).comp hb
  have h2 : Tendsto (fun n => (bsize n : ℝ) ^ (1 / 3 - etaZ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [etaZ])).comp hb
  have hN : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  filter_upwards [hC δ hδ, hN.eventually hS, h1.eventually_ge_atTop 4,
    h2.eventually_ge_atTop (4 * Real.exp 2), TwoFactorizations.tendsto_bsize.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with n hn hSn h4 h5 hb1 hn1 j hj hjn G hG hNB t ht
  obtain ⟨F, hF⟩ := hn j hj hjn G hG hNB
  have hN3 : 3 ≤ 2 * n + 1 := by omega
  have hbj : (bsize n : ℝ) ≤ j := by exact_mod_cast hj
  exact disc_core hI hN3 G (pdens n j) t F δ hSn hF (hR n j hn1 G hNB) (by exact_mod_cast hb1.trans hj)
    (h4.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hbj hη.le))
    (h5.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hbj (by norm_num [etaZ]))) ht

/-! ## From the disc to `ZeroFree` -/

theorem natDegree_Wpoly_le_ham {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) : (Wpoly G p).natDegree ≤ N := by
  unfold Wpoly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun q _ => ?_).trans ?_
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · simpa using TwoFactorizations.card_edgePairs_le_of_mem (hams_sub hF)

theorem eval_zero_Wpoly_ham {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) (h : (Wpoly G p).eval 0 ≠ 0) :
    (Wpoly G p).eval 0 = 1 := by
  have e : (Wpoly G p).eval 0 = ((hams N).card : ℝ)⁻¹ * (hams N).card := by
    simp [Wpoly, eval_finsetSum, eval_prod]
  rw [e] at h ⊢
  exact inv_mul_cancel₀ fun hc => h (by rw [hc]; simp)

theorem zeroFree_of_disc (h : HamZeroFreeDisc) : ZeroFree := by
  obtain ⟨η, hη, h⟩ := h
  set L : ℕ := ⌈1000 / η⌉₊ with hL
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 200 * 5 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ n j : ℕ, 1 ≤ bsize n → bsize n ≤ j →
      ((2 * n + 1 : ℕ) : ℝ) ^ 5 ≤ c * (j : ℝ) ^ m :=
    ⟨_, fun n j h hj => by rw [hm]; exact TwoFactorizations.pow_le_of_bsize_le h hj 5⟩
  refine ⟨η, hη, L, 2 * c, ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp TwoFactorizations.tendsto_bsize)
  filter_upwards [h, hlim.eventually_ge_atTop 2, TwoFactorizations.tendsto_bsize.eventually_ge_atTop 1]
    with n hn h2 hb j hj hjd G hG hNB
  have hz := hn j hj hjd G hG hNB
  refine ⟨hz, ?_⟩
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.trans hj
  have hR : (2 : ℝ) ≤ (j : ℝ) ^ η :=
    h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη.le)
  have h0 : (Wpoly G (pdens n j)).eval 0 = 1 := by
    refine eval_zero_Wpoly_ham G _ fun h0 => hz 0 (by rw [norm_zero]; positivity) ?_
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, h0, map_zero]
  unfold Ptaylor
  refine (OneFactorizations.log_eval_one_approx _ h0 _ hR hz L).trans ?_
  have hLη : (m : ℝ) ≤ η * ((L + 1 : ℕ) : ℝ) := by
    have h1 : 1000 / η ≤ L := by rw [hL]; exact Nat.le_ceil _
    rw [div_le_iff₀ hη] at h1
    have h2 : (m : ℝ) = 1000 := by rw [hm]; norm_num
    rw [h2]
    push_cast
    linarith
  have hpow : (j : ℝ) ^ m ≤ ((j : ℝ) ^ η) ^ (L + 1) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 hLη
  have hN := hc n j hb hj
  have hN0 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n + 1)
  have hdeg : ((Wpoly G (pdens n j)).natDegree : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast natDegree_Wpoly_le_ham G (pdens n j)
  have hc0 : 0 ≤ c := by
    have h2' : (0 : ℝ) < (j : ℝ) ^ m := pow_pos (by linarith) _
    exact (pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos hN0 5) hN) h2'.le).le
  have hN5 : ((2 * n + 1 : ℕ) : ℝ) ^ 5 ≤ c * ((j : ℝ) ^ η) ^ (L + 1) :=
    hN.trans (mul_le_mul_of_nonneg_left hpow hc0)
  have hX : (0 : ℝ) < ((j : ℝ) ^ η) ^ (L + 1) := by positivity
  rw [inv_pow]
  generalize ((j : ℝ) ^ η) ^ (L + 1) = X at hN5 hX ⊢
  generalize ((2 * n + 1 : ℕ) : ℝ) = N at hN5 hN0 hdeg ⊢
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hX (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hdeg (pow_nonneg hN0.le 4)
  rw [← pow_succ'] at h1
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans hN5) two_pos.le

theorem zeroFree_of_steps (hI : IdentityStep) (hR : RemainderStep) (hC : ClusterStep) (hS : SaddleStep) :
    ZeroFree := zeroFree_of_disc (disc_of_steps hI hR hC hS)

end

end HamiltonDecompositions
