module

public import LatinSeq.ZeroFree.Poly
public import LatinSeq.ZeroFree.Saddle
public import OneFactorizations.SaddlePoint.Main

@[expose] public section

/-!
# `ZeroFree`

The matching polynomial of `K_{n,n}` has a small holomorphic logarithm (`ClusterExpansion.core` applied to the
dilation), hence `Wpoly` has no zero on the disc of radius `j ^ η` (Gamma identity and saddle point).

Origin. The Gaussian representation, the passage to perfect matchings by a Gamma variable and the use of the cluster
expansion (`OneFactorizations/ClusterExpansion/`) follow Mira, preprint hexagon:2612.02237v1, Appendix A; the Gaussian and
Gamma identities are those of Divoux and Wang, arXiv:2610.23755, Lemmas 3.4 and 3.5 and proof of Proposition 3.8.
-/

namespace LatinSeq.ZeroFree

open Finset Filter Equiv Polynomial MeasureTheory Metric Matrix OneFactorizations.ClusterExpansion
open Set (Ioi Icc)
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

variable {n j : ℕ}

/-! ## The matrix -/

/-- `Y / n`. -/
def Bm (n j : ℕ) (G : Bip n) (u v : Fin n) : ℝ := Ymat G (pdens n j) u v / n

/-- The dilation of `Y / n`, over `ℂ`. -/
def Bmat (n j : ℕ) (G : Bip n) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  Matrix.of fun u v => ((Ad (Bm n j G) u v : ℝ) : ℂ)

lemma sum_split_sides (f : Fin (n + n) → ℝ) : ∑ w, f w = (∑ c, f (lft c)) + ∑ s, f (rgt s) :=
  Fin.sum_univ_add f

lemma Bm_row (hj : 0 < j) (hjn : j ≤ n) {G : Bip n} (hG : G ∈ regs n j) (a : Fin n) (R : Fin n → Prop)
    (hR : (univ.filter R).card = j) :
    ∑ v, ((if R v then (pdens n j)⁻¹ else 0) - 1) / (n : ℝ) = 0 ∧
      ∑ v, |((if R v then (pdens n j)⁻¹ else 0) - 1) / (n : ℝ)| ≤ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hj hjn
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hpinv : (pdens n j)⁻¹ = n / j := by rw [pdens, inv_div]
  have hp1 : 1 ≤ (pdens n j)⁻¹ := by
    rw [hpinv, one_le_div hj0]; exact_mod_cast hjn
  have hsplit : ∀ f : ℝ → ℝ, ∑ v, f ((if R v then (pdens n j)⁻¹ else 0) - 1) =
      j * f ((pdens n j)⁻¹ - 1) + (n - j) * f (-1) := by
    intro f
    rw [← sum_filter_add_sum_filter_not univ R]
    have h1 : ∑ v ∈ univ.filter R, f ((if R v then (pdens n j)⁻¹ else 0) - 1) =
        j * f ((pdens n j)⁻¹ - 1) := by
      rw [sum_congr rfl (g := fun _ => f ((pdens n j)⁻¹ - 1)), sum_const, hR, nsmul_eq_mul]
      intro v hv
      rw [if_pos (mem_filter.1 hv).2]
    have h2 : ∑ v ∈ univ.filter (fun v => ¬R v), f ((if R v then (pdens n j)⁻¹ else 0) - 1) =
        (n - j) * f (-1) := by
      have hc : (univ.filter fun v => ¬R v).card = n - j := by
        have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) R
        rw [hR, card_univ, Fintype.card_fin] at h
        omega
      rw [sum_congr rfl (g := fun _ => f (-1)), sum_const, hc, nsmul_eq_mul, Nat.cast_sub hjn]
      intro v hv
      rw [if_neg (mem_filter.1 hv).2, zero_sub]
    rw [h1, h2]
  have hjp : (j : ℝ) * (pdens n j)⁻¹ = n := by rw [hpinv]; field_simp
  constructor
  · rw [← sum_div, hsplit (fun x => x)]
    have : (j : ℝ) * ((pdens n j)⁻¹ - 1) + (n - j) * -1 = 0 := by linear_combination hjp
    rw [this, zero_div]
  · simp only [abs_div, Nat.abs_cast]
    rw [← sum_div, div_le_iff₀ hn0, hsplit (fun x => |x|),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (pdens n j)⁻¹ - 1), abs_neg, abs_one]
    have h2 : (j : ℝ) * ((pdens n j)⁻¹ - 1) = n - j := by linear_combination hjp
    rw [h2, mul_one]
    linarith

lemma Ad_rows (hj : 0 < j) (hjn : j ≤ n) {G : Bip n} (hG : G ∈ regs n j) (u : Fin (n + n)) :
    ∑ v, Ad (Bm n j G) u v = 0 ∧ ∑ v, |Ad (Bm n j G) u v| ≤ 2 := by
  have h := (mem_filter.1 hG).2
  induction u using side_cases with
  | hl c =>
    simp only [sum_split_sides, Ad_ll, Ad_lr, sum_const_zero, zero_add, abs_zero]
    exact Bm_row hj hjn hG c (G c) (h.1 c)
  | hr s =>
    simp only [sum_split_sides, Ad_rl, Ad_rr, sum_const_zero, add_zero, abs_zero]
    exact Bm_row hj hjn hG s (fun c => G c s) (h.2 s)

/-- The transpose has the same norm bound. -/
lemma transpose_bound (B : Fin n → Fin n → ℝ) (c : ℝ)
    (h : ∀ x : Fin n → ℝ, ∑ u, (∑ v, B u v * x v) ^ 2 ≤ c ^ 2 * ∑ u, x u ^ 2) (y : Fin n → ℝ) :
    ∑ v, (∑ u, B u v * y u) ^ 2 ≤ c ^ 2 * ∑ u, y u ^ 2 := by
  set z : Fin n → ℝ := fun v => ∑ u, B u v * y u with hz
  set S := ∑ v, z v ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have e : S = ∑ u, y u * ∑ v, B u v * z v := by
    have h1 : S = ∑ v, ∑ u, B u v * y u * z v := by
      rw [hS]; refine sum_congr rfl fun v _ => ?_
      rw [sq, ← sum_mul]
    rw [h1, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  have h2 : S ^ 2 ≤ (∑ u, y u ^ 2) * (c ^ 2 * S) := by
    conv_lhs => rw [e]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (h z) (sum_nonneg fun _ _ => sq_nonneg _))
  change S ≤ _
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  · refine le_of_mul_le_mul_right ?_ h0
    linear_combination h2

lemma Ad_bound {G : Bip n} (h : NormBound 2 n j G) (x : Fin (n + n) → ℝ) :
    ∑ u, (∑ v, Ad (Bm n j G) u v * x v) ^ 2 ≤ (2 * (j : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2 := by
  set c := 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) with hc
  have h1 : ∀ y : Fin n → ℝ, ∑ u, (∑ v, Bm n j G u v * y v) ^ 2 ≤ c ^ 2 * ∑ u, y u ^ 2 := h
  have h2 := transpose_bound _ _ h1
  rw [sum_split_sides, sum_split_sides fun u => x u ^ 2]
  simp only [sum_split_sides (fun v => Ad (Bm n j G) _ v * x v), Ad_ll, Ad_lr, Ad_rl, Ad_rr, zero_mul,
    sum_const_zero, zero_add, add_zero]
  refine (add_le_add (h1 fun s => x (rgt s)) (h2 fun c => x (lft c))).trans_eq ?_
  ring

lemma norm_Bmat {G : Bip n} (h : NormBound 2 n j G) : ‖Bmat n j G‖ ≤ 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) := by
  set c := 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) with hc
  have hc0 : 0 ≤ c := mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x => ?_
  have key : ∑ u, ‖(Bmat n j G *ᵥ x.ofLp) u‖ ^ 2 ≤ c ^ 2 * ∑ u, ‖x.ofLp u‖ ^ 2 := by
    have h1 : ∀ u, ‖(Bmat n j G *ᵥ x.ofLp) u‖ ^ 2 =
        (∑ v, Ad (Bm n j G) u v * (x.ofLp v).re) ^ 2 + (∑ v, Ad (Bm n j G) u v * (x.ofLp v).im) ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      simp only [mulVec, dotProduct, Bmat, of_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have h2 : ∀ u, ‖x.ofLp u‖ ^ 2 = (x.ofLp u).re ^ 2 + (x.ofLp u).im ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    simp only [h1, h2, sum_add_distrib, mul_add]
    exact add_le_add (Ad_bound h fun v => (x.ofLp v).re) (Ad_bound h fun v => (x.ofLp v).im)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) key)).trans_eq ?_
  · exact sum_congr rfl fun u _ => by rw [ofLp_toEuclideanCLM]
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0]

/-! ## The logarithm of the matching polynomial -/

def etaR : ℝ := 1 / 20000

theorem rookDisc : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    ∀ G ∈ regs n j, NormBound 2 n j G →
      ∃ f : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ etaR → DifferentiableAt ℂ f z) ∧
        ∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ etaR →
          aeval z (rookB (Bm n j G)) = Complex.exp (f z) ∧ ‖f z‖ ≤ ε * n := by
  intro ε hε
  set η : ℝ := etaR with hηd
  have hη : η = 1 / 20000 := hηd
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 500 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = K * 4 ^ K := ⟨_, rfl⟩
  have hpow : ∀ a : ℝ, a < 0 → ∀ c : ℝ, ∀ t > (0 : ℝ), ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ t := by
    intro a ha c t ht
    have h := (tendsto_rpow_neg_atTop (y := -a) (by linarith)).const_mul c
    rw [neg_neg, mul_zero] at h
    exact h.eventually_le_const ht
  have hbig : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧
      4 * x ^ (η - 1 / 3) ≤ 1 / 2 ∧
      Real.sqrt 24 * x ^ ((η - 1 / 3) / 2) ≤ 1 / 16 ∧
      256 * Real.sqrt 24 * x ^ (1 / 20 + (η - 1 / 3) / 2) ≤ 1 ∧
      C + 1 ≤ x ^ (1 / 40 : ℝ) ∧
      2 ^ 1104 * x ^ (100 + (η - 1 / 3) * 501) ≤ 1 ∧
      4 * x ^ (η - 1 / 3) + 384 * Real.sqrt 24 ^ 3 * x ^ ((η - 1 / 3) / 2 * 3) ≤ ε / 2 := by
    have hε2 : 0 < ε / 4 := by positivity
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hpow (η - 1 / 3) (by rw [hη]; norm_num) 4 (1 / 2) (by norm_num),
      hpow ((η - 1 / 3) / 2) (by rw [hη]; norm_num) (Real.sqrt 24) (1 / 16) (by norm_num),
      hpow (1 / 20 + (η - 1 / 3) / 2) (by rw [hη]; norm_num) (256 * Real.sqrt 24) 1 one_pos,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).eventually_ge_atTop (C + 1),
      hpow (100 + (η - 1 / 3) * 501) (by rw [hη]; norm_num) (2 ^ 1104) 1 one_pos,
      hpow (η - 1 / 3) (by rw [hη]; norm_num) 4 (ε / 4) hε2,
      hpow ((η - 1 / 3) / 2 * 3) (by rw [hη]; norm_num) (384 * Real.sqrt 24 ^ 3) (ε / 4) hε2]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, by linarith⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 hbig
  have hb : ∀ᶠ n in atTop, x0 ≤ (bsize n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_bsize).eventually_ge_atTop x0
  filter_upwards [hb, eventually_gt_atTop 0] with n hn hn0 j hj hjn G hG hNB
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx0 (j : ℝ) (hn.trans (by exact_mod_cast hj))
  set x : ℝ := (j : ℝ) with hx
  have hx0' : 0 < x := lt_of_lt_of_le one_pos h1
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := hx0'
    exact_mod_cast this
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hNx : Real.sqrt ((n + n : ℕ) : ℝ) ≤ 2 ^ 101 * x ^ (100 : ℕ) := by
    have h8 : (n : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * x := by
      have h9 := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 200))
      have h10 : (bsize n : ℝ) ≤ x := by rw [hx]; exact_mod_cast hj
      have h11 : (n : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := h9
      linarith
    have h12 := pow_le_pow_left₀ (Real.rpow_nonneg hn0'.le _) h8 200
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0'.le] at h12
    norm_num only at h12
    rw [Real.rpow_one] at h12
    rw [Real.sqrt_le_left (by positivity)]
    have h13 : ((n + n : ℕ) : ℝ) = 2 * n := by push_cast; ring
    have e : ((2 : ℝ) ^ 101 * x ^ 100) ^ 2 = 4 * ((2 * x) ^ 200) := by
      rw [mul_pow (2 : ℝ) x 200, mul_pow ((2 : ℝ) ^ 101), ← pow_mul, ← pow_mul,
        show (101 * 2 : ℕ) = 200 + 2 from rfl, pow_add, show (100 * 2 : ℕ) = 200 from rfl]
      ring
    have h14 : (n : ℝ) ≤ (2 * x) ^ 200 := by
      refine h12.trans_eq ?_
      rw [mul_pow]
    rw [h13, e]
    have h15 : (0 : ℝ) ≤ (2 * x) ^ 200 := pow_nonneg (by linarith) _
    linarith
  set R : ℝ := 2 * x ^ η with hR
  set β0 : ℝ := 2 * x ^ (-(1 / 3 : ℝ)) with hβ
  set w : ℝ := 4 * x ^ (η - 1 / 3) with hw
  have hxη : 1 ≤ x ^ η := Real.one_le_rpow h1 (by rw [hη]; norm_num)
  have hwR : w = R * β0 := by
    rw [hw, hR, hβ, sub_eq_add_neg, Real.rpow_add hx0']; ring
  have hw0 : 0 < w := by rw [hw]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hx0' _)
  set ρ : ℝ := Real.sqrt (6 * w) with hρ
  have hρx : ρ = Real.sqrt 24 * x ^ ((η - 1 / 3) / 2) := by
    have e : 6 * w = 24 * x ^ (η - 1 / 3) := by rw [hw]; ring
    rw [hρ, e, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ (η - 1 / 3)),
      ← Real.rpow_mul hx0'.le, mul_one_div]
  set L : ℝ := x ^ (1 / 20 : ℝ) with hL
  have hLρ : 256 * L * ρ ≤ 1 := by
    have e : 256 * L * ρ = 256 * Real.sqrt 24 * x ^ (1 / 20 + (η - 1 / 3) / 2) := by
      rw [hL, hρx, Real.rpow_add hx0']; ring
    rw [e]; exact h4
  have hrowL : (∑ i ∈ range K, (2 * R) ^ (i + 1)) + Real.sqrt ((n + n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ L := by
    have h2R : 1 ≤ 2 * R := by rw [hR]; linarith
    have hs1 : ∑ i ∈ range K, (2 * R) ^ (i + 1) ≤ C * x ^ (1 / 40 : ℝ) := by
      have h9 : ∑ i ∈ range K, (2 * R) ^ (i + 1) ≤ K * (2 * R) ^ K := by
        refine (sum_le_sum fun i hi => pow_le_pow_right₀ h2R (mem_range.1 hi)).trans_eq ?_
        rw [sum_const, card_range, nsmul_eq_mul]
      have h10 : (x ^ η) ^ K = x ^ (1 / 40 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0'.le]
        congr 1
        rw [hη, hK]; norm_num
      have h11 : (2 * R) ^ K = 4 ^ K * x ^ (1 / 40 : ℝ) := by
        rw [hR, ← mul_assoc, mul_pow, h10, show (2 : ℝ) * 2 = 4 by norm_num]
      refine h9.trans_eq ?_
      rw [h11, hC, mul_assoc]
    have hs2 : Real.sqrt ((n + n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ 1 := by
      have h9 : Real.sqrt ((n + n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ 2 ^ 101 * x ^ (100 : ℕ) * w ^ K * (2 * w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNx (pow_nonneg hw0.le _))
          (by positivity)
      have h10 : x ^ (100 : ℕ) * (x ^ (η - 1 / 3)) ^ 501 = x ^ (100 + (η - 1 / 3) * 501) := by
        rw [← Real.rpow_natCast x 100, ← Real.rpow_natCast (x ^ (η - 1 / 3)) 501,
          ← Real.rpow_mul hx0'.le, ← Real.rpow_add hx0']
        norm_num only
      have h11 : 2 ^ 101 * x ^ (100 : ℕ) * w ^ K * (2 * w) =
          2 ^ 101 * 2 * 4 ^ 501 * (x ^ (100 : ℕ) * (x ^ (η - 1 / 3)) ^ 501) := by
        have e : w ^ K * (2 * w) = 2 * w ^ 501 := by
          rw [show (501 : ℕ) = K + 1 by omega, pow_succ w K]; ring
        have e' : w ^ 501 = 4 ^ 501 * (x ^ (η - 1 / 3)) ^ 501 := by rw [hw, mul_pow]
        rw [mul_assoc (2 ^ 101 * x ^ (100 : ℕ)), e, e']
        ring
      have h12 : (2 : ℝ) ^ 101 * 2 * 4 ^ 501 = 2 ^ 1104 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show (1104 : ℕ) = 101 + 1 + 2 * 501 from rfl,
          pow_add, pow_add, pow_one]
      refine h9.trans ?_
      rw [h11, h10, h12]
      exact h6
    have h17 : C * x ^ (1 / 40 : ℝ) + 1 ≤ L := by
      have h18 : 1 ≤ x ^ (1 / 40 : ℝ) := Real.one_le_rpow h1 (by norm_num)
      have h19 : L = x ^ (1 / 40 : ℝ) * x ^ (1 / 40 : ℝ) := by
        rw [hL, ← Real.rpow_add hx0']; norm_num
      have h20 := mul_le_mul_of_nonneg_right h5 (zero_le_one.trans h18)
      rw [h19]
      linarith
    linarith
  have hρ1 : ρ ≤ 1 / 16 := hρx ▸ h3
  have hBsym : (Bmat n j G)ᵀ = Bmat n j G := by
    ext a b
    simp only [transpose_apply, Bmat, of_apply]
    rw [Ad_symm]
  have hrow0 : ∀ d, ∑ c, Bmat n j G c d = 0 := fun d => by
    simp only [Bmat, of_apply, Ad_symm (Bm n j G) _ d]
    rw [← Complex.ofReal_sum, (Ad_rows hj0 hjn hG d).1, Complex.ofReal_zero]
  have hrow : ∀ a, ∑ b, ‖Bmat n j G a b‖ ≤ 2 := fun a => by
    simp only [Bmat, of_apply, Complex.norm_real, Real.norm_eq_abs]
    exact (Ad_rows hj0 hjn hG a).2
  have h2R : 1 ≤ 2 * R := by rw [hR]; linarith
  obtain ⟨f, hf, hR'⟩ := core (Bmat n j G) hBsym hrow0 hrow β0 (norm_Bmat hNB) R w ρ L K h2R hwR
    hw0 h2 hρ hρ1 hLρ hrowL
  have hin : ∀ z : ℂ, ‖z‖ ≤ x ^ η → z ∈ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff, hR]
    linarith
  refine ⟨f, fun z hz => hf z (hin z hz), fun z hz => ?_⟩
  obtain ⟨e, hb'⟩ := hR' z (hin z hz)
  refine ⟨(by rw [← rookD_eq, aeval_rookD]; exact e), hb'.trans ?_⟩
  have e3 : ρ ^ 3 = Real.sqrt 24 ^ 3 * x ^ ((η - 1 / 3) / 2 * 3) := by
    rw [hρx, mul_pow, ← Real.rpow_natCast (x ^ ((η - 1 / 3) / 2)) 3, ← Real.rpow_mul hx0'.le]
    norm_num only
  have h8 : w + 384 * ρ ^ 3 ≤ ε / 2 := by
    refine le_trans (le_of_eq ?_) h7
    rw [e3, hw]; ring
  have h9 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) (n + n))
  refine h9.trans_eq ?_
  push_cast
  ring

/-! ## No zero of `Wpoly` -/

theorem zeroFreeDisc : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs n j, NormBound 2 n j G →
    ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ (etaR / 2) → aeval t (Wpoly G (pdens n j)) ≠ 0 := by
  set η : ℝ := etaR with hηd
  have hη : 0 < η := by rw [hηd, etaR]; norm_num
  have hη2 : 0 < η / 2 := by positivity
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη2).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  set δ : ℝ := OneFactorizations.Saddle.δ with hδ
  have hδ0 : 0 < δ := by rw [hδ, OneFactorizations.Saddle.δ]; norm_num
  filter_upwards [rookDisc (δ / 2) (by positivity), hlim.eventually_ge_atTop 1000,
    integral_ne_zero', eventually_gt_atTop 0] with n hn hbig hsad hn0 j hj hjn G hG hNB t ht
  obtain ⟨f, hf, hR⟩ := hn j hj hjn G hG hNB
  rw [← hηd] at hf hR
  set ρ : ℝ := (j : ℝ) ^ (η / 2) with hρ
  have hρ1 : 1000 ≤ ρ :=
    hbig.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη2.le)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ1
  have hsq : (j : ℝ) ^ η = ρ * ρ := by
    rw [hρ, ← Real.rpow_add' (Nat.cast_nonneg _) (by linarith : η / 2 + η / 2 ≠ 0), add_halves]
  rw [hsq] at hf hR
  set R := rookB (Bm n j G) with hRdef
  set g : ℝ → ℂ := fun x => aeval (t / x) R with hg
  have hin : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖t / z‖ ≤ ρ * ρ ∧ z ≠ 0 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at h1
    have h2 : 1 / 2 ≤ ‖z‖ := by linarith
    have hz0 : 0 < ‖z‖ := by linarith
    refine ⟨?_, norm_pos_iff.1 hz0⟩
    rw [norm_div, div_le_iff₀ hz0]
    have h3 := mul_le_mul_of_nonneg_right hρ1 hρ0.le
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ρ * ρ by positivity)
    linarith
  set q : ℂ[X] := R.map (algebraMap ℝ ℂ) with hq
  have hqa : ∀ z : ℂ, q.eval z = aeval z R := fun z => by rw [hq, eval_map, aeval_def]
  have hn0r : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hco : ∀ k, ‖(R.coeff k : ℂ)‖ ≤ Real.exp (δ * n) / (ρ * ρ) ^ k := by
    intro k
    have e : (R.coeff k : ℂ) = q.coeff k := by rw [hq, coeff_map]; rfl
    rw [e]
    refine OneFactorizations.norm_coeff_le q k _ _ (by positivity) fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨h1, h2⟩ := hR z hz.le
    rw [hqa, h1, Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans (h2.trans (mul_le_mul_of_nonneg_right (by linarith) hn0r))
  have htail : ∀ x : ℝ, 0 < x →
      ‖g x‖ ≤ Real.exp (δ * n) * (n + 1) * (1 + 1 / 1000 / x) ^ n := by
    intro x hx
    have hdR : R.natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_rookB_le _)
    have hterm : ∀ k ∈ range (n + 1), ‖R.coeff k • (t / x) ^ k‖ ≤
        Real.exp (δ * n) * (1 + 1 / 1000 / x) ^ n := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : ‖t / x‖ / (ρ * ρ) ≤ 1 / 1000 / x := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_right_comm]
        refine div_le_div_of_nonneg_right ?_ hx.le
        rw [div_le_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right hρ1 hρ0.le
        linarith
      have h3 : (‖t / x‖ / (ρ * ρ)) ^ k ≤ (1 + 1 / 1000 / x) ^ n := by
        have h4 : (0 : ℝ) ≤ 1 / 1000 / x := by positivity
        refine (pow_le_pow_left₀ (by positivity) (h1.trans (le_add_of_nonneg_left zero_le_one)) k).trans ?_
        exact pow_le_pow_right₀ (le_add_of_nonneg_right h4) (Nat.le_of_lt_succ hk)
      rw [Complex.real_smul, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_right (hco k) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
    simp only [hg]
    rw [aeval_eq_sum_range' hdR]
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨hint, hid⟩ := gamma_identity hn0 G (pdens n j) t
  have hne := hsad g (fun z => f (t / z))
    (fun z hz => by
      obtain ⟨h1, h2⟩ := hin z hz
      exact (hf _ h1).comp z ((differentiableAt_const t).div differentiableAt_id h2))
    (fun z hz => (hR _ (hin z hz).1).2.trans_eq (by ring))
    (fun x hx => by
      have hx' : (x : ℂ) ∈ closedBall (1 : ℂ) (1 / 2) := by
        rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hx.1, hx.2]
      exact (hR _ (hin _ hx').1).1)
    htail hint
  intro h0
  apply hne
  exact hid.trans (by rw [h0, mul_zero])

/-! ## The Taylor approximation -/

theorem zeroFree : LatinSeq.ZeroFree := by
  set η : ℝ := etaR / 2 with hηd
  have hη : 0 < η := by rw [hηd, etaR]; norm_num
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 200 * 5 := ⟨_, rfl⟩
  set c : ℝ := 2 ^ (200 * 5) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨η, hη, ⌈1000 / η⌉₊, 2 * c, fun L hL => ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  filter_upwards [zeroFreeDisc, hlim.eventually_ge_atTop 2, tendsto_bsize.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn h2 hb hn0 j hj hjn G hG hNB
  have hz : ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → aeval t (Wpoly G (pdens n j)) ≠ 0 := hn j hj hjn G hG hNB
  refine ⟨hz, ?_⟩
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.trans hj
  have hR : (2 : ℝ) ≤ (j : ℝ) ^ η :=
    h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη.le)
  have h0 : (Wpoly G (pdens n j)).eval 0 = 1 := by
    have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp [Wpoly, eval_finsetSum, eval_prod, Fintype.card_perm, h]
  refine (OneFactorizations.log_eval_one_approx _ h0 _ hR hz L).trans ?_
  have hLη : (m : ℝ) ≤ η * ((L + 1 : ℕ) : ℝ) := by
    have h1 : 1000 / η ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
    rw [div_le_iff₀ hη] at h1
    have h2 : (m : ℝ) = 1000 := by rw [hm]; norm_num
    rw [h2]
    push_cast
    linarith
  have hpow : (j : ℝ) ^ m ≤ ((j : ℝ) ^ η) ^ (L + 1) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 hLη
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hN : (n : ℝ) ^ 5 ≤ c * (j : ℝ) ^ m := by
    have h8 : (n : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * j := by
      have h9 := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 200))
      have h10 : (bsize n : ℝ) ≤ j := by exact_mod_cast hj
      have h11 : (n : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := h9
      linarith
    have e : ((n : ℝ) ^ ((1 : ℝ) / 200)) ^ (200 * 5) = (n : ℝ) ^ 5 := by
      rw [pow_mul, one_div, show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num,
        Real.rpow_inv_natCast_pow hn0'.le (by norm_num)]
    rw [← e, hc, hm, ← mul_pow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hn0'.le _) h8 _
  have hdeg : ((Wpoly G (pdens n j)).natDegree : ℝ) ≤ n := by
    exact_mod_cast natDegree_Wpoly_le hn0 G (pdens n j)
  have hN5 : (n : ℝ) ^ 5 ≤ c * ((j : ℝ) ^ η) ^ (L + 1) :=
    hN.trans (mul_le_mul_of_nonneg_left hpow hc0)
  have hX : (0 : ℝ) < ((j : ℝ) ^ η) ^ (L + 1) := by positivity
  rw [inv_pow]
  generalize ((j : ℝ) ^ η) ^ (L + 1) = X at hN5 hX ⊢
  generalize (n : ℝ) = N at hN5 hn0' hdeg ⊢
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hX (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hdeg (pow_nonneg hn0'.le 4)
  rw [← pow_succ'] at h1
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans hN5) two_pos.le

end

end LatinSeq.ZeroFree
