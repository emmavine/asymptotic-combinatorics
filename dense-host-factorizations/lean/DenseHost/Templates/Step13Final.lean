module

public import DenseHost.Templates.Step13Main

@[expose] public section

/-!
# `Step13`: part (iii) from parts (i) and (ii)
-/

namespace DenseHost.Templates

open Finset Filter Equiv Matrix OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

lemma small_sum {C : ℝ} (hC : 1 ≤ C) : 39 + 10 * C ^ 2 + C ≤ 200 * C ^ 2 * C := by
  have h1 : C ≤ C ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ C ^ 2 := hC.trans h1
  have h3 : C ^ 2 * 1 ≤ C ^ 2 * C := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  linarith

set_option maxHeartbeats 2000000 in
/-- `gamma = gamma_* + o(1/N)`. -/
lemma gamma_close {c0 δ : ℝ} (hc : 0 < c0) (hδ : 0 < δ) (hδ' : δ < 1 / 10) (h13 : DenseHost.Section13)
    (h2 : PartII) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c0 δ G g →
      |gam n g G - gammaStar G g| ≤ η / ((2 * n : ℕ) : ℝ) := by
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨n2, h2'⟩ := h2 c0 hc δ hδ hδ' (η / 4) hη4
  obtain ⟨Ns, hsum⟩ := summable_of_host (c₀ := c0) hδ
  have hτ : ∀ᶠ n : ℕ in atTop, 1 * ((2 * n : ℕ) : ℝ) ^ (-δ) ≤ min (1 / 4) (min (c0 * η / 32) (η / 32)) := by
    have h : Tendsto (fun n : ℕ => 1 * ((2 * n : ℕ) : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hδ).comp ttN).const_mul (1 : ℝ)
    exact h.eventually_le_const (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hB : ∀ᶠ n : ℕ in atTop, (200 * (1 + c0⁻¹) ^ 2 * (1 + c0⁻¹)) / ((2 * n : ℕ) : ℝ) ≤ η / 4 := ev_div _ hη4
  have hlarge : ∀ᶠ n : ℕ in atTop, max (max (20 : ℝ) (Ns : ℝ)) (2 / c0) ≤ ((2 * n : ℕ) : ℝ) :=
    ttN.eventually_ge_atTop _
  filter_upwards [h13 c0 hc (η / 4) hη4, hτ, hB, hlarge, eventually_ge_atTop n2,
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (10 : ℝ))] with n h13n hτn hBn hL hn2 hn10
  intro g G hG
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have hNn : N = 2 * (n : ℝ) := by rw [hN]; push_cast; ring
  have N20 : (20 : ℝ) ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have N0 : (0 : ℝ) < N := by linarith
  have n1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hNs : Ns ≤ 2 * n := by
    have h := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
    rw [hN] at h
    exact_mod_cast h
  have hgN : c0 * N ≤ g := hG.dense
  have hcN : 2 ≤ c0 * N := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hL) hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have g2R : (2 : ℝ) ≤ g := hcN.trans hgN
  have g1 : 1 ≤ g := by exact_mod_cast (show (1 : ℝ) ≤ g by linarith)
  have g0 : (0 : ℝ) < g := by linarith
  obtain ⟨-, hgd⟩ := host_degree hc (by omega : 0 < n) hG
  have hreg := hG.regular
  have hgN' : (g : ℝ) ≤ N - 1 := by
    have h : g + 1 ≤ 2 * n := by omega
    have : ((g + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast h
    rw [← hN] at this; push_cast at this; linarith
  obtain ⟨s1, s2⟩ := hsum (2 * n) hNs G g hG
  have hPM := h2' n hn2 g G hG
  try rw [← hN] at hPM
  set τ := 1 * N ^ (-δ) with hτdef
  have hτ1 : τ ≤ 1 / 4 := hτn.trans (min_le_left _ _)
  have hτ2 : τ ≤ c0 * η / 32 := hτn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ3 : τ ≤ η / 32 := hτn.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτop : opNorm (centred G g) ≤ τ := by
    rw [hτdef, one_mul, hN]; exact hG.norm_le
  have τ0 : 0 ≤ τ := by rw [hτdef, one_mul]; exact Real.rpow_nonneg N0.le _
  have N1 : (0 : ℝ) < N - 1 := by linarith
  set ν := (N - 1)⁻¹ with hνdef
  have ν0 : 0 ≤ ν := (inv_pos.2 N1).le
  have hν2 : ν ≤ 2 / N := by
    rw [hνdef, inv_eq_one_div, div_le_div_iff₀ N1 N0]; linarith
  have hντ : ν ≤ τ := by
    rw [hνdef, hτdef, one_mul]
    have h1 : N ^ (1 / 10 : ℝ) ≤ N / 2 := by
      have h2 : N ^ (1 / 10 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      refine h2.trans ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
      nlinarith
    have h3 : N ^ (-(1 / 10) : ℝ) ≤ N ^ (-δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine le_trans ?_ h3
    rw [Real.rpow_neg N0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos N0 _) (h1.trans (by linarith))
  set q := qq (2 * n) g with hqdef
  have hq : q = N / g - 1 := by rw [hqdef, qq, ← hN]
  have q0 : 0 ≤ q := by
    rw [hq, sub_nonneg, one_le_div g0]; linarith
  have qb : q ≤ c0⁻¹ := by
    have h1 : N / g ≤ c0⁻¹ := by
      rw [div_le_iff₀ g0]
      have := mul_le_mul_of_nonneg_left hgN (inv_nonneg.2 hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
    rw [hq]; linarith
  have hser := gamma_series (N := 2 * n) (G := G) (g := g) hreg g1 (by omega) (τ := τ) (ν := ν) hτop hτ1
    (by rw [hνdef, hN]) hντ q0 s1 s2
  have hZ : (numPM G : ℝ) = (Z G : ℝ) := by rw [numPM_eq]
  have hZ0 : (0 : ℝ) < Z G := by rw [← hZ]; exact_mod_cast hPM.1
  have hzb : 0 < zbar (2 * n) g := zbar_pos (by omega) g1 hgd
  have hjc : c0 * N ≤ (g : ℝ) := hgN
  have h13g := h13n g hjc hgd
  simp only at h13g
  try rw [← hN] at h13g
  set S1 := ∑' l : ℕ, trace (Mstar G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)) with hS1
  set S2 := ∑' l : ℕ, (-1) ^ (l + 3) * trace (centred G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)) with hS2
  have hgs : gammaStar G g = S1 - q ^ 2 / (4 * N) := by
    unfold gammaStar
    rw [← hS1, ← hqdef, ← hN]
  have hM : ((matchings (2 * n)).card : ℝ) = ((2 * n - 1).doubleFactorial : ℝ) := by
    rw [matchings_eq_mOn, Common.card_mOn, card_univ, Fintype.card_fin, if_pos (even_two_mul n)]
  have M0 : ((2 * n - 1).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hdg : (dg n : ℝ) = N - 1 := by
    rw [hN]; unfold dg; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hp : pdens n g = g / (N - 1) := by rw [pdens, hdg]
  have p0 : 0 < pdens n g := by rw [hp]; exact div_pos g0 N1
  set a := (1 - pdens n g) / pdens n g with ha
  have ea : a = q - 1 / g := by rw [ha, hp, hq]; field_simp; ring
  have e13 : Real.log (((matchings (2 * n)).card : ℝ) * pdens n g ^ n) =
      lpm n + n * (Real.log g - Real.log (N - 1)) := by
    rw [hM, Real.log_mul M0 (pow_ne_zero _ p0.ne'), Real.log_pow, hp, Real.log_div g0.ne' N1.ne']
    rfl
  have epm : Real.log (pmTerm n g G) =
      lpm n + n * (Real.log g - Real.log N) + (1 / 2 + q / 4 + S2 - (q ^ 2 + 2 * q) / (6 * N)) := by
    unfold pmTerm
    rw [← hS2, ← hqdef, ← hN, Real.log_mul (mul_ne_zero M0 (pow_ne_zero _ (div_ne_zero g0.ne' N0.ne')))
      (Real.exp_pos _).ne', Real.log_mul M0 (pow_ne_zero _ (div_ne_zero g0.ne' N0.ne')), Real.log_pow,
      Real.log_div g0.ne' N0.ne', Real.log_exp]
    rfl
  set y : ℝ := 1 / N with hy
  have y0 : 0 ≤ y := by positivity
  have y2 : y ≤ 1 / 2 := by rw [hy]; exact one_div_le_one_div_of_le two_pos (by linarith)
  have lN : Real.log (N - 1) = Real.log N + Real.log (1 - y) := by
    have e : 1 - y = (N - 1) / N := by rw [hy]; field_simp
    rw [e, ← Real.log_mul N0.ne' (div_ne_zero N1.ne' N0.ne')]
    congr 1; field_simp
  have hY := log_three y0 y2
  set ey := y + y ^ 2 / 2 + y ^ 3 / 3 + Real.log (1 - y) with hey
  have e1 : Real.log (1 - y) = ey - (y + y ^ 2 / 2 + y ^ 3 / 3) := by rw [hey]; ring
  set r1 := Real.log (numPM G) - Real.log (pmTerm n g G) with hr1
  set r2 := Real.log (zbar (2 * n) g) - (Real.log (((matchings (2 * n)).card : ℝ) * pdens n g ^ n) + a / 4 +
      (5 * a + a ^ 2) / (12 * N)) with hr2
  set r3 := S1 - (S2 - q * ν / 2) with hr3
  set r4 := (n : ℝ) * (ey - y ^ 3 / 3) with hr4
  set r5 := (1 / (g : ℝ)) * (5 + a + q) / (12 * N) with hr5
  set r6 := q / (2 * N * (N - 1)) with hr6
  have key : gam n g G - gammaStar G g = r1 - r2 - r3 + r4 + r5 + r6 := by
    have eg : gam n g G = Real.log (numPM G) - Real.log (zbar (2 * n) g) := by
      unfold gam
      rw [Real.log_div hZ0.ne' hzb.ne', hZ]
    have eq1 : Real.log (numPM G) = r1 + Real.log (pmTerm n g G) := by rw [hr1]; ring
    have eq2 : Real.log (zbar (2 * n) g) = r2 + (Real.log (((matchings (2 * n)).card : ℝ) * pdens n g ^ n) + a / 4 +
        (5 * a + a ^ 2) / (12 * N)) := by rw [hr2]; ring
    have eq3 : S1 = r3 + (S2 - q * ν / 2) := by rw [hr3]; ring
    have alg : (5 * a + a ^ 2) / (12 * N) = (5 * q + q ^ 2) / (12 * N) - (5 / (g : ℝ)) / (12 * N) -
        (1 / (g : ℝ)) * (a + q) / (12 * N) := by
      rw [ea]; field_simp; ring
    have egq : (1 : ℝ) / g = (q + 1) / N := by rw [hq]; field_simp; ring
    have eν : q * ν / 2 = q / (2 * N) + r6 := by rw [hr6, hνdef]; field_simp; ring
    have e5 : r5 = (5 / (g : ℝ)) / (12 * N) + (1 / (g : ℝ)) * (a + q) / (12 * N) := by rw [hr5]; ring
    have e4 : (a : ℝ) / 4 = q / 4 - (q + 1) / (4 * N) := by
      rw [ea, egq]; field_simp
    have e7 : (n : ℝ) * Real.log (1 - y) = -(1 / 2) - 1 / (4 * N) + r4 := by
      rw [hr4, e1, hy, hNn]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [eg, hgs, eq1, eq2, eq3, epm, e13, lN, alg, e4, eν, e5]
    have e8 : (n : ℝ) * (Real.log g - (Real.log N + Real.log (1 - y))) =
        (n : ℝ) * (Real.log g - Real.log N) - (-(1 / 2) - 1 / (4 * N) + r4) := by
      rw [← e7]; ring
    rw [e8]
    field_simp
    ring
  set C := 1 + c0⁻¹ with hC
  have ci : 0 ≤ c0⁻¹ := inv_nonneg.2 hc.le
  have C1 : 1 ≤ C := by linarith
  have qC : q ≤ C := by linarith
  have b1 : |r1| ≤ (η / 4) / N := hPM.2
  have b2 : |r2| ≤ (η / 4) / N := h13g
  have hgi : 1 / (g : ℝ) ≤ c0⁻¹ / N := by
    have := one_div_le_one_div_of_le (mul_pos hc N0) hgN
    refine this.trans_eq ?_
    rw [one_div, mul_inv, div_eq_mul_inv]
  have ν3 : ν ^ 3 ≤ 8 / N ^ 3 := by
    refine (pow_le_pow_left₀ ν0 hν2 3).trans_eq ?_
    rw [div_pow]; norm_num
  have ν2 : ν ^ 2 ≤ 4 / N ^ 2 := by
    refine (pow_le_pow_left₀ ν0 hν2 2).trans_eq ?_
    rw [div_pow]; norm_num
  have b3 : |r3| ≤ (η / 4) / N + (36 / N) / N := by
    refine hser.trans ?_
    have h1 : q * ν * τ ≤ q * (2 / N) * τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν2 q0) τ0
    have h2 : q * τ ≤ η / 32 := by
      have := mul_le_mul qb hτ2 τ0 ci
      refine this.trans_eq ?_
      field_simp
    have h3 : 8 * (q * τ) / N ≤ (η / 4) / N := div_le_div_of_nonneg_right (by linarith) N0.le
    have h4 : ν ^ 3 ≤ 8 / N ^ 2 := by
      refine ν3.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have e : 4 / N ^ 2 + 4 * (q * (2 / N) * τ + 8 / N ^ 2) = 8 * (q * τ) / N + (36 / N) / N := by
      field_simp; ring
    linarith
  have b4 : |r4| ≤ (3 / N) / N := by
    rw [hr4, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h5 : |ey - y ^ 3 / 3| ≤ 3 * y ^ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 3 / 3)]
      have h6 : y ^ 4 ≤ y ^ 3 := pow_le_pow_of_le_one y0 (by linarith) (by omega)
      have : 0 ≤ y ^ 3 := pow_nonneg y0 3
      linarith
    refine (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans ?_
    have e : (n : ℝ) * (3 * y ^ 3) = (3 / 2) / N / N := by
      rw [hy, hNn]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) N0.le) N0.le
  have b5 : |r5| ≤ (10 * C ^ 2 / N) / N := by
    have a1 : |a| ≤ C := by
      have h1 : 1 / (g : ℝ) ≤ 1 := (div_le_one g0).2 (by linarith)
      have h2 : 0 ≤ 1 / (g : ℝ) := by positivity
      rw [ea, abs_le]; constructor <;> linarith
    have h6 : |5 + a + q| ≤ 10 * C := by
      have h7 := abs_le.1 a1
      rw [abs_le]; constructor <;> linarith
    rw [hr5, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / g),
      abs_of_pos (by positivity : (0 : ℝ) < 12 * N)]
    have h8 := mul_le_mul hgi h6 (abs_nonneg _) (div_nonneg ci N0.le)
    refine (div_le_div_of_nonneg_right h8 (by positivity)).trans ?_
    have e : c0⁻¹ / N * (10 * C) / (12 * N) = ((c0⁻¹ * (10 * C) / 12) / N) / N := by field_simp
    rw [e]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ N0.le) N0.le
    have h9 : c0⁻¹ ≤ C := by linarith
    have h10 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ 10 * C by positivity)
    have h11 : 0 ≤ c0⁻¹ * (10 * C) := by positivity
    nlinarith
  have b6 : |r6| ≤ (C / N) / N := by
    rw [hr6, abs_of_nonneg (div_nonneg q0 (mul_nonneg (by positivity) N1.le))]
    have e : (C / N) / N = C / N ^ 2 := by rw [div_div, sq]
    rw [e]
    refine div_le_div₀ (zero_le_one.trans C1) qC (pow_pos N0 2) ?_
    have h1 := mul_le_mul_of_nonneg_left (show N ≤ 2 * (N - 1) from by clear_value N; linarith only [N20]) N0.le
    exact (sq N).trans_le (h1.trans_eq (by ring))
  rw [key]
  have t : |r1 - r2 - r3 + r4 + r5 + r6| ≤ |r1| + |r2| + |r3| + |r4| + |r5| + |r6| := by
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  refine t.trans ?_
  have hsmall : (36 / N) / N + (3 / N) / N + (10 * C ^ 2 / N) / N + (C / N) / N ≤ (η / 4) / N := by
    have e : (36 / N) / N + (3 / N) / N + (10 * C ^ 2 / N) / N + (C / N) / N =
        ((39 + 10 * C ^ 2 + C) / N) / N := by ring
    rw [e]
    refine div_le_div_of_nonneg_right (le_trans ?_ hBn) N0.le
    refine div_le_div_of_nonneg_right ?_ N0.le
    exact small_sum C1
  have e : η / N = (η / 4) / N + (η / 4) / N + (η / 4) / N + (η / 4) / N := by ring
  rw [e]
  have f : (η / 4) / N + (η / 4) / N + ((η / 4) / N + (36 / N) / N) + (3 / N) / N + (10 * C ^ 2 / N) / N + (C / N) / N =
      (η / 4) / N + (η / 4) / N + (η / 4) / N + ((36 / N) / N + (3 / N) / N + (10 * C ^ 2 / N) / N + (C / N) / N) := by
    ring
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) b6).trans ?_
  rw [f]
  exact add_le_add_right hsmall _

/-! ## The assembly -/

lemma log_Pz {n j : ℕ} (hn : 0 < n) (hj : j ≤ dg n) :
    Real.log (Pz (2 * n) j) = ∑ i ∈ Icc 1 j, Real.log (zbar (2 * n) i) := by
  unfold Pz
  rw [Real.log_prod]
  intro i hi
  rw [mem_Icc] at hi
  exact (zbar_pos hn hi.1 (hi.2.trans hj)).ne'

lemma sum_lB (n g d : ℕ) (h : g ≤ d) : ∑ j ∈ Ioc g d, lB n j = ((d : ℝ) - g) * lc + lW n d - lW n g := by
  induction d, h using Nat.le_induction with
  | base => simp
  | succ d h ih =>
    rw [sum_Ioc_succ_top h, ih]
    unfold lB
    rw [Nat.add_sub_cancel]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
/-- **Part (iii)** from parts (i), (ii), Lemma 13.2 and the product of the complete graph. -/
theorem step13 : DenseHost.Step13 := by
  intro h1 h2 h13 hprod c₀ hc δ hδ hδ' ε hε
  have hε2 : 0 < ε / 4 := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (ε / 16) (1 / 16) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact lt_min (by positivity) (by norm_num)
  have hη16 : η ≤ 1 / 16 := hηdef ▸ min_le_right _ _
  have hηε : η ≤ ε / 16 := hηdef ▸ min_le_left _ _
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min c₀ (1 / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact lt_min hc (by norm_num)
  have hcc : c ≤ c₀ := hcdef ▸ min_le_left _ _
  obtain ⟨n1, h1'⟩ := h1 c₀ hc δ hδ hδ' (min (η / 2) (1 / 2)) (lt_min (by positivity) (by norm_num))
  have hP : ∀ᶠ n : ℕ in atTop, |Real.log (Pz (2 * n) (dg n) / OneFactorizations.mainTerm n)| ≤ η := by
    have h := Tendsto.log hprod one_ne_zero
    rw [Real.log_one] at h
    have := (Metric.tendsto_nhds.1 h) η hη
    refine this.mono fun n hn => ?_
    rw [Real.dist_eq, sub_zero] at hn
    exact hn.le
  have hsix : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((2 * n : ℕ) : ℝ) ≤ η := ev_div _ hη
  have hlarge : ∀ᶠ n : ℕ in atTop, max (20 : ℝ) (2 / c) ≤ ((2 * n : ℕ) : ℝ) := ttN.eventually_ge_atTop _
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((h13 c hc0 η hη).and ((main13 hc0 hη).and
    ((gamma_close hc hδ hδ' h13 h2 hη).and (hP.and (hsix.and hlarge)))))
  refine ⟨max (max n0 n1) 1, fun n hn g G hG => ?_⟩
  have hn0' : n0 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn1' : n1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have n1le : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨h13n, hmain, hgam, hPn, hsixn, hL⟩ := hn0 n hn0'
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have hNn : N = 2 * (n : ℝ) := by rw [hN]; push_cast; ring
  have N20 : (20 : ℝ) ≤ N := (le_max_left _ _).trans hL
  have N0 : (0 : ℝ) < N := by linarith
  have hcN : 2 ≤ c * N := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hL) hc0.le
    rwa [mul_div_cancel₀ _ hc0.ne'] at this
  have hgc : c * N ≤ g := (mul_le_mul_of_nonneg_right hcc N0.le).trans hG.dense
  have g1 : 1 ≤ g := by exact_mod_cast (show (1 : ℝ) ≤ g by linarith)
  have g0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  obtain ⟨-, hgd⟩ := host_degree hc (by omega : 0 < n) hG
  have hgd' : g ≤ dg n := hgd
  have hdg : (dg n : ℝ) = N - 1 := by
    rw [hN]; unfold dg; rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- part (i)
  have a1 := h1' n hn1' g G hG
  set R := (numOrdered G g : ℝ) / (prodPM (2 * n) g * ((numPM G : ℝ) / meanPM (2 * n) g) ^ (g - 1)) with hR
  have hR1 : |R - 1| ≤ η / 2 := a1.trans (min_le_left _ _)
  have hR2 : |R - 1| ≤ 1 / 2 := a1.trans (min_le_right _ _)
  have R0 : 0 < R := by have := (abs_le.1 hR2).1; linarith
  have lR : |Real.log R| ≤ η := by
    have u1 := Real.log_le_sub_one_of_pos R0
    have u2 := Real.one_sub_inv_le_log_of_pos R0
    have v := abs_le.1 hR1
    have v2 := abs_le.1 hR2
    have Ri : R⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ R0 two_pos]; linarith [v2.1]
    have u3 : -η ≤ 1 - R⁻¹ := by
      have e : 1 - R⁻¹ = (R - 1) * R⁻¹ := by field_simp
      have h : |(R - 1) * R⁻¹| ≤ η / 2 * 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 R0)]
        exact mul_le_mul hR1 Ri (inv_pos.2 R0).le (by positivity)
      rw [e]
      have := (abs_le.1 h).1
      linarith
    rw [abs_le]
    exact ⟨u3.trans u2, u1.trans (by linarith [v.2])⟩
  have hden : 0 < prodPM (2 * n) g * ((numPM G : ℝ) / meanPM (2 * n) g) ^ (g - 1) := by
    have h0 : prodPM (2 * n) g * ((numPM G : ℝ) / meanPM (2 * n) g) ^ (g - 1) ≠ 0 := by
      intro h0
      rw [hR, h0, div_zero] at R0
      exact lt_irrefl _ R0
    refine lt_of_le_of_ne (mul_nonneg ?_ (pow_nonneg (div_nonneg (Nat.cast_nonneg _) ?_) _)) (Ne.symm h0)
    · rw [prodPM_eq]; exact (Pz_pos (by omega) hgd).le
    · rw [meanPM_eq]; exact (zbar_pos (by omega) g1 hgd).le
  have hPz : 0 < Pz (2 * n) g := Pz_pos (by omega) hgd
  have hzb : 0 < zbar (2 * n) g := zbar_pos (by omega) g1 hgd
  have hcol : 0 < (numOrdered G g : ℝ) := by
    have := mul_pos R0 hden
    rwa [hR, div_mul_cancel₀ _ hden.ne'] at this
  have hZ0 : 0 < Z G := by
    rw [numOrdered_eq] at hcol
    exact Z_pos_of_Col g1 (by exact_mod_cast hcol)
  have lcol : Real.log (numOrdered G g) = Real.log R + Real.log (Pz (2 * n) g) + ((g : ℝ) - 1) * gam n g G := by
    have e : (numOrdered G g : ℝ) = R * (Pz (2 * n) g * ((Z G : ℝ) / zbar (2 * n) g) ^ (g - 1)) := by
      rw [← prodPM_eq, ← numPM_eq, ← meanPM_eq, hR, div_mul_cancel₀ _ hden.ne']
    have hZR : (0 : ℝ) < (Z G : ℝ) / zbar (2 * n) g := div_pos (by exact_mod_cast hZ0) hzb
    rw [e, Real.log_mul R0.ne' (mul_ne_zero hPz.ne' (pow_ne_zero _ hZR.ne')),
      Real.log_mul hPz.ne' (pow_ne_zero _ hZR.ne'), Real.log_pow, Nat.cast_sub g1]
    unfold gam
    push_cast; ring
  -- the product
  set T := Ioc g (dg n) with hT
  set e := fun j => Real.log (zbar (2 * n) j) - (lB n j - 1 / (6 * N)) with he
  have hej : ∀ j ∈ T, |e j| ≤ (2 * η) / N := by
    intro j hj
    rw [hT, mem_Ioc] at hj
    have hjc : c * N ≤ j := hgc.trans (by exact_mod_cast hj.1.le)
    have u := h13n j hjc hj.2
    have v := hmain j hjc hj.2
    simp only at u
    try rw [← hN] at u
    have t := abs_add_le (Real.log (zbar (2 * n) j) - (Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) +
      (1 - pdens n j) / pdens n j / 4 + (5 * ((1 - pdens n j) / pdens n j) + ((1 - pdens n j) / pdens n j) ^ 2) /
        (12 * N))) (Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) +
      (1 - pdens n j) / pdens n j / 4 + (5 * ((1 - pdens n j) / pdens n j) + ((1 - pdens n j) / pdens n j) ^ 2) /
        (12 * N) - (lB n j - 1 / (6 * N)))
    rw [sub_add_sub_cancel] at t
    refine t.trans ((add_le_add u v).trans_eq ?_)
    ring
  have hsume : |∑ j ∈ T, e j| ≤ 2 * η := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hej).trans ?_)
    rw [sum_const, hT, Nat.card_Ioc, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ N0, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hN]; exact_mod_cast (show dg n - g ≤ 2 * n by unfold dg; omega)
  have hsplit : Real.log (Pz (2 * n) (dg n)) = Real.log (Pz (2 * n) g) + ∑ j ∈ T, Real.log (zbar (2 * n) j) := by
    rw [log_Pz (by omega) le_rfl, log_Pz (by omega) hgd', hT]
    have eI : ∀ m, Icc 1 m = Ioc 0 m := fun m => by
      ext x; rw [mem_Icc, mem_Ioc]; omega
    rw [eI, eI, sum_Ioc_consecutive _ (Nat.zero_le g) hgd']
  have hsumz : ∑ j ∈ T, Real.log (zbar (2 * n) j) =
      (((dg n : ℝ) - g) * lc + lW n (dg n) - lW n g) - ((dg n : ℝ) - g) / (6 * N) + ∑ j ∈ T, e j := by
    have : ∀ j ∈ T, Real.log (zbar (2 * n) j) = lB n j - 1 / (6 * N) + e j := fun j _ => by
      simp only [he]; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, hT, sum_lB n g (dg n) hgd', sum_const, Nat.card_Ioc,
      nsmul_eq_mul, Nat.cast_sub hgd']
    ring
  -- the complete graph
  have d0 : (0 : ℝ) < (dg n : ℝ) := by rw [hdg]; linarith
  have f0 : ((dg n).factorial : ℝ) ≠ 0 := by exact_mod_cast (dg n).factorial_pos.ne'
  have lK : Real.log (OneFactorizations.mainTerm n) =
      ((n : ℝ) - 1) * Real.log 2 + ((n : ℝ) / 2 - 2 / 3) + lW n (dg n) := by
    unfold OneFactorizations.mainTerm lW
    have e1 : (2 * n - 1 : ℕ) = dg n := rfl
    rw [e1, Real.log_mul (mul_ne_zero (by positivity) (Real.exp_pos _).ne')
      (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ f0) (pow_ne_zero _ d0.ne'))),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, Real.log_pow,
      Real.log_div (pow_ne_zero _ f0) (pow_ne_zero _ d0.ne'), Real.log_pow, Real.log_pow, Nat.cast_sub n1le]
    push_cast; ring
  have mK0 : 0 < OneFactorizations.mainTerm n := by
    unfold OneFactorizations.mainTerm
    have e1 : (2 * n - 1 : ℕ) = dg n := rfl
    rw [e1]
    have h1 : (0 : ℝ) < ((dg n).factorial : ℝ) ^ 2 / (dg n : ℝ) ^ (dg n) :=
      div_pos (pow_pos (by exact_mod_cast (dg n).factorial_pos) 2) (pow_pos d0 _)
    exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (pow_pos h1 _)
  have hPd : 0 < Pz (2 * n) (dg n) := Pz_pos (by omega) le_rfl
  rw [Real.log_div hPd.ne' mK0.ne'] at hPn
  -- the main term of the host
  have lM : Real.log (DenseHost.mainTerm n g G) =
      ((g : ℝ) - 1) * lc + lW n g - g / (6 * N) + ((g : ℝ) - 1) * gammaStar G g := by
    have s2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    have f1 : (g.factorial : ℝ) ≠ 0 := by exact_mod_cast g.factorial_pos.ne'
    have h1 : ((g.factorial : ℝ) ^ 2 / (g : ℝ) ^ g) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ f1) (pow_ne_zero _ g0.ne')
    unfold DenseHost.mainTerm lW lc
    rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ (mul_ne_zero s2 (Real.exp_pos _).ne')) (pow_ne_zero _ h1))
      (Real.exp_pos _).ne', Real.log_mul (pow_ne_zero _ (mul_ne_zero s2 (Real.exp_pos _).ne')) (pow_ne_zero _ h1),
      Real.log_pow, Real.log_pow, Real.log_mul s2 (Real.exp_pos _).ne', Real.log_sqrt zero_le_two,
      Real.log_exp, Real.log_exp, Real.log_div (pow_ne_zero _ f1) (pow_ne_zero _ g0.ne'), Real.log_pow,
      Real.log_pow, Nat.cast_sub g1, ← hN]
    push_cast; ring
  have mM0 : 0 < DenseHost.mainTerm n g G := by
    unfold DenseHost.mainTerm
    have h1 : (0 : ℝ) < (g.factorial : ℝ) ^ 2 / (g : ℝ) ^ g :=
      div_pos (pow_pos (by exact_mod_cast g.factorial_pos) 2) (pow_pos g0 _)
    exact mul_pos (mul_pos (pow_pos (mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)) _) (pow_pos h1 _))
      (Real.exp_pos _)
  -- conclusion
  have hgg := hgam g G hG
  try rw [← hN] at hgg
  have hg1' : |((g : ℝ) - 1) * (gam n g G - gammaStar G g)| ≤ η := by
    have g1R : (1 : ℝ) ≤ g := by exact_mod_cast g1
    have gN : (g : ℝ) - 1 ≤ N := by
      have : (g : ℝ) ≤ (dg n : ℝ) := by exact_mod_cast hgd'
      rw [hdg] at this; linarith
    rw [abs_mul, abs_of_nonneg (by linarith)]
    refine (mul_le_mul gN hgg (abs_nonneg _) N0.le).trans_eq ?_
    field_simp
  have hlog : |Real.log (numOrdered G g) - Real.log (DenseHost.mainTerm n g G)| ≤ 6 * η := by
    have main : Real.log (numOrdered G g) - Real.log (DenseHost.mainTerm n g G) =
        Real.log R + (Real.log (Pz (2 * n) (dg n)) - Real.log (OneFactorizations.mainTerm n)) -
          (∑ j ∈ T, e j) + ((g : ℝ) - 1) * (gam n g G - gammaStar G g) - 1 / (6 * N) := by
      rw [lcol, lM, lK]
      have eP : Real.log (Pz (2 * n) g) = Real.log (Pz (2 * n) (dg n)) - ∑ j ∈ T, Real.log (zbar (2 * n) j) := by
        rw [hsplit]; ring
      rw [eP, hsumz, hdg]
      unfold lc
      rw [hNn]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have h6 : |1 / (6 * N)| ≤ η := by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans (one_div_le_one_div_of_le N0 (by linarith)) hsixn
    rw [main]
    have t1 := abs_sub (Real.log R + (Real.log (Pz (2 * n) (dg n)) - Real.log (OneFactorizations.mainTerm n)) -
      (∑ j ∈ T, e j) + ((g : ℝ) - 1) * (gam n g G - gammaStar G g)) (1 / (6 * N))
    have t2 := abs_add_le (Real.log R + (Real.log (Pz (2 * n) (dg n)) - Real.log (OneFactorizations.mainTerm n)) -
      (∑ j ∈ T, e j)) (((g : ℝ) - 1) * (gam n g G - gammaStar G g))
    have t3 := abs_sub (Real.log R + (Real.log (Pz (2 * n) (dg n)) - Real.log (OneFactorizations.mainTerm n)))
      (∑ j ∈ T, e j)
    have t4 := abs_add_le (Real.log R) (Real.log (Pz (2 * n) (dg n)) - Real.log (OneFactorizations.mainTerm n))
    linarith
  set x := Real.log (numOrdered G g) - Real.log (DenseHost.mainTerm n g G) with hx
  have ex : (numOrdered G g : ℝ) / DenseHost.mainTerm n g G = Real.exp x := by
    rw [hx, Real.exp_sub, Real.exp_log hcol, Real.exp_log mM0]
  rw [ex]
  have hx1 : |x| ≤ 1 := hlog.trans (by linarith)
  refine (Real.abs_exp_sub_one_le hx1).trans ?_
  linarith

/-- **Part (iii)** of the theorem from parts (i) and (ii). -/
theorem partIII_of_parts (h1 : PartI) (h2 : PartII) : PartIII :=
  step13 h1 h2 section13 known_product

end

end DenseHost.Templates
