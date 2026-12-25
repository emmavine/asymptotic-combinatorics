module

public import LargeDegrees.Spectral.Laplace
public import LargeDegrees.Spectral.Binomial

@[expose] public section

/-!
# Lemmas 3.1 and 3.2 of the article

`X(G,d) = Z_d(G) / B(s,d) = Zf G d / Bf N s d`, `Λ = (d/s)(1 - d/s)`, `κ = Λ (s - ρ)`.

* `spectral_upper`: if `G` is `s`-regular on `N` vertices, `ρ = rho G ≤ s/2`, `1 ≤ d < s` and `κ ≥ 40`, then
  `X(G,d) ≤ 3 √(κ N) exp(N ρ/s + 4 N/κ)`;
* `spectral_upper_of_bound`: the same with any upper bound `r ≥ 0` of the spectral norm in place of `ρ`;
* `crude_upper`: `X(G,d) ≤ (s+1)^N / c`, and `crude_upper'`: `X(G,d) ≤ N^N`.

`N d` even is not needed (`Z_d(G) = 0` otherwise). `0 < N` is needed: for `N = 0` the bound of `spectral_upper` is `0`, while
`Z_d` counts the empty graph.
-/

namespace LargeDegrees.Spectral

open Finset BoundedDegree BoundedDegree.Local
open scoped Classical Real

noncomputable section

variable {N s d : ℕ}

lemma one_le_cc : 1 ≤ cc := by
  unfold cc
  have h1 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by norm_num))

lemma lt_of_regular (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) : s < N := by
  have h := G.degree_lt_card_verts ⟨0, hN⟩
  rwa [Fintype.card_fin, isRegular_iff_degree.1 hG] at h

/-- `X(G,d)` in terms of `V`. -/
lemma X_le_Vt (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) (hd1 : 1 ≤ d) (hds : d < s)
    {r : ℝ} (hr : SpecBound G r) (hk : 0 ≤ kap s d r) :
    (Zf G d : ℝ) / Bf N s d
      ≤ Vt N (kap s d r) * (√(2 * π * (Lam s d * s)) * Real.exp (1 / (12 * (Lam s d * s)))) ^ N / cc := by
  have hL := Lam_pos hd1 hds
  have hπ := Real.pi_pos
  have hS : 0 < √(2 * π * (Lam s d * s)) := Real.sqrt_pos.2 (by positivity)
  have h1 := Zf_le_Vt hN hG hd1 hds hr hk
  have h2 := Bf_ge (N := N) hd1 hds
  have hc := cc_pos
  set Q : ℝ := √(2 * π * (Lam s d * s)) * Real.exp (1 / (12 * (Lam s d * s))) with hQ
  have hQ0 : 0 < Q := by positivity
  have e1 : (√(2 * π * (Lam s d * s)))⁻¹ * Real.exp (-(1 / (12 * (Lam s d * s)))) = Q⁻¹ := by
    rw [hQ, mul_inv, Real.exp_neg]
  rw [e1] at h2
  have hE := Real.exp_pos (N * Hs s d / 2)
  have hB0 : 0 < cc * (Real.exp (N * Hs s d / 2) * Q⁻¹ ^ N) := by positivity
  have hZ : (0 : ℝ) ≤ Zf G d := Nat.cast_nonneg _
  calc (Zf G d : ℝ) / Bf N s d ≤ Zf G d / (cc * (Real.exp (N * Hs s d / 2) * Q⁻¹ ^ N)) :=
        div_le_div_of_nonneg_left hZ hB0 h2
    _ ≤ Real.exp (N * Hs s d / 2) * Vt N (kap s d r) / (cc * (Real.exp (N * Hs s d / 2) * Q⁻¹ ^ N)) :=
        div_le_div_of_nonneg_right h1 hB0.le
    _ = _ := by rw [inv_pow]; field_simp

/-- **Lemma 3.1**, for any upper bound `r` of the norm on the orthogonal of the constant vector. -/
theorem spectral_upper_of_bound (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) (hd1 : 1 ≤ d) (hds : d < s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : SpecBound G r) (hrs : r ≤ s / 2) (hk : 40 ≤ kap s d r) :
    (Zf G d : ℝ) / Bf N s d
      ≤ 3 * √(kap s d r * N) * Real.exp (N * r / s + 4 * N / kap s d r) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : (s : ℝ) ≤ N := by exact_mod_cast (lt_of_regular hN hG).le
  have hπ := Real.pi_pos
  have hL := Lam_pos hd1 hds
  set k := kap s d r with hkdef
  have hk0 : 0 < k := by linarith
  have hL1 := Lam_le s d
  have hL0 : 0 < Lam s d := (mul_pos_iff_of_pos_right hs0).1 hL
  have hkL : k ≤ Lam s d * s := by
    rw [hkdef, kap]; exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
  have hkN : 4 ≤ N / k := by
    rw [le_div_iff₀ hk0]
    have := mul_le_mul_of_nonneg_right hL1 hs0.le
    linarith
  have h1 := X_le_Vt hN hG hd1 hds hr (by rw [← hkdef]; exact hk0.le)
  rw [← hkdef] at h1
  refine h1.trans ?_
  have h2 := Vt_le hN hk
  -- the ratio of the two square roots
  have h3 : (√(2 * π * k))⁻¹ * √(2 * π * (Lam s d * s)) ≤ Real.exp (r / s) := by
    set y : ℝ := r / s with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 / 2 := by rw [hy, div_le_iff₀ hs0]; linarith
    have h4 : (1 : ℝ) ≤ (1 - y) * Real.exp y ^ 2 := by
      rw [← Real.exp_nat_mul]
      have := Real.add_one_le_exp (((2 : ℕ) : ℝ) * y)
      push_cast at this ⊢
      nlinarith
    have h5 : k = Lam s d * s * (1 - y) := by rw [hkdef, kap, hy]; field_simp
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 (by positivity)), ← Real.sqrt_sq (Real.exp_pos y).le,
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [h5]
    calc 2 * π * (Lam s d * s) = 2 * π * (Lam s d * s) * 1 := by ring
      _ ≤ 2 * π * (Lam s d * s) * ((1 - y) * Real.exp y ^ 2) := by gcongr
      _ = _ := by ring
  have h6 : Real.exp (1 / (12 * (Lam s d * s))) ≤ Real.exp (1 / 12 / k) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h7 : ((√(2 * π * k))⁻¹) ^ N * (√(2 * π * (Lam s d * s)) * Real.exp (1 / (12 * (Lam s d * s)))) ^ N
      ≤ Real.exp (N * r / s + 1 / 12 * (N / k)) := by
    rw [← mul_pow, ← mul_assoc]
    calc _ ≤ (Real.exp (r / s) * Real.exp (1 / 12 / k)) ^ N :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul h3 h6 (Real.exp_pos _).le (Real.exp_pos _).le) N
      _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  -- constants
  have h8 : √(16 * π) ≤ 8 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  have h9 : 8 * Real.exp (4 / (k * N)) ≤ 3 * Real.exp (17 / 20 * (N / k)) := by
    have h10 : 4 / (k * N) ≤ 1 / 10 := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have : 40 ≤ k * N := by nlinarith
      rw [div_le_iff₀ (by positivity)]; linarith
    have h11 := Real.add_one_le_exp (17 / 20 * (N / k) - 4 / (k * N))
    have h12 : 8 ≤ 3 * Real.exp (17 / 20 * (N / k) - 4 / (k * N)) := by linarith
    calc _ ≤ 3 * Real.exp (17 / 20 * (N / k) - 4 / (k * N)) * Real.exp (4 / (k * N)) :=
          mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  set R := (√(2 * π * (Lam s d * s)) * Real.exp (1 / (12 * (Lam s d * s)))) ^ N with hR
  have hR0 : 0 ≤ R := by positivity
  have hV0 : 0 ≤ √(k * N) := Real.sqrt_nonneg _
  have hc1 := one_le_cc
  have hrhs : 0 ≤ 3 * √(k * N) * Real.exp (N * r / s + 4 * N / k) := by positivity
  rw [div_le_iff₀ cc_pos]
  refine le_trans ?_ (le_mul_of_one_le_right hrhs hc1)
  calc Vt N k * R ≤ √(16 * π) * √(k * N) * Real.exp (4 / (k * N) + 46 / 15 * (N / k)) * ((√(2 * π * k))⁻¹) ^ N * R :=
        mul_le_mul_of_nonneg_right h2 hR0
    _ = √(16 * π) * Real.exp (4 / (k * N)) * √(k * N) * Real.exp (46 / 15 * (N / k))
          * (((√(2 * π * k))⁻¹) ^ N * R) := by rw [Real.exp_add]; ring
    _ ≤ 3 * Real.exp (17 / 20 * (N / k)) * √(k * N) * Real.exp (46 / 15 * (N / k))
          * Real.exp (N * r / s + 1 / 12 * (N / k)) := by
        have h13 : √(16 * π) * Real.exp (4 / (k * N)) ≤ 3 * Real.exp (17 / 20 * (N / k)) :=
          (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le).trans h9
        gcongr
    _ = 3 * √(k * N) * (Real.exp (17 / 20 * (N / k)) * Real.exp (46 / 15 * (N / k))
          * Real.exp (N * r / s + 1 / 12 * (N / k))) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- **Lemma 3.1.** -/
theorem spectral_upper (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) (hd1 : 1 ≤ d) (hds : d < s)
    (hrs : rho G ≤ s / 2) (hk : 40 ≤ kap s d (rho G)) :
    (Zf G d : ℝ) / Bf N s d
      ≤ 3 * √(kap s d (rho G) * N) * Real.exp (N * rho G / s + 4 * N / kap s d (rho G)) :=
  spectral_upper_of_bound hN hG hd1 hds (rho_nonneg G) (specBound_rho G) hrs hk

/-- Every `s`-regular graph has `SpecBound G s`. -/
lemma specBound_deg {G : SimpleGraph (Fin N)} (hG : IsRegular G s) : SpecBound G s := by
  intro x _
  have hcol : ∀ v, ∑ u, G.adjMatrix ℝ u v = s := fun v => by
    rw [← adj_row hG v]
    exact sum_congr rfl fun u _ => by simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  have h0 : ∀ u v, 0 ≤ G.adjMatrix ℝ u v := fun u v => by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  calc |quad G x| ≤ ∑ u, ∑ v, (1 / 2 * (x u ^ 2 * G.adjMatrix ℝ u v) + 1 / 2 * (x v ^ 2 * G.adjMatrix ℝ u v)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun v _ => ?_))
        rw [abs_mul, abs_of_nonneg (h0 u v)]
        have h1 : |x u * x v| ≤ 1 / 2 * x u ^ 2 + 1 / 2 * x v ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x u + x v), sq_nonneg (x u - x v)]
        have := mul_le_mul_of_nonneg_left h1 (h0 u v)
        linarith
    _ = s * ∑ v, x v ^ 2 := by
        simp only [sum_add_distrib]
        have h2 : ∑ u, ∑ v, 1 / 2 * (x v ^ 2 * G.adjMatrix ℝ u v) = ∑ v, 1 / 2 * (x v ^ 2 * s) := by
          rw [sum_comm]
          exact sum_congr rfl fun v _ => by rw [← mul_sum, ← mul_sum, hcol]
        have h3 : ∑ u, ∑ v, 1 / 2 * (x u ^ 2 * G.adjMatrix ℝ u v) = ∑ v, 1 / 2 * (x v ^ 2 * s) :=
          sum_congr rfl fun v _ => by rw [← mul_sum, ← mul_sum, adj_row hG]
        rw [h2, h3, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun v _ => by ring

/-- **Lemma 3.2.** -/
theorem crude_upper (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) (hd1 : 1 ≤ d) (hds : d < s) :
    (Zf G d : ℝ) / Bf N s d ≤ ((s : ℝ) + 1) ^ N / cc := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
  have hs0 : (0 : ℝ) < s := by linarith
  have hk : kap s d s = 0 := by rw [kap, sub_self, mul_zero]
  have h1 := X_le_Vt hN hG hd1 hds (specBound_deg hG) hk.ge
  have h2 := Vt_le_one hN hk.ge
  have hπ := Real.pi_pos
  have hL := Lam_pos hd1 hds
  have hL1 := mul_le_mul_of_nonneg_right (Lam_le s d) hs0.le
  have hL2 : 1 / 2 ≤ Lam s d * s := by
    rw [Lam_mul hd1 hds, le_div_iff₀ hs0]
    obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, s - (a + 1) = b + 1 := ⟨s - (a + 1) - 1, by omega⟩
    have hs' : (s : ℝ) = a + 1 + (b + 1) := by exact_mod_cast (by omega : s = a + 1 + (b + 1))
    rw [hb, hs']; push_cast
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith [mul_nonneg ha0 hb0]
  have h3 : Real.exp (1 / (12 * (Lam s d * s))) ≤ 6 / 5 := by
    have h4 : 1 / (12 * (Lam s d * s)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine (Real.exp_le_exp.2 h4).trans ?_
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 6) (by norm_num) (by norm_num)
    linarith
  have h5 : √(2 * π * (Lam s d * s)) * Real.exp (1 / (12 * (Lam s d * s))) ≤ s + 1 := by
    have h6 : √(2 * π * (Lam s d * s)) ≤ 5 / 6 * (s + 1) := by
      rw [Real.sqrt_le_left (by positivity)]
      have h7 : 2 * π * (Lam s d * s) ≤ 2 * 3.15 * (1 / 4 * s) := by
        have := Real.pi_lt_d2
        gcongr
      nlinarith
    calc _ ≤ 5 / 6 * ((s : ℝ) + 1) * (6 / 5) := mul_le_mul h6 h3 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  refine h1.trans (div_le_div_of_nonneg_right ?_ cc_pos.le)
  have hQ : 0 ≤ √(2 * π * (Lam s d * s)) * Real.exp (1 / (12 * (Lam s d * s))) := by positivity
  calc _ ≤ 1 * (√(2 * π * (Lam s d * s)) * Real.exp (1 / (12 * (Lam s d * s)))) ^ N :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hQ N)
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ hQ h5 N

theorem crude_upper' (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) (hd1 : 1 ≤ d) (hds : d < s) :
    (Zf G d : ℝ) / Bf N s d ≤ (N : ℝ) ^ N := by
  refine (crude_upper hN hG hd1 hds).trans ?_
  have h1 : (s : ℝ) + 1 ≤ N := by exact_mod_cast lt_of_regular hN hG
  have h2 : ((s : ℝ) + 1) ^ N ≤ (N : ℝ) ^ N := pow_le_pow_left₀ (by positivity) h1 N
  exact (div_le_self (by positivity) one_le_cc).trans h2

end

end LargeDegrees.Spectral
