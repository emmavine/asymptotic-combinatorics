module

public import TwoFactorizations.SmallBlockTwin
public import OneFactorizations.SmallBlocks.Moments

/-!
# Typical profiles: the exponent `λ = k² - k²/(2m) + k²/(4m²)`, `m = 2k - 1`
-/

@[expose] public section

namespace TwoFactorizations.Cell

open Finset Equiv
open OneFactorizations.Common (Om)
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-- `(1-x)(1-y) ≥ 1-x-y` for factors in `[0,1]`. -/
lemma prod2 {x y a b : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) (hx0 : 0 ≤ x) (ha : 1 - a ≤ x) (hb : 1 - b ≤ y) :
    1 - (a + b) ≤ x * y := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]

/-- The exponent of the cell lemma. -/
def lam (k : ℕ) : ℝ := (k : ℝ) ^ 2 - (k : ℝ) ^ 2 / (2 * (2 * k - 1)) + (k : ℝ) ^ 2 / (4 * (2 * (k : ℝ) - 1) ^ 2)

/-- The error of the typical profiles. -/
def errT (N k : ℕ) (δ : ℝ) : ℝ :=
  5 * (k : ℝ) ^ 2 * δ + 80 * (k : ℝ) ^ 6 / N + 20 / (2 * (k : ℝ) - 1) ^ 2

lemma card_lt_pairs (ι : Type*) [Fintype ι] [LinearOrder ι] :
    2 * ((((univ : Finset (ι × ι)).filter fun p => p.1 < p.2).card : ℕ) : ℝ) = (Fintype.card ι : ℝ) ^ 2 - Fintype.card ι := by
  have h1 : ((univ : Finset (ι × ι)).filter fun p => p.2 < p.1).card = ((univ : Finset (ι × ι)).filter fun p => p.1 < p.2).card :=
    card_equiv (Equiv.prodComm _ _) fun p => by simp
  have h2 : (univ : Finset ι).offDiag = ((univ : Finset (ι × ι)).filter fun p => p.1 < p.2) ∪
      (univ : Finset (ι × ι)).filter fun p => p.2 < p.1 := by
    ext p
    simp only [mem_offDiag, mem_univ, true_and, mem_union, mem_filter]
    exact ne_iff_lt_or_gt
  have h3 := congrArg card h2
  rw [card_union_of_disjoint (disjoint_filter.2 fun p _ h => h.not_gt), h1, offDiag_card, card_univ] at h3
  have h4 : Fintype.card ι ≤ Fintype.card ι * Fintype.card ι := Nat.le_mul_self _
  have h5 : (((Fintype.card ι * Fintype.card ι - Fintype.card ι : ℕ)) : ℝ) = _ := congrArg Nat.cast h3
  rw [Nat.cast_sub h4] at h5
  push_cast at h5
  linarith

/-- `1/μ' (1-δ)(1-20ζ)`, the lower bound of `lo` for the typical sizes (`μ = N/k`, `ζ = k⁴/N`). -/
def Lm (N k : ℕ) (δ : ℝ) : ℝ := 1 / (2 * ((N : ℝ) / k)) * ((1 - δ) * (1 - 20 * ((k : ℝ) ^ 4 / N)))

lemma zeta_le (hk : 3 ≤ k) (hN : 1000 * (k : ℝ) ^ 6 ≤ N) : (k : ℝ) ^ 4 / N ≤ 1 / 9000 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have e : (k : ℝ) ^ 6 = k ^ 4 * k ^ 2 := by ring
  have k6 : (k : ℝ) ^ 4 * 9 ≤ (k : ℝ) ^ 6 := by
    rw [e]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith

lemma dl_cast (k : ℕ) : ((dl (Fin k ×ₗ Fin k) : ℕ) : ℝ) = 4 * (k : ℝ) ^ 2 + 2 := by
  unfold dl
  rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]; push_cast; ring

lemma lo_ge {δ : ℝ} (hk : 3 ≤ k) (hN : 1000 * (k : ℝ) ^ 6 ≤ N) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) {M' : ℕ} {M : ℝ}
    (hMM : (M' : ℝ) ≤ M) (hM' : (N : ℝ) / k ≤ M') (hM : M ≤ 2 * ((N : ℝ) / k) * (1 + δ)) :
    Lm N k δ ≤ lo (dl (Fin k ×ₗ Fin k)) M' := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (1 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hζ := zeta_le hk hN
  unfold Lm
  set μ : ℝ := (N : ℝ) / k with hμ
  have hμ0 : 0 < μ := by positivity
  have hM0 : (0 : ℝ) < M' := hμ0.trans_le hM'
  have e : lo (dl (Fin k ×ₗ Fin k)) M' = 1 / (M' : ℝ) * (1 - 4 * (4 * (k : ℝ) ^ 2 + 3) / M') := by
    unfold lo; rw [dl_cast]; field_simp; ring
  rw [e]
  have a1 : 1 / (2 * μ) * (1 - δ) ≤ 1 / (M' : ℝ) := by
    have a3 : 1 / (2 * μ * (1 + δ)) ≤ 1 / (M' : ℝ) := one_div_le_one_div_of_le hM0 (hMM.trans hM)
    refine le_trans ?_ a3
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 2 * μ * δ ^ 2 := by positivity
    linarith [show 1 * (1 - δ) * (2 * μ * (1 + δ)) = 1 * (2 * μ) - 2 * μ * δ ^ 2 by ring]
  have a2 : 4 * (4 * (k : ℝ) ^ 2 + 3) / M' ≤ 20 * ((k : ℝ) ^ 4 / N) := by
    have a3 : 4 * (4 * (k : ℝ) ^ 2 + 3) / M' ≤ 4 * (4 * (k : ℝ) ^ 2 + 3) / μ :=
      div_le_div_of_nonneg_left (by positivity) hμ0 hM'
    refine a3.trans ?_
    have e3 : 4 * (4 * (k : ℝ) ^ 2 + 3) / μ = (16 * (k : ℝ) ^ 3 + 12 * k) / N := by rw [hμ]; field_simp; ring
    have e4 : 20 * ((k : ℝ) ^ 4 / N) = 20 * (k : ℝ) ^ 4 / N := by ring
    rw [e3, e4]
    refine div_le_div_of_nonneg_right ?_ hN0.le
    have b1 : (k : ℝ) ^ 3 * 3 ≤ k ^ 4 := by
      rw [show (k : ℝ) ^ 4 = k ^ 3 * k by ring]; exact mul_le_mul_of_nonneg_left hk' (by positivity)
    have b2 : (k : ℝ) ≤ k ^ 4 := le_self_pow₀ k1 (by norm_num)
    linarith
  rw [← mul_assoc]
  exact mul_le_mul a1 (by linarith) (by linarith) (by positivity)

/-- The products of the errors. -/
lemma fLL {δ ζ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1 / 9000) :
    0 ≤ ((1 - δ) * (1 - 20 * ζ)) ^ 2 ∧ ((1 - δ) * (1 - 20 * ζ)) ^ 2 ≤ 1 ∧
      1 - (2 * δ + 40 * ζ) ≤ ((1 - δ) * (1 - 20 * ζ)) ^ 2 := by
  have a := prod2 (x := 1 - δ) (y := 1 - 20 * ζ) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl le_rfl
  have b0 : 0 ≤ (1 - δ) * (1 - 20 * ζ) := mul_nonneg (by linarith) (by linarith)
  have b1 : (1 - δ) * (1 - 20 * ζ) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) (by linarith)
  refine ⟨sq_nonneg _, pow_le_one₀ b0 b1, ?_⟩
  have := prod2 b1 b0 b1 b0 a a
  rw [← sq] at this
  linarith

/-- The number of the coincidences of two cells, from the correlation `G`. -/
lemma count_ge (A : Fin N → Fin k → Fin k → Fin 3) {a c : Fin k ×ₗ Fin k} (hac : a < c) {G0 δ ζ : ℝ} (hG0 : 0 < G0)
    (hδ : δ ≤ 1 / 4) (hζ : ζ ≤ 1 / 9000) (h4 : 4 ≤ G0 * (2 * ζ))
    (hG : G0 * (1 - δ) ≤ (∑ v, ((A v (ofLex a).1 (ofLex a).2).val * (A v (ofLex c).1 (ofLex c).2).val : ℕ) : ℝ)) :
    G0 ^ 2 * ((1 - δ) * (1 - (δ + 2 * ζ))) ≤
      2 * (((Evs (cellsH A)).filter fun t => (t.1.1, t.2.1) = (a, c)).card : ℝ) := by
  set G : ℝ := (∑ v, ((A v (ofLex a).1 (ofLex a).2).val * (A v (ofLex c).1 (ofLex c).2).val : ℕ) : ℝ) with hGdef
  have e := card_evs A hac
  have hsq : ∑ v, ((A v (ofLex a).1 (ofLex a).2).val * (A v (ofLex c).1 (ofLex c).2).val : ℝ) ^ 2 ≤ 4 * G := by
    rw [hGdef, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have a1 : ((A v (ofLex a).1 (ofLex a).2).val : ℝ) ≤ 2 := by exact_mod_cast fin3_le _
    have a2 : ((A v (ofLex c).1 (ofLex c).2).val : ℝ) ≤ 2 := by exact_mod_cast fin3_le _
    have a3 : (0 : ℝ) ≤ (A v (ofLex a).1 (ofLex a).2).val := Nat.cast_nonneg _
    have a4 : (0 : ℝ) ≤ (A v (ofLex c).1 (ofLex c).2).val := Nat.cast_nonneg _
    push_cast
    have a5 := mul_le_mul a1 a2 a4 (by norm_num)
    have a6 := mul_nonneg a3 a4
    rw [sq]
    refine (mul_le_mul_of_nonneg_right a5 a6).trans (le_of_eq ?_)
    norm_num
  have eG : (∑ v, ((A v (ofLex a).1 (ofLex a).2).val * (A v (ofLex c).1 (ofLex c).2).val : ℝ)) = G := by
    rw [hGdef]; exact sum_congr rfl fun v _ => by push_cast; ring
  rw [eG] at e
  rw [e]
  have b1 : G0 * (1 - (δ + 2 * ζ)) ≤ G - 4 := by linarith
  have b2 : 0 ≤ G0 * (1 - (δ + 2 * ζ)) := mul_nonneg hG0.le (by linarith)
  have b4 : 0 ≤ G0 * (1 - δ) := mul_nonneg hG0.le (by linarith)
  have b3 := mul_le_mul hG b1 b2 (b4.trans hG)
  have e8 : G0 ^ 2 * ((1 - δ) * (1 - (δ + 2 * ζ))) = G0 * (1 - δ) * (G0 * (1 - (δ + 2 * ζ))) := by ring
  rw [e8]
  linarith

/-- One pair of cells. -/
lemma pair_ge (A : Fin N → Fin k → Fin k → Fin 3) {δ : ℝ} (hk : 3 ≤ k) (hN : 1000 * (k : ℝ) ^ 6 ≤ N) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 4) {a c : Fin k ×ₗ Fin k} (hac : a < c) {g0 f : ℝ} (hg0 : 4 ≤ g0)
    (hf : Lm N k δ ^ 2 * (1 - 8 * ((k : ℝ) ^ 4 / N)) ^ 2 ≤ f)
    (hG : g0 * N / (k * (2 * k - 1)) * (1 - δ) ≤
      (∑ v, ((A v (ofLex a).1 (ofLex a).2).val * (A v (ofLex c).1 (ofLex c).2).val : ℕ) : ℝ)) :
    g0 ^ 2 / (8 * (2 * (k : ℝ) - 1) ^ 2) * (1 - (4 * δ + 58 * ((k : ℝ) ^ 4 / N))) ≤
      (((Evs (cellsH A)).filter fun t => (t.1.1, t.2.1) = (a, c)).card : ℝ) * f := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (1 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hζ := zeta_le hk hN
  have hζ0 : 0 ≤ (k : ℝ) ^ 4 / N := by positivity
  set m : ℝ := 2 * (k : ℝ) - 1 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have h4 : 4 ≤ g0 * N / (k * m) * (2 * ((k : ℝ) ^ 4 / N)) := by
    have e5 : g0 * N / (k * m) * (2 * ((k : ℝ) ^ 4 / N)) = 2 * g0 * k ^ 3 / m := by field_simp
    rw [e5, le_div_iff₀ hm0]
    have b1 : (k : ℝ) ≤ k ^ 3 := le_self_pow₀ k1 (by norm_num)
    have b2 : 4 * (k : ℝ) ≤ g0 * k ^ 3 := mul_le_mul hg0 b1 hk0.le (by linarith)
    rw [hm]; linarith
  have hcount := count_ge A hac (by positivity) hδ hζ h4 hG
  have eL : Lm N k δ ^ 2 = 1 / (4 * ((N : ℝ) / k) ^ 2) * ((1 - δ) * (1 - 20 * ((k : ℝ) ^ 4 / N))) ^ 2 := by
    unfold Lm; rw [mul_pow, div_pow, mul_pow]; norm_num
  rw [eL] at hf
  obtain ⟨u0, u1, u2⟩ := fLL hδ0 hδ hζ0 hζ
  have eG : (g0 * N / (k * m)) ^ 2 * (1 / (4 * ((N : ℝ) / k) ^ 2)) = g0 ^ 2 / (4 * m ^ 2) := by field_simp
  generalize (k : ℝ) ^ 4 / N = ζ at *
  set F : ℝ := ((1 - δ) * (1 - 20 * ζ)) ^ 2 with hF
  set n0 : ℝ := (((Evs (cellsH A)).filter fun t => (t.1.1, t.2.1) = (a, c)).card : ℝ) with hn0
  set G0 : ℝ := g0 * N / (k * m) with hG0
  set M4 : ℝ := 1 / (4 * ((N : ℝ) / k) ^ 2) with hM4
  have M40 : 0 ≤ M4 := by positivity
  have q8' : 0 ≤ (1 - 8 * ζ) ^ 2 ∧ (1 - 8 * ζ) ^ 2 ≤ 1 := ⟨sq_nonneg _, pow_le_one₀ (by linarith) (by linarith)⟩
  have q8 : 1 - 16 * ζ ≤ (1 - 8 * ζ) ^ 2 := by nlinarith [sq_nonneg ζ]
  have v0 : 0 ≤ (1 - δ) * (1 - (δ + 2 * ζ)) := mul_nonneg (by linarith) (by linarith)
  have v1 : (1 - δ) * (1 - (δ + 2 * ζ)) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) (by linarith)
  have q1 := prod2 (x := 1 - δ) (y := 1 - (δ + 2 * ζ)) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl le_rfl
  have q2 := prod2 u1 q8'.1 q8'.2 u0 u2 q8
  have q3 := prod2 v1 (mul_nonneg u0 q8'.1) (mul_le_one₀ u1 q8'.1 q8'.2) v0 q1 q2
  have b0 : 0 ≤ M4 * F * (1 - 8 * ζ) ^ 2 := mul_nonneg (mul_nonneg M40 u0) q8'.1
  have b1 := mul_le_mul hcount hf b0 (by positivity)
  have b2 : g0 ^ 2 / (4 * m ^ 2) * (1 - (4 * δ + 58 * ζ)) ≤ 2 * n0 * f := by
    have q4 : 1 - (4 * δ + 58 * ζ) ≤ (1 - δ) * (1 - (δ + 2 * ζ)) * (F * (1 - 8 * ζ) ^ 2) := by linarith
    refine le_trans (mul_le_mul_of_nonneg_left q4 (by positivity)) (le_trans (le_of_eq ?_) b1)
    rw [← eG]; ring
  have e7 : g0 ^ 2 / (8 * m ^ 2) * (1 - (4 * δ + 58 * ζ)) = g0 ^ 2 / (4 * m ^ 2) * (1 - (4 * δ + 58 * ζ)) / 2 := by
    field_simp; ring
  rw [e7]; linarith

/-- The double edges of one cell. -/
lemma dbl_ge {δ : ℝ} (hk : 3 ≤ k) (hN : 1000 * (k : ℝ) ^ 6 ≤ N) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) {n2 M : ℕ}
    (hlo : Lm N k δ ≤ lo (dl (Fin k ×ₗ Fin k)) M) (hlo' : Lm N k δ ≤ lo (dl (Fin k ×ₗ Fin k)) (M - 2))
    (hM : (N : ℝ) / k + 8 ≤ M)
    (h1 : N / (k * (2 * k - 1)) * (1 - δ) ≤ (n2 : ℝ)) (h2 : (n2 : ℝ) ≤ N / (k * (2 * k - 1)) * (1 + δ)) :
    1 / (4 * (2 * (k : ℝ) - 1) ^ 2) * (1 - (4 * δ + 58 * ((k : ℝ) ^ 4 / N))) - 20 / (2 * (k : ℝ) - 1) ^ 4 ≤
        qD (dl (Fin k ×ₗ Fin k)) n2 M ((N : ℝ) / k) ∧ qD (dl (Fin k ×ₗ Fin k)) n2 M ((N : ℝ) / k) ≤ 1 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (1 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hζ := zeta_le hk hN
  have hζ0 : 0 ≤ (k : ℝ) ^ 4 / N := by positivity
  unfold qD
  rw [dl_cast]
  have eL : Lm N k δ ^ 2 = 1 / (4 * ((N : ℝ) / k) ^ 2) * ((1 - δ) * (1 - 20 * ((k : ℝ) ^ 4 / N))) ^ 2 := by
    unfold Lm; rw [mul_pow, div_pow, mul_pow]; norm_num
  have L0 : 0 ≤ Lm N k δ := by
    unfold Lm; exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  obtain ⟨u0, u1, u2⟩ := fLL hδ0 hδ hζ0 hζ
  set m : ℝ := 2 * (k : ℝ) - 1 with hm
  have hm5 : 5 ≤ m := by rw [hm]; linarith
  have hm0 : 0 < m := by linarith
  set μ : ℝ := (N : ℝ) / k with hμ
  have hμ0 : 0 < μ := by positivity
  set t : ℝ := N / (k * m) with ht
  have ht0 : 0 < t := by positivity
  have etμ : t = μ / m := by rw [ht, hμ]; field_simp
  have hr : (n2 : ℝ) * (2 / μ) ≤ 5 / (2 * m) := by
    have a1 : (n2 : ℝ) ≤ t * (5 / 4) := h2.trans (mul_le_mul_of_nonneg_left (by linarith) ht0.le)
    refine (mul_le_mul_of_nonneg_right a1 (by positivity)).trans (le_of_eq ?_)
    rw [etμ]; field_simp; norm_num
  have hn0 : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  have sec : ((n2 : ℝ) ^ 2) ^ 2 * (2 / μ) ^ 4 / 2 ≤ 20 / m ^ 4 := by
    have a2 := pow_le_pow_left₀ (by positivity) hr 4
    have e1 : ((n2 : ℝ) ^ 2) ^ 2 * (2 / μ) ^ 4 / 2 = ((n2 : ℝ) * (2 / μ)) ^ 4 / 2 := by ring
    have e2 : (5 / (2 * m)) ^ 4 / 2 = (625 / 32) / m ^ 4 := by field_simp; norm_num
    rw [e1]
    refine (div_le_div_of_nonneg_right a2 (by norm_num)).trans ?_
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have sec0 : 0 ≤ ((n2 : ℝ) ^ 2) ^ 2 * (2 / μ) ^ 4 / 2 := by positivity
  constructor
  · have hcount : t ^ 2 * ((1 - δ) * (1 - (δ + 18 * ((k : ℝ) ^ 4 / N)))) ≤
        (n2 : ℝ) ^ 2 - n2 - 2 * (n2 * (4 * (k : ℝ) ^ 2 + 2)) := by
      have a3 : 8 * (k : ℝ) ^ 2 + 5 ≤ t * (18 * ((k : ℝ) ^ 4 / N)) := by
        have e5 : t * (18 * ((k : ℝ) ^ 4 / N)) = 18 * k ^ 3 / m := by rw [ht]; field_simp
        rw [e5, le_div_iff₀ hm0, hm]
        nlinarith [mul_nonneg (mul_nonneg hk0.le hk0.le) hk0.le]
      have b1 : t * (1 - (δ + 18 * ((k : ℝ) ^ 4 / N))) ≤ (n2 : ℝ) - (8 * (k : ℝ) ^ 2 + 5) := by linarith
      have b2 : 0 ≤ t * (1 - (δ + 18 * ((k : ℝ) ^ 4 / N))) := mul_nonneg ht0.le (by linarith)
      have b3 := mul_le_mul h1 b1 b2 hn0
      have e8 : t ^ 2 * ((1 - δ) * (1 - (δ + 18 * ((k : ℝ) ^ 4 / N)))) =
          t * (1 - δ) * (t * (1 - (δ + 18 * ((k : ℝ) ^ 4 / N)))) := by ring
      rw [e8]
      refine b3.trans (le_of_eq ?_)
      ring
    have hL2 : Lm N k δ ^ 2 ≤ lo (dl (Fin k ×ₗ Fin k)) M * lo (dl (Fin k ×ₗ Fin k)) (M - 2) := by
      rw [sq]; exact mul_le_mul hlo hlo' L0 (L0.trans hlo)
    generalize (k : ℝ) ^ 4 / N = ζ at *
    have v0 : 0 ≤ (1 - δ) * (1 - (δ + 18 * ζ)) := mul_nonneg (by linarith) (by linarith)
    have v1 : (1 - δ) * (1 - (δ + 18 * ζ)) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) (by linarith)
    have q1 := prod2 (x := 1 - δ) (y := 1 - (δ + 18 * ζ)) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl le_rfl
    have q3 := prod2 v1 u0 u1 v0 q1 u2
    have b1 := mul_le_mul hcount hL2 (sq_nonneg _) (le_trans (mul_nonneg (sq_nonneg t) v0) hcount)
    have b2 : 1 / (4 * m ^ 2) * (1 - (4 * δ + 58 * ζ)) ≤
        ((n2 : ℝ) ^ 2 - n2 - 2 * (n2 * (4 * (k : ℝ) ^ 2 + 2))) *
          (lo (dl (Fin k ×ₗ Fin k)) M * lo (dl (Fin k ×ₗ Fin k)) (M - 2)) := by
      have q4 : 1 - (4 * δ + 58 * ζ) ≤ (1 - δ) * (1 - (δ + 18 * ζ)) * ((1 - δ) * (1 - 20 * ζ)) ^ 2 := by linarith
      refine le_trans (mul_le_mul_of_nonneg_left q4 (by positivity)) (le_trans (le_of_eq ?_) b1)
      have eG : t ^ 2 * (1 / (4 * μ ^ 2)) = 1 / (4 * m ^ 2) := by rw [etμ]; field_simp
      rw [eL, ← eG]; ring
    linarith
  · -- `q ≤ 1`
    have hM0 : (0 : ℝ) < M := by linarith
    have hM2 : 2 ≤ M := by
      have : (2 : ℝ) ≤ M := by linarith
      exact_mod_cast this
    have hcast : ((M - 2 : ℕ) : ℝ) = M - 2 := by rw [Nat.cast_sub hM2]; norm_num
    have up : ∀ M' : ℕ, μ ≤ M' → lo (dl (Fin k ×ₗ Fin k)) M' ≤ 1 / μ := by
      intro M' h
      unfold lo
      have a1 : 1 / (M' : ℝ) ≤ 1 / μ := one_div_le_one_div_of_le hμ0 h
      have a2 : 0 ≤ 4 * (((dl (Fin k ×ₗ Fin k) : ℕ) : ℝ) + 1) / (M' : ℝ) ^ 2 := by positivity
      linarith
    have c1 := up M (by linarith)
    have c2 := up (M - 2) (by rw [hcast]; linarith)
    have l0 := L0.trans hlo
    have l0' := L0.trans hlo'
    have c3 := mul_le_mul c1 c2 l0' (by positivity)
    have c4 : ((n2 : ℝ) ^ 2 - n2 - 2 * (n2 * (4 * (k : ℝ) ^ 2 + 2))) ≤ (n2 : ℝ) ^ 2 := by
      have : 0 ≤ (n2 : ℝ) * (4 * (k : ℝ) ^ 2 + 2) := by positivity
      linarith
    have c5 := (mul_le_mul_of_nonneg_right c4 (mul_nonneg l0 l0')).trans
      (mul_le_mul_of_nonneg_left c3 (sq_nonneg (n2 : ℝ)))
    have c6 : (n2 : ℝ) ^ 2 * (1 / μ * (1 / μ)) ≤ 1 := by
      have e1 : (n2 : ℝ) ^ 2 * (1 / μ * (1 / μ)) = ((n2 : ℝ) * (2 / μ)) ^ 2 / 4 := by field_simp; norm_num
      have a3 : (5 : ℝ) / (2 * m) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have a4 := pow_le_one₀ (n := 2) (by positivity) (hr.trans a3)
      rw [e1]; linarith
    linarith

/-- The number of the pairs of cells `a < c` in the same row or the same column. -/
lemma card_line (k : ℕ) (hk : 1 ≤ k) :
    let T := (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p => p.1 < p.2
    ((T.filter fun p => (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2).card : ℝ) =
        (k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 / 2 ∧
      ((T.filter fun p => ¬((ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2)).card : ℝ) =
        (k : ℝ) ^ 2 * ((k : ℝ) - 1) := by
  intro T
  have hKc : (Fintype.card (Fin k ×ₗ Fin k) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h1 := card_lt_pairs (Fin k ×ₗ Fin k)
  rw [hKc] at h1
  have h2 := OneFactorizations.SmallBlocks.card_compat k
  have h3 : (2 : ℝ) * ((T.filter fun p => (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2).card : ℝ) =
      ((k : ℝ) * k - k) ^ 2 := by
    have hkk : k ≤ k * k := Nat.le_mul_self k
    have := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [Nat.cast_sub hkk] at this
    rw [← this]
    congr 2
    rw [filter_filter]
  have h4 : ((T.filter fun p => (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2).card : ℝ) +
      ((T.filter fun p => ¬((ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2)).card : ℝ) = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) _
  constructor
  · linear_combination h3 / 2
  · linear_combination h4 - h3 / 2 + h1 / 2

/-- The exponents add up to `-λ + err`. -/
lemma exponent_le {δ : ℝ} (hk : 3 ≤ k) (hN : 1000 * (k : ℝ) ^ 6 ≤ N) (hδ0 : 0 ≤ δ) :
    (k : ℝ) ^ 2 * -(1 / (4 * (2 * (k : ℝ) - 1) ^ 2) * (1 - (4 * δ + 58 * ((k : ℝ) ^ 4 / N))) - 20 / (2 * (k : ℝ) - 1) ^ 4) +
        -((k : ℝ) ^ 2 * (2 * (k : ℝ) - 1 - 1) / (2 * (k : ℝ) - 1) * (1 - (4 * δ + 58 * ((k : ℝ) ^ 4 / N)))) +
        (k : ℝ) ^ 2 * (-(1 / (2 * (2 * (k : ℝ) - 1)) * (1 - 2 * δ)) + 20 / ((N : ℝ) / k)) ≤
      -lam k + errT N k δ := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (1 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  unfold lam errT
  set m : ℝ := 2 * (k : ℝ) - 1 with hm
  have hm5 : 5 ≤ m := by rw [hm]; linarith
  have hm0 : 0 < m := by linarith
  have hkm : (k : ℝ) ≤ m := by rw [hm]; linarith
  clear_value m
  set w : ℝ := (k : ℝ) ^ 6 / N with hw
  have hw0 : 0 ≤ w := by positivity
  set ρ : ℝ := 4 * δ + 58 * ((k : ℝ) ^ 4 / N) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have e1 : (k : ℝ) ^ 2 * (m - 1) / m = (k : ℝ) ^ 2 - (k : ℝ) ^ 2 / m := by field_simp
  have e3 : (k : ℝ) ^ 2 * (20 / ((N : ℝ) / k)) ≤ 20 * w := by
    have : (k : ℝ) ^ 2 * (20 / ((N : ℝ) / k)) = 20 * ((k : ℝ) ^ 3 / N) := by field_simp
    rw [this, hw]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hN0.le) (by norm_num)
    exact pow_le_pow_right₀ k1 (by norm_num)
  have e5 : (k : ℝ) ^ 2 * ρ = 4 * ((k : ℝ) ^ 2 * δ) + 58 * w := by rw [hρ, hw]; ring
  have e6 : (k : ℝ) ^ 2 * (20 / m ^ 4) ≤ 20 / m ^ 2 := by
    have : (k : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hk0.le hkm 2
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc (k : ℝ) ^ 2 * 20 * m ^ 2 ≤ m ^ 2 * 20 * m ^ 2 := by gcongr
      _ = 20 * m ^ 4 := by ring
  have hd0 : 0 ≤ (k : ℝ) ^ 2 * δ := by positivity
  have e7 : (k : ℝ) ^ 2 / m * δ ≤ (k : ℝ) ^ 2 * δ :=
    mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by linarith)) hδ0
  have e8 : (k : ℝ) ^ 2 / (4 * m ^ 2) ≤ (k : ℝ) ^ 2 / m := by
    refine div_le_div_of_nonneg_left (by positivity) hm0 ?_
    have : m * 1 ≤ m * (4 * m) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
    linarith [show 4 * m ^ 2 = m * (4 * m) by ring]
  have e9 := mul_le_mul_of_nonneg_right e8 hρ0
  have h1 : (k : ℝ) ^ 2 * -(1 / (4 * m ^ 2) * (1 - ρ) - 20 / m ^ 4) =
      -((k : ℝ) ^ 2 / (4 * m ^ 2)) + (k : ℝ) ^ 2 / (4 * m ^ 2) * ρ + (k : ℝ) ^ 2 * (20 / m ^ 4) := by ring
  have h2 : (k : ℝ) ^ 2 * (-(1 / (2 * m) * (1 - 2 * δ)) + 20 / ((N : ℝ) / k)) =
      -((k : ℝ) ^ 2 / (2 * m)) + (k : ℝ) ^ 2 / m * δ + (k : ℝ) ^ 2 * (20 / ((N : ℝ) / k)) := by
    generalize 20 / ((N : ℝ) / k) = z
    field_simp; ring
  have h3 : -(((k : ℝ) ^ 2 - (k : ℝ) ^ 2 / m) * (1 - ρ)) =
      -(k : ℝ) ^ 2 + (k : ℝ) ^ 2 / m + (k : ℝ) ^ 2 * ρ - (k : ℝ) ^ 2 / m * ρ := by ring
  have h4 : (k : ℝ) ^ 2 / (2 * m) = (k : ℝ) ^ 2 / m / 2 := by field_simp
  have h5 : 5 * (k : ℝ) ^ 2 * δ + 80 * (k : ℝ) ^ 6 / N + 20 / m ^ 2 = 5 * ((k : ℝ) ^ 2 * δ) + 80 * w + 20 / m ^ 2 := by
    rw [hw]; ring
  rw [e1, h1, h2, h3, h4, h5, e5]
  linarith

/-- **The cell lemma for typical profiles** (upper bound). -/
theorem good_typical (A : Fin N → Fin k → Fin k → Fin 3) {δ : ℝ} (hk : 3 ≤ k) (hN : 1000 * (k : ℝ) ^ 6 ≤ N)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h1 : ∀ i j, |(cellM A i j : ℝ) - 2 * N / k| ≤ δ * (2 * N / k))
    (h2 : ∀ i j, |((univ.filter fun v => A v i j = 2).card : ℝ) - N / (k * (2 * k - 1))| ≤ δ * (N / (k * (2 * k - 1))))
    (h3 : ∀ i i' j j', (i = i' ∧ j ≠ j' ∨ i ≠ i' ∧ j = j') →
      4 * N / (k * (2 * k - 1)) * (1 - δ) ≤ (∑ v, ((A v i j).val * (A v i' j').val : ℕ) : ℝ))
    (h4 : ∀ i i' j j', i ≠ i' → j ≠ j' →
      8 * N / (k * (2 * k - 1)) * (1 - δ) ≤ (∑ v, ((A v i j).val * (A v i' j').val : ℕ) : ℝ)) :
    ((GoodM A).card : ℝ) ≤ Real.exp (-lam k + errT N k δ) * (Om (cellsH A)).card := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (1 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hKc : (Fintype.card (Fin k ×ₗ Fin k) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hζ := zeta_le hk hN
  have hζ0 : 0 ≤ (k : ℝ) ^ 4 / N := by positivity
  set μ : ℝ := (N : ℝ) / k with hμ
  have hμ0 : 0 < μ := by positivity
  have hμbig : 1000 * (k : ℝ) ^ 5 ≤ μ := by
    rw [hμ, le_div_iff₀ hk0]; linarith [show 1000 * (k : ℝ) ^ 5 * k = 1000 * k ^ 6 by ring]
  have k52 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 5 := pow_le_pow_right₀ k1 (by norm_num)
  have k9 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  -- the sizes
  have size : ∀ c : Fin k ×ₗ Fin k, 2 * μ * (1 - δ) ≤ ((cellsH A c).card : ℝ) ∧ ((cellsH A c).card : ℝ) ≤ 2 * μ * (1 + δ) := by
    intro c
    rw [card_cellsH]
    have h := abs_le.1 (h1 (ofLex c).1 (ofLex c).2)
    have e : 2 * (N : ℝ) / k = 2 * μ := by rw [hμ]; ring
    rw [e] at h
    constructor <;> linarith [h.1, h.2]
  have size' : ∀ c : Fin k ×ₗ Fin k, 3 / 2 * μ ≤ ((cellsH A c).card : ℝ) := by
    intro c
    have := (size c).1
    have : δ * (2 * μ) ≤ 1 / 4 * (2 * μ) := mul_le_mul_of_nonneg_right hδ (by positivity)
    linarith
  have hμS : ∀ c : Fin k ×ₗ Fin k, μ + 8 ≤ (cellsH A c).card := fun c => by
    have := size' c; linarith
  have hmc : ∀ c : Fin k ×ₗ Fin k, 8 * (dl (Fin k ×ₗ Fin k) + 1) + 8 ≤ (cellsH A c).card := by
    intro c
    have : 8 * (((dl (Fin k ×ₗ Fin k) : ℕ) : ℝ) + 1) + 8 ≤ (cellsH A c).card := by
      rw [dl_cast]; have := size' c; linarith
    exact_mod_cast this
  have hμK : 8 * (Fintype.card (Fin k ×ₗ Fin k) : ℝ) ≤ μ := by rw [hKc]; linarith
  have hloc : ∀ c : Fin k ×ₗ Fin k, Lm N k δ ≤ lo (dl (Fin k ×ₗ Fin k)) (cellsH A c).card := fun c =>
    lo_ge hk hN hδ0 hδ le_rfl (by have := size' c; linarith) (size c).2
  have hloc' : ∀ c : Fin k ×ₗ Fin k, Lm N k δ ≤ lo (dl (Fin k ×ₗ Fin k)) ((cellsH A c).card - 2) := fun c => by
    have h8 := hmc c
    have hcast : (((cellsH A c).card - 2 : ℕ) : ℝ) = (cellsH A c).card - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    refine lo_ge hk hN hδ0 hδ (M := (cellsH A c).card) (by rw [hcast]; linarith) ?_ (size c).2
    rw [hcast]; have := size' c; linarith
  have hL0 : 0 ≤ Lm N k δ := by
    unfold Lm; exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  -- the double edges
  have two : ∀ c : Fin k ×ₗ Fin k, _ := fun c => dbl_ge hk hN hδ0 hδ (n2 := (Two (cellsH A c)).card) (hloc c) (hloc' c)
    (hμS c) (by rw [card_Two_cellsH]; have := (abs_le.1 (h2 (ofLex c).1 (ofLex c).2)).1; linarith)
    (by rw [card_Two_cellsH]; have := (abs_le.1 (h2 (ofLex c).1 (ofLex c).2)).2; linarith)
  have main := cells_le hmc hμ0 hμS hμK (fun c => sub_nonneg.2 (two c).2)
  refine main.trans ?_
  set m : ℝ := 2 * (k : ℝ) - 1 with hm
  have hm5 : 5 ≤ m := by rw [hm]; linarith
  have hm0 : 0 < m := by linarith
  have hkm : (k : ℝ) ≤ m := by rw [hm]; linarith
  set ζ : ℝ := (k : ℝ) ^ 4 / N with hζdef
  set ρ : ℝ := 4 * δ + 58 * ζ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hO : (0 : ℝ) ≤ (Om (cellsH A)).card := Nat.cast_nonneg _
  -- (a) the coincidences
  have sa : (k : ℝ) ^ 2 * (m - 1) / m * (1 - ρ) ≤ ∑ t ∈ Evs (cellsH A),
      lo (dl (Fin k ×ₗ Fin k)) (cellsH A t.1.1).card * lo (dl (Fin k ×ₗ Fin k)) (cellsH A t.2.1).card *
        (1 - 8 * Fintype.card (Fin k ×ₗ Fin k) / μ) ^ 2 := by
    rw [sum_evs A fun a c => lo (dl (Fin k ×ₗ Fin k)) (cellsH A a).card * lo (dl (Fin k ×ₗ Fin k)) (cellsH A c).card *
        (1 - 8 * Fintype.card (Fin k ×ₗ Fin k) / μ) ^ 2]
    have hθ : 1 - 8 * ζ ≤ 1 - 8 * (Fintype.card (Fin k ×ₗ Fin k) : ℝ) / μ := by
      have e3 : 8 * (Fintype.card (Fin k ×ₗ Fin k) : ℝ) / μ = 8 * (k : ℝ) ^ 3 / N := by
        rw [hKc, hμ]; field_simp
      have e4 : 8 * ζ = 8 * (k : ℝ) ^ 4 / N := by rw [hζdef]; ring
      have : 8 * (k : ℝ) ^ 3 / N ≤ 8 * (k : ℝ) ^ 4 / N := by
        refine div_le_div_of_nonneg_right ?_ hN0.le
        have b1 : (k : ℝ) ^ 3 ≤ k ^ 4 := pow_le_pow_right₀ k1 (by norm_num)
        linarith
      rw [e3, e4]; linarith
    have hfge : ∀ a c : Fin k ×ₗ Fin k, Lm N k δ ^ 2 * (1 - 8 * ζ) ^ 2 ≤
        lo (dl (Fin k ×ₗ Fin k)) (cellsH A a).card * lo (dl (Fin k ×ₗ Fin k)) (cellsH A c).card *
          (1 - 8 * Fintype.card (Fin k ×ₗ Fin k) / μ) ^ 2 := by
      intro a c
      refine mul_le_mul ?_ (pow_le_pow_left₀ (by linarith) hθ 2) (sq_nonneg _) ?_
      · rw [sq]; exact mul_le_mul (hloc a) (hloc c) hL0 (hL0.trans (hloc a))
      · exact mul_nonneg (hL0.trans (hloc a)) (hL0.trans (hloc c))
    obtain ⟨c1, c2⟩ := card_line k (by omega)
    set T := (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p => p.1 < p.2 with hT
    set f : (Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k) → ℝ := fun p =>
      (((Evs (cellsH A)).filter fun t => (t.1.1, t.2.1) = p).card : ℝ) *
        (lo (dl (Fin k ×ₗ Fin k)) (cellsH A p.1).card * lo (dl (Fin k ×ₗ Fin k)) (cellsH A p.2).card *
          (1 - 8 * Fintype.card (Fin k ×ₗ Fin k) / μ) ^ 2) with hf
    change _ ≤ ∑ p ∈ T, f p
    rw [← sum_filter_add_sum_filter_not T fun p => (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2]
    have s1 : (k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 / 2 * (8 ^ 2 / (8 * m ^ 2) * (1 - ρ)) ≤
        ∑ p ∈ T.filter (fun p => (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2), f p := by
      rw [← c1, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp1, hp2, hp3⟩ := mem_filter.1 hp
      exact pair_ge A hk hN hδ0 hδ (mem_filter.1 hp1).2 (g0 := 8) (by norm_num) (hfge p.1 p.2) (h4 _ _ _ _ hp2 hp3)
    have s2 : (k : ℝ) ^ 2 * ((k : ℝ) - 1) * (4 ^ 2 / (8 * m ^ 2) * (1 - ρ)) ≤
        ∑ p ∈ T.filter (fun p => ¬((ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2)), f p := by
      rw [← c2, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      have hlt := (mem_filter.1 hp1).2
      refine pair_ge A hk hN hδ0 hδ hlt (g0 := 4) le_rfl (hfge p.1 p.2) (h3 _ _ _ _ ?_)
      by_cases e : (ofLex p.1).1 = (ofLex p.2).1
      · refine Or.inl ⟨e, fun e' => hlt.ne (ofLex.injective (Prod.ext e e'))⟩
      · refine Or.inr ⟨e, ?_⟩
        by_contra e'
        exact hp2 ⟨e, e'⟩
    refine le_trans (le_of_eq ?_) (add_le_add s1 s2)
    have ek : (k : ℝ) = (m + 1) / 2 := by rw [hm]; ring
    rw [ek]; field_simp; ring
  -- (b) the loops
  have sb : ∏ c : Fin k ×ₗ Fin k, Real.exp (-(((Two (cellsH A c)).card : ℝ) / (cellsH A c).card) + 20 / (cellsH A c).card) ≤
      Real.exp ((k : ℝ) ^ 2 * (-(1 / (2 * m) * (1 - 2 * δ)) + 20 / μ)) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    rw [← hKc, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun c _ => ?_
    have hc0 : (0 : ℝ) < (cellsH A c).card := by have := hμS c; linarith
    have a1 : 20 / ((cellsH A c).card : ℝ) ≤ 20 / μ :=
      div_le_div_of_nonneg_left (by norm_num) hμ0 (by have := hμS c; linarith)
    have a2 : 1 / (2 * m) * (1 - 2 * δ) ≤ ((Two (cellsH A c)).card : ℝ) / (cellsH A c).card := by
      rw [le_div_iff₀ hc0]
      have b1 : (N : ℝ) / (k * m) * (1 - δ) ≤ ((Two (cellsH A c)).card : ℝ) := by
        rw [card_Two_cellsH]; have := (abs_le.1 (h2 (ofLex c).1 (ofLex c).2)).1; linarith
      refine le_trans ?_ b1
      have b2 := mul_le_mul_of_nonneg_left (size c).2 (show 0 ≤ 1 / (2 * m) * (1 - 2 * δ) from
        mul_nonneg (by positivity) (by linarith))
      refine b2.trans ?_
      have e1 : 1 / (2 * m) * (1 - 2 * δ) * (2 * μ * (1 + δ)) = N / (k * m) * ((1 - 2 * δ) * (1 + δ)) := by
        rw [hμ]; field_simp
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [sq_nonneg δ]
    linarith
  -- (c) the double edges
  have sc : ∏ c : Fin k ×ₗ Fin k, (1 - qD (dl (Fin k ×ₗ Fin k)) (Two (cellsH A c)).card (cellsH A c).card μ) ≤
      Real.exp ((k : ℝ) ^ 2 * -(1 / (4 * m ^ 2) * (1 - ρ) - 20 / m ^ 4)) := by
    have e : Real.exp ((k : ℝ) ^ 2 * -(1 / (4 * m ^ 2) * (1 - ρ) - 20 / m ^ 4)) =
        ∏ _c : Fin k ×ₗ Fin k, Real.exp (-(1 / (4 * m ^ 2) * (1 - ρ) - 20 / m ^ 4)) := by
      rw [← Real.exp_sum, sum_const, card_univ, nsmul_eq_mul, hKc]
    rw [e]
    refine prod_le_prod₀ (fun c _ => sub_nonneg.2 (two c).2) fun c _ => ?_
    have a1 := (two c).1
    have a2 := Real.add_one_le_exp (-(1 / (4 * m ^ 2) * (1 - ρ) - 20 / m ^ 4))
    linarith
  have hprod0 : 0 ≤ ∏ c : Fin k ×ₗ Fin k, (1 - qD (dl (Fin k ×ₗ Fin k)) (Two (cellsH A c)).card (cellsH A c).card μ) :=
    prod_nonneg fun c _ => sub_nonneg.2 (two c).2
  have step1 := mul_le_mul_of_nonneg_right sb hO
  have step2 := mul_le_mul (Real.exp_le_exp.2 (neg_le_neg sa)) step1
    (mul_nonneg (prod_nonneg fun _ _ => (Real.exp_pos _).le) hO) (Real.exp_pos _).le
  have step3 := mul_le_mul sc step2 (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (prod_nonneg fun _ _ => (Real.exp_pos _).le) hO)) (Real.exp_pos _).le
  refine step3.trans ?_
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hO
  exact exponent_le hk hN hδ0

end

end TwoFactorizations.Cell
