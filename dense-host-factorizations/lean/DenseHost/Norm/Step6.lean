module

public import DenseHost.Steps
public import DenseHost.Hosts
public import OneFactorizations.Glue

@[expose] public section

/-!
# `Step6`: the first block in the host, from `Section5` and the small blocks of the complete graph

The ratios `C_b/N_b` and `S_b/N_b` given by Proposition 5.1 do not depend on the density, so they are the same in the
host and in `K_N`.
-/

namespace DenseHost

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

/-- `C_k` is the sum of the numbers of ordered factorizations of the `k`-factors. -/
lemma tuples_eq_sum_Col {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) :
    tuples G k = ∑ H ∈ factors G k, Col k H := by
  have hcg : ∀ (σ : Fin k → Perm (Fin N)), IsPartial σ → ((∀ i v, G.Adj v (σ i v)) ↔ colourGraph σ ≤ G) := by
    intro σ hσ
    constructor
    · intro h u v huv
      obtain ⟨i, hi⟩ := (colourGraph_adj hσ u v).1 huv
      exact hi ▸ h i u
    · intro h i v
      exact h ((colourGraph_adj hσ v (σ i v)).2 ⟨i, rfl⟩)
  unfold tuples
  rw [card_eq_sum_card_fiberwise (f := fun σ : Fin k → Perm (Fin N) => colourGraph σ) (t := factors G k)]
  · refine sum_congr rfl fun H hH => ?_
    unfold Col
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hσ, -⟩, rfl⟩
      exact ⟨hσ, fun u v => colourGraph_adj hσ u v⟩
    · rintro ⟨hσ, h⟩
      have e : colourGraph σ = H := by
        ext u v
        rw [colourGraph_adj hσ, h]
      exact ⟨⟨hσ, (hcg σ hσ).2 (e ▸ (mem_factors.1 hH).2)⟩, e⟩
  · intro σ hσ
    have hσ' := (mem_filter.1 hσ).2
    exact mem_factors.2 ⟨colourGraph_mem_regs hσ'.1, (hcg σ hσ'.1).1 hσ'.2⟩

lemma quotient_near {a b c d e ε η : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hη : η ≤ 1 / 10) (ha : |a - 1| ≤ ε)
    (hb : |b - 1| ≤ ε) (hc : |c - 1| ≤ ε) (hd : |d - 1| ≤ ε) (he : |e - 1| ≤ η) :
    |a * b / (c * d) * e - 1| ≤ 6 * ε + η := by
  rw [abs_le] at ha hb hc hd
  have he' := abs_le.1 he
  have hcd : 0 < c * d := mul_pos (by linarith) (by linarith)
  have hab1 : (1 - ε) * (1 - ε) ≤ a * b :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hab2 : a * b ≤ (1 + ε) * (1 + ε) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hcd1 : (1 - ε) * (1 - ε) ≤ c * d :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hcd2 : c * d ≤ (1 + ε) * (1 + ε) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hεε : ε * ε ≤ ε * (1 / 10) := mul_le_mul_of_nonneg_left hε1 hε
  have hq : |a * b / (c * d) - 1| ≤ 5 * ε := by
    have e1 : a * b / (c * d) - 1 = (a * b - c * d) / (c * d) := by
      rw [sub_div, div_self hcd.ne']
    rw [e1, abs_div, abs_of_pos hcd, div_le_iff₀ hcd]
    have h1 : |a * b - c * d| ≤ 4 * ε := by
      rw [abs_le]; constructor <;> nlinarith
    have h2 : 4 / 5 ≤ c * d := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 5 * ε by linarith)
    linarith
  have e2 : a * b / (c * d) * e - 1 = (a * b / (c * d) - 1) * e + (e - 1) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ he)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ e by linarith)]
  have h4 := mul_le_mul hq (show e ≤ 11 / 10 by linarith) (by linarith) (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- **`Step6`**. -/
theorem step6 : Step6 := by
  intro h5 hsmall ε hε c₀ hc δ hδ hδ'
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min ε 1 / 40 := ⟨_, rfl⟩
  have hs0 : 0 < s := hsdef ▸ div_pos (lt_min hε one_pos) (by norm_num)
  have hs40 : s ≤ 1 / 40 := hsdef ▸ div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hsε : 9 * s ≤ ε := by
    have := min_le_left ε 1
    linarith [lt_min hε one_pos]
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min c₀ (1 / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := hcdef ▸ lt_min hc (by norm_num)
  have hcc : c ≤ c₀ := hcdef ▸ min_le_left _ _
  have hch : c ≤ 1 / 2 := hcdef ▸ min_le_right _ _
  obtain ⟨n5, k0, h5⟩ := h5 c hc0 δ hδ hδ' s hs0
  obtain ⟨k1, hsm⟩ := hsmall (s ^ 2) (pow_pos hs0 2)
  have hκ : 0 < kap δ := by unfold kap; positivity
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)
  have hbt : Tendsto (fun n : ℕ => blk δ n) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hκ).comp hNt)
  have hev : ∀ᶠ n : ℕ in atTop, (0 < n ∧ n5 ≤ n) ∧ (k0 ≤ blk δ n ∧ k1 ≤ blk δ n ∧ 1 ≤ blk δ n) ∧
      (2 ≤ ((2 * n : ℕ) : ℝ) ^ (1 - δ) ∧ 3 ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200)) :=
    ((eventually_gt_atTop 0).and (eventually_ge_atTop n5)).and
      (((hbt.eventually_ge_atTop k0).and ((hbt.eventually_ge_atTop k1).and (hbt.eventually_ge_atTop 1))).and
        ((((tendsto_rpow_atTop (show 0 < 1 - δ by linarith)).comp hNt).eventually_ge_atTop 2).and
          (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 200 by norm_num)).comp hNt).eventually_ge_atTop 3)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and hsm)
  refine ⟨n₀, fun n hn g G hG => ?_⟩
  obtain ⟨⟨⟨hnpos, hnn5⟩, ⟨hk0, hk1, hk⟩, h2N, h3N⟩, hsmn⟩ := hn₀ n hn
  obtain ⟨k, hkdef⟩ : ∃ k, k = blk δ n := ⟨_, rfl⟩
  rw [← hkdef] at hk0 hk1 hk ⊢
  have hNr : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hN1r : (1 : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
  -- the size of the block
  have hkr : (k : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ kap δ + 1 := by
    rw [hkdef]; exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hNr.le _)).le
  have hk2 : (k : ℝ) ≤ 2 * ((2 * n : ℕ) : ℝ) ^ (δ / 10 ^ 6) := by
    have h1 : ((2 * n : ℕ) : ℝ) ^ kap δ ≤ ((2 * n : ℕ) : ℝ) ^ (δ / 10 ^ 6) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by unfold kap; linarith)
    have h2 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (δ / 10 ^ 6) := Real.one_le_rpow hN1r (by positivity)
    linarith
  have hkb : k ≤ 2 * bsize n := by
    have h1 : ((2 * n : ℕ) : ℝ) ^ kap δ ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by unfold kap; linarith)
    have h2 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := Nat.lt_floor_add_one _
    have h3 : (k : ℝ) ≤ 2 * bsize n := by linarith
    exact_mod_cast h3
  -- the two hosts
  have hGc : IsHost c δ G g :=
    ⟨hG.regular, (mul_le_mul_of_nonneg_right hcc hNr.le).trans hG.dense, hG.norm_le⟩
  have hKh : IsHost c δ (⊤ : SimpleGraph (Fin (2 * n))) (2 * n - 1) := by
    have h := host_complete (N := 2 * n) (δ := δ) (by omega) h2N
    exact ⟨h.regular, (mul_le_mul_of_nonneg_right hch hNr.le).trans h.dense, h.norm_le⟩
  obtain ⟨hg1, hgN⟩ := host_degree hc0 hnpos hGc
  obtain ⟨a1, a2, a3⟩ := h5 n hnn5 g G hGc k hk hk2
  obtain ⟨b1, b2, b3⟩ := h5 n hnn5 (2 * n - 1) ⊤ hKh k hk hk2
  have a3 := a3 hk0
  have b3 := b3 hk0
  have hft : factors (⊤ : SimpleGraph (Fin (2 * n))) k = regs (2 * n) k := by simp [factors]
  have hkd : k ≤ dg n := by
    have h1 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ ((2 * n : ℕ) : ℝ) / 2 := by
      have h2 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) * 3 ≤ ((2 * n : ℕ) : ℝ) := by
        have h3 : (3 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ ((199 : ℝ) / 200) :=
          h3N.trans (Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num))
        refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hNr.le _)).trans_eq ?_
        rw [← Real.rpow_add hNr]; norm_num
      linarith [Real.rpow_nonneg hNr.le ((1 : ℝ) / 200)]
    have h4 : ((2 * n : ℕ) : ℝ) ^ kap δ ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by unfold kap; linarith)
    have h5' : (k : ℝ) + 1 ≤ (2 * n : ℕ) := by
      have h6 : (3 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
        refine h3N.trans ?_
        refine (Real.rpow_le_rpow_of_exponent_le hN1r (show (1 : ℝ) / 200 ≤ 1 by norm_num)).trans_eq
          (Real.rpow_one _)
      have h7 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) + 2 ≤ ((2 * n : ℕ) : ℝ) := by
        rcases le_or_gt (4 : ℝ) ((2 * n : ℕ) : ℝ) with h | h
        · linarith
        · exfalso
          have h8 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
            (Real.rpow_le_rpow hNr.le h.le (by norm_num)).trans
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
          have h9 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
          linarith
      linarith
    have : k + 1 ≤ 2 * n := by exact_mod_cast h5'
    unfold dg; omega
  have hP : 0 < Pz (2 * n) k := Pz_pos hnpos (by unfold dg at hkd; omega)
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = Pz (2 * n) k := ⟨_, rfl⟩
  have hP0 : 0 < P := hPdef ▸ hP
  -- the three models
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun p => ((matchings (2 * n)).card : ℝ) ^ k * p ^ (n * k) *
      Real.exp (k / 4 + k / (2 * p) - k ^ 2 / (4 * p)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, Y = fun p => ((2 * n * k - 1).doubleFactorial : ℝ) / (k.factorial : ℝ) ^ (2 * n) *
      p ^ (n * k) * Real.exp (1 / 4 + 1 / (4 * p) - (k - 1) ^ 2 / (4 * p)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun p => Ik (2 * n) k * p ^ (n * k) *
      Real.exp (k / (2 * p) - k ^ 2 / (4 * p)) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (g : ℝ) / (2 * n : ℕ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((2 * n - 1 : ℕ) : ℝ) / (2 * n : ℕ) := ⟨_, rfl⟩
  have hp0 : 0 < p := hp ▸ div_pos (by exact_mod_cast hg1) hNr
  have hq0 : 0 < q := hq ▸ div_pos (by exact_mod_cast (show 0 < 2 * n - 1 by omega)) hNr
  have hr : ∀ (C M : ℝ) (R : ℝ), |C / M - R| ≤ s → R = 1 → M ≠ 0 := by
    intro C M R h hR h0
    rw [h0, div_zero, hR, zero_sub, abs_neg, abs_one] at h
    linarith
  obtain ⟨CG, hCG⟩ : ∃ C : ℝ, C = (tuples G k : ℝ) := ⟨_, rfl⟩
  obtain ⟨CK, hCK⟩ : ∃ C : ℝ, C = (tuples (⊤ : SimpleGraph (Fin (2 * n))) k : ℝ) := ⟨_, rfl⟩
  obtain ⟨NG, hNG⟩ : ∃ C : ℝ, C = ((factors G k).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨NK, hNK⟩ : ∃ C : ℝ, C = ((factors (⊤ : SimpleGraph (Fin (2 * n))) k).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨SG, hSG⟩ : ∃ C : ℝ, C = ∑ F ∈ factors G k, (Col k F : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨SK, hSK⟩ : ∃ C : ℝ, C = ∑ F ∈ factors (⊤ : SimpleGraph (Fin (2 * n))) k, (Col k F : ℝ) ^ 2 := ⟨_, rfl⟩
  have A1 : |CG / X p - 1| ≤ s := by rw [hCG, hX, hp]; exact a1
  have A2 : |NG / Y p - 1| ≤ s := by rw [hNG, hY, hp]; exact a2
  have A3 : |SG / W p - 1| ≤ s := by rw [hSG, hW, hp]; exact a3
  have B1 : |CK / X q - 1| ≤ s := by rw [hCK, hX, hq]; exact b1
  have B2 : |NK / Y q - 1| ≤ s := by rw [hNK, hY, hq]; exact b2
  have B3 : |SK / W q - 1| ≤ s := by rw [hSK, hW, hq]; exact b3
  have hXp := hr _ _ _ A1 rfl
  have hXq := hr _ _ _ B1 rfl
  have hYp := hr _ _ _ A2 rfl
  have hYq := hr _ _ _ B2 rfl
  have hWp := hr _ _ _ A3 rfl
  have hWq := hr _ _ _ B3 rfl
  have hnz : ∀ x : ℝ, |x - 1| ≤ s → x ≠ 0 := by
    intro x h h0
    rw [h0, zero_sub, abs_neg, abs_one] at h
    linarith
  have hNG0 : NG ≠ 0 := fun h => hnz _ A2 (by rw [h, zero_div])
  have hNK0 : NK ≠ 0 := fun h => hnz _ B2 (by rw [h, zero_div])
  have hCK0 : CK ≠ 0 := fun h => hnz _ B1 (by rw [h, zero_div])
  have hSK0 : SK ≠ 0 := fun h => hnz _ B3 (by rw [h, zero_div])
  -- the ratios of the models do not depend on the density
  have hXY : X p * Y q = X q * Y p := by
    have key : ∀ x y : ℝ, 0 < x → 0 < y →
        Real.exp (k / 4 + k / (2 * x) - k ^ 2 / (4 * x)) * Real.exp (1 / 4 + 1 / (4 * y) - (k - 1) ^ 2 / (4 * y)) =
          Real.exp (k / 4 + k / (2 * y) - k ^ 2 / (4 * y)) *
            Real.exp (1 / 4 + 1 / (4 * x) - (k - 1) ^ 2 / (4 * x)) := by
      intro x y hx hy
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have h := key p q hp0 hq0
    rw [hX, hY]
    dsimp only
    linear_combination (((matchings (2 * n)).card : ℝ) ^ k *
      (((2 * n * k - 1).doubleFactorial : ℝ) / (k.factorial : ℝ) ^ (2 * n)) * p ^ (n * k) * q ^ (n * k)) * h
  have hWY : W p * Y q = W q * Y p := by
    have key : ∀ x y : ℝ, 0 < x → 0 < y →
        Real.exp (k / (2 * x) - k ^ 2 / (4 * x)) * Real.exp (1 / 4 + 1 / (4 * y) - (k - 1) ^ 2 / (4 * y)) =
          Real.exp (k / (2 * y) - k ^ 2 / (4 * y)) *
            Real.exp (1 / 4 + 1 / (4 * x) - (k - 1) ^ 2 / (4 * x)) := by
      intro x y hx hy
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have h := key p q hp0 hq0
    rw [hW, hY]
    dsimp only
    linear_combination (Ik (2 * n) k *
      (((2 * n * k - 1).doubleFactorial : ℝ) / (k.factorial : ℝ) ^ (2 * n)) * p ^ (n * k) * q ^ (n * k)) * h
  -- the two moments as quotients
  have m1 : ∀ K : SimpleGraph (Fin (2 * n)),
      Enu K k (ff (2 * n) k) = (tuples K k : ℝ) / ((factors K k).card * P) := by
    intro K
    unfold Enu ff
    rw [← sum_div, tuples_eq_sum_Col, Nat.cast_sum, div_div, ← hPdef, mul_comm P]
  have m2 : ∀ K : SimpleGraph (Fin (2 * n)), Enu K k (fun F => ff (2 * n) k F ^ 2) =
      (∑ F ∈ factors K k, (Col k F : ℝ) ^ 2) / ((factors K k).card * P ^ 2) := by
    intro K
    unfold Enu ff
    simp only [div_pow]
    rw [← sum_div, div_div, ← hPdef, mul_comm (P ^ 2)]
  -- the complete graph
  have hK1 : Enu (⊤ : SimpleGraph (Fin (2 * n))) k (ff (2 * n) k) = CK / (NK * P) := by rw [m1, hCK, hNK]
  have hK2 : Enu (⊤ : SimpleGraph (Fin (2 * n))) k (fun F => ff (2 * n) k F ^ 2) = SK / (NK * P ^ 2) := by
    rw [m2, hSK, hNK]
  have hcard : (0 : ℝ) < (regs (2 * n) k).card := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => hNK0 ?_
    rw [hNK, hft, ← h]
  have hV := hsmn k hk1 hkb
  have hEm : |Enu (⊤ : SimpleGraph (Fin (2 * n))) k (ff (2 * n) k) - 1| ≤ s ∧
      |Enu (⊤ : SimpleGraph (Fin (2 * n))) k (fun F => ff (2 * n) k F ^ 2) - 1| ≤ 3 * s := by
    obtain ⟨R, hR⟩ : ∃ R, R = regs (2 * n) k := ⟨_, rfl⟩
    rw [← hR] at hcard
    have hV' : ∑ F ∈ R, (ff (2 * n) k F - 1) ^ 2 ≤ s ^ 2 * R.card := by
      unfold Emu at hV
      rw [← hR, div_le_iff₀ hcard] at hV
      exact hV
    have e1 : Enu (⊤ : SimpleGraph (Fin (2 * n))) k (ff (2 * n) k) - 1 =
        (∑ F ∈ R, (ff (2 * n) k F - 1)) / R.card := by
      unfold Enu
      rw [hft, ← hR, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hcard.ne']
    have h1 : |Enu (⊤ : SimpleGraph (Fin (2 * n))) k (ff (2 * n) k) - 1| ≤ s := by
      refine abs_le_of_sq_le_sq ?_ hs0.le
      rw [e1, div_pow, div_le_iff₀ (pow_pos hcard 2)]
      refine (sq_sum_le_card_mul_sum_sq (s := R) (f := fun F => ff (2 * n) k F - 1)).trans ?_
      refine (mul_le_mul_of_nonneg_left hV' hcard.le).trans_eq (by ring)
    refine ⟨h1, ?_⟩
    have e2 : Enu (⊤ : SimpleGraph (Fin (2 * n))) k (fun F => ff (2 * n) k F ^ 2) - 1 =
        (∑ F ∈ R, (ff (2 * n) k F - 1) ^ 2) / R.card +
          2 * (Enu (⊤ : SimpleGraph (Fin (2 * n))) k (ff (2 * n) k) - 1) := by
      rw [e1]
      unfold Enu
      rw [hft, ← hR]
      have h : ∑ F ∈ R, ff (2 * n) k F ^ 2 = ∑ F ∈ R, (ff (2 * n) k F - 1) ^ 2 +
          2 * ∑ F ∈ R, (ff (2 * n) k F - 1) + R.card := by
        rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun F _ => by push_cast; ring
      rw [h, add_div, add_div, div_self hcard.ne']
      ring
    have h2 : (∑ F ∈ R, (ff (2 * n) k F - 1) ^ 2) / R.card ≤ s ^ 2 := by
      rw [div_le_iff₀ hcard]; exact hV'
    have h3 : (0 : ℝ) ≤ (∑ F ∈ R, (ff (2 * n) k F - 1) ^ 2) / R.card :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hcard.le
    have h4 : s ^ 2 ≤ s := by
      rw [sq]; exact mul_le_of_le_one_left hs0.le (by linarith)
    rw [e2]
    have h5' := abs_le.1 h1
    rw [abs_le]
    constructor <;> linarith [h5'.1, h5'.2]
  have hNGpos : 0 < (factors G k).card := by
    refine Nat.pos_of_ne_zero fun h => hNG0 ?_
    rw [hNG, h, Nat.cast_zero]
  refine ⟨hNGpos, ?_, ?_⟩
  · have e : Enu G k (ff (2 * n) k) = (CG / X p) * (NK / Y q) / ((CK / X q) * (NG / Y p)) *
        Enu (⊤ : SimpleGraph (Fin (2 * n))) k (ff (2 * n) k) := by
      rw [hK1, m1, ← hCG, ← hNG]
      have h : X q = X p * Y q / Y p := by rw [eq_div_iff hYp, ← hXY]
      rw [h]
      field_simp
    rw [e]
    refine (quotient_near hs0.le (by linarith) (by linarith) A1 B2 B1 A2 hEm.1).trans ?_
    linarith
  · have e : Enu G k (fun F => ff (2 * n) k F ^ 2) = (SG / W p) * (NK / Y q) / ((SK / W q) * (NG / Y p)) *
        Enu (⊤ : SimpleGraph (Fin (2 * n))) k (fun F => ff (2 * n) k F ^ 2) := by
      rw [hK2, m2, ← hSG, ← hNG]
      have h : W q = W p * Y q / Y p := by rw [eq_div_iff hYp, ← hWY]
      rw [h]
      field_simp
    rw [e]
    refine (quotient_near hs0.le (by linarith) (by linarith) A3 B2 B3 A2 hEm.2).trans ?_
    linarith

end

end DenseHost
