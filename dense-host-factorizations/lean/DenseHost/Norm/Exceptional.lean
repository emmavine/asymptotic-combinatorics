module

public import DenseHost.Norm.Moment
public import DenseHost.Reference.Ratio
public import DenseHost.Reference.Bregman
public import DenseHost.Switch.Presence
public import DenseHost.Existence.Section8

@[expose] public section

/-!
# The exceptional factors carry a small part of `E Z`

For a dense host and `b ≤ j ≤ g`, the `j`-factors with a large deviation of the motif counts, or a large norm, have
`∑ Z(H) = O(j^(-2) + N^(-4)) ∑ Z(H)`. This is the heart of Proposition 10.2 and, applied to `K_N`, it gives
Proposition 9.3 (ii). Degrees above `g/2` use Brégman's bound, the others the removal of a matching and a second
moment of the new copies of a motif.
-/

namespace DenseHost.Exceptional

open Finset Filter Matrix Equiv OneFactorizations OneFactorizations.Sequential DenseHost.Switch DenseHost.Motifs
  DenseHost.Reference
open scoped Classical Topology

noncomputable section

/-- The weight of a graph: `pm p^n` at degree `h`. -/
def Pw (n h : ℕ) : ℝ := ((matchings (2 * n)).card : ℝ) * ((h : ℝ) / (2 * n : ℕ)) ^ n

lemma Pw_pos {n h : ℕ} (hn : 0 < n) (hh : 0 < h) : 0 < Pw n h := by
  refine mul_pos (by exact_mod_cast Entropy.card_matchings_pos hn) (pow_pos (div_pos (by exact_mod_cast hh) ?_) _)
  exact_mod_cast (show 0 < 2 * n by omega)

/-- Brégman against `pm p^n`. -/
lemma Z_le_Pw {n h K1 : ℕ} {c1 : ℝ} (hc1 : 0 < c1) (hK1 : 1 / c1 + 1 ≤ K1) (hn : 1 ≤ n) (hh : 0 < h)
    (hcN : c1 * (2 * n : ℕ) ≤ h) (hhN : h ≤ 2 * n) (hlog : 1 ≤ Real.log (2 * n : ℕ))
    (K : SimpleGraph (Fin (2 * n))) (hK : IsRegular K h) : (Z K : ℝ) ≤ Pw n h * ((2 * n : ℕ) : ℝ) ^ K1 := by
  have hNr : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hP := Pw_pos (show 0 < n by omega) hh
  rcases Nat.eq_zero_or_pos (Z K) with h0 | h0
  · rw [h0, Nat.cast_zero]; exact (mul_pos hP (pow_pos hNr _)).le
  have hZr : (0 : ℝ) < Z K := by exact_mod_cast h0
  have h1 := log_Z_le K (fun v => by convert hK v) h0
  have h2 := log_fact_le (show 1 ≤ h by omega)
  have h3 := log_pm_ge hn
  have hlh : Real.log h ≤ Real.log (2 * n : ℕ) := Real.log_le_log hhr (by exact_mod_cast hhN)
  have hlh0 : 0 ≤ Real.log h := Real.log_natCast_nonneg _
  have hnh : (n : ℝ) / h ≤ 1 / (2 * c1) := by
    rw [div_le_div_iff₀ hhr (by positivity)]
    have : c1 * (2 * (n : ℝ)) ≤ h := by exact_mod_cast hcN
    linarith
  have hlogP : Real.log (Pw n h) = Real.log ((matchings (2 * n)).card) +
      n * (Real.log h - Real.log (2 * n : ℕ)) := by
    unfold Pw
    have hm : (0 : ℝ) < (matchings (2 * n)).card := by
      exact_mod_cast Entropy.card_matchings_pos (show 0 < n by omega)
    rw [Real.log_mul hm.ne' (pow_pos (div_pos hhr hNr) _).ne', Real.log_pow, Real.log_div hhr.ne' hNr.ne']
  have h4 : (n : ℝ) / h * Real.log (h.factorial) ≤
      n * Real.log h - n + (n : ℝ) / h * (Real.log h / 2 + 1) := by
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    field_simp
    ring
  have h5 : (n : ℝ) / h * (Real.log h / 2 + 1) ≤ 1 / (2 * c1) * (Real.log (2 * n : ℕ) / 2 + 1) :=
    mul_le_mul hnh (by linarith) (by positivity) (by positivity)
  have h6 : 1 / (2 * c1) * (Real.log (2 * n : ℕ) / 2 + 1) + Real.log (2 * n : ℕ) / 2 ≤
      K1 * Real.log (2 * n : ℕ) := by
    have h7 : 1 / (2 * c1) * (Real.log (2 * n : ℕ) / 2 + 1) ≤ 1 / c1 * Real.log (2 * n : ℕ) := by
      have e : 1 / (2 * c1) * (Real.log (2 * n : ℕ) / 2 + 1) =
          1 / c1 * ((Real.log (2 * n : ℕ) / 2 + 1) / 2) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h8 := mul_le_mul_of_nonneg_right hK1 (zero_le_one.trans hlog)
    rw [add_mul, one_mul] at h8
    linarith
  have h9 : Real.log (Z K) ≤ Real.log (Pw n h * ((2 * n : ℕ) : ℝ) ^ K1) := by
    rw [Real.log_mul hP.ne' (pow_pos hNr _).ne', Real.log_pow, hlogP]
    linear_combination h1 + h4 + h5 + h6 + h3
  exact (Real.log_le_log_iff hZr (mul_pos hP (pow_pos hNr _))).1 h9

lemma host_mono {N g : ℕ} {c₀ δ δ' : ℝ} {G : SimpleGraph (Fin N)} (h : IsHost c₀ δ G g) (hN : 1 ≤ N)
    (hδ : δ' ≤ δ) : IsHost c₀ δ' G g :=
  ⟨h.regular, h.dense, h.norm_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (neg_le_neg hδ))⟩

set_option maxHeartbeats 4000000 in
/-- **The exceptional factors.** -/
theorem exceptional (h5 : Section5) (c₀ : ℝ) (hc : 0 < c₀) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 10) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 ≤ δ ∧ ρ0 ≤ 1 / 3 ∧ ∃ l : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∀ L : ℕ, l ≤ L → ∀ c2 > (0 : ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g → ∀ j,
        blk δ n ≤ j → j ≤ g →
          ∑ H ∈ (factors G j).filter (fun H => c2 < Dev L G g j H ∨ 3 * (j : ℝ) ^ (-ρ) < opNorm (centred H j)),
              (Z H : ℝ) ≤
            C * (((j : ℝ) ^ 2)⁻¹ + (((2 * n : ℕ) : ℝ) ^ 4)⁻¹) * ∑ H ∈ factors G j, (Z H : ℝ) := by
  obtain ⟨l1, hl1, hnorm⟩ := norm_small c₀ hc (δ / 2) (by positivity) (by linarith)
  have hl1r : (1 : ℝ) ≤ l1 := by exact_mod_cast hl1
  have hρ0δ : δ / 2 / (4 * l1) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨δ / 2 / (4 * l1), by positivity, by linarith, by linarith, 2 * l1, fun ρ hρ hρ0 L hL c2 hc2 => ?_⟩
  have hρ8 : ρ ≤ δ / 8 := hρ0.trans hρ0δ
  have hρ1 : ρ ≤ 1 := by linarith
  have hρ10 : ρ / 2 < 1 / 10 := by linarith
  obtain ⟨n1, hn1⟩ := hnorm ρ hρ hρ0 L hL
  obtain ⟨ω, hω, h8⟩ := section8 L c₀ hc δ hδ hδ'
  obtain ⟨C8, j8, n8, h8⟩ := h8 1
  obtain ⟨c1, hc1def⟩ : ∃ c1 : ℝ, c1 = min c₀ 1 / 2 := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1def]; exact div_pos (lt_min hc one_pos) two_pos
  have hc1h : c1 ≤ 1 / 2 := by
    rw [hc1def]; exact div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  have hc11 : c1 ≤ 1 := by linarith
  have hc1c : 2 * c1 ≤ c₀ := by rw [hc1def]; linarith [min_le_left c₀ 1]
  obtain ⟨n5, k0, h5⟩ := h5 c1 hc10 (ρ / 2) (by positivity) hρ10 (1 / 2) (by norm_num)
  obtain ⟨Cp, hCp, hpres1⟩ := presence_uniform (c₀ := c1) (δ := ρ / 2) hc10 (by positivity)
  obtain ⟨Cq, hCq, hpres2⟩ := presence_uniform (c₀ := c₀) (δ := δ) hc hδ
  obtain ⟨Np, hNp⟩ := hpres1 (2 * L)
  obtain ⟨Nq, hNq⟩ := hpres2 (2 * L)
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = max 1 (max Cp Cq) := ⟨_, rfl⟩
  have hC01 : 1 ≤ C0 := hC0def ▸ le_max_left _ _
  have hC0p : Cp ≤ C0 := hC0def ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC0q : Cq ≤ C0 := hC0def ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 3 / 2 * Real.exp (1 / 4 + 1 / (4 * c1)) := ⟨_, rfl⟩
  have hA0 : 0 < A := hAdef ▸ mul_pos (by norm_num) (Real.exp_pos _)
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℕ, K1 = ⌈1 / c1⌉₊ + 1 := ⟨_, rfl⟩
  have hK1 : 1 / c1 + 1 ≤ (K1 : ℝ) := by
    rw [hK1def]; push_cast; linarith [Nat.le_ceil (1 / c1)]
  -- the motifs
  have hF : ∀ F : Motif L, F.1.2.Connected ∧ F.1.1.val ≤ F.1.2.edgeFinset.card := fun F =>
    ⟨F.2.1, v_le_edges F.2.1 F.2.2.1⟩
  have hFv : ∀ F : Motif L, 0 < F.1.1.val := fun F => Fin.pos_iff_nonempty.2 F.2.1.nonempty
  have hFL : ∀ F : Motif L, F.1.2.edgeFinset.card ≤ L := fun F => by convert F.2.2.2
  have hio : ∀ F : Motif L, 0 ≤ iota F.1.2 := fun F => sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∑ F : Motif L, iota F.1.2 := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hIdef]; exact sum_nonneg fun F _ => hio F
  have hIF : ∀ F : Motif L, iota F.1.2 ≤ I := fun F => by
    rw [hIdef]; exact single_le_sum (f := fun F : Motif L => iota F.1.2) (fun F _ => hio F) (mem_univ F)
  have hc1i : 0 ≤ c1⁻¹ := inv_nonneg.2 hc10.le
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = c1⁻¹ * (1 + I) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hBdef ▸ mul_nonneg hc1i (by linarith)
  obtain ⟨Ca, hCadef⟩ : ∃ Ca : ℝ, Ca = ∑ F : Motif L, ((F.1.2.edgeFinset.card : ℝ) * B + c1⁻¹ * I) := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca := by
    rw [hCadef]; exact sum_nonneg fun F _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (mul_nonneg hc1i hI0)
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = c2 ^ 2 / (4 * ((Fintype.card (Motif L) : ℝ) + 1)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := hθdef ▸ div_pos (pow_pos hc2 2) (by positivity)
  obtain ⟨W, hWdef⟩ : ∃ W : Motif L → ℝ, W = fun F => 2 ^ (2 * L) * C0 ^ (2 * L) * A *
      ((F.1.1.val : ℝ) ^ F.1.1.val * ((F.1.1.val + F.1.1.val : ℕ) : ℝ) ^ F.1.1.val) := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := zero_le_one.trans hC01
  have hW0 : ∀ F, 0 ≤ W F := fun F => by
    rw [hWdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hC00 _)) hA0.le) (by positivity)
  obtain ⟨C6, hC6def⟩ : ∃ C6 : ℝ, C6 = θ⁻¹ * ∑ F : Motif L, W F := ⟨_, rfl⟩
  have hC60 : 0 ≤ C6 := hC6def ▸ mul_nonneg (inv_nonneg.2 hθ0.le) (sum_nonneg fun F _ => hW0 F)
  -- large `n`
  have hκ : 0 < kap δ := by unfold kap; positivity
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)
  have hpow : ∀ t : ℝ, 0 < t → ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M ≤ ((2 * n : ℕ) : ℝ) ^ t := fun t ht M =>
    ((tendsto_rpow_atTop ht).comp hNt).eventually_ge_atTop M
  have htail : ∀ᶠ n : ℕ in atTop,
      |C8| * Real.exp (-((((2 * n : ℕ) : ℝ) ^ kap δ / 2) ^ ω)) * ((2 * n : ℕ) : ℝ) ^ (K1 + 4) ≤ 1 / 2 := by
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun n : ℕ => (((2 * n : ℕ) : ℝ) ^ kap δ / 2) ^ ω := ⟨_, rfl⟩
    have hxt : Tendsto x atTop atTop := by
      rw [hx]
      exact (tendsto_rpow_atTop hω).comp (((tendsto_rpow_atTop hκ).comp hNt).atTop_div_const two_pos)
    set t : ℝ := ((K1 + 4 : ℕ) : ℝ) / (kap δ * ω) with ht
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero t 1 one_pos).comp hxt
    have h2 := h1.const_mul (|C8| * (2 : ℝ) ^ (((K1 + 4 : ℕ) : ℝ) / kap δ))
    rw [mul_zero] at h2
    refine (h2.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)).mono fun n hn => ?_
    refine le_trans (le_of_eq ?_) hn
    have hxn : x n = (((2 * n : ℕ) : ℝ) ^ kap δ / 2) ^ ω := by rw [hx]
    have hb : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ kap δ / 2 := by positivity
    have e : ((2 * n : ℕ) : ℝ) ^ (K1 + 4) = (2 : ℝ) ^ (((K1 + 4 : ℕ) : ℝ) / kap δ) * x n ^ t := by
      have e1 : x n ^ t = (((2 * n : ℕ) : ℝ) ^ kap δ / 2) ^ (((K1 + 4 : ℕ) : ℝ) / kap δ) := by
        rw [hxn, ← Real.rpow_mul hb, ht]
        congr 1
        field_simp
      rw [e1, Real.div_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) two_pos.le,
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hκ.ne', Real.rpow_natCast,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos two_pos _).ne']
    simp only [Function.comp, neg_mul, one_mul]
    rw [← hxn, e]
    ring
  have hev : ∀ᶠ n : ℕ in atTop, (0 < n ∧ n1 ≤ n ∧ n8 ≤ n ∧ n5 ≤ n) ∧ (Np ≤ 2 * n ∧ Nq ≤ 2 * n) ∧
      (1 ≤ Real.log (2 * n : ℕ) ∧ c1⁻¹ * (2 + c1⁻¹) ≤ ((2 * n : ℕ) : ℝ) ^ (ρ / 2)) ∧
      (4 ≤ ((2 * n : ℕ) : ℝ) ^ (kap δ / 2) ∧ 2 * (j8 : ℝ) + 4 ≤ ((2 * n : ℕ) : ℝ) ^ (kap δ) ∧
        4 * (1 + Ca) / c2 + 4 ≤ ((2 * n : ℕ) : ℝ) ^ (kap δ) ∧ (4 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (kap δ * (1 - ρ))) ∧
      |C8| * Real.exp (-((((2 * n : ℕ) : ℝ) ^ kap δ / 2) ^ ω)) * ((2 * n : ℕ) : ℝ) ^ (K1 + 4) ≤ 1 / 2 := by
    refine ((eventually_gt_atTop 0).and ((eventually_ge_atTop n1).and ((eventually_ge_atTop n8).and
      (eventually_ge_atTop n5)))).and ((((eventually_ge_atTop Np).mono fun n h => by omega).and
        ((eventually_ge_atTop Nq).mono fun n h => by omega)).and
      ((((Real.tendsto_log_atTop.comp hNt).eventually_ge_atTop 1).and (hpow (ρ / 2) (by positivity) _)).and
        (((hpow (kap δ / 2) (by positivity) 4).and ((hpow (kap δ) hκ _).and ((hpow (kap δ) hκ _).and
          (hpow (kap δ * (1 - ρ)) (mul_pos hκ (by linarith)) 4)))).and htail)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨4 * C6 + 4, by linarith, n₀, fun n hn g G hG j hj hjg => ?_⟩
  obtain ⟨⟨hnpos, hnn1, hnn8, hnn5⟩, ⟨hNpn, hNqn⟩, ⟨hlog, hbig⟩, ⟨hk4, hkj8, hkc2, hk1ρ⟩, htl⟩ := hn₀ n hn
  have hN1 : 1 ≤ 2 * n := by omega
  have hNr : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hN1r : (1 : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast hN1
  have hGr : IsRegular G g := hG.regular
  obtain ⟨hg1, hgN1⟩ := host_degree hc hnpos hG
  have hgN : g ≤ 2 * n := by omega
  have hgc : 2 * c1 * (2 * n : ℕ) ≤ g := (mul_le_mul_of_nonneg_right hc1c hNr.le).trans hG.dense
  have hjκ : ((2 * n : ℕ) : ℝ) ^ kap δ ≤ j := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast (show blk δ n ≤ j from hj)
  -- what holds at the degrees `j` and `j - 1`
  have hdeg : ∀ i : ℕ, ((2 * n : ℕ) : ℝ) ^ kap δ / 2 ≤ i → i ≤ g →
      1 ≤ i ∧ blk (δ / 2) n ≤ i ∧ j8 ≤ i ∧ 1 / (i : ℝ) ≤ c2 / 2 ∧
        |C8| * Real.exp (-((i : ℝ) ^ ω)) * ((2 * n : ℕ) : ℝ) ^ (K1 + 4) ≤ 1 / 2 := by
    intro i hi hig
    have hk0 : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ kap δ := Real.rpow_nonneg hNr.le _
    have hir : (0 : ℝ) < i := by
      have h4 : (4 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ kap δ := by
        have : (0 : ℝ) ≤ j8 := Nat.cast_nonneg _
        linarith
      linarith
    have hi1 : 1 ≤ i := by exact_mod_cast hir
    refine ⟨hi1, ?_, ?_, ?_, ?_⟩
    · have hk : ((2 * n : ℕ) : ℝ) ^ kap δ =
          ((2 * n : ℕ) : ℝ) ^ (kap δ / 2) * ((2 * n : ℕ) : ℝ) ^ (kap δ / 2) := by
        rw [← Real.rpow_add hNr]; congr 1; ring
      have hk2 : kap (δ / 2) = kap δ / 2 := by unfold kap; ring
      unfold blk
      rw [hk2, Nat.ceil_le]
      have h1 := mul_le_mul_of_nonneg_left hk4 (Real.rpow_nonneg hNr.le (kap δ / 2))
      rw [← hk] at h1
      have h2 := Real.rpow_nonneg hNr.le (kap δ / 2)
      linarith
    · have : (j8 : ℝ) ≤ i := by linarith
      exact_mod_cast this
    · rw [div_le_div_iff₀ hir two_pos, one_mul]
      have h1 : 4 * (1 + Ca) / c2 ≤ 2 * i := by linarith
      rw [div_le_iff₀ hc2] at h1
      have h2 : 0 ≤ 4 * Ca := by linarith
      nlinarith
    · refine le_trans ?_ htl
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
        (abs_nonneg _)) (pow_nonneg hNr.le _)
      exact Real.rpow_le_rpow (div_nonneg hk0 two_pos.le) hi hω.le
  -- the factors with a large deviation are few
  have htailS : ∀ i : ℕ, j8 ≤ i → i ≤ g → 1 ≤ i →
      (((factors G i).filter fun H => 1 / (i : ℝ) < Dev L G g i H).card : ℝ) ≤
        |C8| * Real.exp (-((i : ℝ) ^ ω)) * (factors G i).card := by
    intro i hi hig hi1
    have hir : (0 : ℝ) < i := by exact_mod_cast hi1
    rcases Nat.eq_zero_or_pos (factors G i).card with h0 | h0
    · have : (factors G i).filter (fun H => 1 / (i : ℝ) < Dev L G g i H) = ∅ := by
        rw [card_eq_zero.1 h0]; rfl
      rw [this, card_empty, h0, Nat.cast_zero, mul_zero]
    have hcr : (0 : ℝ) < (factors G i).card := by exact_mod_cast h0
    have h := h8 n hnn8 g G hG i hi hig
    unfold Enu at h
    rw [div_le_iff₀ hcr] at h
    have h1 : (((factors G i).filter fun H => 1 / (i : ℝ) < Dev L G g i H).card : ℝ) *
        Real.exp ((i : ℝ) ^ ω) ≤ |C8| * (factors G i).card := by
      refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hcr.le))
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun H hH => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
      refine Real.exp_le_exp.2 ?_
      have hd := (mem_filter.1 hH).2
      rw [one_mul, Real.rpow_add hir, Real.rpow_one]
      have h2 := mul_le_mul_of_nonneg_left hd.le (mul_nonneg hir.le (Real.rpow_nonneg hir.le ω))
      refine le_trans (le_of_eq ?_) h2
      field_simp
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((i : ℝ) ^ ω))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    refine h2.trans_eq (by ring)
  -- hosts of degree `≥ c1 N`
  have hZhost : ∀ (K : SimpleGraph (Fin (2 * n))) (h : ℕ), IsHost c1 (ρ / 2) K h → 0 < h →
      Pw n h / 2 ≤ Z K ∧ (Z K : ℝ) ≤ A * Pw n h := by
    intro K h hK hh
    have h1 := h5 n hnn5 h K hK 1 le_rfl (by
      have : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (ρ / 2 / 10 ^ 6) := Real.one_le_rpow hN1r (by positivity)
      rw [Nat.cast_one]; linarith)
    have h2 := h1.1
    rw [tuples_one] at h2
    have hp : c1 ≤ (h : ℝ) / (2 * n : ℕ) := by
      rw [le_div_iff₀ hNr]; exact hK.dense
    have hp0 : (0 : ℝ) < (h : ℝ) / (2 * n : ℕ) := hc10.trans_le hp
    set p : ℝ := (h : ℝ) / (2 * n : ℕ) with hpdef
    have hex : ((1 : ℕ) : ℝ) / 4 + ((1 : ℕ) : ℝ) / (2 * p) - ((1 : ℕ) : ℝ) ^ 2 / (4 * p) = 1 / 4 + 1 / (4 * p) := by
      push_cast; field_simp; ring
    rw [hex, pow_one, mul_one] at h2
    have hP : Pw n h = ((matchings (2 * n)).card : ℝ) * p ^ n := rfl
    rw [← hP] at h2
    have hPp := Pw_pos hnpos hh
    have hE1 : 1 ≤ Real.exp (1 / 4 + 1 / (4 * p)) := Real.one_le_exp (by positivity)
    have hE2 : Real.exp (1 / 4 + 1 / (4 * p)) ≤ Real.exp (1 / 4 + 1 / (4 * c1)) :=
      Real.exp_le_exp.2 (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith)))
    have hD : 0 < Pw n h * Real.exp (1 / 4 + 1 / (4 * p)) := mul_pos hPp (Real.exp_pos _)
    rw [abs_le] at h2
    have l := (le_div_iff₀ hD).1 (show (1 / 2 : ℝ) ≤ (Z K : ℝ) / (Pw n h * Real.exp (1 / 4 + 1 / (4 * p))) by
      linarith [h2.1])
    have u := (div_le_iff₀ hD).1 (show (Z K : ℝ) / (Pw n h * Real.exp (1 / 4 + 1 / (4 * p))) ≤ 3 / 2 by
      linarith [h2.2])
    constructor
    · have := mul_le_mul_of_nonneg_left hE1 hPp.le
      linarith
    · refine u.trans ?_
      rw [hAdef]
      have := mul_le_mul_of_nonneg_left hE2 hPp.le
      linarith
  -- a factor of small norm and large degree is a host
  have hhost : ∀ i : ℕ, c1 * (2 * n : ℕ) ≤ (i : ℝ) → ∀ H ∈ factors G i,
      opNorm (centred H i) ≤ (i : ℝ) ^ (-ρ) → IsHost c1 (ρ / 2) H i := by
    intro i hi H hH hn'
    refine ⟨isRegular_iff.2 (mem_factors.1 hH).1, hi, hn'.trans ?_⟩
    have h0 : (0 : ℝ) < c1 * (2 * n : ℕ) := mul_pos hc10 hNr
    refine (Real.rpow_le_rpow_of_nonpos h0 hi (by linarith)).trans ?_
    rw [Real.mul_rpow hc10.le hNr.le]
    have h1 : c1 ^ (-ρ) ≤ c1⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hc10 hc11 (by linarith)
    have h2 : c1⁻¹ ≤ ((2 * n : ℕ) : ℝ) ^ (ρ / 2) := by
      refine le_trans ?_ hbig
      exact le_mul_of_one_le_right hc1i (by linarith)
    refine (mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hNr.le _)).trans_eq ?_
    rw [← Real.rpow_add hNr]; congr 1; ring
  have hj2 : ((2 * n : ℕ) : ℝ) ^ kap δ / 2 ≤ j := (half_le_self (Real.rpow_nonneg hNr.le _)).trans hjκ
  obtain ⟨hj1, hbj, hj8, hjc2, htj⟩ := hdeg j hj2 hjg
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hN4 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) ^ 4 := pow_pos hNr 4
  have hK14 : ∀ x : ℝ, 0 ≤ x → x * ((2 * n : ℕ) : ℝ) ^ (K1 + 4) ≤ 1 / 2 →
      x * ((2 * n : ℕ) : ℝ) ^ K1 ≤ (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ / 2 ∧ x ≤ 1 / 2 := by
    intro x hx h
    constructor
    · rw [pow_add, ← mul_assoc] at h
      have h' := mul_le_mul_of_nonneg_right h (inv_nonneg.2 hN4.le)
      rw [mul_assoc, mul_inv_cancel₀ hN4.ne', mul_one] at h'
      linarith
    · exact (le_mul_of_one_le_right hx (one_le_pow₀ hN1r)).trans h
  set exc : SimpleGraph (Fin (2 * n)) → Prop := fun H =>
    c2 < Dev L G g j H ∨ 3 * (j : ℝ) ^ (-ρ) < opNorm (centred H j) with hexc
  have hZ0 : (0 : ℝ) ≤ ∑ H ∈ factors G j, (Z H : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hfin : ∀ X : ℝ, X ≤ (4 * C6 * ((j : ℝ) ^ 2)⁻¹ + 4 * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹) *
        ∑ H ∈ factors G j, (Z H : ℝ) →
      X ≤ (4 * C6 + 4) * (((j : ℝ) ^ 2)⁻¹ + (((2 * n : ℕ) : ℝ) ^ 4)⁻¹) * ∑ H ∈ factors G j, (Z H : ℝ) := by
    intro X hX
    refine hX.trans (mul_le_mul_of_nonneg_right ?_ hZ0)
    have p : (0 : ℝ) ≤ ((j : ℝ) ^ 2)⁻¹ := by positivity
    have q : (0 : ℝ) ≤ (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ := inv_nonneg.2 hN4.le
    have := mul_nonneg hC60 q
    linear_combination 4 * this + 4 * p
  apply hfin
  rcases lt_or_ge g (2 * j) with hdense | hsparse
  · -- degrees above `g/2`
    have hjc : c1 * (2 * n : ℕ) ≤ (j : ℝ) := by
      have : (g : ℝ) ≤ 2 * j := by exact_mod_cast hdense.le
      linarith
    obtain ⟨S, hS⟩ : ∃ S, S = factors G j := ⟨_, rfl⟩
    set Bd := S.filter fun H => 1 / (j : ℝ) < Dev L G g j H with hBd
    have hsub : S.filter exc ⊆ Bd := by
      intro H hH
      obtain ⟨h1, h2⟩ := mem_filter.1 hH
      refine mem_filter.2 ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact lt_of_le_of_lt (hjc2.trans (by linarith)) h2
      · by_contra hcon
        have h3 := hn1 n hnn1 g G (host_mono hG hN1 (by linarith)) j hbj hjg H (hS ▸ h1) (not_lt.1 hcon)
        have h4 : (0 : ℝ) ≤ (j : ℝ) ^ (-ρ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        linarith
    have hBc : (Bd.card : ℝ) ≤ |C8| * Real.exp (-((j : ℝ) ^ ω)) * S.card := by
      rw [hBd, hS]; exact htailS j hj8 hjg hj1
    have hxx : 0 ≤ |C8| * Real.exp (-((j : ℝ) ^ ω)) := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    obtain ⟨t1, t2⟩ := hK14 _ hxx htj
    have hPp := Pw_pos (h := j) hnpos (show 0 < j by omega)
    have hhalf : (S.card : ℝ) / 2 ≤ ((S \ Bd).card : ℝ) := by
      have h1 := card_sdiff_add_card_eq_card (filter_subset (fun H => 1 / (j : ℝ) < Dev L G g j H) S)
      rw [← hBd] at h1
      have h2 : ((S \ Bd).card : ℝ) + Bd.card = S.card := by exact_mod_cast h1
      have h3 := mul_le_mul_of_nonneg_right t2 (Nat.cast_nonneg (α := ℝ) S.card)
      linarith
    have hden : (S.card : ℝ) * Pw n j / 4 ≤ ∑ H ∈ S, (Z H : ℝ) := by
      have h1 : ∑ _H ∈ S \ Bd, Pw n j / 2 ≤ ∑ H ∈ S \ Bd, (Z H : ℝ) := by
        refine sum_le_sum fun H hH => ?_
        obtain ⟨h2, h3⟩ := mem_sdiff.1 hH
        have h4 : Dev L G g j H ≤ 1 / (j : ℝ) := not_lt.1 fun h => h3 (mem_filter.2 ⟨h2, h⟩)
        have h5' := hn1 n hnn1 g G (host_mono hG hN1 (by linarith)) j hbj hjg H (hS ▸ h2) h4
        exact (hZhost H j (hhost j hjc H (hS ▸ h2) h5') (by omega)).1
      rw [sum_const, nsmul_eq_mul] at h1
      have h6 := mul_le_mul_of_nonneg_right hhalf (show 0 ≤ Pw n j / 2 by linarith)
      have h7 : ∑ H ∈ S \ Bd, (Z H : ℝ) ≤ ∑ H ∈ S, (Z H : ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.cast_nonneg _
      linarith
    have hnum : ∑ H ∈ S.filter exc, (Z H : ℝ) ≤ (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ / 2 * (S.card * Pw n j) := by
      have h1 : ∑ H ∈ S.filter exc, (Z H : ℝ) ≤ (Bd.card : ℝ) * (Pw n j * ((2 * n : ℕ) : ℝ) ^ K1) := by
        refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans ?_
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun H hH => ?_
        have h2 : H ∈ factors G j := hS ▸ (mem_filter.1 hH).1
        exact Z_le_Pw hc10 hK1 (by omega) (by omega) hjc (by omega) hlog H (isRegular_iff.2 (mem_factors.1 h2).1)
      refine h1.trans ?_
      have h3 := mul_le_mul_of_nonneg_right hBc
        (show 0 ≤ Pw n j * ((2 * n : ℕ) : ℝ) ^ K1 from mul_nonneg hPp.le (pow_nonneg hNr.le _))
      have h4 := mul_le_mul_of_nonneg_right t1 (show 0 ≤ (S.card : ℝ) * Pw n j from
        mul_nonneg (Nat.cast_nonneg _) hPp.le)
      refine h3.trans (le_trans (le_of_eq (by ring)) h4)
    rw [← hS] at hZ0 ⊢
    have q : (0 : ℝ) ≤ (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ := inv_nonneg.2 hN4.le
    have h1 := mul_le_mul_of_nonneg_left hden (show 0 ≤ 4 * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ by linarith)
    have h2 : 0 ≤ 4 * C6 * ((j : ℝ) ^ 2)⁻¹ * ∑ H ∈ S, (Z H : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) hZ0
    have h3 : 0 ≤ (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ * ((S.card : ℝ) * Pw n j) :=
      mul_nonneg q (mul_nonneg (Nat.cast_nonneg _) hPp.le)
    linear_combination hnum + h1 + h2 + (1 / 2 : ℝ) * h3
  · -- degrees up to `g/2`
    obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hir : ((2 * n : ℕ) : ℝ) ^ kap δ / 2 ≤ i := by
      have h1 : ((2 * n : ℕ) : ℝ) ^ kap δ ≤ (i : ℝ) + 1 := by exact_mod_cast hi ▸ hjκ
      have h2 : (4 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ kap δ := by
        have : (0 : ℝ) ≤ j8 := Nat.cast_nonneg _
        linarith
      linarith
    have hig : i ≤ g := by omega
    obtain ⟨hi1, hbi, hi8, hic2, hti⟩ := hdeg i hir hig
    obtain ⟨h, hh⟩ : ∃ h, h = g - i := ⟨_, rfl⟩
    have hh0 : 0 < h := by omega
    have hhN : h ≤ 2 * n := by omega
    have hih : i ≤ h := by omega
    have hhc : c1 * (2 * n : ℕ) ≤ (h : ℝ) := by
      have : (g : ℝ) ≤ 2 * h := by exact_mod_cast (show g ≤ 2 * h by omega)
      linarith
    obtain ⟨S, hS⟩ : ∃ S, S = factors G i := ⟨_, rfl⟩
    set Bd := S.filter fun H => 1 / (i : ℝ) < Dev L G g i H with hBd
    have hPp := Pw_pos (h := h) hnpos hh0
    have hBc : (Bd.card : ℝ) ≤ |C8| * Real.exp (-((i : ℝ) ^ ω)) * S.card := by
      rw [hBd, hS]; exact htailS i hi8 hig hi1
    have hxx : 0 ≤ |C8| * Real.exp (-((i : ℝ) ^ ω)) := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    obtain ⟨t1, t2⟩ := hK14 _ hxx hti
    have hir1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hir0 : (0 : ℝ) < i := by linarith
    have hdiff : ∀ H' ∈ S, IsRegular (G \ H') h := by
      intro H' hH'
      rw [hh]
      have h1 := mem_factors.1 (hS ▸ hH')
      exact deg_sdiff hGr (isRegular_iff.2 h1.1) h1.2
    have hgood : ∀ H' ∈ S \ Bd, Dev L G g i H' ≤ 1 / (i : ℝ) ∧ opNorm (centred H' i) ≤ (i : ℝ) ^ (-ρ) ∧
        IsHost c1 (ρ / 2) (G \ H') h := by
      intro H' hH'
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hH'
      have h3 : Dev L G g i H' ≤ 1 / (i : ℝ) := not_lt.1 fun hc => h2 (mem_filter.2 ⟨h1, hc⟩)
      have h4 := hn1 n hnn1 g G (host_mono hG hN1 (by linarith)) i hbi hig H' (hS ▸ h1) h3
      refine ⟨h3, h4, hdiff H' h1, hhc, ?_⟩
      have hle := (mem_factors.1 (hS ▸ h1)).2
      have hgr : (0 : ℝ) < g := by exact_mod_cast hg1
      have hhr : (0 : ℝ) < h := by exact_mod_cast hh0
      have hhg : (h : ℝ) = g - i := by rw [hh, Nat.cast_sub hig]
      refine (norm_sdiff G H' hle hig (show 0 < g by omega) hh0 hh (by omega)).trans ?_
      have p1 : (g : ℝ) / h * opNorm (centred G g) ≤ c1⁻¹ * ((2 * n : ℕ) : ℝ) ^ (-ρ) := by
        have q1 : (g : ℝ) / h ≤ c1⁻¹ := by
          rw [div_le_iff₀ hhr, inv_mul_eq_div, le_div_iff₀ hc10]
          have : (g : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast hgN
          have := mul_le_mul_of_nonneg_right this hc10.le
          linarith
        exact mul_le_mul q1 (hG.norm_le.trans (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)))
          (opNorm_nonneg _) hc1i
      have p2 : (i : ℝ) / h * opNorm (centred H' i) ≤ c1⁻¹ * ((2 * n : ℕ) : ℝ) ^ (-ρ) := by
        refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
        have q1 : (i : ℝ) / h * (i : ℝ) ^ (-ρ) = (i : ℝ) ^ (1 - ρ) / h := by
          rw [sub_eq_add_neg, Real.rpow_add hir0, Real.rpow_one]; ring
        have q2 : (i : ℝ) ^ (1 - ρ) ≤ ((2 * n : ℕ) : ℝ) ^ (1 - ρ) :=
          Real.rpow_le_rpow hir0.le (by exact_mod_cast (show i ≤ 2 * n by omega)) (by linarith)
        have q3 : ((2 * n : ℕ) : ℝ) ^ (1 - ρ) = ((2 * n : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ (-ρ) := by
          rw [sub_eq_add_neg, Real.rpow_add hNr, Real.rpow_one]
        rw [q1, div_le_iff₀ hhr]
        refine q2.trans (q3.le.trans ?_)
        have q4 : ((2 * n : ℕ) : ℝ) ≤ c1⁻¹ * h := by
          rw [inv_mul_eq_div, le_div_iff₀ hc10, mul_comm]; exact hhc
        refine (mul_le_mul_of_nonneg_right q4 (Real.rpow_nonneg hNr.le _)).trans_eq ?_
        ring
      refine (add_le_add p1 p2).trans ?_
      have q5 : c1⁻¹ * 2 ≤ ((2 * n : ℕ) : ℝ) ^ (ρ / 2) :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) hc1i) hbig
      have q6 : ((2 * n : ℕ) : ℝ) ^ (ρ / 2) * ((2 * n : ℕ) : ℝ) ^ (-ρ) = ((2 * n : ℕ) : ℝ) ^ (-(ρ / 2)) := by
        rw [← Real.rpow_add hNr]; congr 1; ring
      have q7 := mul_le_mul_of_nonneg_right q5 (Real.rpow_nonneg hNr.le (-ρ))
      rw [q6] at q7
      linarith
    have hhalf : (S.card : ℝ) / 2 ≤ ((S \ Bd).card : ℝ) := by
      have h1 := card_sdiff_add_card_eq_card (filter_subset (fun H => 1 / (i : ℝ) < Dev L G g i H) S)
      rw [← hBd] at h1
      have h2 : ((S \ Bd).card : ℝ) + Bd.card = S.card := by exact_mod_cast h1
      have h3 := mul_le_mul_of_nonneg_right t2 (Nat.cast_nonneg (α := ℝ) S.card)
      linarith
    -- the denominator
    have hden : (S.card : ℝ) * Pw n h / 4 ≤ ∑ H ∈ factors G j, (Z H : ℝ) := by
      have h1 := sum_switch G i (fun _ => (1 : ℝ))
      simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, card_pm] at h1
      rw [hi, h1, ← hS]
      have h2 : ∑ _H ∈ S \ Bd, Pw n h / 2 ≤ ∑ H' ∈ S \ Bd, (Z (G \ H') : ℝ) :=
        sum_le_sum fun H' hH' => (hZhost _ h (hgood H' hH').2.2 hh0).1
      rw [sum_const, nsmul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right hhalf (show 0 ≤ Pw n h / 2 by linarith)
      have h4 : ∑ H' ∈ S \ Bd, (Z (G \ H') : ℝ) ≤ ∑ H' ∈ S, (Z (G \ H') : ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.cast_nonneg _
      linarith
    -- the new copies
    set new : (F : Motif L) → SimpleGraph (Fin (2 * n)) → Perm (Fin (2 * n)) → Finset (Fin F.1.1.val ↪ Fin (2 * n)) :=
      fun F H' σ => (embs F.1.2 (H' ⊔ mg σ)).filter fun φ => φ ∉ embs F.1.2 H' with hnew
    have hMpart : ∀ H' ∈ S \ Bd, ∀ SM : Finset (Sym2 (Fin (2 * n))), SM.card ≤ 2 * L →
        ∑ σ ∈ pm (G \ H'), (if (∀ z ∈ SM, z ∈ (mg σ).edgeSet) then (1 : ℝ) else 0) ≤
          (C0 * ((2 * n : ℕ) : ℝ)⁻¹) ^ SM.card * (A * Pw n h) := by
      intro H' hH' SM hSMc
      have hK := (hgood H' hH').2.2
      have h1 := hNp (2 * n) hNpn h (G \ H') hK 1 one_pos SM hSMc
      unfold Enu at h1
      have hZK := hZhost _ h hK hh0
      have hZpos : (0 : ℝ) < Z (G \ H') := lt_of_lt_of_le (by linarith) hZK.1
      have hc1' : (factors (G \ H') 1).card = Z (G \ H') := by
        have := card_factors_one (G \ H') (fun _ => True)
        rwa [filter_true_of_mem (fun _ _ => trivial), filter_true_of_mem (fun _ _ => trivial), card_pm] at this
      rw [sum_boole, hc1', div_le_iff₀ hZpos,
        card_factors_one (G \ H') (fun A => ∀ z ∈ SM, z ∈ A.edgeSet)] at h1
      rw [sum_boole]
      refine h1.trans (mul_le_mul (pow_le_pow_left₀ (mul_nonneg hCp.le (by positivity)) ?_ _) hZK.2
        (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hC00 (inv_nonneg.2 hNr.le)) _))
      rw [Nat.cast_one, one_div]
      exact mul_le_mul_of_nonneg_right hC0p (inv_nonneg.2 hNr.le)
    have hOpart : ∀ So : Finset (Sym2 (Fin (2 * n))), So.card ≤ 2 * L →
        ∑ H' ∈ S \ Bd, (if (∀ z ∈ So, z ∈ H'.edgeSet) then (1 : ℝ) else 0) ≤
          (C0 * ((j : ℝ) * ((2 * n : ℕ) : ℝ)⁻¹)) ^ So.card * S.card := by
      intro So hSoc
      refine (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by split_ifs <;> norm_num).trans ?_
      rcases Nat.eq_zero_or_pos S.card with h0 | h0
      · rw [card_eq_zero.1 h0, sum_empty, card_empty, Nat.cast_zero, mul_zero]
      have hcr : (0 : ℝ) < S.card := by exact_mod_cast h0
      have h1 := hNq (2 * n) hNqn g G hG i (by omega) So hSoc
      unfold Enu at h1
      rw [← hS, div_le_iff₀ hcr] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hCq.le (by positivity)) ?_ _)
        hcr.le)
      rw [div_eq_mul_inv]
      refine mul_le_mul hC0q (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hNr.le)) (by positivity) hC00
      exact_mod_cast (show i ≤ j by omega)
    have hmoment : ∀ F : Motif L, ∑ H' ∈ S \ Bd, ∑ σ ∈ pm (G \ H'), ((new F H' σ).card : ℝ) ^ 2 ≤
        W F * (j : ℝ) ^ (2 * (F.1.2.edgeFinset.card - 1)) * ((S.card : ℝ) * Pw n h) := by
      intro F
      have h := moment_bound (n := n) (j := j) (L := L) F.1.2 (hF F).1 rfl (hF F).2 (hFL F)
        ((hFv F).trans_le (hF F).2) G (S \ Bd) (C0 := C0) (A := A) (P := Pw n h) (Sc := (S.card : ℝ)) hC01 hA0.le
        hPp.le (Nat.cast_nonneg _) hnpos hjr (fun H' hH' SM hSMc => hMpart H' hH' SM hSMc)
        (fun So hSo => hOpart So hSo)
      rw [hWdef]
      exact h
    -- an exceptional factor has many new copies
    have hexcind : ∀ H' ∈ S \ Bd, ∀ σ ∈ pm (G \ H'),
        (if exc (H' ⊔ mg σ) then (1 : ℝ) else 0) ≤
          θ⁻¹ * ∑ F : Motif L, (((new F H' σ).card : ℝ) / (j : ℝ) ^ F.1.2.edgeFinset.card) ^ 2 := by
      intro H' hH' σ hσ
      have hR : 0 ≤ θ⁻¹ * ∑ F : Motif L, (((new F H' σ).card : ℝ) / (j : ℝ) ^ F.1.2.edgeFinset.card) ^ 2 :=
        mul_nonneg (inv_nonneg.2 hθ0.le) (sum_nonneg fun _ _ => sq_nonneg _)
      split_ifs with hx
      swap
      · exact hR
      obtain ⟨hdev, hnrm, -⟩ := hgood H' hH'
      have hHS : H' ∈ factors G i := hS ▸ (mem_sdiff.1 hH').1
      have hH'r : IsRegular H' i := isRegular_iff.2 (mem_factors.1 hHS).1
      have hmm : σ ∈ matchings (2 * n) := (mem_pm.1 hσ).1
      have hdisj : Disjoint H' (mg σ) :=
        (disjoint_sdiff_self_right (x := H') (y := G)).mono_right (mg_le hσ)
      have hjr0 : (0 : ℝ) < j := by linarith
      have hij : (i : ℝ) + 1 = j := by exact_mod_cast hi.symm
      have hnrm' : opNorm (centred (H' ⊔ mg σ) j) ≤ 3 * (j : ℝ) ^ (-ρ) := by
        have h1 := norm_add_matching (i := i) H' hmm hdisj hi1
        rw [← hi] at h1
        have p4 : (i : ℝ) ^ (-ρ) ≤ 2 * (j : ℝ) ^ (-ρ) := by
          have q1 : (j : ℝ) / 2 ≤ i := by linarith
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) q1 (by linarith)).trans ?_
          rw [Real.div_rpow hjr0.le two_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
          have q2 : (2 : ℝ)⁻¹ ≤ 2 ^ (-ρ) := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          have q3 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 2 * (j : ℝ) ^ (-ρ) from
            mul_nonneg two_pos.le (Real.rpow_nonneg hjr0.le _))
          linarith
        have p5 : 2 * (j : ℝ)⁻¹ ≤ (j : ℝ) ^ (-ρ) / 1 * (1 / 1) := by
          rw [div_one, div_one, mul_one]
          have q1 : (4 : ℝ) ≤ (j : ℝ) ^ (1 - ρ) := by
            refine hk1ρ.trans ?_
            rw [Real.rpow_mul hNr.le]
            exact Real.rpow_le_rpow (Real.rpow_nonneg hNr.le _) hjκ (by linarith)
          have q2 : (j : ℝ) ^ (1 - ρ) * (j : ℝ)⁻¹ = (j : ℝ) ^ (-ρ) := by
            rw [sub_eq_add_neg, Real.rpow_add hjr0, Real.rpow_one]; field_simp
          have q3 := mul_le_mul_of_nonneg_right q1 (inv_nonneg.2 hjr0.le)
          rw [q2] at q3
          have q4 : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
          linarith
        rw [div_one, div_one, mul_one] at p5
        linarith
      have hD : c2 < Dev L G g j (H' ⊔ mg σ) := by
        rcases hx with hx | hx
        · exact hx
        · exact absurd hnrm' (not_le.2 hx)
      obtain ⟨x, hxdef⟩ : ∃ x : Motif L → ℝ,
          x = fun F => ((new F H' σ).card : ℝ) / (j : ℝ) ^ F.1.2.edgeFinset.card := ⟨_, rfl⟩
      have hx0 : ∀ F, 0 ≤ x F := fun F => by rw [hxdef]; positivity
      have hterm : ∀ F : Motif L, |Tm F.1.2 j (H' ⊔ mg σ) - tref F.1.2 G g j| ≤
          |Tm F.1.2 i H' - tref F.1.2 G g i| + ((F.1.2.edgeFinset.card : ℝ) * B + c1⁻¹ * I) * (j : ℝ)⁻¹ + x F := by
        intro F
        have h := dev_step F.1.2 G H' (mg σ) hi1 hig hi (hio F) (hIF F) hc1i hBdef
          (embs_div_le (hF F).1 (hF F).2 G hGr hc10 (by omega)
            (le_trans (mul_le_mul_of_nonneg_right (by linarith) hNr.le) hgc))
        rw [hxdef]
        exact h
      have hsum : c2 / 2 ≤ ∑ F, x F := by
        have h1 : Dev L G g j (H' ⊔ mg σ) ≤ Dev L G g i H' + Ca * (j : ℝ)⁻¹ + ∑ F, x F := by
          unfold Dev
          rw [hCadef, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_le_sum fun F _ => hterm F
        have h2 : Dev L G g i H' + Ca * (j : ℝ)⁻¹ ≤ c2 / 2 := by
          have h3 : Ca * (j : ℝ)⁻¹ ≤ Ca * (i : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hir0 (by linarith)) hCa0
          have h4 : (1 + Ca) * (i : ℝ)⁻¹ ≤ c2 / 2 := by
            have q1 : 4 * (1 + Ca) / c2 ≤ 2 * i := by
              have : ((2 * n : ℕ) : ℝ) ^ kap δ ≤ 2 * i := by linarith only [hir]
              linarith only [this, hkc2]
            rw [div_le_iff₀ hc2] at q1
            rw [← div_eq_mul_inv, div_le_iff₀ hir0]
            linarith only [q1]
          rw [one_div] at hdev
          rw [add_mul, one_mul] at h4
          linarith only [hdev, h3, h4]
        linarith only [h1, h2, hD]
      have hsq : θ ≤ ∑ F, x F ^ 2 := by
        have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Motif L))) (f := x)
        rw [card_univ] at h1
        have h2 : (c2 / 2) ^ 2 ≤ (∑ F, x F) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
        have h3 : 0 ≤ ∑ F, x F ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        rw [hθdef, div_le_iff₀ (by positivity)]
        have := h2.trans h1
        nlinarith
      have h1 : ∑ F, (((new F H' σ).card : ℝ) / (j : ℝ) ^ F.1.2.edgeFinset.card) ^ 2 = ∑ F, x F ^ 2 := by
        rw [hxdef]
      rw [h1, inv_mul_eq_div, le_div_iff₀ hθ0, one_mul]
      exact hsq
    -- conclusion
    have hgoodsum : ∑ H' ∈ S \ Bd, ∑ σ ∈ pm (G \ H'), (if exc (H' ⊔ mg σ) then (1 : ℝ) else 0) ≤
        C6 * ((j : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) * Pw n h) := by
      refine (sum_le_sum fun H' hH' => sum_le_sum fun σ hσ => hexcind H' hH' σ hσ).trans ?_
      have hswap : ∑ H' ∈ S \ Bd, ∑ σ ∈ pm (G \ H'),
            θ⁻¹ * ∑ F : Motif L, (((new F H' σ).card : ℝ) / (j : ℝ) ^ F.1.2.edgeFinset.card) ^ 2 =
          θ⁻¹ * ∑ F : Motif L, (∑ H' ∈ S \ Bd, ∑ σ ∈ pm (G \ H'), ((new F H' σ).card : ℝ) ^ 2) *
            (((j : ℝ) ^ F.1.2.edgeFinset.card) ^ 2)⁻¹ := by
        simp only [← mul_sum]
        congr 1
        rw [sum_congr rfl fun H' _ => sum_comm, sum_comm]
        refine sum_congr rfl fun F _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun H' _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun σ _ => by rw [div_pow, div_eq_mul_inv]
      rw [hswap, hC6def, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hθ0.le)
      rw [sum_mul]
      refine sum_le_sum fun F _ => ?_
      refine (mul_le_mul_of_nonneg_right (hmoment F) (by positivity)).trans_eq ?_
      have he1 : 1 ≤ F.1.2.edgeFinset.card := (hFv F).trans_le (hF F).2
      obtain ⟨d, hd⟩ : ∃ d, F.1.2.edgeFinset.card = d + 1 := ⟨F.1.2.edgeFinset.card - 1, by omega⟩
      rw [hd, Nat.add_sub_cancel]
      have hj0 : (j : ℝ) ≠ 0 := by positivity
      rw [show 2 * d = d * 2 by ring, pow_mul, pow_succ]
      field_simp
      ring
    have hbadsum : ∑ H' ∈ Bd, (Z (G \ H') : ℝ) ≤ (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ / 2 * ((S.card : ℝ) * Pw n h) := by
      have h1 : ∑ H' ∈ Bd, (Z (G \ H') : ℝ) ≤ (Bd.card : ℝ) * (Pw n h * ((2 * n : ℕ) : ℝ) ^ K1) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun H' hH' => ?_
        exact Z_le_Pw hc10 hK1 (by omega) hh0 hhc hhN hlog _ (hdiff H' (mem_filter.1 hH').1)
      refine h1.trans ?_
      have h3 := mul_le_mul_of_nonneg_right hBc
        (show 0 ≤ Pw n h * ((2 * n : ℕ) : ℝ) ^ K1 from mul_nonneg hPp.le (pow_nonneg hNr.le _))
      have h4 := mul_le_mul_of_nonneg_right t1 (show 0 ≤ (S.card : ℝ) * Pw n h from
        mul_nonneg (Nat.cast_nonneg _) hPp.le)
      refine h3.trans (le_trans (le_of_eq (by ring)) h4)
    have hnum : ∑ H ∈ (factors G j).filter exc, (Z H : ℝ) ≤
        (C6 * ((j : ℝ) ^ 2)⁻¹ + (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ / 2) * ((S.card : ℝ) * Pw n h) := by
      have h1 := sum_switch G i (fun H => if exc H then (1 : ℝ) else 0)
      rw [← hi, ← hS] at h1
      have h2 : ∑ H ∈ (factors G j).filter exc, (Z H : ℝ) =
          ∑ H ∈ factors G j, (if exc H then (1 : ℝ) else 0) * Z H := by
        rw [sum_filter]
        exact sum_congr rfl fun H _ => by split_ifs <;> simp
      have h3 : ∑ H' ∈ Bd, ∑ σ ∈ pm (G \ H'), (if exc (H' ⊔ mg σ) then (1 : ℝ) else 0) ≤
          ∑ H' ∈ Bd, (Z (G \ H') : ℝ) := by
        refine sum_le_sum fun H' _ => ?_
        rw [← card_pm, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        exact sum_le_sum fun σ _ => by split_ifs <;> norm_num
      have h4 := sum_sdiff (f := fun H' => ∑ σ ∈ pm (G \ H'), (if exc (H' ⊔ mg σ) then (1 : ℝ) else 0))
        (filter_subset (fun H => 1 / (i : ℝ) < Dev L G g i H) S)
      rw [← hBd] at h4
      rw [h2, h1, ← h4, add_mul]
      exact add_le_add hgoodsum (h3.trans hbadsum)
    have q : (0 : ℝ) ≤ (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ := inv_nonneg.2 hN4.le
    have p : (0 : ℝ) ≤ ((j : ℝ) ^ 2)⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hden (show 0 ≤ 4 * C6 * ((j : ℝ) ^ 2)⁻¹ +
      4 * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ from add_nonneg (mul_nonneg (by linarith) p) (by linarith))
    have h2 : 0 ≤ (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ * ((S.card : ℝ) * Pw n h) :=
      mul_nonneg q (mul_nonneg (Nat.cast_nonneg _) hPp.le)
    linear_combination hnum + h1 + (1 / 2 : ℝ) * h2

end

end DenseHost.Exceptional
