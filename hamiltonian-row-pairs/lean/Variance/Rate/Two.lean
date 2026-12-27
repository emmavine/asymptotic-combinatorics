module

public import Variance.Rate.Steps
public import LatinSeq.TwoBlocks.Main
public import LatinSeq.Entropy.Gain

@[expose] public section

/-!
# `StepTwoBlocks` and `StepGain` with errors `O(1/a)`, `a = n^(1/200)`

The proofs of `LatinSeq.TwoBlocks.stepTwoBlocks` and `LatinSeq.Entropy.stepGain` with explicit errors.

Origin. The idea of separating two blocks of rows by a random relabelling is in Mira, preprint hexagon:2612.02237v1,
Lemma 5.1; the proof is different.
The idea of paying for the last rows by early blocks is in Mira, preprint hexagon:2612.02237v1, Sections 3 and 4;
the use of two blocks in an entropy inequality is different.
-/

namespace Variance.Rate

open Finset Equiv Filter LatinSeq LatinSeq.Counting LatinSeq.TwoBlocks LatinSeq.Entropy
open scoped Classical Topology

noncomputable section

theorem two_final {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 4) :
    Real.exp (3 * σ) * (σ + 2 * Real.exp (2 * σ) - 1) ^ 2 ≤ 1 + 200 * σ := by
  have ex : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x ≤ 1 + 2 * x := by
    intro x x0 x1
    have h := (abs_le.1 (Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg x0]; exact x1))).2
    rw [abs_of_nonneg x0] at h; linarith
  have e3 := ex (3 * σ) (by linarith) (by linarith)
  have e2 := ex (2 * σ) (by linarith) (by linarith)
  have p : 1 ≤ Real.exp (2 * σ) := Real.one_le_exp (by linarith)
  have a : (σ + 2 * Real.exp (2 * σ) - 1) ^ 2 ≤ (1 + 9 * σ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine (mul_le_mul e3 a (sq_nonneg _) (by linarith)).trans ?_
  have s2 : σ ^ 2 ≤ σ / 4 := by rw [sq]; nlinarith
  have s3 : σ ^ 3 ≤ σ / 16 := by
    have := mul_le_mul_of_nonneg_left s2 h0
    nlinarith
  nlinarith

theorem stepTwoBlocks : StepTwoBlocks := by
  rintro ⟨C, small⟩
  set S : ℝ := max C 216 with hS
  have S1 : 216 ≤ S := le_max_right _ _
  refine ⟨200 * S, ?_⟩
  filter_upwards [small, tendsto_bsize.eventually_ge_atTop 1, tendsto_As.eventually_ge_atTop (4 * S),
    ev_pow_le 16 (p := 2) (by norm_num), ev_pow_le 24 (p := 1) (by norm_num), eventually_gt_atTop 0]
    with n h1 hb hAS h16 h24 hn
  have ha0 : 0 < As n := by linarith
  have ha : 1 ≤ As n := by linarith
  set σ : ℝ := S / As n with hσdef
  have hσ : 0 < σ := div_pos (by linarith) ha0
  have hσ1 : σ ≤ 1 / 4 := by rw [hσdef, div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have le : ∀ c ≤ S, c / As n ≤ σ := fun c hc => div_le_div_of_nonneg_right hc ha0.le
  have h1 := h1.trans (le C (le_max_left _ _))
  have her : ∀ k ≤ 2 * bsize n, (k : ℝ) * er n (2 * bsize n) ≤ σ := by
    intro k hk
    refine (mul_er_le hn hk ha).trans ((pow_div_le (by positivity) ha (by norm_num)).trans ?_)
    have h := le 108 (by linarith)
    have e : 9 * ((2 : ℕ) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) + 1) / As n = 108 / As n := by push_cast; ring
    rw [e]; exact h
  have h4 : 16 / As n ≤ σ := le 16 (by linarith)
  rw [mul_div_assoc]
  change _ ≤ 1 + 200 * σ
  set b := bsize n with hbdef
  have hb1 : 1 ≤ b := hb
  have hbA := bsize_le_As n
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hN : 16 * b ^ 2 ≤ n := by
    have : (16 : ℝ) * (b : ℝ) ^ 2 ≤ n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbA 2) (by norm_num)).trans h16
    exact_mod_cast this
  have hK : 8 * (2 * b + 1) ≤ n := by
    have : (8 : ℝ) * (2 * b + 1) ≤ n := by rw [pow_one] at h24; linarith
    exact_mod_cast this
  have hbn : b ≤ n := by omega
  refine (two_blocks_le hb1 hK hN).trans (le_trans ?_ (two_final hσ.le hσ1))
  have e2 : (b : ℝ) * er n (2 * b) ≤ σ := her b (by omega)
  have e1 : 16 * (b : ℝ) ^ 4 / n ≤ σ := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hbA 4) (by norm_num)) (Nat.cast_nonneg _)) ?_
    exact (pow_div_le (by norm_num) ha (by norm_num)).trans h4
  have e3 : 2 * ((b : ℝ) * er n (2 * b)) ≤ σ := by
    have := her (2 * b) le_rfl
    push_cast at this
    linarith
  have hm : m2 n b ≤ σ + 2 * Real.exp (2 * σ) - 1 := by
    rw [m2_eq hbn]
    have a1 := h1
    have a2 : Emu n b (ff n b) ≤ Real.exp (2 * σ) := by
      rw [Emu_ff hbn]
      refine (facts_div_Xk hK (by omega : b ≤ 2 * b)).2.trans (Real.exp_le_exp.2 ?_)
      linarith
    linarith
  refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) (pow_le_pow_left₀ (m2_nonneg _ _) hm 2) (sq_nonneg _)
    (Real.exp_pos _).le

theorem stepGain : StepGain := by
  rintro ⟨C, hT⟩
  refine ⟨|C|, ?_⟩
  filter_upwards [hT, eventually_mul_bsize_le 3, eventually_gt_atTop 0] with n hQ0 h3 hn
  set ε : ℝ := |C| / As n with hεdef
  have hε : 0 ≤ ε := div_nonneg (abs_nonneg _) (As_nonneg n)
  have hQ := hQ0.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (le_abs_self C) (As_nonneg n)))
  rw [← hεdef] at hQ
  set b := bsize n with hb
  set k := n - b with hk
  have hkm : k + b = n := by omega
  have hkn : k ≤ n := by omega
  have hle : b + b ≤ k := by omega
  have hbn : b ≤ n := by omega
  -- the two early blocks
  set f1 : (Fin k → Perm (Fin n)) → ℝ := fun σ =>
    ff n b (colourGraph fun i => σ (Fin.castLE hle (Fin.castAdd b i))) with hf1
  set f2 : (Fin k → Perm (Fin n)) → ℝ := fun σ =>
    ff n b (colourGraph fun i => σ (Fin.castLE hle (Fin.natAdd b i))) with hf2
  have hPb : 0 < Pz n b := Pz_pos hbn
  have hff : ∀ G, 0 ≤ ff n b G := fun G => div_nonneg (Nat.cast_nonneg _) hPb.le
  have hpos : ∀ (e : Fin b → Fin k) (_ : Function.Injective e) (σ : Fin k → Perm (Fin n)),
      0 < pStar σ → 0 < ff n b (colourGraph fun i => σ (e i)) := by
    intro e he σ hσ
    have hp := (qW_pos_of_pStar_pos hσ).1
    exact div_pos (by exact_mod_cast Col_pos_of_partial (isPartial_comp hp e he)) hPb
  have inj1 : Function.Injective fun i : Fin b => Fin.castLE hle (Fin.castAdd b i) :=
    (Fin.castLE_injective hle).comp (Fin.castAdd_injective _ _)
  have inj2 : Function.Injective fun i : Fin b => Fin.castLE hle (Fin.natAdd b i) :=
    (Fin.castLE_injective hle).comp (Fin.natAdd_injective _ _)
  have hQk : ∑ σ : Fin k → Perm (Fin n), qW σ * (f1 σ * f2 σ) ≤ 1 + ε := by
    have h := sum_qW_prefix_le (n := n) (l := b + b) (k := k)
      (fun τ => ff n b (colourGraph (τ ∘ Fin.castAdd b)) * ff n b (colourGraph (τ ∘ Fin.natAdd b)))
      (fun τ => mul_nonneg (hff _) (hff _)) hle
    refine h.trans (le_trans (le_of_eq ?_) hQ)
    exact sum_congr rfl fun τ _ => by ring
  have hent := Epre_log_le (n := n) hkn (fun σ => f1 σ * f2 σ) (fun σ => mul_nonneg (hff _) (hff _))
    (fun σ hσ => mul_pos (hpos _ inj1 σ hσ) (hpos _ inj2 σ hσ)) hQk
  have hlog : Real.log (1 + ε) ≤ ε := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by linarith)
    linarith
  have hsplit : Epre n k (fun σ => Real.log (f1 σ * f2 σ)) =
      Epre n k (fun σ => Real.log (f1 σ)) + Epre n k (fun σ => Real.log (f2 σ)) := by
    unfold Epre
    rw [← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    dsimp only
    rcases (pStar_nonneg σ).lt_or_eq with hp | hp
    · rw [Real.log_mul (hpos _ inj1 σ hp).ne' (hpos _ inj2 σ hp).ne', mul_add]
    · simp [← hp]
  -- exchangeability
  have hex : ∀ (e : Fin b → Fin k) (_ : Function.Injective e),
      Epre n k (fun σ => Real.log (ff n b (colourGraph fun i => σ (e i)))) =
        Epre n k (fun σ => Real.log (ff n b (rem σ))) := by
    intro e he
    rw [Epre_eq_avgF hkm, Epre_eq_avgF hkm]
    have hrem : avgF n (k + b) (fun F => Real.log (ff n b (rem (F ∘ Fin.castAdd b)))) =
        avgF n (k + b) (fun F => Real.log (ff n b (colourGraph (F ∘ Fin.natAdd k)))) := by
      unfold avgF
      congr 1
      refine sum_congr rfl fun F hF => ?_
      have hF' := mem_facts.1 hF
      have hkle : k ≤ k + b := by omega
      have e1 : (F ∘ Fin.castAdd b) = fun t : Fin k => F (Fin.castLE hkle t) := by
        funext t; exact congrArg F (Fin.ext (by simp))
      have e2 : rem (fun t : Fin k => F (Fin.castLE hkle t)) = colourGraph (F ∘ Fin.natAdd k) := by
        rw [rem_pre_eq hkm hF' k hkle, colourGraph_comp]
        congr 1
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro htk
          have := t.isLt
          exact ⟨⟨t.val - k, by omega⟩, Fin.ext (by simp; omega)⟩
        · rintro ⟨i, rfl⟩
          simp
      dsimp only
      rw [e1, e2]
    rw [hrem]
    exact avgF_block (fun G => Real.log (ff n b G)) (fun i => Fin.castAdd b (e i)) (Fin.natAdd k)
      ((Fin.castAdd_injective _ _).comp he) (Fin.natAdd_injective _ _)
  have hK : Kent n k = Kn n := rfl
  have a1 := hex _ inj1
  have a2 := hex _ inj2
  change Epre n k (fun σ => Real.log (f1 σ)) = _ at a1
  change Epre n k (fun σ => Real.log (f2 σ)) = _ at a2
  rw [hsplit, a1, a2, hK] at hent
  linarith

end

end Variance.Rate
