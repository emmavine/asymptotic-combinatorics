module

public import HamiltonDecompositions.Skeleton

/-!
# The entropy gain of the last block

The entropy inequality, and the step `StepGain`: `E_U log f_b(G_b) ≤ H/2 + o(1)` from the two early blocks. Port of
`Entropy/Inequality.lean` and `Entropy/Gain.lean` of the project `oneFactorizations`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Filter
open OneFactorizations (regs Emu Ymat Word)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical Topology

noncomputable section

variable {N n k m l b L : ℕ}

/-- `E_* log g ≤ K + log M` whenever `E_Q g ≤ M` and `g > 0` on the support of `P_*`. -/
theorem Epre_log_le (h : k + m = n)
    (g : (Fin k → SimpleGraph (Fin (2 * n + 1))) → ℝ) (hg : ∀ σ, 0 ≤ g σ) (hpos : ∀ σ, 0 < pStar σ → 0 < g σ)
    {M : ℝ} (hM : ∑ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), qW σ * g σ ≤ M) :
    Epre n k (fun σ => Real.log (g σ)) ≤ Kent n k + Real.log M := by
  have hs := sum_pStar h
  have hM0 : 0 < M := by
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), 0 < pStar σ := by
      by_contra hc
      push Not at hc
      have : ∑ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), pStar σ ≤ 0 := sum_nonpos fun σ _ => hc σ
      linarith
    have hq := qW_pos (isPartial_of_pStar_pos hσ)
    refine lt_of_lt_of_le (mul_pos hq (hpos σ hσ)) (le_trans ?_ hM)
    exact single_le_sum (f := fun σ => qW σ * g σ)
      (fun τ _ => mul_nonneg (qW_nonneg τ) (hg τ)) (mem_univ σ)
  have key : ∀ σ : Fin k → SimpleGraph (Fin (2 * n + 1)),
      pStar σ * Real.log (g σ) - pStar σ * Real.log (pStar σ / qW σ) - pStar σ * Real.log M ≤
        qW σ * g σ / M - pStar σ := by
    intro σ
    rcases (pStar_nonneg σ).lt_or_eq with hp | hp
    swap
    · rw [← hp]
      simp only [zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg (qW_nonneg σ) (hg σ)) hM0.le
    have hq := qW_pos (isPartial_of_pStar_pos hp)
    have hgs := hpos σ hp
    have hy : 0 < qW σ * g σ / (M * pStar σ) := div_pos (mul_pos hq hgs) (mul_pos hM0 hp)
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hp.le
    have e1 : Real.log (qW σ * g σ / (M * pStar σ)) =
        Real.log (g σ) - Real.log (pStar σ / qW σ) - Real.log M := by
      rw [Real.log_div (mul_pos hq hgs).ne' (mul_pos hM0 hp).ne', Real.log_mul hq.ne' hgs.ne',
        Real.log_mul hM0.ne' hp.ne', Real.log_div hp.ne' hq.ne']
      ring
    have e2 : pStar σ * (qW σ * g σ / (M * pStar σ) - 1) = qW σ * g σ / M - pStar σ := by
      have := hp.ne'
      have := hM0.ne'
      field_simp
    rw [e1, e2] at hl
    linarith
  have := sum_le_sum fun σ (_ : σ ∈ univ) => key σ
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hs, ← sum_div] at this
  have h1 : (∑ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), qW σ * g σ) / M ≤ 1 := (div_le_one hM0).2 hM
  unfold Epre Kent
  linarith

theorem sum_snoc (f : (Fin (k + 1) → SimpleGraph (Fin N)) → ℝ) :
    ∑ σ, f σ = ∑ σ : Fin k → SimpleGraph (Fin N), ∑ x : SimpleGraph (Fin N),
      f (Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x) := by
  rw [← (Fin.snocEquiv fun _ => SimpleGraph (Fin N)).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

theorem sum_qW_snoc_le (σ : Fin k → SimpleGraph (Fin N)) :
    ∑ x, qW (Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x) ≤ qW σ := by
  simp only [qW_snoc]
  rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_right (qW_nonneg σ) mul_inv_le_one

/-- Forgetting the colours after the first `l` ones can only increase the `Q`-average. -/
theorem sum_qW_restrict_le (h : (Fin l → SimpleGraph (Fin N)) → ℝ) (hh : ∀ τ, 0 ≤ h τ) :
    ∀ d (hle : l ≤ l + d),
      ∑ σ : Fin (l + d) → SimpleGraph (Fin N), qW σ * h (fun i => σ (Fin.castLE hle i)) ≤
        ∑ τ : Fin l → SimpleGraph (Fin N), qW τ * h τ := by
  intro d
  induction d with
  | zero =>
    intro hle
    exact le_of_eq (sum_congr rfl fun σ _ => rfl)
  | succ d ih =>
    intro hle
    have hle' : l ≤ l + d := by omega
    refine le_trans ?_ (ih hle')
    change (∑ σ : Fin (l + d + 1) → SimpleGraph (Fin N), qW σ * h (fun i => σ (Fin.castLE hle i))) ≤ _
    rw [sum_snoc]
    refine sum_le_sum fun σ _ => ?_
    have e : ∀ x : SimpleGraph (Fin N), (fun i => Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x
        (Fin.castLE hle i)) = fun i => σ (Fin.castLE hle' i) := by
      intro x
      funext i
      have : (Fin.castLE hle i : Fin (l + d + 1)) = (Fin.castLE hle' i).castSucc := by
        ext; simp
      rw [this, Fin.snoc_castSucc]
    simp only [e]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_qW_snoc_le σ) (hh _)

theorem sum_qW_prefix_le (h : (Fin l → SimpleGraph (Fin N)) → ℝ) (hh : ∀ τ, 0 ≤ h τ) (hle : l ≤ k) :
    ∑ σ : Fin k → SimpleGraph (Fin N), qW σ * h (fun i => σ (Fin.castLE hle i)) ≤
      ∑ τ : Fin l → SimpleGraph (Fin N), qW τ * h τ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact sum_qW_restrict_le h hh d hle

theorem Col_pos_of_partial {σ : Fin b → SimpleGraph (Fin N)} (hσ : IsPartial σ) :
    0 < Col b (union σ) := by
  exact card_pos.2 ⟨σ, mem_filter.2 ⟨mem_univ _, hσ, rfl⟩⟩

/-- Exchangeability: all blocks of the same size give the same average. -/
theorem avgF_block (g : SimpleGraph (Fin N) → ℝ) (f f' : Fin b → Fin L)
    (hf : Function.Injective f) (hf' : Function.Injective f') :
    avgF N L (fun F => g (union (F ∘ f))) = avgF N L (fun F => g (union (F ∘ f'))) := by
  have key : ∀ (f : Fin b → Fin L) (F : Fin L → SimpleGraph (Fin N)),
      union (F ∘ f) = unionOn F (univ.image f) := by
    intro f F
    ext u v
    rw [union_adj, unionOn_adj]
    constructor
    · rintro ⟨i, h⟩
      exact ⟨f i, mem_image_of_mem _ (mem_univ _), h⟩
    · rintro ⟨j, hj, h⟩
      obtain ⟨i, _, rfl⟩ := mem_image.1 hj
      exact ⟨i, h⟩
  simp only [key]
  unfold avgF
  congr 1
  exact sum_unionOn_eq g (by
    rw [card_image_of_injective _ hf, card_image_of_injective _ hf'])

theorem stepGain : StepGain := by
  intro hT ε hε
  have h1 : ∀ᶠ n in atTop, (∑ σ : Fin (bsize n + bsize n) → SimpleGraph (Fin (2 * n + 1)),
      qW σ * ff (2 * n + 1) (bsize n) (union (σ ∘ Fin.castAdd (bsize n))) *
        ff (2 * n + 1) (bsize n) (union (σ ∘ Fin.natAdd (bsize n)))) ≤ Real.exp ε :=
    hT.eventually_le_const (by
      have := Real.add_one_le_exp ε
      linarith)
  filter_upwards [h1, mul_bsize_le 3] with n hQ h3
  set b := bsize n with hb
  set k := n - b with hk
  have hkm : k + b = n := by omega
  have hle : b + b ≤ k := by omega
  -- the two early blocks
  set f1 : (Fin k → SimpleGraph (Fin (2 * n + 1))) → ℝ := fun σ =>
    ff (2 * n + 1) b (union fun i => σ (Fin.castLE hle (Fin.castAdd b i))) with hf1
  set f2 : (Fin k → SimpleGraph (Fin (2 * n + 1))) → ℝ := fun σ =>
    ff (2 * n + 1) b (union fun i => σ (Fin.castLE hle (Fin.natAdd b i))) with hf2
  have hPb : 0 < Pz (2 * n + 1) b := Pz_pos (by omega)
  have hff : ∀ G, 0 ≤ ff (2 * n + 1) b G := fun G => div_nonneg (Nat.cast_nonneg _) hPb.le
  have hpos : ∀ (e : Fin b → Fin k) (_ : Function.Injective e) (σ : Fin k → SimpleGraph (Fin (2 * n + 1))),
      0 < pStar σ → 0 < ff (2 * n + 1) b (union fun i => σ (e i)) := by
    intro e he σ hσ
    have hp := isPartial_of_pStar_pos hσ
    exact div_pos (by exact_mod_cast Col_pos_of_partial (isPartial_comp hp e he)) hPb
  have inj1 : Function.Injective fun i : Fin b => Fin.castLE hle (Fin.castAdd b i) :=
    (Fin.castLE_injective hle).comp (Fin.castAdd_injective _ _)
  have inj2 : Function.Injective fun i : Fin b => Fin.castLE hle (Fin.natAdd b i) :=
    (Fin.castLE_injective hle).comp (Fin.natAdd_injective _ _)
  have hQk : ∑ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), qW σ * (f1 σ * f2 σ) ≤ Real.exp ε := by
    have h := sum_qW_prefix_le (N := 2 * n + 1) (l := b + b) (k := k)
      (fun τ => ff (2 * n + 1) b (union (τ ∘ Fin.castAdd b)) *
        ff (2 * n + 1) b (union (τ ∘ Fin.natAdd b)))
      (fun τ => mul_nonneg (hff _) (hff _)) hle
    refine h.trans (le_trans (le_of_eq ?_) hQ)
    exact sum_congr rfl fun τ _ => by ring
  have hent := Epre_log_le hkm (fun σ => f1 σ * f2 σ)
    (fun σ => mul_nonneg (hff _) (hff _))
    (fun σ hσ => mul_pos (hpos _ inj1 σ hσ) (hpos _ inj2 σ hσ)) hQk
  rw [Real.log_exp] at hent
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
      Epre n k (fun σ => Real.log (ff (2 * n + 1) b (union fun i => σ (e i)))) =
        Epre n k (fun σ => Real.log (ff (2 * n + 1) b (rem σ))) := by
    intro e he
    rw [Epre_eq_avgF hkm, Epre_eq_avgF hkm]
    have hrem : avgF (2 * n + 1) (k + b) (fun F => Real.log (ff (2 * n + 1) b (rem (F ∘ Fin.castAdd b)))) =
        avgF (2 * n + 1) (k + b) (fun F => Real.log (ff (2 * n + 1) b
          (union (F ∘ Fin.natAdd k)))) := by
      unfold avgF
      congr 1
      refine sum_congr rfl fun F hF => ?_
      have hF' := mem_facts.1 hF
      have hkle : k ≤ k + b := by omega
      have e1 : (F ∘ Fin.castAdd b) = fun t : Fin k => F (Fin.castLE hkle t) := by
        funext t; exact congrArg F (Fin.ext (by simp))
      have e2 : rem (fun t : Fin k => F (Fin.castLE hkle t)) = union (F ∘ Fin.natAdd k) := by
        rw [rem_pre_eq hkm hF'.two k hkle]
        ext u v
        rw [unionOn_adj, union_adj]
        constructor
        · rintro ⟨t, ht, h⟩
          have htk : k ≤ t.val := (mem_filter.1 ht).2
          have := t.isLt
          refine ⟨⟨t.val - k, by omega⟩, ?_⟩
          have : Fin.natAdd k (⟨t.val - k, by omega⟩ : Fin b) = t := by
            ext; simp; omega
          simpa [this] using h
        · rintro ⟨i, h⟩
          exact ⟨Fin.natAdd k i, mem_filter.2 ⟨mem_univ _, by simp⟩, h⟩
      dsimp only
      rw [e1, e2]
    rw [hrem]
    exact avgF_block (fun G => Real.log (ff (2 * n + 1) b G)) (fun i => Fin.castAdd b (e i))
      (Fin.natAdd k) ((Fin.castAdd_injective _ _).comp he) (Fin.natAdd_injective _ _)
  have hK : Kent n k = Kn n := rfl
  have a1 := hex _ inj1
  have a2 := hex _ inj2
  change Epre n k (fun σ => Real.log (f1 σ)) = _ at a1
  change Epre n k (fun σ => Real.log (f2 σ)) = _ at a2
  rw [hsplit, a1, a2, hK] at hent
  linarith

end

end HamiltonDecompositions
