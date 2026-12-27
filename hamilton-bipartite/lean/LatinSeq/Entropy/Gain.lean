module

public import LatinSeq.Entropy.Inequality

@[expose] public section

/-!
# The entropy gain of the last block: `E_* log f_b(G_b) ≤ K/2 + o(1)`

Origin. The idea of paying for the last rows by early blocks is in Mira, preprint hexagon:2612.02237v1, Sections 3 and 4;
the use of two blocks in an entropy inequality is different.
-/

namespace LatinSeq.Entropy

open Finset Filter Equiv LatinSeq
open scoped Classical Topology

noncomputable section

variable {n k b L : ℕ}

theorem Col_pos_of_partial {σ : Fin b → Perm (Fin n)} (hσ : IsPartial σ) : 0 < Col b (colourGraph σ) :=
  card_pos.2 ⟨σ, mem_filter.2 ⟨mem_univ _, hσ, fun u v => colourGraph_apply σ u v⟩⟩

lemma colourGraph_comp (f : Fin b → Fin L) (F : Fin L → Perm (Fin n)) :
    colourGraph (F ∘ f) = colourGraphOn F (univ.image f) := by
  funext u v
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, _, h⟩
    exact ⟨f i, mem_image_of_mem _ (mem_univ _), h⟩
  · rintro ⟨j, hj, h⟩
    obtain ⟨i, _, rfl⟩ := mem_image.1 hj
    exact ⟨i, mem_univ _, h⟩

/-- Exchangeability: all blocks of the same size give the same average. -/
theorem avgF_block (g : Bip n → ℝ) (f f' : Fin b → Fin L) (hf : Function.Injective f)
    (hf' : Function.Injective f') :
    avgF n L (fun F => g (colourGraph (F ∘ f))) = avgF n L (fun F => g (colourGraph (F ∘ f'))) := by
  simp only [colourGraph_comp]
  unfold avgF
  congr 1
  exact sum_colourGraphOn_eq g (by rw [card_image_of_injective _ hf, card_image_of_injective _ hf'])

theorem stepGain : StepGain := by
  intro hT ε hε
  filter_upwards [hT ε hε, eventually_mul_bsize_le 3, eventually_gt_atTop 0] with n hQ h3 hn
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

end LatinSeq.Entropy
