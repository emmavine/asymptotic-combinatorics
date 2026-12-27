module

public import OneFactorizations.Entropy.Inequality

@[expose] public section

/-!
# The entropy gain of the last block: `E_* log f_b(G_b) ≤ K/2 + o(1)`
-/

namespace OneFactorizations.Entropy

open Finset Filter Equiv OneFactorizations
open scoped Classical Topology

noncomputable section

variable {N k b L : ℕ}

theorem Col_pos_of_partial {σ : Fin b → Perm (Fin N)} (hσ : IsPartial σ) :
    0 < Col b (colourGraph σ) := by
  refine card_pos.2 ⟨σ, mem_filter.2 ⟨mem_univ _, hσ, fun u v => colourGraph_adj hσ u v⟩⟩

/-- Exchangeability: all blocks of the same size give the same average. -/
theorem avgF_block (g : SimpleGraph (Fin N) → ℝ) (f f' : Fin b → Fin L)
    (hf : Function.Injective f) (hf' : Function.Injective f') :
    avgF N L (fun F => g (colourGraph (F ∘ f))) = avgF N L (fun F => g (colourGraph (F ∘ f'))) := by
  have key : ∀ (f : Fin b → Fin L) (F : Fin L → Perm (Fin N)),
      colourGraph (F ∘ f) = colourGraphOn F (univ.image f) := by
    intro f F
    unfold colourGraph colourGraphOn
    congr 1
    funext u v
    refine propext ⟨?_, ?_⟩
    · rintro ⟨i, _, h⟩
      exact ⟨f i, mem_image_of_mem _ (mem_univ _), h⟩
    · rintro ⟨j, hj, h⟩
      obtain ⟨i, _, rfl⟩ := mem_image.1 hj
      exact ⟨i, mem_univ _, h⟩
  simp only [key]
  unfold avgF
  congr 1
  exact sum_colourGraphOn_eq g (by
    rw [card_image_of_injective _ hf, card_image_of_injective _ hf'])

theorem stepGain : StepGain := by
  intro hT ε hε
  have h1 : ∀ᶠ n in atTop, (∑ σ : Fin (bsize n + bsize n) → Perm (Fin (2 * n)),
      qW σ * ff (2 * n) (bsize n) (colourGraph (σ ∘ Fin.castAdd (bsize n))) *
        ff (2 * n) (bsize n) (colourGraph (σ ∘ Fin.natAdd (bsize n)))) ≤ Real.exp ε :=
    hT.eventually_le_const (by
      have := Real.add_one_le_exp ε
      linarith)
  have h2 : ∀ᶠ n in atTop, 3 * bsize n ≤ dg n := by
    have : ∀ᶠ n in atTop, 3 * ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ ((2 * n : ℕ) : ℝ) - 1 := by
      have hbig : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
      have h' : ∀ᶠ x : ℝ in atTop, 3 * x ^ ((1 : ℝ) / 200) ≤ x - 1 := by
        filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).eventually_ge_atTop 4,
          eventually_ge_atTop (1 : ℝ)] with x hx h1
        have hle : x ^ ((1 : ℝ) / 200) ≤ x ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        have hsq : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        nlinarith [mul_le_mul_of_nonneg_right hx (le_trans (by norm_num : (0:ℝ) ≤ 4) hx)]
      exact hbig.eventually h'
    filter_upwards [this, eventually_gt_atTop 0] with n hn hn0
    have hfl : (bsize n : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) :=
      Nat.floor_le (by positivity)
    have : ((3 * bsize n : ℕ) : ℝ) ≤ ((dg n : ℕ) : ℝ) := by
      unfold dg
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul]
      push_cast at hn hfl ⊢
      linarith
    exact_mod_cast this
  filter_upwards [h1, h2, eventually_gt_atTop 0] with n hQ h3 hn
  set b := bsize n with hb
  set k := dg n - b with hk
  have hkm : k + b = 2 * n - 1 := by unfold dg at *; omega
  have hle : b + b ≤ k := by omega
  have hne : (facts (2 * n) (2 * n - 1)).Nonempty := card_pos.1 (card_facts_pos hn)
  -- the two early blocks
  set f1 : (Fin k → Perm (Fin (2 * n))) → ℝ := fun σ =>
    ff (2 * n) b (colourGraph fun i => σ (Fin.castLE hle (Fin.castAdd b i))) with hf1
  set f2 : (Fin k → Perm (Fin (2 * n))) → ℝ := fun σ =>
    ff (2 * n) b (colourGraph fun i => σ (Fin.castLE hle (Fin.natAdd b i))) with hf2
  have hPb : 0 < Pz (2 * n) b := Pz_pos hn (by omega)
  have hff : ∀ G, 0 ≤ ff (2 * n) b G := fun G => div_nonneg (Nat.cast_nonneg _) hPb.le
  have hpos : ∀ (e : Fin b → Fin k) (_ : Function.Injective e) (σ : Fin k → Perm (Fin (2 * n))),
      0 < pStar σ → 0 < ff (2 * n) b (colourGraph fun i => σ (e i)) := by
    intro e he σ hσ
    have hp := (qW_pos_of_pStar_pos hσ).1
    exact div_pos (by exact_mod_cast Col_pos_of_partial (isPartial_comp hp e he)) hPb
  have inj1 : Function.Injective fun i : Fin b => Fin.castLE hle (Fin.castAdd b i) :=
    (Fin.castLE_injective hle).comp (Fin.castAdd_injective _ _)
  have inj2 : Function.Injective fun i : Fin b => Fin.castLE hle (Fin.natAdd b i) :=
    (Fin.castLE_injective hle).comp (Fin.natAdd_injective _ _)
  have hQk : ∑ σ : Fin k → Perm (Fin (2 * n)), qW σ * (f1 σ * f2 σ) ≤ Real.exp ε := by
    have h := sum_qW_prefix_le (N := 2 * n) (l := b + b) (k := k)
      (fun τ => ff (2 * n) b (colourGraph (τ ∘ Fin.castAdd b)) *
        ff (2 * n) b (colourGraph (τ ∘ Fin.natAdd b)))
      (fun τ => mul_nonneg (hff _) (hff _)) hle
    refine h.trans (le_trans (le_of_eq ?_) hQ)
    exact sum_congr rfl fun τ _ => by ring
  have hent := Epre_log_le (N := 2 * n) hkm hne (fun σ => f1 σ * f2 σ)
    (fun σ => mul_nonneg (hff _) (hff _))
    (fun σ hσ => mul_pos (hpos _ inj1 σ hσ) (hpos _ inj2 σ hσ)) hQk
  rw [Real.log_exp] at hent
  have hsplit : Epre (2 * n) k (fun σ => Real.log (f1 σ * f2 σ)) =
      Epre (2 * n) k (fun σ => Real.log (f1 σ)) + Epre (2 * n) k (fun σ => Real.log (f2 σ)) := by
    unfold Epre
    rw [← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    dsimp only
    rcases (pStar_nonneg σ).lt_or_eq with hp | hp
    · rw [Real.log_mul (hpos _ inj1 σ hp).ne' (hpos _ inj2 σ hp).ne', mul_add]
    · simp [← hp]
  -- exchangeability
  have hex : ∀ (e : Fin b → Fin k) (_ : Function.Injective e),
      Epre (2 * n) k (fun σ => Real.log (ff (2 * n) b (colourGraph fun i => σ (e i)))) =
        Epre (2 * n) k (fun σ => Real.log (ff (2 * n) b (rem σ))) := by
    intro e he
    rw [Epre_eq_avgF hkm, Epre_eq_avgF hkm]
    have hrem : avgF (2 * n) (k + b) (fun F => Real.log (ff (2 * n) b (rem (F ∘ Fin.castAdd b)))) =
        avgF (2 * n) (k + b) (fun F => Real.log (ff (2 * n) b
          (colourGraph (F ∘ Fin.natAdd k)))) := by
      unfold avgF
      congr 1
      refine sum_congr rfl fun F hF => ?_
      have hF' := mem_facts.1 hF
      have hkle : k ≤ k + b := by omega
      have e1 : (F ∘ Fin.castAdd b) = fun t : Fin k => F (Fin.castLE hkle t) := by
        funext t; exact congrArg F (Fin.ext (by simp))
      have e2 : rem (fun t : Fin k => F (Fin.castLE hkle t)) = colourGraph (F ∘ Fin.natAdd k) := by
        rw [rem_pre_eq hkm hF' k hkle]
        ext u v
        rw [colourGraphOn_adj hF', colourGraph_adj (isPartial_comp hF' _ (Fin.natAdd_injective b k))]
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
    exact avgF_block (fun G => Real.log (ff (2 * n) b G)) (fun i => Fin.castAdd b (e i))
      (Fin.natAdd k) ((Fin.castAdd_injective _ _).comp he) (Fin.natAdd_injective _ _)
  have hK : Kent (2 * n) k = Kn n := rfl
  have a1 := hex _ inj1
  have a2 := hex _ inj2
  change Epre (2 * n) k (fun σ => Real.log (f1 σ)) = _ at a1
  change Epre (2 * n) k (fun σ => Real.log (f2 σ)) = _ at a2
  rw [hsplit, a1, a2, hK] at hent
  linarith

end

end OneFactorizations.Entropy
