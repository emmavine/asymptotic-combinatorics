module

public import Mathlib

@[expose] public section

/-!
# Level sets on a segment

Points of `[-1, 1]` which enclose every point between two of almost the same level, and the common point of finitely many intervals.
-/

namespace Duplex.Plan
open Finset

/-- **Finite net.** Every point of small level lies between two points of the net whose levels exceed its own by at most `d`. -/
theorem exists_net {J : ℝ → ℝ} (hJ : Continuous J) {d H : ℝ} (hd : 0 < d) (hH : 0 ≤ H) (h0 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ J s) :
    ∃ T : Finset ℝ, (#T : ℝ) ≤ 2 * (H / d + 2) ∧ (∀ s ∈ T, s ∈ Set.Icc (-1 : ℝ) 1 ∧ J s ≤ H + d) ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, J s ≤ H → ∃ a ∈ T, ∃ b ∈ T, a ≤ s ∧ s ≤ b ∧ J a ≤ J s + d ∧ J b ≤ J s + d := by
  classical
  let A (k : ℕ) : Set ℝ := Set.Icc (-1 : ℝ) 1 ∩ {s | J s ≤ k * d}
  have hA (k) : IsCompact (A k) := isCompact_Icc.inter_right (isClosed_le hJ continuous_const)
  let I := {k ∈ range (⌈H / d⌉₊ + 1) | (A k).Nonempty}
  have hI (k) (hk : k ∈ I) : (k : ℝ) * d ≤ H + d := by
    have h1 : k ≤ ⌈H / d⌉₊ := by
      have := mem_range.mp (mem_filter.mp hk).1
      omega
    have h2 : (k : ℝ) < H / d + 1 := lt_of_le_of_lt (by exact_mod_cast h1) (Nat.ceil_lt_add_one (by positivity))
    have h3 := (mul_lt_mul_of_pos_right h2 hd).le
    rwa [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at h3
  refine ⟨I.image (fun k => sInf (A k)) ∪ I.image (fun k => sSup (A k)), ?_, fun s hs => ?_, fun s hs hs' => ?_⟩
  · have h1 : #(I.image (fun k => sInf (A k)) ∪ I.image (fun k => sSup (A k))) ≤ 2 * (⌈H / d⌉₊ + 1) := by
      have h2 : #I ≤ ⌈H / d⌉₊ + 1 := (card_filter_le _ _).trans_eq (card_range _)
      have h3 := card_union_le (I.image (fun k => sInf (A k))) (I.image (fun k => sSup (A k)))
      have h4 : #(I.image (fun k => sInf (A k))) ≤ #I := card_image_le
      have h5 : #(I.image (fun k => sSup (A k))) ≤ #I := card_image_le
      omega
    have h2 : (⌈H / d⌉₊ : ℝ) < H / d + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (#(I.image (fun k => sInf (A k)) ∪ I.image (fun k => sSup (A k))) : ℝ) ≤ 2 * (⌈H / d⌉₊ + 1) := by exact_mod_cast h1
    linarith
  · have key (k) (hk : k ∈ I) (h : s ∈ A k) : s ∈ Set.Icc (-1 : ℝ) 1 ∧ J s ≤ H + d := ⟨h.1, h.2.trans (hI k hk)⟩
    rcases mem_union.mp hs with h | h
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      exact key k hk ((hA k).sInf_mem (mem_filter.mp hk).2)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      exact key k hk ((hA k).sSup_mem (mem_filter.mp hk).2)
  · have hk1 : J s ≤ ⌈J s / d⌉₊ * d := by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil (J s / d)) hd.le
      rwa [div_mul_cancel₀ _ hd.ne'] at this
    have hk2 : (⌈J s / d⌉₊ : ℝ) * d ≤ J s + d := by
      have := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (h0 s hs) hd.le)) hd).le
      rwa [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this
    have hsA : s ∈ A ⌈J s / d⌉₊ := ⟨hs, hk1⟩
    have hkI : ⌈J s / d⌉₊ ∈ I := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le_ceil ?_)), s, hsA⟩
      exact div_le_div_of_nonneg_right hs' hd.le
    refine ⟨_, mem_union_left _ (mem_image_of_mem _ hkI), _, mem_union_right _ (mem_image_of_mem _ hkI),
      csInf_le (hA _).bddBelow hsA, le_csSup (hA _).bddAbove hsA, ?_, ?_⟩
    · exact ((hA _).sInf_mem ⟨s, hsA⟩).2.trans hk2
    · exact ((hA _).sSup_mem ⟨s, hsA⟩).2.trans hk2

/-- A point between two points is a mean of them. -/
theorem exists_mean {a b s : ℝ} (h1 : a ≤ s) (h2 : s ≤ b) : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ s = α * a + β * b := by
  have h : s ∈ segment ℝ a b := by
    rw [segment_eq_Icc (h1.trans h2)]
    exact ⟨h1, h2⟩
  obtain ⟨α, β, h3, h4, h5, h6⟩ := h
  exact ⟨α, β, h3, h4, h5, by simpa using h6.symm⟩

/-- The greatest of the left ends of some compact intervals with a common point lies in all of them. -/
theorem exists_left {ι : Type} (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i)) (ho : ∀ i, (K i).OrdConnected) {t : Finset ι}
    (ht : t.Nonempty) {s : ℝ} (hs : ∀ i ∈ t, s ∈ K i) : ∃ i ∈ t, ∀ j ∈ t, sInf (K i) ∈ K j := by
  obtain ⟨i, hi, h⟩ := exists_max_image t (fun i => sInf (K i)) ht
  refine ⟨i, hi, fun j hj => (ho j).out ((hK j).sInf_mem ⟨s, hs j hj⟩) (hs j hj) ⟨h j hj, ?_⟩⟩
  exact csInf_le (hK i).bddBelow (hs i hi)

/-- Markov's inequality for a finite set. -/
theorem card_large {α : Type} (F : Finset α) (c : α → ℝ) (hc : ∀ f ∈ F, 0 ≤ c f) {a M : ℝ} (ha : 0 < a) (h : ∑ f ∈ F, c f ≤ M) :
    (#{f ∈ F | a < c f} : ℝ) ≤ M / a := by
  rw [le_div_iff₀ ha, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun f hf => (mem_filter.mp hf).2.le) (le_trans ?_ h)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f hf _ => hc f hf

end Duplex.Plan
