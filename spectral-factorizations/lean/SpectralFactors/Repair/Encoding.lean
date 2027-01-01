module

public import SpectralFactors.Repair.Skeleton

@[expose] public section

/-! The optional color word determines the partial coloring. -/

namespace SpectralFactors.Repair

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {D d s : ℕ} {P Q : Fin D → Edges V}
    {e : Finset V} {i : Fin D} {G H : Edges V}

lemma word_some (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (he : e ∈ P i) :
    word P e = some i := by
  have hn : ∃ j, e ∈ P j := ⟨i,he⟩
  rw [word,dif_pos hn]
  exact congrArg some (by
    by_contra h
    exact disjoint_left.mp (hd _ _ h) hn.choose_spec he)

lemma mem_of_word (he : word P e = some i) : e ∈ P i := by
  unfold word at he
  split at he
  · rename_i h
    exact Option.some.inj he ▸ h.choose_spec
  contradiction

lemma word_subset (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hp : ∀ i, P i ⊆ H)
    (he : ∀ e ∈ H, word P e = word Q e) (i) : P i ⊆ Q i := by
  intro e h
  exact mem_of_word ((he _ (hp i h)).symm.trans (word_some hd h))

variable [Fintype V] {b : ℝ}

lemma word_injective (hp : Nibble.Good G H b P) (hq : Nibble.Good G H b Q)
    (he : ∀ e ∈ H, word P e = word Q e) : P = Q := by
  funext i
  exact Subset.antisymm (word_subset hp.2.1 (fun j => (hp.1 j).1) he i)
    (word_subset hq.2.1 (fun j => (hq.1 j).1) (fun _ h => (he _ h).symm) i)

lemma size_edges (hs : Simple G) (hr : Regular G d) :
    (G.card : ℝ) = (Fintype.card V : ℝ)*d/2 := by
  have hh : (Fintype.card V : ℝ)*d = 2*G.card := by exact_mod_cast hs.size hr
  linarith

theorem encoding : EncodingStep := by
  intro V _ G R d D s b p hd hs hr h
  let S := univ.filter (Nibble.Good (D:=D) G (G \ R) b)
  let T := univ.filter (Factorization G d)
  let g (F : Fin d → Edges V) := word (first hd F)
  let m := (Fintype.card V : ℝ)*d/2
  have hz : Fintype.card (Option (Fin D)) ≤ d+1 := by
    rw [Fintype.card_option,Fintype.card_fin]; omega
  have hi : ∀ P ∈ S, ∀ Q ∈ S, (∀ e ∈ G \ R, word P e = word Q e) → P = Q :=
    fun _ hp _ hq => word_injective (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have hh : ∀ P ∈ S, ∃ F ∈ T,
      ((differences (G \ R) (word P) (g F)).card : ℝ) ≤ 8*p*m := by
    intro P hp
    obtain ⟨F,hF,hg⟩ := h P (mem_filter.mp hp).2
    exact ⟨F,mem_filter.mpr ⟨mem_univ _,hF⟩,hg⟩
  have hcov := Hamming.cover (G \ R) S T word g hz hi hh
  have he : ((G \ R).card : ℝ) ≤ m :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans_eq (size_edges hs hr)
  apply hcov.trans
  change (T.card : ℝ) * _ ≤ T.card * exp (m * _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  have hc := div_le_div_of_nonneg_right he (show 0 ≤ (d:ℝ)+1 by positivity)
  calc
    _ ≤ m / ((d:ℝ)+1) + 2*(8*p*m)*log ((d:ℝ)+1) := add_le_add hc le_rfl
    _ = _ := by ring
end

end SpectralFactors.Repair
