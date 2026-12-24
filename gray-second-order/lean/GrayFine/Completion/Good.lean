module

public import GrayFine.Completion.Path

/-!
# Counting the allowed triples of § 6.4
-/

@[expose] public section

open Finset SimpleGraph
open RuskeySavage (V)
open RuskeySavage renaming flip → fl
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}



lemma cnt3 (p : Fin d → Fin d → Fin d → Prop) [∀ j k l, Decidable (p j k l)] {N : ℝ} (h : ∀ j k, ((univ.filter fun l => p j k l).card : ℝ) ≤ N) :
    ((univ.filter fun t : Fin d × Fin d × Fin d => p t.1 t.2.1 t.2.2).card : ℝ) ≤ (d : ℝ) ^ 2 * N := by
  have e : ((univ.filter fun t : Fin d × Fin d × Fin d => p t.1 t.2.1 t.2.2).card : ℝ) =
      ∑ j, ∑ k, ((univ.filter fun l => p j k l).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  rw [e]
  refine (sum_le_sum fun j _ => sum_le_sum fun k _ => h j k).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma cnt1 (p : Fin d → Fin d → Fin d → Prop) [∀ j k l, Decidable (p j k l)] {N : ℝ} (h : ∀ k l, ((univ.filter fun j => p j k l).card : ℝ) ≤ N) :
    ((univ.filter fun t : Fin d × Fin d × Fin d => p t.1 t.2.1 t.2.2).card : ℝ) ≤ (d : ℝ) ^ 2 * N := by
  have e : ((univ.filter fun t : Fin d × Fin d × Fin d => p t.1 t.2.1 t.2.2).card : ℝ) =
      ∑ k, ∑ l, ((univ.filter fun j => p j k l).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_comm
  rw [e]
  refine (sum_le_sum fun j _ => sum_le_sum fun k _ => h j k).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma cnt2 (p : Fin d → Fin d → Fin d → Prop) [∀ j k l, Decidable (p j k l)] {N : ℝ} (h : ∀ j l, ((univ.filter fun k => p j k l).card : ℝ) ≤ N) :
    ((univ.filter fun t : Fin d × Fin d × Fin d => p t.1 t.2.1 t.2.2).card : ℝ) ≤ (d : ℝ) ^ 2 * N := by
  have e : ((univ.filter fun t : Fin d × Fin d × Fin d => p t.1 t.2.1 t.2.2).card : ℝ) =
      ∑ j, ∑ l, ((univ.filter fun k => p j k l).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => sum_comm
  rw [e]
  refine (sum_le_sum fun j _ => sum_le_sum fun k _ => h j k).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma card_or_le {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] {a b : ℝ} (hp : ((univ.filter p).card : ℝ) ≤ a)
    (hq : ((univ.filter q).card : ℝ) ≤ b) : ((univ.filter fun t => p t ∨ q t).card : ℝ) ≤ a + b := by
  rw [filter_or]
  refine le_trans ?_ (add_le_add hp hq)
  exact_mod_cast card_union_le _ _

lemma bad_count (U : Finset (V d)) (F : V d → V d → Prop) {Δ : ℝ}
    (hn : ∀ z, ((univ.filter fun l => fl l z ∈ U).card : ℝ) ≤ 2 * Δ)
    (hF : ∀ z, ((univ.filter fun l => F z (fl l z)).card : ℝ) ≤ 3 * Δ) (u w : V d) :
    ((univ.filter fun t : Fin d × Fin d × Fin d =>
      fl t.1 u ∈ U ∨ fl t.2.1 (fl t.1 u) ∈ U ∨ fl t.2.2 (fl t.2.1 (fl t.1 u)) ∈ U ∨
      fl t.2.2 (fl t.2.1 (fl t.1 w)) ∈ U ∨ fl t.2.2 (fl t.2.1 w) ∈ U ∨ fl t.2.2 w ∈ U ∨
      F u (fl t.1 u) ∨ F w (fl t.2.2 w)).card : ℝ) ≤ 18 * Δ * (d : ℝ) ^ 2 := by
  have b1 := cnt1 (fun j _ _ => fl j u ∈ U) (N := 2 * Δ) fun _ _ => by
    convert hn u
  have b2 := cnt2 (fun j k _ => fl k (fl j u) ∈ U) (N := 2 * Δ) fun j _ => by
    convert hn (fl j u)
  have b3 := cnt3 (fun j k l => fl l (fl k (fl j u)) ∈ U) (N := 2 * Δ) fun j k => by
    convert hn (fl k (fl j u))
  have b4 := cnt3 (fun j k l => fl l (fl k (fl j w)) ∈ U) (N := 2 * Δ) fun j k => by
    convert hn (fl k (fl j w))
  have b5 := cnt3 (fun _ k l => fl l (fl k w) ∈ U) (N := 2 * Δ) fun _ k => by
    convert hn (fl k w)
  have b6 := cnt3 (fun _ _ l => fl l w ∈ U) (N := 2 * Δ) fun _ _ => by
    convert hn w
  have b7 := cnt1 (fun j _ _ => F u (fl j u)) (N := 3 * Δ) fun _ _ => by
    convert hF u
  have b8 := cnt3 (fun _ _ l => F w (fl l w)) (N := 3 * Δ) fun _ _ => by
    convert hF w
  refine (card_or_le _ _ b1 (card_or_le _ _ b2 (card_or_le _ _ b3 (card_or_le _ _ b4 (card_or_le _ _ b5
    (card_or_le _ _ b6 (card_or_le _ _ b7 b8))))))).trans (le_of_eq ?_)
  ring

/-- Room, the neighbourhood bounds and the sparsity of the forbidden edges leave many triples. -/
lemma good_triples {E : V d → Fin d → Prop} {F : V d → V d → Prop} {A B S U : Finset (V d)} {Δ : ℝ}
    (hU : ∀ z, z ∉ U → z ∉ A ∧ z ∉ B) (hFA : ∀ z z', F z z' → z ∈ A ∨ z' ∈ A)
    (hn : ∀ z, ((nbrs U z).card : ℝ) ≤ 2 * Δ)
    (hF : ∀ z, ((univ.filter fun l => F z (fl l z)).card : ℝ) ≤ 3 * Δ)
    (hedge : ∀ (z : V d) (m : Fin d), z ∉ B → fl m z ∉ B →
        (z ∉ A ∧ z ∉ S) ∨ (fl m z ∉ A ∧ fl m z ∉ S) → ¬ F z (fl m z) → E z m)
    (hroom : HasRoom S) (u : V d) (i : Fin d) (huB : u ∉ B) (hwB : fl i u ∉ B) :
    alpha * d ^ 3 - 18 * Δ * (d : ℝ) ^ 2 ≤ (goodT E u i).card := by
  have hr := hroom u i
  obtain ⟨w, hw⟩ : ∃ w, w = fl i u := ⟨_, rfl⟩
  have hn' : ∀ z, ((univ.filter fun l => fl l z ∈ U).card : ℝ) ≤ 2 * Δ := fun z => by
    have h := hn z
    unfold nbrs at h
    convert h
  have hbad := bad_count U F hn' hF u w
  have hsub : ((triples i).filter fun t => Disjoint (six u i t.1 t.2.1 t.2.2) S) ⊆ goodT E u i ∪
      univ.filter fun t : Fin d × Fin d × Fin d =>
      fl t.1 u ∈ U ∨ fl t.2.1 (fl t.1 u) ∈ U ∨ fl t.2.2 (fl t.2.1 (fl t.1 u)) ∈ U ∨
      fl t.2.2 (fl t.2.1 (fl t.1 w)) ∈ U ∨ fl t.2.2 (fl t.2.1 w) ∈ U ∨ fl t.2.2 w ∈ U ∨
      F u (fl t.1 u) ∨ F w (fl t.2.2 w) := by
    intro t ht
    obtain ⟨j, k, l⟩ := t
    have hdis := (mem_filter.mp ht).2
    rw [mem_union, mem_filter]
    refine or_iff_not_imp_right.mpr fun hb => mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_univ, true_and, not_or] at hb
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hb
    have hnS : ∀ z ∈ six u i j k l, z ∉ S := fun z hz => disjoint_left.mp hdis hz
    have s1 : fl j u ∉ S := hnS _ (by simp [six])
    have s2 : fl k (fl j u) ∉ S := hnS _ (by simp [six])
    have s3 : fl l (fl k (fl j u)) ∉ S := hnS _ (by simp [six])
    have s4 : fl l (fl k w) ∉ S := hnS _ (by simp [six, hw])
    have s6 : fl l w ∉ S := hnS _ (by simp [six, hw])
    have hnA : ∀ z, z ∉ U → z ∉ A := fun z h => (hU z h).1
    have hnB : ∀ z, z ∉ U → z ∉ B := fun z h => (hU z h).2
    have nf : ∀ z z', z ∉ A → z' ∉ A → ¬ F z z' := fun z z' h1 h2 h => (hFA _ _ h).elim h1 h2
    have huB' : u ∉ B := huB
    have hwB' : w ∉ B := hw ▸ hwB
    have e4 : fl i (fl l (fl k (fl j u))) = fl l (fl k (fl j w)) := by
      rw [hw, flip_comm i l, flip_comm i k, flip_comm i j]
    have e5 : fl j (fl l (fl k w)) = fl l (fl k (fl j w)) := by
      rw [flip_comm j l, flip_comm j k]
    have e6 : fl k (fl l w) = fl l (fl k w) := flip_comm _ _ _
    show SevenPath E u i j k l
    unfold SevenPath
    rw [← hw]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hedge u j huB' (hnB _ n1) (Or.inr ⟨hnA _ n1, s1⟩) n7
    · exact hedge _ k (hnB _ n1) (hnB _ n2) (Or.inl ⟨hnA _ n1, s1⟩) (nf _ _ (hnA _ n1) (hnA _ n2))
    · exact hedge _ l (hnB _ n2) (hnB _ n3) (Or.inl ⟨hnA _ n2, s2⟩) (nf _ _ (hnA _ n2) (hnA _ n3))
    · refine hedge _ i (hnB _ n3) ?_ (Or.inl ⟨hnA _ n3, s3⟩) ?_
      · rw [e4]; exact hnB _ n4
      · rw [e4]; exact nf _ _ (hnA _ n3) (hnA _ n4)
    · refine hedge _ j (hnB _ n5) ?_ (Or.inl ⟨hnA _ n5, s4⟩) ?_
      · rw [e5]; exact hnB _ n4
      · rw [e5]; exact nf _ _ (hnA _ n5) (hnA _ n4)
    · refine hedge _ k (hnB _ n6) ?_ (Or.inl ⟨hnA _ n6, s6⟩) ?_
      · rw [e6]; exact hnB _ n5
      · rw [e6]; exact nf _ _ (hnA _ n6) (hnA _ n5)
    · exact hedge w l hwB' (hnB _ n6) (Or.inr ⟨hnA _ n6, s6⟩) n8
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 := (Nat.cast_le (α := ℝ)).mpr h1
  rw [Nat.cast_add] at h3
  linarith

end GrayFine
