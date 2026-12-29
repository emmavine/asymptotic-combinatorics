module

public import Mathlib
public import Decomp.Commutator.Copies
public import Decomp.Graphs.Action

@[expose] public section

/-!
# Copies of the commutator in the generalized Johnson graphs

For `k ≥ 1702`, `1 ≤ s ≤ k`, `2 k ≤ v` and `k + s < v`, the commutator embeds in `J(v,k,s)`, and no two of its vertices go to
subsets at the distance `v - k` (that is, for `v = 2k`, to complementary subsets).
-/

namespace Decomp.Graphs

open Finset Commutator

/-- Two subsets with given sizes and a given intersection. -/
lemma exists_two {n a b c : ℕ} (hca : c ≤ a) (hcb : c ≤ b) (h : a + b ≤ n + c) :
    ∃ U U' : Finset (Fin n), U.card = a ∧ U'.card = b ∧ (U ∩ U').card = c := by
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (show a ≤ (univ : Finset (Fin n)).card by
    rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨C, hC, hCc⟩ := exists_subset_card_eq (show c ≤ U.card by omega)
  obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (show b - c ≤ (Uᶜ).card by
    rw [card_compl, Fintype.card_fin]; omega)
  have hDU : ∀ x ∈ D, x ∉ U := fun x hx => mem_compl.1 (hD hx)
  refine ⟨U, C ∪ D, hU, ?_, ?_⟩
  · rw [card_union_of_disjoint (disjoint_left.2 fun x h1 h2 => hDU x h2 (hC h1))]
    omega
  · rw [← hCc]
    congr 1
    ext x
    have h1 := hDU x
    have h2 : x ∈ C → x ∈ U := fun h => hC h
    simp only [mem_inter, mem_union]
    tauto

section Glue

variable {m n v : ℕ} (ψ : Fin m ⊕ Fin n ≃ Fin v)

/-- A subset given by its two parts. -/
def glue (L : Finset (Fin m)) (R : Finset (Fin n)) : Finset (Fin v) := (L.disjSum R).map ψ.toEmbedding

lemma card_glue (L : Finset (Fin m)) (R : Finset (Fin n)) : (glue ψ L R).card = L.card + R.card := by
  rw [glue, card_map, card_disjSum]

lemma glue_inter (L L' : Finset (Fin m)) (R R' : Finset (Fin n)) :
    glue ψ L R ∩ glue ψ L' R' = glue ψ (L ∩ L') (R ∩ R') := by
  rw [glue, glue, ← map_inter, glue]
  congr 1
  ext x
  rcases x with x | x <;> simp

lemma glue_inj {L L' : Finset (Fin m)} {R R' : Finset (Fin n)} (h : glue ψ L R = glue ψ L' R') : L = L' ∧ R = R' := by
  have h1 := map_injective _ h
  constructor
  · ext x
    have : (Sum.inl x : Fin m ⊕ Fin n) ∈ L.disjSum R ↔ Sum.inl x ∈ L'.disjSum R' := by rw [h1]
    simpa using this
  · ext x
    have : (Sum.inr x : Fin m ⊕ Fin n) ∈ L.disjSum R ↔ Sum.inr x ∈ L'.disjSum R' := by rw [h1]
    simpa using this

end Glue

/-- **Copies of the commutator in `J(v,k,s)`.** -/
theorem exists_copy {v k s : ℕ} (hk : 1702 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k) (hv2 : 2 * k ≤ v) (hv : k + s < v) :
    ∃ φ : Vertex → Subsets v k, Function.Injective φ ∧ (∀ p q, commutator.Arc p q → dis (φ p) (φ q) = s) ∧
      ∀ p q, dis (φ p) (φ q) < v - k := by
  let e := commutatorEmbedding
  let ψ : Fin (2 * 850 + 1) ⊕ Fin (v - 1701) ≃ Fin v := Fintype.equivFinOfCardEq (by simp; omega)
  have he : ∀ b, (e.toSet b).card = if commutator.stage b % 2 = 0 then 850 else 851 := e.card
  -- an arc is an inclusion from the even stage to the odd stage
  have harc : ∀ p q, commutator.Arc p q →
      (commutator.stage p % 2 = 0 ∧ ¬ commutator.stage q % 2 = 0 ∧ e.toSet p ⊆ e.toSet q) ∨
      (¬ commutator.stage p % 2 = 0 ∧ commutator.stage q % 2 = 0 ∧ e.toSet q ⊆ e.toSet p) := by
    intro p q h
    have hst := h.stage_succ
    have hp := he p
    have hq := he q
    by_cases h0 : commutator.stage p % 2 = 0
    · rw [if_pos h0] at hp
      rw [if_neg (by omega)] at hq
      refine .inl ⟨h0, by omega, (e.arc p q h).resolve_right fun h' => ?_⟩
      have := card_le_card h'
      omega
    · rw [if_neg h0] at hp
      rw [if_pos (by omega)] at hq
      refine .inr ⟨h0, by omega, (e.arc p q h).resolve_left fun h' => ?_⟩
      have := card_le_card h'
      omega
  -- the general construction
  have key : ∀ (L : Vertex → Finset (Fin (2 * 850 + 1))) (U U' : Finset (Fin (v - 1701))),
      (∀ p, commutator.stage p % 2 = 0 → L p = e.toSet p ∧ U.card = k - 850) →
      (∀ p, ¬ commutator.stage p % 2 = 0 → (L p).card + U'.card = k) →
      (∀ p q, ¬ commutator.stage p % 2 = 0 → ¬ commutator.stage q % 2 = 0 → L p = L q → p = q) →
      (∀ p q, commutator.stage p % 2 = 0 → ¬ commutator.stage q % 2 = 0 → L p = L q → U ≠ U') →
      (∀ p q, commutator.stage p % 2 = 0 → ¬ commutator.stage q % 2 = 0 → e.toSet p ⊆ e.toSet q →
        (L p ∩ L q).card + (U ∩ U').card + s = k) →
      (v = 2 * k → 0 < (U ∩ U').card) →
      ∃ φ : Vertex → Subsets v k, Function.Injective φ ∧ (∀ p q, commutator.Arc p q → dis (φ p) (φ q) = s) ∧
        ∀ p q, dis (φ p) (φ q) < v - k := by
    intro L U U' h0 h1 hinj hne hadj hcomp
    let R : Vertex → Finset (Fin (v - 1701)) := fun p => if commutator.stage p % 2 = 0 then U else U'
    have hcard : ∀ p, (glue ψ (L p) (R p)).card = k := by
      intro p
      rw [card_glue]
      simp only [R]
      split_ifs with h
      · obtain ⟨h2, h3⟩ := h0 p h
        have := he p
        rw [if_pos h] at this
        rw [h2, h3, this]
        omega
      · exact h1 p h
    refine ⟨fun p => ⟨glue ψ (L p) (R p), hcard p⟩, fun p q h => ?_, fun p q h => ?_, fun p q => ?_⟩
    · obtain ⟨h2, h3⟩ := glue_inj ψ (congrArg Subtype.val h)
      simp only [R] at h3
      by_cases hp : commutator.stage p % 2 = 0 <;> by_cases hq : commutator.stage q % 2 = 0
      · rw [(h0 p hp).1, (h0 q hq).1] at h2
        exact e.injective h2
      · rw [if_pos hp, if_neg hq] at h3
        exact absurd h3 (hne p q hp hq h2)
      · rw [if_neg hp, if_pos hq] at h3
        exact absurd h3.symm (hne q p hq hp h2.symm)
      · exact hinj p q hp hq h2
    · have key2 : ∀ p q, commutator.stage p % 2 = 0 → ¬ commutator.stage q % 2 = 0 → e.toSet p ⊆ e.toSet q →
          dis (⟨glue ψ (L p) (R p), hcard p⟩ : Subsets v k) ⟨glue ψ (L q) (R q), hcard q⟩ = s := by
        intro p q hp hq hpq
        have h2 := dis_add_inter (⟨glue ψ (L p) (R p), hcard p⟩ : Subsets v k) ⟨glue ψ (L q) (R q), hcard q⟩
        simp only [glue_inter, card_glue] at h2
        have h3 := hadj p q hp hq hpq
        have h4 : R p = U := if_pos hp
        have h5 : R q = U' := if_neg hq
        have h6 : (R p ∩ R q).card = (U ∩ U').card := by rw [h4, h5]
        omega
      rcases harc p q h with ⟨hp, hq, h2⟩ | ⟨hp, hq, h2⟩
      · exact key2 p q hp hq h2
      · rw [dis_comm]
        exact key2 q p hq hp h2
    · change dis (⟨glue ψ (L p) (R p), hcard p⟩ : Subsets v k) ⟨glue ψ (L q) (R q), hcard q⟩ < v - k
      have h2 := dis_add_inter (⟨glue ψ (L p) (R p), hcard p⟩ : Subsets v k) ⟨glue ψ (L q) (R q), hcard q⟩
      by_cases hv3 : v = 2 * k
      · simp only [glue_inter, card_glue] at h2
        have h3 := hcomp hv3
        have h4 : (U ∩ U').card ≤ (R p ∩ R q).card := by
          refine card_le_card fun x hx => ?_
          obtain ⟨h5, h6⟩ := mem_inter.1 hx
          simp only [R]
          refine mem_inter.2 ⟨?_, ?_⟩ <;> split_ifs <;> assumption
        omega
      · omega
  by_cases hcase : s + 851 ≤ k
  · obtain ⟨U, U', hU, hU', hUU⟩ := exists_two (n := v - 1701) (a := k - 850) (b := k - 851) (c := k - s - 850)
      (by omega) (by omega) (by omega)
    refine key e.toSet U U' (fun p _ => ⟨rfl, hU⟩) (fun p hp => ?_) (fun p q _ _ h => e.injective h)
      (fun p q _ _ _ h => ?_) (fun p q hp hq h => ?_) fun _ => by omega
    · rw [he, if_neg hp]; omega
    · rw [h] at hU; omega
    · have := he p
      rw [if_pos hp] at this
      rw [inter_eq_left.2 h, this]; omega
  · obtain ⟨U, U', hU, hU', hUU⟩ := exists_two (n := v - 1701) (a := k - 850) (b := k - 850) (c := k - s)
      (by omega) (by omega) (by omega)
    refine key (fun p => if commutator.stage p % 2 = 0 then e.toSet p else (e.toSet p)ᶜ) U U'
      (fun p hp => ⟨if_pos hp, hU⟩) (fun p hp => ?_) (fun p q hp hq h => ?_)
      (fun p q _ _ _ h => ?_) (fun p q hp hq h => ?_) fun _ => by omega
    · simp only [if_neg hp]
      rw [card_compl, Fintype.card_fin, he, if_neg hp]; omega
    · simp only [if_neg hp, if_neg hq] at h
      exact e.injective (compl_injective h)
    · rw [h, inter_self] at hUU; omega
    · simp only [if_pos hp, if_neg hq]
      have : e.toSet p ∩ (e.toSet q)ᶜ = ∅ := by
        ext x
        have h2 : x ∈ e.toSet p → x ∈ e.toSet q := fun hx => h hx
        simp only [mem_inter, mem_compl, notMem_empty, iff_false]
        tauto
      rw [this, card_empty]; omega

end Decomp.Graphs
