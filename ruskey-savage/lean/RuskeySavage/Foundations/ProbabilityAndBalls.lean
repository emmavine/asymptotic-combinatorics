module

public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.EdgeSets
public import RuskeySavage.Foundations.FiniteProbability

@[expose] public section

/-!
# Elementary probability, and balls in the hypercube
-/

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

namespace FinProd

variable (P : FinProd)

lemma prob_eq (A : P.Outcome → Prop) [DecidablePred A] :
    P.prob A = ∑ ω, if A ω then P.weight ω else 0 := by
  unfold prob
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω <;> simp [h]

lemma prob_nonneg (A : P.Outcome → Prop) : 0 ≤ P.prob A := by
  classical
  rw [prob_eq]
  exact sum_nonneg fun ω _ => by split_ifs; exacts [P.weight_nonneg ω, le_refl 0]

lemma prob_mono {A B : P.Outcome → Prop} (h : ∀ ω, A ω → B ω) : P.prob A ≤ P.prob B := by
  classical
  rw [prob_eq, prob_eq]
  refine sum_le_sum fun ω _ => ?_
  by_cases hA : A ω
  · rw [if_pos hA, if_pos (h ω hA)]
  · rw [if_neg hA]
    split_ifs
    exacts [P.weight_nonneg ω, le_refl 0]

lemma prob_false : P.prob (fun _ => False) = 0 := by
  classical
  rw [prob_eq]
  simp

lemma prob_eq_expect (A : P.Outcome → Prop) [DecidablePred A] :
    P.prob A = P.expect (fun ω => if A ω then 1 else 0) := by
  rw [prob_eq]
  unfold expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω <;> simp [h]

lemma expect_sum {κ : Type*} (s : Finset κ) (c : κ → ℝ) (f : κ → P.Outcome → ℝ) :
    P.expect (fun ω => ∑ i ∈ s, c i * f i ω) = ∑ i ∈ s, c i * P.expect (f i) := by
  unfold expect
  simp only [mul_sum]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

lemma expect_congr {f g : P.Outcome → ℝ} (h : ∀ ω, f ω = g ω) : P.expect f = P.expect g := by
  unfold expect
  simp [h]

end FinProd

section Hamming

variable {n : ℕ}

lemma hammingDist_flip_of_ne {u v : V n} {i : Fin n} (h : u i ≠ v i) :
    hammingDist (flip i u) v + 1 = hammingDist u v := by
  unfold hammingDist
  have hset : (univ.filter (fun k => flip i u k ≠ v k)) =
      (univ.filter (fun k => u k ≠ v k)).erase i := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hk : k = i
    · subst hk
      rw [flip_apply_self]
      cases hu : u k <;> cases hv : v k <;> simp_all
    · rw [flip_apply_ne hk]
      simp [hk]
  have hmem : i ∈ univ.filter (fun k => u k ≠ v k) := by simp [h]
  rw [hset, card_erase_of_mem hmem]
  have := card_pos.2 ⟨i, hmem⟩
  omega

lemma hammingDist_flip_self (j : Fin n) (v : V n) : hammingDist v (flip j v) = 1 :=
  adj_flip j v

lemma card_ball_le (c : V n) (r : ℕ) :
    (univ.filter (fun u : V n => hammingDist c u ≤ r)).card ≤ (n + 1) ^ r := by
  induction r with
  | zero =>
    have : univ.filter (fun u : V n => hammingDist c u ≤ 0) = {c} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, nonpos_iff_eq_zero, hammingDist_eq_zero,
        mem_singleton]
      exact eq_comm
    rw [this]
    simp
  | succ r ih =>
    set B := univ.filter (fun u : V n => hammingDist c u ≤ r)
    have hsub : univ.filter (fun u : V n => hammingDist c u ≤ r + 1) ⊆
        B ∪ (univ ×ˢ B).image (fun p : Fin n × V n => flip p.1 p.2) := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      by_cases h : hammingDist c u ≤ r
      · exact mem_union_left _ (by simp [B, h])
      · apply mem_union_right
        have hpos : 0 < hammingDist u c := by rw [hammingDist_comm]; omega
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ c i := by
          by_contra hno
          push Not at hno
          have : u = c := funext hno
          rw [this, hammingDist_self] at hpos
          exact lt_irrefl 0 hpos
        have h1 := hammingDist_flip_of_ne hi
        refine mem_image.2 ⟨(i, flip i u), mem_product.2 ⟨mem_univ _, ?_⟩, by simp⟩
        simp only [B, mem_filter, mem_univ, true_and]
        rw [hammingDist_comm]
        rw [hammingDist_comm u c] at h1
        omega
    calc _ ≤ (B ∪ (univ ×ˢ B).image (fun p : Fin n × V n => flip p.1 p.2)).card :=
          card_le_card hsub
      _ ≤ B.card + (univ ×ˢ B).card := (card_union_le _ _).trans (by gcongr; exact card_image_le)
      _ = (n + 1) * B.card := by rw [card_product, card_univ, Fintype.card_fin]; ring
      _ ≤ (n + 1) * (n + 1) ^ r := by gcongr
      _ = (n + 1) ^ (r + 1) := by ring

end Hamming

section Forest

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma deg_le_one_isAcyc {F : Finset (Sym2 α)} (h : ∀ v, deg F v ≤ 1) : IsAcyc F := by
  intro S hS hne
  obtain ⟨e, he⟩ := hne
  obtain ⟨u, hu⟩ := exists_mem_sym2 e
  refine ⟨u, le_antisymm ((deg_le_of_subset hS u).trans (h u)) (deg_pos_iff.2 ⟨e, he, hu⟩)⟩

end Forest

end RuskeySavage
