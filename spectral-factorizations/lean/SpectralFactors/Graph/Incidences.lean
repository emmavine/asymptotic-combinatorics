module

public import SpectralFactors.Graph.Edges

@[expose] public section

/-! Counting edge-vertex incidences in two ways. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}

lemma inc_sum {R : Type*} [AddCommMonoid R] (G : Edges V) (S : Finset V)
    (f : V → Finset V → R) :
    (∑ x ∈ S, ∑ e ∈ starAt G x, f x e) =
      ∑ e ∈ G, ∑ x ∈ e ∩ S, f x e := by
  simp_rw [starAt, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  congr 1
  ext
  simp [and_comm]

lemma sum_deg (G : Edges V) (S : Finset V) :
    (∑ x ∈ S, deg G x) = ∑ e ∈ G, (e ∩ S).card := by
  simpa [deg] using inc_sum G S (fun _ _ => (1 : ℕ))

lemma sum_cut_deg (G : Edges V) (S : Finset V) :
    (∑ x ∈ S, deg (cut G S) x) = (cut G S).card := by
  rw [sum_deg]
  exact (sum_congr rfl (fun e he => (mem_cut.mp he).2)).trans (by simp)

lemma Simple.sum_eq (h : Simple G) (hu : Carried G U) :
    (∑ x ∈ U, deg G x) = 2 * G.card := by
  rw [sum_deg]
  calc
    _ = ∑ _ ∈ G, 2 := sum_congr rfl fun e he => by
      rw [inter_eq_left.mpr (hu e he), h e he]
    _ = _ := by simp [Nat.mul_comm]

lemma Simple.sum_le (h : Simple G) (U : Finset V) :
    (∑ x ∈ U, deg G x) ≤ 2 * G.card := by
  rw [sum_deg]
  calc
    _ ≤ ∑ _ ∈ G, 2 := sum_le_sum fun e he => (card_le_card inter_subset_left).trans_eq (h e he)
    _ = _ := by simp [Nat.mul_comm]

lemma Simple.sum_deg_split (h : Simple G) (S : Finset V) :
    (∑ x ∈ S, deg G x) = (cut G S).card + 2 * (SpectralFactors.induced G S).card := by
  have hh (e) (he : e ∈ G) :
      (e ∩ S).card = (if (e ∩ S).card = 1 then 1 else 0) +
        2 * (if e ⊆ S then 1 else 0) := by
    have hc := h e he
    by_cases hs : e ⊆ S
    · simp [hs, inter_eq_left.mpr hs, hc]
    · have hlt : (e ∩ S).card < e.card :=
        card_lt_card ⟨inter_subset_left, fun he => hs (he.trans inter_subset_right)⟩
      rw [if_neg hs]
      split <;> omega
  rw [sum_deg, sum_congr rfl hh, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter]
  simp [cut, SpectralFactors.induced]

lemma card_partition (H : Edges V) (S : Finset V) :
    (H \ cut H S).card + (cut H S).card = H.card :=
  card_sdiff_add_card_eq_card (cut_sub _ _)

lemma deg_add (hh : Disjoint G H) (x : V) :
    deg (G ∪ H) x = deg G x + deg H x := by
  unfold deg starAt
  rw [filter_union, card_union_of_disjoint]
  exact hh.mono (filter_subset _ _) (filter_subset _ _)

lemma deg_sdiff (hh : H ⊆ G) (x : V) : deg (G \ H) x + deg H x = deg G x := by
  rw [← deg_add sdiff_disjoint, sdiff_union_of_subset hh]

lemma deg_zero (hu : Carried G U) (hx : x ∉ U) : deg G x = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro e he
  exact hx (hu e (mem_star.mp he).1 (mem_star.mp he).2)

variable [Fintype V]

lemma Simple.size (h : Simple G) {d : ℕ} (hr : Regular G d) :
    Fintype.card V * d = 2 * G.card := by
  unfold Regular at hr
  simpa [hr] using h.sum_eq (carried_univ G)

end

end SpectralFactors
