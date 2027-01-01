module

public import SpectralFactors.Trees.Witness

@[expose] public section

/-! Deterministic regions defined by sparse dominating sets. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Seed

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}
variable [Fintype V] {A K P : Finset V} {m : V → ℝ} {k h : ℝ}

/-- The part of U with a sufficiently large number of neighbors in P. -/
def region (G : Edges V) (U : Finset V) (m : V → ℝ) (k : ℝ) (P : Finset V) : Finset V :=
  U.filter fun x => m x ≤ 6 * k * (nbr G x ∩ P).card

@[simp] lemma mem_region :
    x ∈ region G U m k P ↔ x ∈ U ∧ m x ≤ 6 * k * (nbr G x ∩ P).card :=
  mem_filter

lemma region_sub : region G U m k P ⊆ U := filter_subset _ _

lemma has_nbr (hx : x ∈ region G U m k P) (hm : 0 < m x) :
    ∃ y ∈ P, y ∈ nbr G x := by
  have hn : (nbr G x ∩ P).Nonempty := by
    by_contra he
    have hh := (mem_region.mp hx).2
    rw [not_nonempty_iff_eq_empty.mp he] at hh
    simp at hh
    linarith
  obtain ⟨y,hy⟩ := hn
  exact ⟨y,(mem_inter.mp hy).2,(mem_inter.mp hy).1⟩

lemma region_close (hm : ∀ x ∈ U, 0 < m x) :
    region G U m k P ⊆ P.biUnion (nbr G) := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := has_nbr hx (hm x (region_sub hx))
  exact mem_biUnion.mpr ⟨y,hy,nbr_symm.mp hxy⟩

/-- Count the ordered incidences, allowing the two vertex sets to overlap. -/
def links (G : Edges V) (S T : Finset V) : ℝ :=
  ∑ x ∈ S, ((nbr G x ∩ T).card : ℝ)

lemma links_symm (G : Edges V) (S T : Finset V) :
    links G S T = links G T S := by
  have ht (x : V) (U : Finset V) :
      ((nbr G x ∩ U).card : ℝ) = ∑ y ∈ U, if y ∈ nbr G x then (1:ℝ) else 0 := by
    rw [← sum_filter]
    have he : U.filter (· ∈ nbr G x) = nbr G x ∩ U := by ext; simp [and_comm]
    rw [he]; simp
  simp only [links,ht]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    by_cases h : y ∈ nbr G x
    · rw [if_pos h,if_pos (nbr_symm.mp h)]
    · rw [if_neg h,if_neg (mt nbr_symm.mp h)]

lemma links_mono (G : Edges V) (P : Finset V) (h : S ⊆ T) :
    links G P S ≤ links G P T :=
  sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) h))

lemma links_nonneg (G : Edges V) (S T : Finset V) : 0 ≤ links G S T :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma links_bound (hg : Simple G) {D : ℝ} (hd : ∀ x, (deg G x : ℝ) ≤ D) (S T : Finset V) :
    links G S T ≤ D * S.card := by
  unfold links
  calc
    _ ≤ ∑ _ ∈ S, D := sum_le_sum fun x _ =>
      (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (by rw [card_nbr hg]; exact hd x)
    _ = _ := by simp [mul_comm]

lemma links_cut (h : Simple G) (hs : S ⊆ A) :
    links G S (A \ S) = (cut (induced G A) S).card := by
  rw [cut_card_induced h hs,Nat.cast_sum]
  rfl

lemma region_sum (ht : T ⊆ region G U m k P) :
    (∑ x ∈ T, m x) ≤ 6 * k * links G P T := by
  rw [links_symm,links,mul_sum]
  exact sum_le_sum fun _ hx => (mem_region.mp (ht hx)).2

lemma region_card (hg : Simple G) {D a : ℝ} (hd : ∀ x, (deg G x : ℝ) ≤ D)
    (hm : ∀ x ∈ U, a ≤ m x) (hk : 0 ≤ k) :
    a * (region G U m k P).card ≤ 6 * k * (D * P.card) := by
  have h := sum_le_sum (s := region G U m k P) (fun x hx => hm x (region_sub hx))
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h.trans ((region_sum (Subset.refl _)).trans
    (mul_le_mul_of_nonneg_left (links_bound hg hd _ _) (by positivity)))

def side (U K : Finset V) : Finset V :=
  if K.card ≤ (U \ K).card then K else U \ K

lemma side_sub (hk : K ⊆ U) : side U K ⊆ U := by unfold side; split <;> simp [hk]

lemma side_card (U K : Finset V) : (side U K).card ≤ K.card := by
  unfold side
  split
  · exact le_rfl
  · omega

lemma side_small (hk : K ⊆ U) : (side U K).card ≤ (U \ side U K).card := by
  have ht : U \ (U \ K) = K := by ext; simp; grind
  unfold side
  split
  · assumption
  · rw [ht]; omega

lemma side_cut (hg : Simple G) (ha : A ⊆ U) :
    cut (induced G A) (side U K ∩ A) = cut (induced G A) (K ∩ A) := by
  unfold side
  split
  · rfl
  · have hh : (U \ K) ∩ A = A \ (K ∩ A) := by ext; simp; grind
    rw [hh,cut_sdiff (hg.induced _) (induced_carried _ _)]

lemma side_lower (ha : A ⊆ U) (hs : S ⊆ K ∩ A) (hsize : S.card ≤ (A \ S).card) :
    S.card ≤ (side U K ∩ A).card + ((K ∩ A) \ S).card := by
  unfold side
  split
  · exact (card_le_card hs).trans (Nat.le_add_right _ _)
  · have ht : A \ S = (U \ K) ∩ A ∪ ((K ∩ A) \ S) := by
      have hh := hs.trans (inter_subset_left : K ∩ A ⊆ K)
      ext; simp; grind
    rw [ht] at hsize
    exact hsize.trans (card_union_le _ _)

end Seed

end

end SpectralFactors
