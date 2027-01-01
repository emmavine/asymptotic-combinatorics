module

public import SpectralFactors.Statement

@[expose] public section

/-! Endpoints, stars, restrictions and neighborhoods. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}

/-- All edge endpoints belong to the indicated set. -/
def Carried (G : Edges V) (U : Finset V) : Prop := ∀ e ∈ G, e ⊆ U

def induced (G : Edges V) (S : Finset V) : Edges V := G.filter (· ⊆ S)

def link (x y : V) : Finset V := {x,y}

@[simp] lemma mem_link {z : V} : z ∈ link x y ↔ z = x ∨ z = y := by simp [link]

lemma link_comm (x y : V) : link x y = link y x := pair_comm _ _

lemma link_inj (x : V) : Function.Injective (link x) := by
  intro a b h
  have ha : a ∈ link x b := by rw [← h]; simp
  have hb : b ∈ link x a := by rw [h]; simp
  simp only [mem_link] at ha hb
  grind

lemma link_subset : link x y ⊆ S ↔ x ∈ S ∧ y ∈ S := by
  exact ⟨fun h => ⟨h (by simp), h (by simp)⟩, fun h _ hz =>
    (mem_link.mp hz).elim (fun eq => eq.symm ▸ h.1) (fun eq => eq.symm ▸ h.2)⟩

lemma Simple.pair (h : Simple G) (he : e ∈ G) :
    ∃ x y, x ≠ y ∧ e = link x y :=
  Finset.card_eq_two.mp (h e he)

lemma Simple.ends (h : Simple G) (he : e ∈ G) (hx : x ∈ e) :
    ∃ y, x ≠ y ∧ e = link x y := by
  obtain ⟨a,b,hab,rfl⟩ := h.pair he
  rcases mem_link.mp hx with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,link_comm _ _⟩

lemma Simple.sub (h : Simple G) (hs : H ⊆ G) : Simple H := fun _ he => h _ (hs he)

lemma Carried.sub (h : Carried G U) (hs : H ⊆ G) : Carried H U :=
  fun _ he => h _ (hs he)

lemma Carried.mono (h : Carried G U) (hs : U ⊆ S) : Carried G S :=
  fun _ he => (h _ he).trans hs

@[simp] lemma mem_star : e ∈ starAt G x ↔ e ∈ G ∧ x ∈ e := mem_filter

@[simp] lemma mem_cut : e ∈ cut G S ↔ e ∈ G ∧ (e ∩ S).card = 1 := mem_filter

@[simp] lemma mem_induced : e ∈ induced G S ↔ e ∈ G ∧ e ⊆ S := mem_filter

lemma star_sub (G : Edges V) (x : V) : starAt G x ⊆ G := filter_subset _ _

lemma cut_sub (G : Edges V) (S : Finset V) : cut G S ⊆ G := filter_subset _ _

lemma induced_sub (G : Edges V) (S : Finset V) : induced G S ⊆ G := filter_subset _ _

lemma induced_carried (G : Edges V) (S : Finset V) : Carried (induced G S) S :=
  fun _ he => (mem_induced.mp he).2

lemma Carried.induced_eq (h : Carried G U) : induced G U = G :=
  filter_true_of_mem h

lemma Simple.induced (h : Simple G) (S : Finset V) : Simple (induced G S) :=
  h.sub (induced_sub _ _)

lemma deg_mono (h : H ⊆ G) (x : V) : deg H x ≤ deg G x :=
  card_le_card (filter_subset_filter _ h)

lemma induced_mono (h : S ⊆ T) : induced G S ⊆ induced G T :=
  fun _ he => mem_induced.mpr ⟨(mem_induced.mp he).1, (mem_induced.mp he).2.trans h⟩

lemma cut_mono (h : H ⊆ G) (S : Finset V) : cut H S ⊆ cut G S :=
  filter_subset_filter _ h

lemma Expands.weaken {a b : ℝ} (h : Expands G U b) (ha : a ≤ b) : Expands G U a :=
  fun S hs => le_trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)) (h S hs)

lemma Expands.mono {a : ℝ} (h : Expands H U a) (hh : H ⊆ G) : Expands G U a :=
  fun S hs => (h S hs).trans (Nat.cast_le.mpr (card_le_card (cut_mono hh S)))

variable [Fintype V]

lemma carried_univ (G : Edges V) : Carried G univ := fun _ _ => subset_univ _

@[simp] lemma mem_nbr : y ∈ nbr G x ↔ link x y ∈ G := by simp [nbr, link]

lemma nbr_symm : x ∈ nbr G y ↔ y ∈ nbr G x := by rw [mem_nbr, mem_nbr, link_comm]

lemma Simple.ne (h : Simple G) (hy : y ∈ nbr G x) : x ≠ y := by
  rintro rfl
  have := h _ (mem_nbr.mp hy)
  simp [link] at this

lemma Simple.irrefl (h : Simple G) (x : V) : x ∉ nbr G x :=
  fun hx => h.ne hx rfl

lemma nbr_mono (h : H ⊆ G) (x : V) : nbr H x ⊆ nbr G x :=
  fun _ hy => mem_nbr.mpr (h (mem_nbr.mp hy))

lemma Carried.nbr_sub (h : Carried G U) (x : V) : nbr G x ⊆ U := by
  intro y hy
  exact (link_subset.mp (h _ (mem_nbr.mp hy))).2

lemma nbr_induced (G : Edges V) (hx : x ∈ S) :
    nbr (induced G S) x = nbr G x ∩ S := by
  ext
  simp [link_subset, hx]

lemma star_image (h : Simple G) (x : V) :
    starAt G x = (nbr G x).image (link x) := by
  ext e
  simp only [mem_star, mem_image, mem_nbr]
  constructor
  · rintro ⟨he,hx⟩
    obtain ⟨y,_,rfl⟩ := h.ends he hx
    exact ⟨y,he,rfl⟩
  · rintro ⟨y,he,rfl⟩
    exact ⟨he,by simp⟩

lemma card_nbr (h : Simple G) (x : V) : (nbr G x).card = deg G x := by
  rw [deg, star_image h, card_image_of_injective _ (link_inj x)]

lemma deg_induced (h : Simple G) (hx : x ∈ S) :
    deg (induced G S) x = (nbr G x ∩ S).card := by
  rw [← card_nbr (h.induced _), nbr_induced G hx]

lemma sum_star {R : Type*} [AddCommMonoid R] (h : Simple G) (x : V)
    (f : Finset V → R) :
    (∑ e ∈ starAt G x, f e) = ∑ y ∈ nbr G x, f (link x y) := by
  rw [star_image h, sum_image (link_inj x).injOn]

end

end SpectralFactors
