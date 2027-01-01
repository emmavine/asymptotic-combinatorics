module

public import SpectralFactors.Nibble.Frame

@[expose] public section

/-! The linear system of edge and color incidences. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

namespace Graph

variable {V : Type} [Fintype V] {G H : Edges V} {d D : ℕ}

abbrev Point (V : Type) (H : Edges V) (D : ℕ) := ↥H ⊕ (V × Fin D)
abbrev Block (H : Edges V) (D : ℕ) := ↥H × Fin D
abbrev Line (V : Type) (d D : ℕ) := (V × Fin d) ⊕ ((V × Fin d) ⊕ (V × Fin D))

def incident (H : Edges V) (x : V) : Finset ↥H := univ.filter fun e => x ∈ e.val

@[simp] lemma mem_incident {x : V} {e : ↥H} : e ∈ incident H x ↔ x ∈ e.val := by
  simp [incident]

lemma incident_size (H : Edges V) (x : V) : (incident H x).card = deg H x := by
  have he : (incident H x).image Subtype.val = starAt H x := by
    ext e
    simp only [mem_image, mem_incident, starAt, mem_filter]
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨f.property,hf⟩
    · rintro ⟨he,hx⟩
      exact ⟨⟨e,he⟩,hx,rfl⟩
  rw [deg, ← he, card_image_of_injective _ Subtype.val_injective]

lemma edge_eq (hs : Simple H) {e : ↥H} {x y : V}
    (hx : x ∈ e.val) (hy : y ∈ e.val) (hxy : x ≠ y) : e.val = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · rwa [mem_singleton.mp hz]
  · rw [hs _ e.property, card_pair hxy]

lemma edge_total (hs : Simple H) (hr : Regular H D) :
    (H.card : ℝ) = Fintype.card V * (D : ℝ) / 2 := by
  have hh := incidence H univ id
  have hi (e : Finset V) (he : e ∈ H) : (univ ∩ id e).card = 2 := by
    simpa using hs e he
  rw [sum_congr rfl hi] at hh
  have hj (x : V) : (H.filter fun e => x ∈ id e).card = D := hr x
  simp only [hj,sum_const,card_univ,smul_eq_mul] at hh
  have he : (H.card : ℝ) * 2 = Fintype.card V * (D : ℝ) := by exact_mod_cast hh
  linarith

lemma nbr_size (hs : Simple G) (hr : Regular G d) (x : V) :
    (nbr G x).card = d := by
  let f (y : V) : Finset V := {x,y}
  have hinj : Function.Injective f := by
    intro y z h
    have hy : y ∈ f z := by rw [← h]; simp [f]
    have hz : z ∈ f y := by rw [h]; simp [f]
    simp [f] at hy hz
    grind
  have he : (nbr G x).image f = starAt G x := by
    ext e
    simp only [mem_image, nbr, mem_filter, mem_univ, true_and, starAt]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,by simp [f]⟩
    · rintro ⟨he,hx⟩
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hs e he)
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨b,he,rfl⟩
      · have := mem_singleton.mp hx
        subst b
        exact ⟨a,by rwa [pair_comm],pair_comm _ _⟩
  rw [← card_image_of_injective _ hinj, he]
  exact hr x

def triple (b : Block H D) : Finset (Point V H D) :=
  insert (.inl b.1) (b.1.val.image fun x => .inr (x,b.2))

@[simp] lemma edge_mem {b : Block H D} {e : ↥H} :
    Sum.inl e ∈ triple b ↔ e = b.1 := by simp [triple]

@[simp] lemma color_mem {b : Block H D} {x : V} {i : Fin D} :
    Sum.inr (x,i) ∈ triple b ↔ x ∈ b.1.val ∧ i = b.2 := by
  simp [triple,eq_comm]

lemma triple_size (hs : Simple H) (b : Block H D) : (triple b).card = 3 := by
  rw [triple, card_insert_of_notMem (by simp), card_image_of_injective,
    hs _ b.1.property]
  · intro x y he
    exact (Prod.mk.inj (Sum.inr.inj he)).1

lemma triple_regular (hr : Regular H D) (c : Point V H D) :
    (univ.filter fun b : Block H D => c ∈ triple b).card = D := by
  rcases c with e | ⟨x,i⟩
  · have he : (univ.filter fun b : Block H D => Sum.inl e ∈ triple b) =
        univ.image (fun i : Fin D => (e,i)) := by
      ext ⟨f,i⟩
      simp
    rw [he,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    simp
  · have he : (univ.filter fun b : Block H D => Sum.inr (x,i) ∈ triple b) =
        (incident H x).image (fun e => (e,i)) := by
      ext ⟨f,j⟩
      simp
    rw [he,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),incident_size,hr]

lemma triple_linear (hs : Simple H) {b b' : Block H D} {c c' : Point V H D}
    (hc : c ∈ triple b) (hd : c ∈ triple b') (hc' : c' ∈ triple b)
    (hd' : c' ∈ triple b') (hne : c ≠ c') : b = b' := by
  rcases c with e | ⟨x,i⟩ <;> rcases c' with f | ⟨y,j⟩ <;>
    simp only [edge_mem, color_mem] at hc hd hc' hd'
  · exact False.elim (hne (congrArg Sum.inl (hc.trans hc'.symm)))
  · exact Prod.ext (hc.symm.trans hd) (hc'.2.symm.trans hd'.2)
  · exact Prod.ext (hc'.symm.trans hd') (hc.2.symm.trans hd.2)
  · have hxy : x ≠ y := by
      intro he
      exact hne (congrArg Sum.inr (Prod.ext he (hc.2.trans hc'.2.symm)))
    exact Prod.ext (Subtype.ext ((edge_eq hs hc.1 hc'.1 hxy).trans
      (edge_eq hs hd.1 hd'.1 hxy).symm)) (hc.2.symm.trans hd.2)

end Graph

end

end SpectralFactors.Nibble
