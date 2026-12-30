module

public import SteinerMatchings.Reading.Reduction

@[expose] public section

/-! Expansion of the extra letters into their orthogonal and axial components. -/

namespace SteinerMatchings.Reading

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Sectors
open scoped Real

variable {n M : ℕ} {β : ℝ} {D T : Finset (Fin n)} {v : Vec (Fin n)} {ι : Type}

open NearTransversals.OneBlock (repeatPoint)

theorem scaled_axial (hn : 0 < n) (v z : Vec (Fin n)) :
    axial (Directions.scaled v) z = herm v z :=
  axial_scaled hn (repeatPoint v) (repeatPoint z) 0

theorem scaled_cross (hn : 0 < n) (v z : Vec (Fin n)) (x : Fin n) :
    crossLetter (Directions.scaled v) z x = Sectors.cross v z x :=
  cross_scaled hn (repeatPoint v) (repeatPoint z) 0 x

theorem letter_split (v z : Vec (Fin n)) (x : Fin n) :
    letter z x = Sectors.cross v z x + Directions.scaled v x * herm v z := by
  rw [letter, Sectors.cross, Directions.scaled, across_apply]
  ring

def combined (f : ι → Fin n) : ι ⊕ Fin n → Fin n := Sum.elim f id

def augmented (v : Vec (Fin n)) (s : Finset ι) (f : ι → Fin n) (T : Finset (Fin n)) :
    Vec (Fin n) → ℂ :=
  projectedWord (Directions.scaled v) (s.disjSum T) (combined f)

def multiplier (D : Finset (Fin n)) (v : Vec (Fin n)) (T : Finset (Fin n)) : ℂ :=
  ∏ x ∈ D \ T, Directions.scaled v x

theorem augmented_apply (hn : 0 < n) (v z : Vec (Fin n)) (s : Finset ι)
    (f : ι → Fin n) (T : Finset (Fin n)) :
    augmented v s f T z =
      ((∏ i ∈ s, Sectors.cross v z (f i)) * ∏ x ∈ T, Sectors.cross v z x) *
        herm v z ^ (n - (s.card + T.card)) := by
  rw [augmented, projectedWord, prod_disjSum, card_disjSum, scaled_axial hn]
  simp only [combined, Sum.elim_inl, Sum.elim_inr, id_eq, scaled_cross hn]

theorem augmented_poly (hn : 0 < n) (v : Vec (Fin n)) (s : Finset ι)
    (f : ι → Fin n) (T : Finset (Fin n)) : Contour.Poly (augmented v s f T) := by
  have hh (i : Fin n) : Contour.Poly (fun z => Sectors.cross v z i) :=
    (Contour.Poly.const _).mul (across_poly v i)
  have he : augmented v s f T = fun z =>
      ((∏ i ∈ s, Sectors.cross v z (f i)) * ∏ x ∈ T, Sectors.cross v z x) *
        herm v z ^ (n - (s.card + T.card)) :=
    funext fun z => augmented_apply hn v z s f T
  rw [he]
  apply Contour.Poly.mul _ ((herm_poly _).pow _)
  apply Contour.Poly.mul
  · exact Contour.Poly.prod _ (f := fun i z => Sectors.cross v z (f i)) (fun _ _ => hh _)
  · exact Contour.Poly.prod _ (f := fun i z => Sectors.cross v z i) (fun _ _ => hh _)

theorem append_expansion (hn : 0 < n) (D : Finset (Fin n)) (v : Vec (Fin n))
    (s : Finset ι) (f : ι → Fin n) (hs : s.card + D.card ≤ n) :
    appendLetters D (word (n - D.card) v s f) = fun z =>
      ∑ T ∈ D.powerset, multiplier D v T * augmented v s f T z := by
  funext z
  simp only [appendLetters, letter_split v, prod_add, mul_sum]
  apply sum_congr rfl
  intro T hT
  have ht := mem_powerset.mp hT
  have hc := card_le_card ht
  rw [word, multiplier, augmented_apply hn, prod_mul_distrib, prod_const,
    card_sdiff_of_subset ht, show n - (s.card + T.card) =
      (n - D.card - s.card) + (D.card - T.card) by omega, pow_add]
  ring

theorem full_expansion (hn : 0 < n) (D : Finset (Fin n)) (v : Vec (Fin n))
    (s : Finset ι) (f : ι → Fin n) (hs : s.card + D.card ≤ n) :
    reading (appendLetters D (word (n - D.card) v s f)) =
      ∑ T ∈ D.powerset, multiplier D v T * reading (augmented v s f T) := by
  rw [append_expansion hn D v s f hs]
  exact reading_sum _ _ _ (fun T _ => augmented_poly hn v s f T)

theorem augmented_read (v : Vec (Fin n)) (s : Finset ι)
    (f : ι → Fin n) (T : Finset (Fin n)) (hs : s.card + T.card ≤ n) :
    reading (augmented v s f T) =
      Words.projected n (Directions.scaled v) (Words.hist (s.disjSum T) (combined f)) :=
  read_projected _ _ _ (by rw [card_disjSum]; exact hs)

end

end SteinerMatchings.Reading
