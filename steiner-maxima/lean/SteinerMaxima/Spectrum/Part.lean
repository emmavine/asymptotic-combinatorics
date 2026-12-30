module

public import SteinerMaxima.Spectrum.Prefix
public import SteinerMaxima.Spectrum.Shifts

@[expose] public section

/-! An extra active row splits into three possible arities. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor NearTransversals.Prox Read Equations

namespace Spectrum

variable {n : ℕ}
variable {v : Vec (Fin n)} {t : Table n} {q m s d l j k : ℕ} {Q : Vec (Fin n) → ℂ}
  {M : Read.End n} {H : Site n}

def high (d : ℕ) (t : Table n) (v z : Vec (Fin n)) :=
  T2 (two t) (Directions.scaled z) * herm v z^(d-2) +
  T3 (three t) (Directions.scaled z) * herm v z^(d-3) +
  T4 (four t) (Directions.scaled z) * herm v z^(d-4)

def part (d : ℕ) (t : Table n) (v : Vec (Fin n)) (Q : Vec (Fin n) → ℂ) (s j : ℕ)
    (z : Vec (Fin n)) := Q z * herm v z^s * high d t v z ^ j

lemma high_poly (d : ℕ) (hn : 0 < n) (t : Table n) (v : Vec (Fin n)) :
    Contour.Poly (high d t v) := by
  have ha := Read.start hn v
  have h₂ : Contour.Poly (fun z => T2 (two t) (Directions.scaled z)) := by
    simpa using (ha.two hn (two t)).poly
  have h₃ : Contour.Poly (fun z => T3 (three t) (Directions.scaled z)) := by
    simpa using (ha.three hn (three t)).poly
  have h₄ : Contour.Poly (fun z => T4 (four t) (Directions.scaled z)) := by
    simpa using (ha.four hn (four t)).poly
  have hp := Sectors.herm_poly v
  exact ((h₂.mul (hp.pow _)).add (h₃.mul (hp.pow _))).add (h₄.mul (hp.pow _))

lemma Prefix.part_poly (p : Prefix v q Q M) (d : ℕ) (hn : 0 < n) (t : Table n)
    (s j : ℕ) : Contour.Poly (part d t v Q s j) :=
  ((p.plain s).poly).mul ((high_poly d hn t v).pow j)

lemma split (d : ℕ) (t : Table n) (v : Vec (Fin n)) (Q : Vec (Fin n) → ℂ) (s j : ℕ) :
    part d t v Q s (j+1) = fun z =>
      part d t v (fun z => T2 (two t) (Directions.scaled z) * Q z) (s+(d-2)) j z +
      part d t v (fun z => T3 (three t) (Directions.scaled z) * Q z) (s+(d-3)) j z +
      part d t v (fun z => T4 (four t) (Directions.scaled z) * Q z) (s+(d-4)) j z := by
  funext z
  simp only [part, pow_succ (high d t v z) j,high,pow_add]
  ring

lemma Prefix.next (p : Prefix v q Q M) (ht : Centered (Directions.scaled v) t)
    (hv : energy v = 1) (hn : 0 < n) (d s j m : ℕ)
    (P : Vec (Fin n) → ℂ) (hp : Contour.Poly P) :
    bracket m (part d t v Q s (j+1)) P =
      bracket m (part d t v (fun z => T2 (two t) (Directions.scaled z) * Q z) (s+(d-2)) j) P +
      bracket m (part d t v (fun z => T3 (three t) (Directions.scaled z) * Q z) (s+(d-3)) j) P +
      bracket m (part d t v (fun z => T4 (four t) (Directions.scaled z) * Q z) (s+(d-4)) j) P := by
  have p₂ := (p.extend2 hn hv ht).part_poly d hn t (s+(d-2)) j
  have p₃ := (p.extend3 hn hv ht).part_poly d hn t (s+(d-3)) j
  have p₄ := (p.extend4 hn hv ht).part_poly d hn t (s+(d-4)) j
  rw [Spectrum.split, Sectors.bracket_add (p₂.add p₃) p₄ hp, Sectors.bracket_add p₂ p₃ hp]

end Spectrum

end

end SteinerMaxima
