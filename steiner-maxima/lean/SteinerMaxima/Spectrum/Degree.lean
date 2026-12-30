module

public import SteinerMaxima.Read.Relation

@[expose] public section

/-! Frequency under rotation around the distinguished axis. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor NearTransversals.Prox Read Equations

namespace Spectrum

variable {n : ℕ}
variable {v : Vec (Fin n)} {t : Table n} {q m s d l j k : ℕ} {Q : Vec (Fin n) → ℂ}
  {M : Read.End n} {H : Site n}

open NearTransversals.OneBlock (Degree repeatPoint unit_repeat uniform_repeat)

lemma axial_spin (hv : energy v = 1) (c : ℂ) (z : Vec (Fin n)) :
    herm v (OneBlock.spin (repeatPoint v) c z) = herm v z := by
  change overlap (repeatPoint v) (repeatPoint (OneBlock.spin (repeatPoint v) c z)) 0 = _
  rw [OneBlock.repeat_spin (uniform_repeat _),(unit_repeat hv).turn_overlap]
  rfl

lemma scaled_spin (hv : energy v = 1) (c : ℂ) (z : Vec (Fin n)) :
    (fun x => scaled (OneBlock.spin (repeatPoint v) c z) x -
      scaled v x • herm v (OneBlock.spin (repeatPoint v) c z)) =
      fun x => c * (scaled z x - scaled v x • herm v z) := by
  have ha (v z : Vec (Fin n)) (x : Fin n) :
      scaled z x - scaled v x • herm v z =
        (Real.sqrt n : ℂ) * Sectors.across v z x := by
    rw [Sectors.across_apply, Directions.scaled, Directions.scaled, smul_eq_mul]
    ring
  funext x
  rw [ha v _ x, ha v z x]
  simp only [Sectors.across,OneBlock.repeat_spin (uniform_repeat _),
    (unit_repeat hv).turn_perp,Pi.smul_apply,smul_eq_mul]
  ring

lemma hom1 (a : Vec1 n) (c : ℂ) (X : Phase n) :
    T1 a (fun x => c * X x) = c^1 * T1 a X := by
  rw [T1,T1,pow_one,mul_sum]
  exact sum_congr rfl fun x _ => by simp only [smul_eq_mul]; ring

lemma hom2 (a : Vec2 n) (c : ℂ) (X : Phase n) :
    T2 a (fun x => c * X x) = c^2 * T2 a X := by
  rw [T2,T2,mul_sum]
  exact sum_congr rfl fun x _ => by rw [hom1]; ring

lemma hom3 (a : Vec3 n) (c : ℂ) (X : Phase n) :
    T3 a (fun x => c * X x) = c^3 * T3 a X := by
  rw [T3,T3,mul_sum]
  exact sum_congr rfl fun x _ => by rw [hom2]; ring

lemma hom4 (a : Vec4 n) (c : ℂ) (X : Phase n) :
    T4 a (fun x => c * X x) = c^4 * T4 a X := by
  rw [T4,T4,mul_sum]
  exact sum_congr rfl fun x _ => by rw [hom3]; ring

lemma degree2 (hv : energy v = 1) (h : Centered (Directions.scaled v) t) :
    Degree (repeatPoint v) 2 (fun z => T2 (two t) (Directions.scaled z)) := by
  intro c z
  have he (z : Vec (Fin n)) := cancel_two h.sym2 h.eq2 (Directions.scaled z) (herm v z)
  dsimp only
  rw [← he (OneBlock.spin (repeatPoint v) c z), scaled_spin hv c z, hom2, he]

lemma degree3 (hv : energy v = 1) (h : Centered (Directions.scaled v) t) :
    Degree (repeatPoint v) 3 (fun z => T3 (three t) (Directions.scaled z)) := by
  intro c z
  have he (z : Vec (Fin n)) := cancel_three h.sym3 h.eq3 (Directions.scaled z) (herm v z)
  dsimp only
  rw [← he (OneBlock.spin (repeatPoint v) c z), scaled_spin hv c z, hom3, he]

lemma degree4 (hv : energy v = 1) (h : Centered (Directions.scaled v) t) :
    Degree (repeatPoint v) 4 (fun z => T4 (four t) (Directions.scaled z)) := by
  intro c z
  have he (z : Vec (Fin n)) := cancel_four h.sym4 h.eq4 (Directions.scaled z) (herm v z)
  dsimp only
  rw [← he (OneBlock.spin (repeatPoint v) c z), scaled_spin hv c z, hom4, he]

end Spectrum

end

end SteinerMaxima
