module

public import SteinerMatchings.Sectors.Bounds
public import NearTransversals.SingleAxes

@[expose] public section

/-! Partial tests and the orthogonal degree. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {u v x y z : Vec (Fin n)} {D : Finset (Fin n)} {α : ℝ}
open NearTransversals.OneBlock (repeatPoint uniform_repeat unit_repeat Degree spin)

def onAxis (v z : Vec (Fin n)) := parallelPart (repeatPoint v) (repeatPoint z) 0
def across (v z : Vec (Fin n)) := perp (repeatPoint v) (repeatPoint z) 0

theorem onAxis_apply (v z : Vec (Fin n)) (i : Fin n) : onAxis v z i = v i * herm v z := rfl
theorem across_apply (v z : Vec (Fin n)) (i : Fin n) : across v z i = z i - v i * herm v z := rfl
theorem split (v z : Vec (Fin n)) : across v z + onAxis v z = z := perp_add _ _ _

def layer (D : Finset (Fin n)) (v : Vec (Fin n)) (S : Finset (Fin n))
    (z : Vec (Fin n)) := chooseTerm D (across v z) (onAxis v z) S

def project (D : Finset (Fin n)) (l : ℕ) (v z : Vec (Fin n)) :=
  kept D (across v z) (onAxis v z) l

def residual (D : Finset (Fin n)) (l : ℕ) (A : Finset (Vec (Fin n))) (z : Vec (Fin n)) :=
  Laws.test D z - ∑ v ∈ A, project D l v z

theorem all_layers (D : Finset (Fin n)) (v z : Vec (Fin n)) :
    Laws.test D z = ∑ S ∈ Dᶜ.powerset, layer D v S z := by
  simpa only [split,layer] using expand (D := D) (across v z) (onAxis v z)

theorem low_layers (D : Finset (Fin n)) (l : ℕ) (v z : Vec (Fin n)) :
    project D l v z = ∑ S ∈ Dᶜ.powerset with S.card ≤ l, layer D v S z := rfl

theorem herm_poly (v : Vec (Fin n)) : Contour.Poly (herm v) :=
  Contour.Poly.sum _ (f := fun i z => conj (v i) * z i)
    fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)

theorem onAxis_poly (v : Vec (Fin n)) (i : Fin n) : Contour.Poly (fun z => onAxis v z i) :=
  (Contour.Poly.const (v i)).mul (herm_poly _)

theorem across_poly (v : Vec (Fin n)) (i : Fin n) : Contour.Poly (fun z => across v z i) :=
  (Contour.Poly.coord i).sub (onAxis_poly v i)

theorem layer_poly (D : Finset (Fin n)) (v : Vec (Fin n)) (S : Finset (Fin n)) :
    Contour.Poly (layer D v S) := by
  unfold layer chooseTerm
  apply Contour.Poly.prod
  intro i _
  apply Contour.Poly.mul (Contour.Poly.const _)
  by_cases h : i ∈ S
  · simp only [if_pos h]
    exact across_poly _ _
  · simp only [if_neg h]
    exact onAxis_poly _ _

theorem project_poly (D : Finset (Fin n)) (l : ℕ) (v : Vec (Fin n)) :
    Contour.Poly (project D l v) :=
  Contour.Poly.sum _ (f := layer D v) (fun _ _ => layer_poly _ _ _)

theorem residual_poly (D : Finset (Fin n)) (l : ℕ) (A : Finset (Vec (Fin n))) :
    Contour.Poly (residual D l A) :=
  (Laws.test_poly D).sub (Contour.Poly.sum A (f := project D l) fun _ _ => project_poly _ _ _)

theorem layer_degree (hv : energy v = 1) {S : Finset (Fin n)} (hs : S ⊆ Dᶜ) :
    Degree (repeatPoint v) S.card (layer D v S) := by
  intro c z
  have hh := unit_repeat hv
  rw [layer,layer,across,onAxis,OneBlock.repeat_spin (uniform_repeat _),hh.turn_perp,
    hh.turn_parallel]
  simpa only [one_smul,one_pow,mul_one,across,onAxis] using
    scale (across v z) (onAxis v z) hs c 1

theorem residual_smul (D : Finset (Fin n)) (l : ℕ) (A : Finset (Vec (Fin n)))
    (c : ℂ) (z : Vec (Fin n)) :
    residual D l A (c • z) = c^(n-D.card) * residual D l A z := by
  have hx : Dᶜ.card = n-D.card := by rw [card_compl,Fintype.card_fin]
  have he (v : Vec (Fin n)) (S : Finset (Fin n)) :
      layer D v S (c • z) = c^(n-D.card) * layer D v S z := by
    rw [← hx,← prod_const]
    unfold layer chooseTerm
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [across_apply,onAxis_apply,herm_right,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  have ht : Laws.test D (c • z) = c^(n-D.card) * Laws.test D z := by
    rw [all_layers D z (c • z),all_layers D z z,mul_sum]
    exact sum_congr rfl fun S _ => he _ _
  simp only [residual,ht,low_layers,he,mul_sub,mul_sum]

end Sectors

end

end SteinerMatchings
