module

public import SteinerMatchings.Sectors.Projection

@[expose] public section

/-! Normalized pairing identities and transfer of the degree cutoff. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {u v x y z : Vec (Fin n)} {D : Finset (Fin n)} {α : ℝ}
open SteinerMatchings.Localization (bracket)
open MeasureTheory
open NearTransversals.OneBlock (repeatPoint uniform_repeat unit_repeat Degree)

variable {m : ℕ} {G H P : Vec (Fin n) → ℂ}

theorem bracket_sum {ι : Type*} (s : Finset ι) (G : ι → Vec (Fin n) → ℂ) (a : ι → ℂ)
    (hG : ∀ i ∈ s, Contour.Poly (G i)) (hp : Contour.Poly P) :
    bracket m (fun x => ∑ i ∈ s, a i * G i x) P =
      ∑ i ∈ s, a i * bracket m (G i) P := by
  let d := (Real.pi : ℂ)^Fintype.card (Fin n) * m.factorial
  have he : original (fun x => ∑ i ∈ s, a i * G i x) P =
      fun x => ∑ i ∈ s, a i * original (G i) P x := by
    funext x
    simp only [original, sum_mul, mul_assoc]
  change (∫ x, original (fun x => ∑ i ∈ s, a i * G i x) P x) / d =
    ∑ i ∈ s, a i * ((∫ x, original (G i) P x) / d)
  rw [he, integral_finsetSum s (f := fun i x => a i * original (G i) P x)
    (fun i hi => (original_integrable (hG i hi) hp).const_mul _), sum_div]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul, mul_div_assoc]

theorem bracket_scale (G P : Vec (Fin n) → ℂ) (c : ℂ) :
    bracket m (fun x => c * G x) P = c * bracket m G P := by
  simp only [bracket, original, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem bracket_sum_right {ι : Type*} (s : Finset ι) (P : ι → Vec (Fin n) → ℂ)
    (hg : Contour.Poly G) (hp : ∀ i ∈ s, Contour.Poly (P i)) :
    bracket m G (fun z => ∑ i ∈ s, P i z) = ∑ i ∈ s, bracket m G (P i) := by
  let d := (Real.pi : ℂ)^Fintype.card (Fin n) * m.factorial
  have he : original G (fun z => ∑ i ∈ s, P i z) = fun z => ∑ i ∈ s, original G (P i) z := by
    funext z
    simp only [original,map_sum,mul_sum,sum_mul]
  change (∫ z, original G (fun z => ∑ i ∈ s, P i z) z) / d =
    ∑ i ∈ s, (∫ z, original G (P i) z) / d
  rw [he, integral_finsetSum s (f := fun i => original G (P i))
    (fun i hi => original_integrable hg (hp i hi)), sum_div]

theorem bracket_add (hg : Contour.Poly G) (hh : Contour.Poly H) (hp : Contour.Poly P) :
    bracket m (fun x => G x + H x) P = bracket m G P + bracket m H P := by
  have he : original (fun x => G x + H x) P = fun z => original G P z + original H P z := by
    funext z
    simp [original,add_mul]
  rw [bracket,bracket,bracket,he,integral_add (original_integrable hg hp)
    (original_integrable hh hp),add_div]

theorem bracket_sub_right (hg : Contour.Poly G) (hh : Contour.Poly H) (hp : Contour.Poly P) :
    bracket m G (fun x => P x - H x) = bracket m G P - bracket m G H := by
  have he : original G (fun x => P x - H x) = fun z => original G P z - original G H z := by
    funext z
    simp [original,sub_mul,mul_sub]
  rw [bracket,bracket,bracket,he,integral_sub (original_integrable hg hp)
    (original_integrable hg hh),sub_div]

theorem read_degree (D : Finset (Fin n)) (l : ℕ) (hv : energy v = 1)
    (hg : Contour.Poly G) (hd : Degree (repeatPoint v) d G) :
    bracket m G (project D l v) =
      if d ≤ l then bracket m G (Laws.test D) else 0 := by
  have he : project D l v = fun z =>
      ∑ S ∈ Dᶜ.powerset with S.card ≤ l, layer D v S z := rfl
  have ht : Laws.test D = fun z => ∑ S ∈ Dᶜ.powerset, layer D v S z :=
    funext (all_layers D v)
  have hi (p : Prop) [Decidable p] (f : Finset (Fin n) → ℂ) :
      (if p then ∑ x ∈ Dᶜ.powerset, f x else 0) =
        ∑ x ∈ Dᶜ.powerset, if p then f x else 0 := by by_cases h : p <;> simp [h]
  rw [he,ht,bracket_sum_right _ (layer D v) hg (fun i _ => layer_poly _ _ _),
    bracket_sum_right _ (layer D v) hg (fun i _ => layer_poly _ _ _),sum_filter,hi]
  refine sum_congr rfl fun S hS => ?_
  by_cases hh : d = S.card
  · rw [hh]
  · have ho := OneBlock.degree_orthogonal (unit_repeat hv) (uniform_repeat _)
      hg (layer_poly D v S) hd (layer_degree hv (mem_powerset.mp hS)) hh
    have hh' : (∫ z, original G (layer D v S) z) = 0 := by
      have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
      have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      exact (div_eq_zero_iff.mp ho).resolve_right (mul_ne_zero (pow_ne_zero _ hp) hn)
    simp [bracket,hh']

theorem decompose (D : Finset (Fin n)) (l : ℕ) (A : Finset (Vec (Fin n))) (hg : Contour.Poly G) :
    bracket m G (Laws.test D) = bracket m G (residual D l A) +
      ∑ u ∈ A, bracket m G (project D l u) := by
  have hp := Contour.Poly.sum A (f := project D l) fun _ _ => project_poly _ _ _
  unfold residual
  rw [bracket_sub_right hg hp (Laws.test_poly D),
    bracket_sum_right _ (project D l) hg (fun _ _ => project_poly _ _ _),sub_add_cancel]

end Sectors

end

end SteinerMatchings
