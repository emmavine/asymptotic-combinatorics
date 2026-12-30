module

public import ArrayPermanents.Multi.Basic
public import SteinerMatchings.Laws.Product

@[expose] public section

/-! Polynomials, additivity and the separate degree cutoffs in the blocks. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings MeasureTheory

namespace Multi

variable {d n : ℕ}

variable {G H P : Point d n → ℂ}

theorem block_poly (i : Fin d) {f : (Fin n → ℂ) → ℂ} (h : Poly f) :
    Poly (fun z : Point d n => f (blocks z i)) := by
  induction h with
  | const _ => exact NearTransversals.Contour.Poly.const _
  | coord x => exact Poly.coord (i,x)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem product_poly (F : Fin d → (Fin n → ℂ) → ℂ) (h : ∀ i, Poly (F i)) :
    Poly (fun z : Point d n => ∏ i, F i (blocks z i)) :=
  Poly.prod _ (f := fun i z => F i (blocks z i)) fun i _ => block_poly i (h i)

theorem test_poly : Poly (test (d:=d) (n:=n)) :=
  product_poly (fun _ => Laws.test ∅) fun _ => Laws.test_poly _

theorem cut_poly (l : ℕ) (u : Bundles.Bundle d n) : Poly (cut l u) :=
  product_poly (fun i => Sectors.project ∅ l (u i)) fun _ => Sectors.project_poly _ _ _

theorem residual_poly (l : ℕ) (A : Finset (Bundles.Bundle d n)) : Poly (residual l A) :=
  test_poly.sub (Poly.sum A (f := cut l) (fun u _ => cut_poly _ _))

theorem main_poly (w : Weights d n) : Poly (main w) := by
  unfold main Bundles.form Laws.evaluate
  apply Poly.sum
  intro x _
  apply Poly.mul (NearTransversals.Contour.Poly.const _)
  exact Poly.prod _ (f := fun i z => z (i,x i)) fun _ _ => Poly.coord _

theorem free_poly : Poly (free (d:=d) (n:=n)) :=
  product_poly (fun _ => Laws.linear) fun _ => Laws.linear_poly

theorem power_poly (w : Weights d n) (k : ℕ) : Poly (power w k) :=
  ((main_poly w).pow k).mul (free_poly.pow (n-k))

theorem pair_sum {ι : Type*} (s : Finset ι) (G : ι → Point d n → ℂ) (a : ι → ℂ)
    (hG : ∀ i ∈ s, Poly (G i)) (hp : Poly P) :
    pair (fun x => ∑ i ∈ s, a i * G i x) P =
      ∑ i ∈ s, a i * pair (G i) P := by
  let den := (Real.pi:ℂ)^(Fintype.card (Coord d n)) * (n.factorial:ℂ)^d
  have he : original (fun x => ∑ i ∈ s, a i * G i x) P =
      fun x => ∑ i ∈ s, a i * original (G i) P x := by
    funext x
    simp only [original, sum_mul, mul_assoc]
  change (∫ x, original (fun x => ∑ i ∈ s, a i * G i x) P x) / den =
    ∑ i ∈ s, a i * ((∫ x, original (G i) P x) / den)
  rw [he, integral_finsetSum s (f := fun i x => a i * original (G i) P x)
    (fun i hi => (original_integrable (hG i hi) hp).const_mul _), sum_div]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul, mul_div_assoc]

theorem pair_scale (G P : Point d n → ℂ) (c : ℂ) :
    pair (fun x => c * G x) P = c * pair G P := by
  simp only [pair, original, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem pair_sum_right {ι : Type*} (s : Finset ι) (P : ι → Point d n → ℂ)
    (hg : Poly G) (hp : ∀ i ∈ s, Poly (P i)) :
    pair G (fun z => ∑ i ∈ s, P i z) = ∑ i ∈ s, pair G (P i) := by
  let den := (Real.pi:ℂ)^(Fintype.card (Coord d n)) * (n.factorial:ℂ)^d
  have he : original G (fun z => ∑ i ∈ s, P i z) = fun z => ∑ i ∈ s, original G (P i) z := by
    funext z
    simp only [original,map_sum,mul_sum,sum_mul]
  change (∫ z, original G (fun z => ∑ i ∈ s, P i z) z) / den =
    ∑ i ∈ s, (∫ z, original G (P i) z) / den
  rw [he, integral_finsetSum s (f := fun i => original G (P i))
    (fun i hi => original_integrable hg (hp i hi)), sum_div]

theorem pair_add (hg : Poly G) (hh : Poly H) (hp : Poly P) :
    pair (fun x => G x + H x) P = pair G P + pair H P := by
  have he : original (fun x => G x + H x) P = fun z => original G P z + original H P z := by
    funext z
    simp [original,add_mul]
  rw [pair,pair,pair,he,integral_add (original_integrable hg hp)
    (original_integrable hh hp),add_div]

theorem pair_sub_right (hg : Poly G) (hh : Poly H) (hp : Poly P) :
    pair G (fun x => P x - H x) = pair G P - pair G H := by
  have he : original G (fun x => P x - H x) = fun z => original G P z - original G H z := by
    funext z
    simp [original,sub_mul,mul_sub]
  rw [pair,pair,pair,he,integral_sub (original_integrable hg hp)
    (original_integrable hg hh),sub_div]

theorem laws_read (f : (Fin n → ℂ) → ℂ) :
    Localization.bracket n f (Laws.test ∅) = NearTransversals.reading f := by
  have he : Laws.test (∅ : Finset (Fin n)) = NearTransversals.blockTest := by
    funext z
    simp [Laws.test,NearTransversals.blockTest]
  rw [he,Localization.bracket,Fintype.card_fin]
  rfl

theorem pair_test (F : Fin d → (Fin n → ℂ) → ℂ) :
    pair (fun y : Point d n => ∏ i, F i (blocks y i)) test =
      ∏ i, NearTransversals.reading (F i) := by
  unfold test
  rw [pair_blocks F (fun _ => Laws.test ∅)]
  simp_rw [laws_read]

theorem pair_cut (F : Fin d → (Fin n → ℂ) → ℂ)
    (u : Bundles.Bundle d n) (l : ℕ) (q : Fin d → ℕ) (hu : Bundles.unit u)
    (hf : ∀ i, Poly (F i)) (hd : ∀ i, NearTransversals.OneBlock.Degree
      (NearTransversals.OneBlock.repeatPoint (u i)) (q i) (F i)) :
    pair (fun y : Point d n => ∏ i, F i (blocks y i)) (cut l u) =
      ∏ i, if q i ≤ l then NearTransversals.reading (F i) else 0 := by
  unfold cut
  rw [pair_blocks F (fun i => Sectors.project ∅ l (u i))]
  refine prod_congr rfl fun i _ => ?_
  rw [Sectors.read_degree _ _ (hu i) (hf i) (hd i),laws_read]

theorem decompose (w : Weights d n) (k l : ℕ) (A : Finset (Bundles.Bundle d n)) :
    pair (power w k) test - (∑ u ∈ A, sector w k l u) =
      pair (power w k) (residual l A) := by
  unfold residual sector
  rw [pair_sub_right (power_poly _ _) (Poly.sum A (f := cut l)
    (fun _ _ => cut_poly _ _)) test_poly,pair_sum_right A _ (power_poly _ _)
      (fun _ _ => cut_poly _ _)]

end Multi

end

end ArrayPermanents
