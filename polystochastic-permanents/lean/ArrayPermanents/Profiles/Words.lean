module

public import ArrayPermanents.Profiles.Masks

@[expose] public section

/-! Evaluation and sector pairing of a product of rows. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged
open NearTransversals (herm)
open NearTransversals.Reveal (width)

namespace Profiles

variable {d n k j p l : ℕ} {w : Weights d n} {u : Bundle d n}

variable {I : Type} [Fintype I] [DecidableEq I]

def component (S : I → Finset (Fin d)) (u : Bundle d n) (v : I → Cell d n)
    (i : Fin d) := Sectors.word n (u i) (positions S i) (fun r => v r i)

def whole (S : I → Finset (Fin d)) (u : Bundle d n) (v : I → Cell d n)
    (z : Point d n) := ∏ i, component S u v i (blocks z i)

def build (S : I → Finset (Fin d)) (b : I → Cell d n → ℂ)
    (u : Bundle d n) (z : Point d n) :=
  ∑ v, (∏ r, b r (v r)) * whole S u v z

theorem whole_poly (S : I → Finset (Fin d)) (u : Bundle d n) (v : I → Cell d n) :
    Poly (whole S u v) :=
  product_poly (component S u v) fun _ => Rows.word_poly _ _ _ _

theorem build_poly (S : I → Finset (Fin d)) (b : I → Cell d n → ℂ) (u : Bundle d n) :
    Poly (build S b u) := by
  unfold build
  apply Poly.sum
  exact fun _ _ => (NearTransversals.Contour.Poly.const _).mul (whole_poly _ _ _)

theorem product_slots (S : I → Finset (Fin d)) (u : Bundle d n)
    (v : I → Cell d n) (z : Point d n) :
    (∏ i, ∏ r ∈ positions S i, cross u z i (v r i)) =
      ∏ r, factors u z (S r) (v r) := by
  simp only [positions,prod_filter]
  rw [prod_comm]
  exact prod_congr rfl fun r _ => by rw [← prod_filter,filter_mem_eq_inter,univ_inter]; rfl

theorem whole_eq (S : I → Finset (Fin d)) (u : Bundle d n)
    (v : I → Cell d n) (z : Point d n) :
    whole S u v z = (∏ r, factors u z (S r) (v r)) *
      ∏ i, parallel u z i ^ (n-(positions S i).card) := by
  simp only [whole,component,Sectors.word,prod_mul_distrib]
  rw [← product_slots]
  rfl

theorem build_eq (S : I → Finset (Fin d)) (b : I → Cell d n → ℂ)
    (u : Bundle d n) (z : Point d n) :
    build S b u z = (∏ r, term (S r) (b r) u z) *
      ∏ i, parallel u z i ^ (n-(positions S i).card) := by
  simp only [build,whole_eq,term,Fintype.prod_sum,prod_mul_distrib,sum_mul,mul_assoc]

theorem whole_cut (hu : unit u) (S : I → Finset (Fin d)) (v : I → Cell d n) (l : ℕ) :
    pair (whole S u v) (cut l u) =
    ∏ i, if (positions S i).card ≤ l then NearTransversals.reading (component S u v i)
      else 0 :=
  pair_cut (component S u v) u l _ hu (fun _ => Rows.word_poly _ _ _ _)
    (fun i => Rows.word_degree _ (hu i) _ _)

theorem build_cut (S : I → Finset (Fin d)) (b : I → Cell d n → ℂ)
    (u : Bundle d n) (l : ℕ) :
    pair (build S b u) (cut l u) =
    ∑ v, (∏ r, b r (v r)) * pair (whole S u v) (cut l u) :=
  pair_sum _ (whole S u) _ (fun _ _ => whole_poly _ _ _) (cut_poly _ _)

end Profiles

end

end ArrayPermanents
