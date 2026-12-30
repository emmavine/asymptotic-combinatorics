module

public import NearTransversals.SingleHistogram
public import NearTransversals.SingleDegree
public import NearTransversals.RowProduct

@[expose] public section

/-! A projected word is read on a single alphabet of active letters. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal

variable {n : ℕ} {u : Point n} {I : Type*} [Fintype I] [DecidableEq I]

def common (a : Point n) (p : Key n) := a (0,p.2)

def word (u : Point n) (K : I → Kind) (v : I → Box n) (z : Plane n) :=
  (∏ t ∈ slots K, remainder u (repeatPoint z) (0,readSlot v t)) *
    overlap u (repeatPoint z) 0 ^ (n-(slots K).card)

def rowPoly (w : Array3 n) (u : Point n) (lam : ℝ) (K : I → Kind) (z : Plane n) :=
  ∑ v : I → Box n, (∏ j, Kind.weight w (scaled u) lam (K j) (v j)) * word u K v z

def mean (w : Array3 n) (a : Point n) (lam : ℝ) (K : I → Kind) :=
  ∑ v : I → Box n, (∏ j, Kind.weight w a lam (K j) (v j)) *
    blockWord n (common a) (Reveal.multiplicity (arity K) (supports K v))

theorem word_poly (u : Point n) (K : I → Kind) (v : I → Box n) : Contour.Poly (word u K v) := by
  unfold word
  refine Contour.Poly.mul ?_ ((restrict_poly (overlap_poly _ _)).pow _)
  apply Contour.Poly.prod
  exact fun _ _ => restrict_poly (remainder_poly _ _)

theorem row_poly (w : Array3 n) (u : Point n) (lam : ℝ) (K : I → Kind) :
    Contour.Poly (rowPoly w u lam K) := by
  unfold rowPoly
  apply Contour.Poly.sum
  exact fun _ _ => (Contour.Poly.const _).mul (word_poly _ _ _)

theorem word_degree (hu : UnitBlocks u) (h : Uniform u) (K : I → Kind) (v : I → Box n) :
    Degree u (slots K).card (word u K v) := by
  intro c z
  rw [word,word,repeat_spin h,hu.turn_overlap,← mul_assoc,← prod_const,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  simp only [remainder,hu.turn_perp,Pi.smul_apply,smul_eq_mul]
  ring

theorem row_degree (hu : UnitBlocks u) (h : Uniform u) (w : Array3 n) (lam : ℝ) (K : I → Kind) :
    Degree u (slots K).card (rowPoly w u lam K) := by
  intro c z
  rw [rowPoly,rowPoly,mul_sum]
  exact sum_congr rfl fun v _ => by rw [word_degree hu h K v c z,mul_left_comm]

theorem read_word (hn : 0 < n) (u : Point n) (K : I → Kind) (v : I → Box n)
    (hp : (slots K).card ≤ n) (hs : Ordinary (arity K) (supports K v)) :
    reading (word u K v) =
      blockWord n (common (scaled u)) (Reveal.multiplicity (arity K) (supports K v)) := by
  have he : word u K v = projectedWord (block (scaled u) 0) (slots K) (readSlot v) := by
    funext z
    have hc := cross_scaled hn u (repeatPoint z) 0
    have ha := axial_scaled hn u (repeatPoint z) 0
    change axial (block (scaled u) 0) z = _ at ha
    change ∀ x, crossLetter (block (scaled u) 0) z x =
      (Real.sqrt n:ℂ) * perp u (repeatPoint z) 0 x at hc
    simp only [word,projectedWord,ha,hc,remainder]
  rw [he,read_projected _ _ _ hp,hist_supports _ _ hs,blockWord,Fintype.prod_unique]
  rfl

end

end NearTransversals.OneBlock
