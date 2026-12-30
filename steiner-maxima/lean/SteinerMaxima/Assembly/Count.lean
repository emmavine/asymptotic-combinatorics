module

public import SteinerMaxima.Assembly.Skeleton

@[expose] public section

/-! Extraction at zero free slots and summation of the local discrepancies. -/

namespace SteinerMaxima.Assembly

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Directions SteinerMatchings.Sectors
open SteinerMatchings.Localization (bracket)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {S : Finset (Vec (Fin n))} {H : Finset (Fin n)} {w : Laws.Table d n}
  {α ε b ξ B : ℝ} {E : System n}

/-- Use the finite extraction identities, also valid for triples. -/
theorem exact_count (hd : 0 < d) (hn : d ≤ n) (hE : IsDesign d E)
    (hk : d*k+H.card = n) :
    bracket (n-H.card) (Laws.power (Laws.completion d E) k 0) (Laws.test H) =
      (count E H k : ℂ) / (mainTerm d n H.card k : ℂ) := by
  have he : d*k+0+H.card = n := by omega
  have hx := Design.extraction_of he (Design.integrated _ (hd.trans_le hn) H he)
    (Design.counted hd hE H he)
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using hx

/-- Zero-free-slot analogue of SteinerMatchings.Sectors.split_count. -/
theorem readout : Readout := by
  intro j m F a A D l hj hn hF he hout W
  rw [← exact_count (by omega) hn hF he,
    decompose D ⌊a*m⌋₊ (axes A) (Laws.power_poly _ _ _),axes,sum_insert hout]
  rfl

theorem aggregate : Aggregate := by
  intro ι A x r c t f g m C y hy hc hA hx hr hh hu
  have hs : (A.card:ℝ) ≤ 2*m := by exact_mod_cast hA
  have hsum := (norm_sum_le _ _).trans (sum_le_sum hu)
  rw [sum_const,nsmul_eq_mul] at hsum
  have he : x - t * ∑ v ∈ A, g v =
      (r+c) + ∑ v ∈ A, (f v - t*g v) := by
    rw [hx,sum_sub_distrib,← mul_sum]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hsum).trans ?_)
  linarith [mul_le_mul_of_nonneg_right hs hy.le]

end

end SteinerMaxima.Assembly
