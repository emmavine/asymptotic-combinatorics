module

public import SpectralFactors.Core.Basic

@[expose] public section

/-! Room for the blocks on both sides of the initial cut. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Budget Scale Bits

namespace Core

variable {V : Type} [Fintype V] {A S T : Finset V} {R d k a : ℕ}
variable {x y : V} {G H : Edges V} {e : Finset V} {b : V → Bool}

namespace Base

variable [Nonempty V] (f : Base G A R d k a)
include f

lemma order_ge : d ≤ Fintype.card V := by
  let x := Classical.arbitrary V
  exact (f.reg x).symm.le.trans ((card_nbr f.simple x).symm.le.trans (card_le_univ _))

lemma left_nonempty : A.Nonempty := by
  have hh := Fintype.card_pos (α:=V)
  have := f.major
  exact card_pos.mp (by omega)

lemma right_size : d ≤ 2*(univ \ A).card := by
  obtain ⟨x,hx⟩ := f.left_nonempty
  have hs : nbr G x \ A ⊆ univ \ A := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have hh := f.half x
  rw [deg_cut_in f.simple hx] at hh
  exact hh.trans (Nat.mul_le_mul_left 2 (card_le_card hs))

lemma tile_fit : 4*tile R ≤ d := by exact_mod_cast f.scale.tile_fit

lemma left_tile : tile R ≤ A.card := by
  have := f.tile_fit
  have := f.order_ge
  have := f.major
  omega

lemma right_tile : tile R ≤ (univ \ A).card := by
  have := f.tile_fit
  have := f.right_size
  omega

lemma enough : (1000000:ℝ) ≤ d := by
  have hv := f.scale.degree (i:=1) (by decide)
  rw [pow_one] at hv
  exact f.scale.big.trans hv

lemma pay : 17+2*(d:ℝ) ≤ base d ^ 30 := by
  have hh : (d:ℝ)^2 ≤ base d^30 :=
    (pow_le_pow_left₀ (by positivity) (le_base d) _).trans
      (pow_le_pow_right₀ (base_one d) (by decide))
  exact le_trans (by nlinarith only [f.enough]) hh

end Base

end Core

end

end SpectralFactors
