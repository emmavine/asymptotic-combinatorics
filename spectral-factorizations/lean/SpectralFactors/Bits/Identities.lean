module

public import SpectralFactors.Bits.Cuts

@[expose] public section

/-! Signed class sizes in an exact bisection. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows

namespace Bits

variable {V I : Type} [Fintype V] {A S T : Finset V} {x y : V} {b : V → Bool}
variable {G H : Edges V} {e : Finset V} {P : FinProd} {B k a : ℕ} {η : ℝ} {p : V → ℝ}

lemma effective_split (A : Finset V) (b : V → Bool) :
    effective A b = (A ∩ level b true) ∪ ((univ \ A) ∩ level b false) := by
  ext x
  by_cases hx : x ∈ A <;> cases hb : b x <;> simp [mem_effective,Rows.flip,hx,hb]

lemma effective_size (A : Finset V) (b : V → Bool) :
    (effective A b).card = (A ∩ level b true).card + ((univ \ A) ∩ level b false).card := by
  rw [effective_split,card_union_of_disjoint
    (sdiff_disjoint.symm.mono inter_subset_left inter_subset_left)]

lemma offset (hb : Balanced A k b) (ha : A.card = k+a)
    (hc : (univ \ A).card + a = k) (v : Bool) :
    (A ∩ level b v).card = ((univ \ A) ∩ level b v).card + a := by
  rw [Balanced,effective_size] at hb
  have hh := level_split A b
  have hh' := level_split (univ \ A) b
  cases v <;> omega

lemma uniform_total (A : Finset V) (h : Fintype.card V = 2*k) :
    ∑ x, target A (fun _ => 1/2) x = (k:ℝ) := by
  have hh (x : V) : target A (fun _ => 1/2) x = (1:ℝ)/2 := by
    unfold target
    split <;> norm_num
  simp_rw [hh]
  rw [sum_const,card_univ,h,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma split_sum {Z : Type} [AddCommMonoid Z] (S : Finset V) (b : V → Bool) (g : V → Z) :
    (∑ x ∈ S, g x) = (∑ x ∈ S ∩ level b true, g x) + ∑ x ∈ S ∩ level b false, g x := by
  rw [← sum_union ((levels_disjoint b).mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left,levels_union,inter_univ]

end Bits

end

end SpectralFactors
