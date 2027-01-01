module

public import SpectralFactors.Allocate.Skeleton
public import SpectralFactors.Bipartite.Matching

@[expose] public section

/-! A large bipartite regular piece in each allocated graph. -/

namespace SpectralFactors.Allocate

open Finset Real
open scoped Classical

noncomputable section

open Double Bisect

variable {V : Type} [Fintype V] {B : Edges V} {U A : Finset V}
    {d : ℕ} {Q h η L : ℝ}

lemma floor_error (b : Rules d L Q h η (1/2)) :
    0 < ⌊Q/4⌋₊ ∧ |(⌊Q/4⌋₊ : ℝ) - Q/4| ≤ 1 := by
  have hh : 1 ≤ Q/4 := by linarith only [b.gap,b.positive]
  refine ⟨Nat.floor_pos.mpr hh,abs_le.mpr ?_⟩
  have h₁ := Nat.floor_le (show 0 ≤ Q/4 by linarith)
  have h₂ := Nat.lt_floor_add_one (Q/4)
  constructor <;> linarith

lemma constant_demand (b : Rules d L Q h η (1/2)) (hsl : 1 + η ≤ h/256)
    (hc : Close B U Q η) (hb : Half B U A h η) (x) (hx : x ∈ U) :
    |((⌊Q/4⌋₊ : ℤ) : ℝ) - 1/2*deg (cut B A) x| ≤ 1/2*(h/128) := by
  have hh := abs_le.mp (floor_error b).2
  have ht := abs_le.mp (hb.degrees x hx)
  have hu := abs_le.mp (hc x hx)
  rw [Int.cast_natCast]
  exact abs_le.mpr (by constructor <;> linarith [b.error])

theorem matching : MatchingStep := by
  intro V _ B U d Q h η L b hsl hs hu hev hc he
  obtain ⟨A,hb⟩ := Bisect.halve b hs hu hev hc he
  let r := ⌊Q/4⌋₊
  let g : V → ℤ := fun _ => r
  have ht : (∑ x ∈ U ∩ A, g x) = ∑ x ∈ U \ A, g x := by
    rw [inter_eq_right.mpr hb.inside]
    unfold g
    rw [sum_const,sum_const,hb.balanced]
  have hs' := hs.sub (cut_sub B A)
  have hu' := hu.sub (cut_sub B A)
  obtain ⟨K,hK,hg⟩ := Flow.prescribed (z:=1/2) (β:=1/2)
    hs' hu' (Reserve.cut_idem B A) hb.expansion (by linarith [b.positive])
    (by norm_num) le_rfl (by norm_num) ht (constant_demand b hsl hc hb)
  have hcut : cut K A = K := filter_true_of_mem (fun _ hx => (mem_cut.mp (hK hx)).2)
  have hreg (x) (hx : x ∈ U) : deg K x = r := by
    have hh : (deg K x : ℤ) = r := hg x hx
    exact_mod_cast hh
  obtain ⟨F,hF,ho⟩ := Bipartite.matching_on (hs'.sub hK) (hu'.sub hK)
    ⟨A,hcut⟩ (floor_error b).1 hreg
  exact ⟨F,hF.trans (hK.trans (cut_sub _ _)),ho⟩
end

end SpectralFactors.Allocate
