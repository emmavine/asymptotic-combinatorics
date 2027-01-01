module

public import SpectralFactors.Half.Functions

@[expose] public section

/-! Interpreting the indicators as degrees and cardinalities. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse Scale Bits

namespace Half

variable {V I : Type} [Fintype V] [Fintype I] {A S : Finset V} {R d k : ℕ}
variable {x y : V} {P : FinProd} {G H : Edges V} {e : Finset V} {b : V → Bool}

lemma diff_eq (hg : Simple G) (he : e ∈ G) (b : V → Bool) :
    value diff b e = if (e ∩ level b true).card = 1 then 1 else 0 := by
  obtain ⟨x,y,h,rfl⟩ := hg.pair he
  rw [(diff_symm G).link_value hg he,inter_link h]
  cases hx : b x <;> cases hy : b y <;> simp [hx,hy,diff]

lemma sum_apart (hg : Simple G) (b : V → Bool) :
    (∑ e ∈ G, value diff b e) = ((apart G b).card : ℝ) := by
  have hh : (∑ e ∈ G, value diff b e) =
      ∑ e ∈ G, if (e ∩ level b true).card = 1 then (1:ℝ) else 0 :=
    sum_congr rfl fun e he => diff_eq hg he b
  rw [hh,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma sum_star_apart (hg : Simple G) (b : V → Bool) (x : V) :
    (∑ e ∈ starAt G x, value diff b e) = (deg (apart G b) x : ℝ) := by
  have he : apart (starAt G x) b = starAt (apart G b) x := by
    ext e
    simp only [apart,mem_cut,mem_star]
    tauto
  rw [sum_apart (hg.sub (star_sub _ _)),he]
  rfl

lemma yes_count (b : V → Bool) (S : Finset V) :
    (∑ x ∈ S, yesWeight x (b x)) = ((S ∩ level b true).card : ℝ) := by
  have hs : S ∩ level b true = S.filter (fun x => b x = true) := by ext; simp
  unfold yesWeight
  rw [hs,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma neighbors_half (hg : Simple G) (b : V → Bool) (x : V) :
    (∑ y ∈ nbr G x, first (plain fair) y (diff x y (b x))) = (deg G x : ℝ)/2 := by
  simp_rw [diff_mean]
  rw [sum_const,card_nbr hg,nsmul_eq_mul,mul_one_div]

end Half

end

end SpectralFactors
