module

public import SpectralFactors.Pairs.Letters

@[expose] public section

/-! Lower bounds for the pair tests with and without a frozen center. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}

lemma meet_first (x y : V) (a : Letter) :
    first (dual f.p) y (meet x y a) = dual f.p y (opp a) := by
  simp [first,meet,mul_ite]

lemma meet_second (x y : V) :
    2*tiny R 5 ≤ second (dual f.p) x y (meet x y) ∧
    second (dual f.p) x y (meet x y) ≤ 1 := by
  simp only [second,f.meet_first]
  constructor
  · let t : Letter := (true,true)
    apply (f.two_dual x y t (opp t)).trans
    exact single_le_sum (f:=fun a => dual f.p x a * dual f.p y (opp a))
      (fun a _ => mul_nonneg (f.dual_pos x a).le (f.dual_pos y _).le) (mem_univ t)
  · have hh (a : Letter) (_ : a ∈ univ) :
        dual f.p x a*dual f.p y (opp a) ≤ dual f.p x a :=
      mul_le_of_le_one_right (f.dual_pos x a).le (f.dual_high y _)
    apply (sum_le_sum hh).trans
    simp [Fintype.sum_prod_type,dual,Fintype.sum_bool]
    exact le_of_eq (by ring)

lemma meet_targets (H : Edges V) (S : Finset V) :
    Heavy.Targets H S (dual f.p) meet (2*tiny R 5) 1 := by
  refine ⟨fun x y _ => f.meet_second x y,?_⟩
  intro x hx y he hy a
  rw [f.meet_first]
  exact ⟨(f.two_dual x y a (opp a)).trans
    (mul_le_of_le_one_left (f.dual_pos y _).le (f.dual_high x a)),f.dual_high y _⟩

lemma match_second (x y : V) (t : Letter) :
    second (dual f.p) x y (matchBoth t x y) = dual f.p x t * dual f.p y t := by
  have hh (a : Letter) :
      first (dual f.p) y (matchBoth t x y a) = if a = t then dual f.p y t else 0 := by
    by_cases h : a = t <;> simp [first,matchBoth,h,mul_ite]
  simp only [second,hh,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]

lemma match_low (hh : Simple H) (he : e ∈ H) (t : Letter) :
    2*tiny R 5 ≤ ideal (dual f.p) (matchBoth t) e := by
  apply ideal_bound hh _ he
  intro x y _
  rw [f.match_second]
  exact f.two_dual _ _ _ _

end Zero.Frame

end

end SpectralFactors
