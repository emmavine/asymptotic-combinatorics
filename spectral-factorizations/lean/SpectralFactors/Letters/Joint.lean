module

public import SpectralFactors.Letters.Code

@[expose] public section

/-! Joint events on two distinct rows use independent coordinate sets. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows

namespace Letters

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U : ℝ} {x y : V} {P : FinProd}

variable (R : Survey P I A B k p η) {i j : I}

def bits (R : Survey P I A B k p η) (i j : I) (x : V) (ω : P.Outcome) :=
  (R.bit i x ω,R.bit j x ω)

def cells (R : Survey P I A B k p η) (i j : I) (x : V) : Finset P.ι :=
  {R.key i x, R.key j x}

lemma cells_size (i j : I) (x : V) : (cells R i j x).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

lemma cells_width (i j : I) (c : P.ι) :
    (univ.filter (fun x => c ∈ cells R i j x)).card ≤ 4*B := by
  let T (a : I) := univ.filter (fun x => c ∈ ({R.key a x} : Finset P.ι))
  have hs : univ.filter (fun x => c ∈ cells R i j x) ⊆ T i ∪ T j := by
    intro x hx
    simpa [T,cells] using hx
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (used R i c) (used R j c)).trans (by omega)))

lemma bits_dep (i j : I) (x : V) : P.DependsOn (bits R i j x) (cells R i j x) := by
  intro ω ω' he
  unfold bits
  rw [R.dep i x ω ω' (fun c hc => he c (mem_insert.mpr (.inl (mem_singleton.mp hc)))),
      R.dep j x ω ω' (fun c hc => he c (mem_insert.mpr (.inr hc)))]

lemma one_dep (i : I) (x : V) (b : Bool) :
    P.DependsOn (fun ω => R.bit i x ω = b) ↑({R.key i x} : Finset P.ι) := by
  intro ω ω' he
  dsimp only
  rw [R.dep i x ω ω' he]

lemma two_dep (i : I) (x y : V) (b c : Bool) :
    P.DependsOn (fun ω => R.bit i x ω = b ∧ R.bit i y ω = c)
      ↑({R.key i x,R.key i y} : Finset P.ι) := by
  intro ω ω' he
  apply propext
  apply and_congr
  · exact Iff.of_eq (one_dep R i x b ω ω' (fun a ha =>
      he a (mem_insert.mpr (.inl (mem_singleton.mp ha)))))
  · exact Iff.of_eq (one_dep R i y c ω ω' (fun a ha =>
      he a (mem_insert.mpr (.inr ha))))

lemma separate (hij : i ≠ j) (x y : V) : R.key i x ≠ R.key j y :=
  fun he => hij (R.line i j x y he)

lemma joint_one (hij : i ≠ j) (x : V) (a : Bool × Bool) :
    P.prob (fun ω => bits R i j x ω = a) =
      P.prob (fun ω => R.bit i x ω = a.1) * P.prob (fun ω => R.bit j x ω = a.2) := by
  rw [← P.prob_independent (one_dep R i x a.1) (one_dep R j x a.2)
    (by simpa using separate R hij x x)]
  congr 1
  funext ω
  exact propext Prod.ext_iff

lemma joint_two (hij : i ≠ j) (x y : V) (a b : Bool × Bool) :
    P.prob (fun ω => bits R i j x ω = a ∧ bits R i j y ω = b) =
      P.prob (fun ω => R.bit i x ω = a.1 ∧ R.bit i y ω = b.1) *
      P.prob (fun ω => R.bit j x ω = a.2 ∧ R.bit j y ω = b.2) := by
  rw [← P.prob_independent (two_dep R i x y a.1 b.1) (two_dep R j x y a.2 b.2)
    (by simp [separate R hij,separate R hij.symm])]
  congr 1
  funext ω
  simp only [bits,Prod.ext_iff]
  apply propext
  tauto

end Letters

end

end SpectralFactors
