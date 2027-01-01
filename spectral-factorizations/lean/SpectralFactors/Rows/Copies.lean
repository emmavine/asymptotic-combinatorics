module

public import SpectralFactors.Rows.Basic

@[expose] public section

/-! A separate independent draw for each row and tile. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack

namespace Rows

variable {V I : Type} [Fintype V] [Fintype I] {A S T : Finset V} {B k : ℕ}
variable {p : V → ℝ} {η : ℝ} {x y : V} {P : FinProd}

/-- Independent copies of a finite experiment. -/
abbrev copies (I : Type) [Fintype I] (P : FinProd) : FinProd where
  ι := I
  Ω _ := P.Outcome
  p _ := P.weight
  p_nonneg _ := P.weight_nonneg
  p_sum _ := P.sum_weight

lemma copy_prob (i : I) (P : FinProd) (q : P.Outcome → Prop) :
    (copies I P).prob (fun ω => q (ω i)) = P.prob q := by
  rw [FinProd.prob_eq_expect,FinProd.prob_eq_expect]
  exact ExpectTools.expect_coord (copies I P) i (fun a => if q a then 1 else 0)

namespace Local

open Slack.Margin

variable {L : Tiles.Layout A B}

abbrev space (I : Type) [Fintype I] (L : Tiles.Layout A B) (h : Margin p η) : FinProd :=
  copies (I × L.tiles) h.law

def read (Q : L.Quota p k) (x : V) (w : V → Option Bool) :=
  answer (pick (Q.bound (L.key x)) w) x

lemma local_read (Q : L.Quota p k) (w : V → Option Bool) (x : V) (i : L.tiles)
    (hx : L.key x = i) : read Q x w = answer (pick (Q.bound i) w) x := by
  subst i
  rfl

def bits (Q : L.Quota p k) (h : Margin p η) (i : I) (x : V)
    (ω : (space I L h).Outcome) : Bool := read Q x (ω (i,L.key x))

lemma local_dep (Q : L.Quota p k) (h : Margin p η) (i : I) (x : V) :
    (space I L h).DependsOn (bits Q h i x) ↑({(i,L.key x)} : Finset (I × L.tiles)) := by
  intro ω ω' he
  unfold bits
  rw [he (i,L.key x) (by simp)]

lemma width (L : Tiles.Layout A B) (i : I) (c : I × L.tiles) :
    (univ.filter (fun x => (i,L.key x) = c)).card ≤ 2*B := by
  refine (card_le_card ?_).trans (L.bounds c.2).2
  intro x hx
  exact L.key_eq.mp (congrArg Prod.snd (mem_filter.mp hx).2)

lemma fiber (Q : L.Quota p k) (h : Margin p η) (i : I)
    (ω : (space I L h).Outcome) (t : L.tiles) :
    ((univ.filter (fun x => bits Q h i x ω = true)).filter (fun x => L.key x = t)) =
      pick (Q.bound t) (ω (i,t)) := by
  ext x
  simp only [mem_filter,mem_univ,true_and]
  by_cases hx : L.key x = t
  · rw [bits,local_read Q _ x t hx,hx]
    simp
  · exact iff_of_false (fun he => hx he.2)
      (fun he => hx (L.key_eq.mpr (pick_sub _ _ he)))

lemma total (Q : L.Quota p k) (h : Margin p η) (i : I)
    (ω : (space I L h).Outcome) :
    (univ.filter (fun x => bits Q h i x ω = true)).card = k := by
  let S := univ.filter (fun x => bits Q h i x ω = true)
  have he (t : L.tiles) : (S.filter (fun x => L.key x = t)).card = Q.value t := by
    unfold S
    rw [fiber]
    exact pick_card _ _
  refine Eq.trans ?_ Q.total
  change S.card = _
  symm
  simp_rw [← he]
  simp [sum_card_fiberwise_eq_card_filter]

end Local

end Rows

end

end SpectralFactors
