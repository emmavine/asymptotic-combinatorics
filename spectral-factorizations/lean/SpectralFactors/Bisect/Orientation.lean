module

public import SpectralFactors.Bisect.Skeleton
public import SpectralFactors.Bisect.Pairing

@[expose] public section

/-! Independent orientations of pairs as a sample of the two-copy graph. -/

namespace SpectralFactors.Bisect

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double

namespace Pairing

variable {V : Type} [Fintype V] {U : Finset V} {P : Pairing V}

def coins (V : Type) : Rates (Finset V) where
  p _ := 1/2
  pos _ := by norm_num
  le _ := by norm_num

def side (P : Pairing V) (U : Finset V) (ω : Finset V → Bool) : Finset V :=
  U.filter fun x => ω (P.key x) = P.bit x

@[simp] lemma mem_side {x : V} {ω : Finset V → Bool} :
    x ∈ P.side U ω ↔ x ∈ U ∧ ω (P.key x) = P.bit x := mem_filter

lemma score_sum (P : Pairing V) (U : Finset V) (ω : Finset V → Bool) (w : V → ℝ) :
    (∑ x ∈ U, P.score ω w x) = (∑ x ∈ P.side U ω, w x) -
      ∑ x ∈ U \ P.side U ω, w x := by
  have he : U.filter (fun x => ¬ω (P.key x) = P.bit x) = U \ P.side U ω := by
    ext x
    simp
    tauto
  unfold score
  rw [sum_ite,he,sum_neg_distrib,sub_eq_add_neg]
  rfl

def label (P : Pairing V) (p : V × Bool) : Bool :=
  if p.2 then !(P.bit p.1) else P.bit p.1

def sample (P : Pairing V) : Sample (coins V).law (V × Bool) where
  key p := P.key p.1
  hit p ω := ω (P.key p.1) = P.label p
  dep p := by
    intro ω η h
    dsimp only
    rw [h _ (mem_singleton_self _)]

lemma fair (P : Pairing V) (p : V × Bool) : P.sample.density p = 1/2 := by
  let i := P.key p.1
  let b := P.label p
  change (coins V).law.prob (fun ω => ω i = b) = 1/2
  rw [FinProd.prob_eq_expect]
  apply (ExpectTools.expect_coord (coins V).law i (fun j => if j = b then 1 else 0)).trans
  change (∑ j : Bool, (if j then (1:ℝ)/2 else 1 - 1/2) *
    (if j = b then (1:ℝ) else 0)) = 1/2
  cases b <;> norm_num [Fintype.sum_bool]

lemma blocks (hv : P.valid U) (i : Finset V) :
    (P.sample.bag (tube U) i).card ≤ 4 := by
  by_cases h : (P.sample.bag (tube U) i).Nonempty
  · have key (p) (hp : p ∈ P.sample.bag (tube U) i) : p.1 ∈ i ∧ i.card ≤ 2 := by
      obtain ⟨hu,he⟩ := P.sample.mem_bag.mp hp
      change P.key p.1 = i at he
      rw [← he]
      exact hv _ (mem_tube.mp hu)
    obtain ⟨p,hp⟩ := h
    have hc := (key p hp).2
    have hs : P.sample.bag (tube U) i ⊆ tube i :=
      fun q hq => mem_tube.mpr (key q hq).1
    exact (card_le_card hs).trans (by rw [tube_card]; omega)
  simp [not_nonempty_iff_eq_empty.mp h]

lemma selected (P : Pairing V) (U : Finset V) (ω : Finset V → Bool) :
    P.sample.sel (tube U) ω = transversal U (P.side U ω) := by
  ext ⟨x,b⟩
  rw [Sample.mem_sel,mem_tube,mem_transversal]
  change x ∈ U ∧ ω (P.key x) = P.label (x,b) ↔ x ∈ U ∧ (x,b) = embed (P.side U ω) x
  by_cases hx : x ∈ U
  · cases b <;> cases hw : ω (P.key x) <;> cases hp : P.bit x <;>
      simp [label,embed,hx,hw,hp]
  simp [hx]

end Pairing

theorem pairStep : PairStep := by
  intro V _ G U Q ε hev hε hc
  have hw (x) (hx : x ∈ U) :
      Q - ε ≤ (deg G x : ℝ) ∧ (deg G x : ℝ) ≤ Q + ε := by
    have h := abs_le.mp (hc x hx)
    constructor <;> linarith
  obtain ⟨P,hv,hω⟩ := Pairing.sorted hev (show Q - ε ≤ Q + ε by linarith) hw
  refine ⟨(Pairing.coins V).law,P.sample,P.side U,Pairing.blocks hv,
    fun x _ => P.fair x,P.selected U,fun _ => filter_subset _ _,?_,?_⟩
  · intro ω
    have hh := (hω ω).1
    rw [P.score_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,
      sub_eq_zero] at hh
    exact_mod_cast hh
  intro ω
  have hh := (hω ω).2
  rw [P.score_sum] at hh
  exact hh.trans (by linarith)
end

end SpectralFactors.Bisect
