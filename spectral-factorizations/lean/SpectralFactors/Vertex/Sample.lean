module

public import SpectralFactors.Tests.Blocks
public import SpectralFactors.Seed.Criterion

@[expose] public section

/-! Vertex selections controlled by products of independent variables. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

variable {P : FinProd} {r : ℝ}

/-- Several points can use a common coordinate, with arbitrary dependence inside the block. -/
structure Sample (P : FinProd) (V : Type) where
  key : V → P.ι
  hit : V → P.Outcome → Prop
  dep : ∀ x, P.DependsOn (hit x) ↑({key x} : Finset P.ι)

namespace Sample

variable {V : Type} (R : Sample P V) {S T U A : Finset V} {x y : V}

def sel (U : Finset V) (ω : P.Outcome) : Finset V :=
  U.filter fun x => R.hit x ω

def density (x : V) : ℝ := P.prob (R.hit x)

def mass (S : Finset V) : ℝ := ∑ x ∈ S, R.density x

def bag (S : Finset V) (i : P.ι) := S.filter fun x => R.key x = i

def uses (S : Finset V) := S.image R.key

@[simp] lemma mem_sel {ω : P.Outcome} : x ∈ R.sel U ω ↔ x ∈ U ∧ R.hit x ω :=
  mem_filter

@[simp] lemma mem_bag {i : P.ι} : x ∈ R.bag S i ↔ x ∈ S ∧ R.key x = i :=
  mem_filter

lemma bag_sub (S : Finset V) (i : P.ι) : R.bag S i ⊆ S := filter_subset _ _

lemma bag_mono (h : S ⊆ T) (i : P.ι) : R.bag S i ⊆ R.bag T i := filter_subset_filter _ h

lemma sel_sub (S : Finset V) (ω : P.Outcome) : R.sel S ω ⊆ S := filter_subset _ _

lemma sel_inter (h : S ⊆ U) (ω : P.Outcome) : S ∩ R.sel U ω = R.sel S ω := by
  ext x
  simp only [mem_inter,mem_sel]
  grind

lemma uses_card (S : Finset V) : (R.uses S).card ≤ S.card := card_image_le

lemma spread (S : Finset V) : (∑ i, ((R.bag S i).card : ℝ)) = S.card := by
  simp [bag,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]

lemma mean (S : Finset V) :
    P.expect (fun ω => ((R.sel S ω).card : ℝ)) = R.mass S :=
  Blocks.mean P S R.hit

lemma interval {p q : ℝ} (h : ∀ x ∈ S, p ≤ R.density x ∧ R.density x ≤ q) :
    p * S.card ≤ R.mass S ∧ R.mass S ≤ q * S.card := by
  have hl := sum_le_sum (s:=S) (fun x hx => (h x hx).1)
  have hu := sum_le_sum (s:=S) (fun x hx => (h x hx).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hl hu
  exact ⟨hl,hu⟩

lemma sel_dep (S : Finset V) : P.DependsOn (R.sel S) (R.uses S) := by
  intro ω η he
  ext x
  simp only [mem_sel]
  exact and_congr_right fun hx => iff_of_eq (R.dep x ω η (fun i hi => by
    have hh := mem_singleton.mp hi
    subst i
    exact he _ (mem_image.mpr ⟨x,hx,rfl⟩)))

lemma count_diff (S : Finset V) :
    P.BoundedDiff (fun ω => ((R.sel S ω).card : ℝ)) (fun i => (R.bag S i).card) := by
  have he (i) : Blocks.freq S (fun x => ({R.key x} : Finset P.ι)) i = (R.bag S i).card :=
    by simp [Blocks.freq,bag,eq_comm]
  have hb := Blocks.count (P:=P) S (fun x => {R.key x}) R.hit (fun x _ => R.dep x)
  rw [funext he] at hb
  exact hb

lemma count_cert {B t u : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, ((R.bag S i).card : ℝ) ≤ B)
    (hu : 0 < u) (ht : 1 ≤ t) (hpay : 2*r*(R.uses S).card ≤ t)
    (hvar : 2*t*(B*S.card) ≤ u^2) :
    Cert P r (fun i => if i ∈ R.uses S then exp (-t) else 0)
      (fun ω => |((R.sel S ω).card : ℝ) - R.mass S| ≤ u) := by
  have hv := Average.squares (fun i => Nat.cast_nonneg _) hb hB (R.spread S).le
  have hd : P.DependsOn (fun ω => ((R.sel S ω).card : ℝ)) (R.uses S) :=
    fun ω η h => congrArg (fun u : Finset V => (u.card : ℝ)) (R.sel_dep S ω η h)
  simpa only [R.mean] using Cert.bounded hd (R.count_diff S) hu ht hpay
    ((mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 2*t)).trans hvar)

lemma both (h : R.key x ≠ R.key y) :
    P.prob (fun ω => R.hit x ω ∧ R.hit y ω) = R.density x * R.density y :=
  P.prob_independent (R.dep x) (R.dep y) (by simpa using h)

end Sample

end

end SpectralFactors
