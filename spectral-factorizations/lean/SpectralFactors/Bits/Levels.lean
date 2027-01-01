module

public import SpectralFactors.Rows.Build
public import SpectralFactors.Gap.Maximum

@[expose] public section

/-! The two classes of a binary labeling and the induced subgraphs. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows

namespace Bits

variable {V I : Type} [Fintype V] {A S T : Finset V} {x y : V} {b : V → Bool}
variable {G H : Edges V} {e : Finset V} {P : FinProd} {B k a : ℕ} {η : ℝ} {p : V → ℝ}

def level (b : V → Bool) (v : Bool) : Finset V := univ.filter fun x => b x = v

def apart (G : Edges V) (b : V → Bool) := cut G (level b true)

def same (G : Edges V) (b : V → Bool) := G \ apart G b

def Balanced (A : Finset V) (k : ℕ) (b : V → Bool) := (effective A b).card = k

@[simp] lemma mem_level {v : Bool} : x ∈ level b v ↔ b x = v := by
  simp [level]

lemma complement (b : V → Bool) (v : Bool) : univ \ level b v = level b (!v) := by
  ext x
  cases v <;> cases hx : b x <;> simp [hx]

lemma levels_disjoint (b : V → Bool) : Disjoint (level b true) (level b false) :=
  disjoint_left.mpr fun _ h h' => (show true ≠ false by decide) ((mem_level.mp h).symm.trans (mem_level.mp h'))

lemma levels_union (b : V → Bool) : level b true ∪ level b false = univ := by
  ext x
  cases hx : b x <;> simp [hx]

lemma level_split (S : Finset V) (b : V → Bool) :
    (S ∩ level b true).card + (S ∩ level b false).card = S.card := by
  rw [← card_union_of_disjoint ((levels_disjoint b).mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left,levels_union,inter_univ]

lemma sample_sel (R : Survey P I A B k p η) (i : I) (v : Bool) (S : Finset V)
    (ω : P.Outcome) :
    (R.sample i v).sel S ω = S ∩ level (fun x => R.bit i x ω) v := by
  ext x
  simp [Sample.mem_sel,Survey.sample]

lemma twice_induced (G : Edges V) (S T : Finset V) :
    induced (induced G S) T = induced G (S ∩ T) := by
  ext e
  simp only [mem_induced,subset_inter_iff]
  tauto

lemma apart_sub (G : Edges V) (b : V → Bool) : apart G b ⊆ G := cut_sub _ _

lemma same_sub (G : Edges V) (b : V → Bool) : same G b ⊆ G := sdiff_subset

lemma partition (G : Edges V) (b : V → Bool) : same G b ∪ apart G b = G :=
  sdiff_union_of_subset (apart_sub G b)

lemma degree (G : Edges V) (b : V → Bool) (x : V) :
    deg (same G b) x + deg (apart G b) x = deg G x := deg_sdiff (apart_sub G b) x

end Bits

end

end SpectralFactors
