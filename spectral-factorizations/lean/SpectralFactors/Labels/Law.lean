module

public import SpectralFactors.Transfer.Final
public import SpectralFactors.Bonds.Degrees

@[expose] public section

/-! Independent labels on the actual edge set. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer

namespace Labels

variable {V I : Type} [Fintype I] {G H : Edges V} {e f : Finset V} {d : ℕ} {u : ℝ}

/-- A categorical distribution on the labels of each present edge. -/
structure Table (G : Edges V) (I : Type) [Fintype I] where
  nonempty : G.Nonempty
  p : Finset V → I → ℝ
  pos : ∀ e ∈ G, ∀ i, 0 ≤ p e i
  norm : ∀ e ∈ G, ∑ i, p e i = 1

namespace Table

variable (T : Table G I)

abbrev law : FinProd where
  ι := G
  Ω _ := I
  p e := T.p e.val
  p_nonneg e := T.pos e.val e.property
  p_sum e := T.norm e.val e.property

def key (e : Finset V) : G :=
  if h : e ∈ G then ⟨e,h⟩ else ⟨T.nonempty.choose,T.nonempty.choose_spec⟩

lemma key_of (he : e ∈ G) : T.key e = ⟨e,he⟩ := dif_pos he

lemma key_eq (he : e ∈ G) : (T.key e).val = e := by rw [T.key_of he]

lemma key_inj (he : e ∈ G) (hf : f ∈ G) (hh : T.key e = T.key f) : e = f :=
  (T.key_eq he).symm.trans ((congrArg Subtype.val hh).trans (T.key_eq hf))

def label (ω : T.law.Outcome) (e : Finset V) : I := ω (T.key e)

lemma label_dep (e : Finset V) :
    T.law.DependsOn (fun ω => T.label ω e) ↑({T.key e} : Finset G) :=
  fun _ _ he => he (T.key e) (mem_singleton_self _)

lemma prob (he : e ∈ G) (A : I → Prop) :
    T.law.prob (fun ω => A (T.label ω e)) = ∑ i, if A i then T.p e i else 0 := by
  rw [FinProd.prob_eq_expect]
  apply (ExpectTools.expect_coord T.law (T.key e) (fun i => if A i then 1 else 0)).trans
  change (∑ i, T.p (T.key e).val i * (if A i then 1 else 0)) = _
  rw [T.key_eq he]
  simp [mul_ite]

lemma prob_label (he : e ∈ G) (i : I) :
    T.law.prob (fun ω => T.label ω e = i) = T.p e i := by
  rw [T.prob he (fun j => j = i)]
  simp

lemma weight (ω : T.law.Outcome) :
    T.law.weight ω = ∏ e ∈ G, T.p e (T.label ω e) := by
  rw [← prod_attach]
  change (∏ i : G, T.p i.val (ω i)) = ∏ e : G, T.p e.val (T.label ω e.val)
  apply prod_congr rfl
  intro i _
  rw [label,T.key_of i.property]

lemma label_pos {ω : T.law.Outcome} (hω : 0 < T.law.weight ω) (he : e ∈ G) :
    0 < T.p e (T.label ω e) := by
  refine lt_of_le_of_ne (T.pos e he _) ?_
  intro hn
  rw [T.weight,prod_eq_zero he hn.symm] at hω
  exact lt_irrefl _ hω

end Table

end Labels

end

end SpectralFactors
