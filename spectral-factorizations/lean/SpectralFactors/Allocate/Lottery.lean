module

public import SpectralFactors.Allocate.Skeleton

@[expose] public section

/-! Independent edge decisions with one optional eligible color per edge. -/

namespace SpectralFactors.Allocate

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Bisect Reopen

variable {V : Type} [Fintype V] {R : Edges V} {D : ℕ} {T : Fin D → Finset V}
    {t : ℝ} {e : Finset V}

def eligible (R : Edges V) (T : Fin D → Finset V) (e : Finset V) : Finset (Fin D) :=
  univ.filter fun i => e ∈ induced R (T i)

@[simp] lemma mem_eligible {i : Fin D} :
    i ∈ eligible R T e ↔ e ∈ induced R (T i) := by simp [eligible]

def mass (t : ℝ) (A : Finset (Fin D)) (o : Option (Fin D)) : ℝ :=
  match o with
  | none => 1 - A.card*t
  | some i => if i ∈ A then t else 0

lemma sum_mass (t : ℝ) (A : Finset (Fin D)) : ∑ o, mass t A o = 1 := by
  rw [Fintype.sum_option]
  simp only [mass]
  rw [← sum_filter]
  simp

structure Valid (t : ℝ) (R : Edges V) (T : Fin D → Finset V) : Prop where
  positive : 0 < t
  bound : ∀ e, (eligible R T e).card * t ≤ 1

lemma valid {d s : ℕ} {p a ε Q h δ η L : ℝ}
    {P J : Fin D → Edges V} (r : Setup d D s p a ε t Q h δ η L)
    (hh : Holes R P J T d s a ε p) : Valid t R T := by
  refine ⟨r.thin.pos,?_⟩
  intro e
  by_cases he : e ∈ R
  · have eq : eligible R T e = univ.filter (fun i => e ⊆ T i) := by
      ext i
      simp [he]
    rw [eq,mul_comm]
    exact (mul_le_mul_of_nonneg_left (hh.edge e he) r.thin.pos.le).trans r.admissible
  have eq : eligible R T e = ∅ := by ext; simp [he]
  simp [eq]

namespace Valid

variable (v : Valid t R T)

lemma nonneg (v : Valid t R T) (e : Finset V) (o : Option (Fin D)) :
    0 ≤ mass t (eligible R T e) o := by
  cases o with
  | none => exact sub_nonneg.mpr (v.bound e)
  | some i =>
    simp only [mass]
    split
    · exact v.positive.le
    exact le_rfl

abbrev law (v : Valid t R T) : FinProd where
  ι := Finset V
  Ω _ := Option (Fin D)
  p e := mass t (eligible R T e)
  p_nonneg := v.nonneg
  p_sum e := sum_mass _ _

def sample (v : Valid t R T) (i : Fin D) : Sample v.law (Finset V) where
  key e := e
  hit e ω := ω e = some i
  dep e := by
    intro ω ν h
    dsimp only
    rw [h _ (mem_singleton_self _)]

lemma density (i : Fin D) (he : e ∈ induced R (T i)) : (v.sample i).density e = t := by
  change v.law.prob (fun ω => ω e = some i) = t
  rw [FinProd.prob_eq_expect]
  apply (ExpectTools.expect_coord v.law e (fun j => if j = some i then 1 else 0)).trans
  change (∑ j, mass t (eligible R T e) j * (if j = some i then (1:ℝ) else 0)) = t
  simp [mass,(mem_induced.mp he).1,(mem_induced.mp he).2]

lemma bag (i : Fin D) (e : v.law.ι) :
    ((v.sample i).bag (induced R (T i)) e).card ≤ 1 := by
  have hs : (v.sample i).bag (induced R (T i)) e ⊆ {e} :=
    fun _ h => mem_singleton.mpr ((v.sample i).mem_bag.mp h).2
  exact (card_le_card hs).trans_eq (card_singleton _)

def allocated (v : Valid t R T) (ω : v.law.Outcome) (i : Fin D) : Edges V :=
  (v.sample i).sel (induced R (T i)) ω

lemma sub (ω : v.law.Outcome) (i : Fin D) :
    v.allocated ω i ⊆ induced R (T i) := (v.sample i).sel_sub _ _

lemma exclusive (ω : v.law.Outcome) (i j : Fin D) (hij : i ≠ j) :
    Disjoint (v.allocated ω i) (v.allocated ω j) := by
  apply disjoint_left.mpr
  intro e he hf
  have hi : ω e = some i := ((v.sample i).mem_sel.mp he).2
  have hj : ω e = some j := ((v.sample j).mem_sel.mp hf).2
  exact hij (Option.some.inj (hi.symm.trans hj))

end Valid
end

end SpectralFactors.Allocate
