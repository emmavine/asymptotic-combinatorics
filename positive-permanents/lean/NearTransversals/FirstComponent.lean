module

public import NearTransversals.NewComponent
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Splitting off the component of a distinguished position in a labeled word. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {L : Type*} [DecidableEq L] {j : ℕ}

abbrev RowList (L : Type*) (j : ℕ) := Fin j → Finset L

def addRow (i : Fin (j+1)) (S : Finset L) (A : RowList L j) : RowList L (j+1) :=
  Fin.insertNth (α := fun _ => Finset L) i S A

def headRow (S : Finset L) (A : RowList L j) : RowList L (j+1) := addRow 0 S A

@[simp] theorem addRow_same (i : Fin (j+1)) (S : Finset L) (A : RowList L j) :
    addRow i S A i = S := Fin.insertNth_apply_same _ _ _

@[simp] theorem addRow_other (i : Fin (j+1)) (S : Finset L) (A : RowList L j) (t : Fin j) :
    addRow i S A (i.succAbove t) = A t := Fin.insertNth_apply_succAbove _ _ _ _

theorem freq_addRow (i : Fin (j+1)) (S : Finset L) (A : RowList L j) (T : Finset L) :
    freq (addRow i S A) T = (if S = T then 1 else 0) + freq A T := by
  simp only [freq,group,card_filter]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [addRow_same,addRow_other]

theorem freq_head (S : Finset L) (A : RowList L j) (T : Finset L) :
    freq (headRow S A) T = (if S = T then 1 else 0) + freq A T := freq_addRow _ _ _ _

theorem extends_diagonal {S : Finset L} (hs : S.card = 1) (A : RowList L j) :
    ExtendsBy A (headRow S A) S := by
  intro T
  simp [freq_head,needed,hs]

theorem extends_pair {S : Finset L} (hs : S.card = 3) (i : Fin (j+1)) (A : RowList L j) :
    ExtendsBy A (headRow S (addRow i S A)) S := by
  intro T
  by_cases he : S = T
  · subst T; simp [freq_head,freq_addRow,needed,hs,← add_assoc]
  · simp [freq_head,freq_addRow,he]

variable [Fintype L]

theorem head_value (S : Finset L) (A : RowList L j) :
    principalValue (headRow S A) =
      (if S.card = 1 ∧ Avoid S A then 2 * principalValue A else 0) +
      ∑ i, if S.card = 3 ∧ A i = S then principalValue (headRow S A) else 0 := by
  by_cases h1 : S.card = 1
  · have he := (extends_diagonal h1 A).value (Or.inl h1)
    simp [he,h1]
  rw [if_neg (fun h => h1 h.1),zero_add]
  by_cases hp : PureRows (headRow S A)
  · have hs : ValidSize S := by simpa [headRow] using hp.size 0
    have h3 := hs.resolve_left h1
    have hh := hp.freq_eq 0
    have he : headRow S A 0 = S := addRow_same _ _ _
    rw [he,freq_head,if_pos rfl,needed,if_neg h1] at hh
    have hc : freq A S = 1 := by omega
    simp only [h3,true_and,← sum_filter,sum_const]
    change _ = (freq A S) • _
    rw [hc,one_smul]
  · simp [principalValue,hp]

theorem pair_value {S : Finset L} (hs : S.card = 3) (i : Fin (j+1)) (A : RowList L j) :
    principalValue (headRow S (addRow i S A)) =
      if Avoid S A then -principalValue A else 0 := by
  simpa [hs] using (extends_pair hs i A).value (Or.inr hs)

end

end NearTransversals.Reveal
