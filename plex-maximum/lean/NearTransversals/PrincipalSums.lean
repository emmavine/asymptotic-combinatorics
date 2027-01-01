module

public import NearTransversals.FirstComponent
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Separating a chosen first position and its possible mate in a sum of principal values. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L] {j : ℕ}

def draw (μ : Finset L → ℝ) (A : RowList L j) := ∏ t, μ (A t)

theorem draw_addRow (μ : Finset L → ℝ) (S : Finset L) (i : Fin (j+1)) (A : RowList L j) :
    draw μ (addRow i S A) = μ S * draw μ A := by
  rw [draw,Fin.prod_univ_succAbove _ i]
  simp only [addRow_same,addRow_other,draw]

theorem sum_addRow {M : Type*} [AddCommMonoid M] (i : Fin (j+1)) (f : RowList L (j+1) → M) :
    ∑ A, f A = ∑ S, ∑ A : RowList L j, f (addRow i S A) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Finset L) i) f,Fintype.sum_prod_type]
  rfl

structure Probe (F : ℂ → ℂ) (e : ℂ) : Prop where
  zero : F 0 = 0
  one : F 1 = 1
  twice : ∀ x, F (2*x) = 2*F x
  neg : ∀ x, F (-x) = e * F x

theorem probe_id : Probe id (-1) := by
  constructor <;> simp

theorem probe_abs : Probe (fun z => (‖z‖:ℂ)) 1 := by
  constructor <;> norm_num [norm_mul]

variable {F : ℂ → ℂ} {e : ℂ}

theorem Probe.head (h : Probe F e) (S : Finset L) (A : RowList L j) :
    F (principalValue (headRow S A)) =
      (if S.card = 1 ∧ Avoid S A then 2 * F (principalValue A) else 0) +
      ∑ i, if S.card = 3 ∧ A i = S then F (principalValue (headRow S A)) else 0 := by
  by_cases h1 : S.card = 1
  · have he := (extends_diagonal h1 A).value (Or.inl h1)
    by_cases hd : Avoid S A <;> simp [he,h1,hd,h.zero,h.twice]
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
  · simp [principalValue,hp,h.zero]

def diagWeight (μ : Finset L → ℝ) (S : Finset L) := if S.card = 1 then 2*μ S else 0

def pairWeight (μ : Finset L → ℝ) (S : Finset L) := if S.card = 3 then (μ S)^2 else 0

def fresh (q : Finset L → ℝ) (A : RowList L j) :=
  ∑ S, if Avoid S A then q S else 0

def componentSum (F : ℂ → ℂ) (μ q : Finset L → ℝ) (j : ℕ) :=
  ∑ A : RowList L j, (draw μ A:ℂ) * F (principalValue A) * (fresh q A:ℂ)

def probeSum (F : ℂ → ℂ) (μ : Finset L → ℝ) (j : ℕ) :=
  ∑ A : RowList L j, (draw μ A:ℂ) * F (principalValue A)

theorem component_expand (F : ℂ → ℂ) (μ q : Finset L → ℝ) (j : ℕ) :
    componentSum F μ q j = ∑ S, ∑ A : RowList L j,
      (draw μ A:ℂ) * F (principalValue A) * (if Avoid S A then (q S:ℂ) else 0) := by
  simp only [componentSum,fresh,Complex.ofReal_sum,apply_ite Complex.ofReal,
    Complex.ofReal_zero,mul_sum]
  rw [sum_comm]

theorem diagonal_sum (F : ℂ → ℂ) (μ : Finset L → ℝ) (j : ℕ) :
    ∑ S, ∑ A : RowList L j, ((μ S * draw μ A:ℝ):ℂ) *
      (if S.card = 1 ∧ Avoid S A then 2 * F (principalValue A) else 0) =
      componentSum F μ (diagWeight μ) j := by
  rw [component_expand]
  refine sum_congr rfl fun S _ => sum_congr rfl fun A _ => ?_
  by_cases hs : S.card = 1 <;> by_cases hd : Avoid S A <;>
    simp [hs,hd,diagWeight]
  ring

end

end NearTransversals.Reveal
