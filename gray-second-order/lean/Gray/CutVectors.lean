module

public import Gray.CutLabels

/-!
# Sums on the two sides of a cut
-/

@[expose] public section

open RuskeySavage (V)
open Finset
open scoped Classical

noncomputable section

namespace Gray3.Reflection

variable {d : ℕ} {i : Fin d} {L : Type} {A : Fin d → Type}
  (pr : ∀ i, L → A i) (f : V d → L → ℝ)

def weight (σ : V d → L) := ∏ v, f v (σ v)
def sideWeight (i : Fin d) (b : Bool) (s : Half i → L) := ∏ u, f (put b u) (s u)

lemma weight_glue (s t : Half i → L) :
    weight f (glue i s t) = sideWeight f i false s * sideWeight f i true t := by
  unfold weight
  rw [← Equiv.prod_comp (splitCube i), Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  change (∏ u, f (put false u) (glue i s t (put false u))) *
    (∏ u, f (put true u) (glue i s t (put true u))) = _
  simp only [glue_put, Bool.false_eq_true, ite_false, ite_true, sideWeight]

def reflect (i : Fin d) (b : Bool) : V d → L → ℝ :=
  fun v => f (Function.update v i b)

lemma side_reflect (a b : Bool) (s : Half i → L) :
    sideWeight (reflect f i b) i a s = sideWeight f i b s := by
  simp only [sideWeight, reflect, put, Function.update_idem]

variable [Fintype L]

def Z := ∑ σ, if Valid pr σ then weight f σ else 0

def partWeight (i : Fin d) (b : Bool) (r : Half i → A i) (s : Half i → L) :=
  if Internal pr i s ∧ boundary pr i s = r then sideWeight f i b s else 0

def vec (i : Fin d) (b : Bool) (r : Half i → A i) := ∑ s, partWeight pr f i b r s

lemma Z_nonneg (hf : ∀ v a, 0 ≤ f v a) : 0 ≤ Z pr f := by
  apply sum_nonneg
  intro σ _
  split
  · exact prod_nonneg fun _ _ => hf _ _
  · exact le_rfl

lemma vec_reflect (a b : Bool) : vec pr (reflect f i b) i a = vec pr f i b := by
  funext r
  simp only [vec, partWeight, side_reflect]

variable [∀ j, Fintype (A j)]

omit [Fintype L] in
lemma cut_weight (s t : Half i → L) :
    (if Valid pr (glue i s t) then weight f (glue i s t) else 0) =
      ∑ r, partWeight pr f i false r s * partWeight pr f i true r t := by
  rw [sum_eq_single (boundary pr i s), valid_glue, weight_glue]
  · unfold partWeight
    simp only [and_true, eq_comm (a := boundary pr i t)]
    split_ifs <;> first | rfl | simp_all
  · intro r _ hne
    simp [partWeight,Ne.symm hne]
  · simp

theorem scalar (i : Fin d) :
    Z pr f = ∑ r, vec pr f i false r * vec pr f i true r := by
  rw [Z, ← Equiv.sum_comp (splitLabels i L),Fintype.sum_prod_type]
  change (∑ s, ∑ t, if Valid pr (glue i s t) then weight f (glue i s t) else 0) = _
  simp_rw [cut_weight,vec,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Half i → A i)))]
  exact sum_congr rfl fun _ _ => sum_comm

lemma norm (i : Fin d) (b : Bool) :
    Z pr (reflect f i b) = ∑ r, vec pr f i b r ^ 2 := by
  rw [scalar pr _ i,vec_reflect,vec_reflect]
  simp only [sq]

theorem one_cut (i : Fin d) :
    Z pr f ^ 2 ≤ Z pr (reflect f i false) * Z pr (reflect f i true) := by
  rw [norm, norm, scalar pr f i]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem lagrange {ι : Type} [Fintype ι] (a b : ι → ℝ) :
    ∑ r, ∑ s, (a r * b s - a s * b r)^2 =
      2 * ((∑ r, a r ^ 2) * (∑ r, b r ^ 2) - (∑ r, a r * b r)^2) := by
  have he (r s : ι) : (a r * b s - a s * b r)^2 =
      a r ^ 2 * b s ^ 2 + b r ^ 2 * a s ^ 2 - (2 * (a r * b r)) * (a s * b s) := by ring
  simp_rw [he,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  rw [← mul_sum]
  ring

lemma strict_scalar {ι : Type} [Fintype ι] (a b : ι → ℝ) {r s : ι}
    (h : a r * b s ≠ a s * b r) :
    (∑ i, a i * b i)^2 < (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
  have hp : 0 < ∑ i, ∑ j, (a i * b j - a j * b i)^2 := by
    refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_
    exact ⟨r,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _)
      ⟨s,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩⟩
  rw [lagrange] at hp
  linarith

theorem strict_cut {r s : Half i → A i}
    (h : vec pr f i false r * vec pr f i true s ≠ vec pr f i false s * vec pr f i true r) :
    Z pr f ^ 2 < Z pr (reflect f i false) * Z pr (reflect f i true) := by
  rw [norm, norm, scalar pr f i]
  exact strict_scalar _ _ h

end Gray3.Reflection
