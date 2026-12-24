module

public import Gray.CutVectors

/-!
# The local reflection inequality on the cube
-/

@[expose] public section

open RuskeySavage (V flip_apply_self flip_apply_ne flip_flip)
open Finset
open scoped Classical

noncomputable section

namespace Gray3.Reflection

variable {d : ℕ} {i : Fin d} {D : Finset (Fin d)} {L : Type} {A : Fin d → Type}

def flipEquiv (i : Fin d) : V d ≃ V d :=
  ⟨RuskeySavage.flip i, RuskeySavage.flip i, flip_flip _, flip_flip _⟩

def replace (D : Finset (Fin d)) (x v : V d) : V d :=
  fun i => if i ∈ D then x i else v i

variable (f : V d → L → ℝ)

def branch (D : Finset (Fin d)) (x : V d) : V d → L → ℝ :=
  fun v => f (replace D x v)

lemma reflect_branch (hi : i ∉ D) (x : V d) (b : Bool) :
    reflect (branch f D x) i b = branch f (insert i D) (Function.update x i b) := by
  funext v
  apply congrArg f
  funext j
  by_cases h : j = i
  · subst j
    simp [replace,hi]
  · simp [replace,h]

lemma branch_empty (x : V d) : branch f ∅ x = f := by
  funext v
  exact congrArg f (funext fun j => by simp [replace])

lemma branch_univ (x : V d) : branch f univ x = (fun _ => f x) := by
  funext v
  exact congrArg f (funext fun j => by simp [replace])

lemma branch_last (i : Fin d) (x : V d) :
    branch f (univ.erase i) x = fun v => f (Function.update x i (v i)) := by
  funext v
  apply congrArg f
  funext j
  by_cases h : j = i
  · simp [h, replace]
  · simp [replace,h]

variable [Fintype L] (pr : ∀ i, L → A i)

def aggregate (D : Finset (Fin d)) := ∏ x, Z pr (branch f D x)

lemma aggregate_nonneg (hf : ∀ v a, 0 ≤ f v a) (D : Finset (Fin d)) :
    0 ≤ aggregate f pr D := prod_nonneg fun _ _ => Z_nonneg _ _ fun _ _ => hf _ _

lemma aggregate_empty : aggregate f pr ∅ = Z pr f ^ (2^d : ℕ) := by
  simp [aggregate,branch_empty,V]

lemma aggregate_univ : aggregate f pr univ = ∏ x, Z pr (fun _ => f x) := by
  simp only [aggregate,branch_univ]

lemma square_aggregate (D : Finset (Fin d)) (i : Fin d) :
    aggregate f pr D ^ 2 =
      ∏ x, Z pr (branch f D x) * Z pr (branch f D (RuskeySavage.flip i x)) := by
  rw [prod_mul_distrib]
  have h := (flipEquiv i).prod_comp (fun x => Z pr (branch f D x))
  exact (sq _).trans (congrArg (fun r => aggregate f pr D * r) h.symm)

lemma children (hi : i ∉ D) (x : V d) :
    Z pr (branch f (insert i D) x) * Z pr (branch f (insert i D) (RuskeySavage.flip i x)) =
    Z pr (reflect (branch f D x) i false) * Z pr (reflect (branch f D x) i true) := by
  rw [reflect_branch f hi, reflect_branch f hi]
  unfold RuskeySavage.flip
  cases h : x i
  · have hh : Function.update x i false = x := by rw [← h, Function.update_eq_self]
    rw [hh]; rfl
  · have hh : Function.update x i true = x := by rw [← h, Function.update_eq_self]
    rw [hh,mul_comm]; rfl

variable [∀ j, Fintype (A j)]

theorem aggregate_step (hf : ∀ v a, 0 ≤ f v a) (hi : i ∉ D) :
    aggregate f pr D ≤ aggregate f pr (insert i D) := by
  apply (sq_le_sq₀ (aggregate_nonneg _ _ hf _) (aggregate_nonneg _ _ hf _)).mp
  rw [square_aggregate _ _ (insert i D) i, aggregate, ← prod_pow]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun x _ =>
    (one_cut _ _ _).trans_eq (children _ _ hi x).symm

lemma power_le_aggregate (hf : ∀ v a, 0 ≤ f v a) (D : Finset (Fin d)) :
    Z pr f ^ (2^d : ℕ) ≤ aggregate f pr D := by
  induction D using Finset.induction_on with
  | empty => exact (aggregate_empty _ _).ge
  | @insert i D hi ih => exact ih.trans (aggregate_step _ _ hf hi)

theorem power_bound (hf : ∀ v a, 0 ≤ f v a) :
    Z pr f ^ (2^d : ℕ) ≤ ∏ x, Z pr (fun _ => f x) :=
  (power_le_aggregate f pr hf univ).trans_eq (aggregate_univ _ _)

theorem local_bound (hf : ∀ v a, 0 ≤ f v a) :
    Z pr f ≤ ∏ x, Z pr (fun _ => f x) ^ ((2:ℝ)^d)⁻¹ := by
  have hn : (2^d : ℕ) ≠ 0 := by positivity
  have hn' (x : V d) : 0 ≤ Z pr (fun _ => f x) := Z_nonneg _ _ (fun _ => hf x)
  apply (pow_le_pow_iff_left₀ (Z_nonneg _ _ hf)
    (prod_nonneg fun x _ => Real.rpow_nonneg (hn' x) _) hn).mp
  rw [← prod_pow]
  apply (power_bound f pr hf).trans_eq
  exact prod_congr rfl fun x _ => by
    simpa using (Real.rpow_inv_natCast_pow (hn' x) hn).symm

theorem local_reflection (g : V d → (∀ j, A j) → ℝ) (hg : ∀ v a, 0 ≤ g v a) :
    Z (fun j (a : ∀ j, A j) => a j) g ≤
      ∏ x, Z (fun j (a : ∀ j, A j) => a j) (fun _ => g x) ^ ((2:ℝ)^d)⁻¹ :=
  local_bound _ _ hg

lemma aggregate_step_strict (hf : ∀ v a, 0 ≤ f v a) (hi : i ∉ D)
    (hp : 0 < aggregate f pr (insert i D)) (x : V d)
    (ht : Z pr (branch f D x) ^ 2 <
      Z pr (reflect (branch f D x) i false) * Z pr (reflect (branch f D x) i true)) :
    aggregate f pr D < aggregate f pr (insert i D) := by
  by_cases hz : aggregate f pr D = 0
  · exact hz ▸ hp
  apply (sq_lt_sq₀ (aggregate_nonneg _ _ hf _) hp.le).mp
  rw [square_aggregate _ _ (insert i D) i, aggregate, ← prod_pow]
  apply prod_lt_prod₀
  · intro y _
    exact sq_pos_of_ne_zero (fun h => hz (prod_eq_zero (mem_univ y) h))
  · intro y _
    rw [children _ _ hi]
    exact one_cut _ _ _
  · exact ⟨x,mem_univ _,ht.trans_eq (children _ _ hi x).symm⟩

theorem power_strict (hf : ∀ v a, 0 ≤ f v a) (hp : ∀ v, 0 < Z pr (fun _ => f v))
    (i : Fin d) (x : V d)
    (ht : Z pr (branch f (univ.erase i) x) ^ 2 <
      Z pr (reflect (branch f (univ.erase i) x) i false) *
      Z pr (reflect (branch f (univ.erase i) x) i true)) :
    Z pr f ^ (2^d : ℕ) < ∏ v, Z pr (fun _ => f v) := by
  have he : insert i (univ.erase i) = univ := insert_erase (mem_univ i)
  have hh : 0 < aggregate f pr (insert i (univ.erase i)) := by
    rw [he, aggregate_univ]
    exact prod_pos fun v _ => hp v
  have hc := aggregate_step_strict f pr hf (notMem_erase i univ) hh x ht
  rw [he, aggregate_univ] at hc
  exact lt_of_le_of_lt (power_le_aggregate _ _ hf _) hc

end Gray3.Reflection
