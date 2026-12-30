module

public import NearTransversals.Growth

@[expose] public section

/-! Polynomial functions of finite complex coordinates. -/

namespace NearTransversals.Contour

open Complex Finset
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*}

/-- The algebra of polynomials in the coordinates, defined by its generators. -/
inductive Poly : (Vec ι → ℂ) → Prop
  | const (a : ℂ) : Poly (fun _ => a)
  | coord (i : ι) : Poly (fun z => z i)
  | add {f g} : Poly f → Poly g → Poly (fun z => f z + g z)
  | mul {f g} : Poly f → Poly g → Poly (fun z => f z * g z)

variable {f g : Vec ι → ℂ}

theorem Poly.neg (hf : Poly f) : Poly (fun z => -f z) := by
  simpa using (Poly.const (-1)).mul hf

theorem Poly.sub (hf : Poly f) (hg : Poly g) : Poly (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem Poly.div_const (hf : Poly f) (c : ℂ) : Poly (fun z => f z / c) := by
  simpa [div_eq_mul_inv] using hf.mul (Poly.const c⁻¹)

theorem Poly.pow (hf : Poly f) (n : ℕ) : Poly (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Poly.const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem Poly.sum {κ : Type*} (s : Finset κ) {f : κ → Vec ι → ℂ}
    (h : ∀ i ∈ s, Poly (f i)) : Poly (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.const (ι := ι) 0)
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Poly.prod {κ : Type*} (s : Finset κ) {f : κ → Vec ι → ℂ}
    (h : ∀ i ∈ s, Poly (f i)) : Poly (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.const (ι := ι) 1)
  | @insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def bar (z : Vec ι) : Vec ι := fun i => conj (z i)

@[simp] theorem bar_bar (z : Vec ι) : bar (bar z) = z := by
  funext i
  simp [bar]

/-- Conjugate only the coefficients. -/
def reflected (f : Vec ι → ℂ) (z : Vec ι) : ℂ := conj (f (bar z))

theorem Poly.reflected (hf : Poly f) : Poly (Contour.reflected f) := by
  unfold Contour.reflected
  induction hf with
  | const c => exact Poly.const _
  | coord i => simpa [bar] using (Poly.coord (ι := ι) i)
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul _ _ h k => simp only [map_mul]; exact h.mul k

variable [Fintype ι]

theorem Poly.diff (hf : Poly f) : Differentiable ℂ f := by
  induction hf with
  | const c => exact differentiable_const _
  | coord i => exact differentiable_apply _
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem Poly.comp_tame (hf : Poly f) {W : Domain ι → Vec ι}
    (hw : ∀ i, Tame (fun x => W x i)) : Tame (fun x => f (W x)) := by
  induction hf with
  | const c => exact Tame.const _
  | coord i => exact hw i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem Poly.base_tame (hf : Poly f) : Tame (fun x : Domain ι => f x.2) :=
  hf.comp_tame (W := Prod.snd) Tame.coord

/-- The factor containing the entire complex Gaussian. -/
def kernel (G P : Vec ι → ℂ) (y : Vec ι × Vec ι) : ℂ :=
  G y.1 * reflected P y.2 * exp (-(∑ i, y.1 i * y.2 i))

theorem kernel_diff {G P : Vec ι → ℂ} (hG : Poly G) (hP : Poly P) :
    Differentiable ℂ (kernel G P) := by
  unfold kernel
  have h₁ := hG.diff
  have h₂ := hP.reflected.diff
  fun_prop

def phase (W : Domain ι → Vec ι) (x : Domain ι) : ℂ :=
  -(∑ i, x.2 i * W x i)

theorem phase_tame {W : Domain ι → Vec ι} (hw : ∀ i, Tame (fun x => W x i)) :
    Tame (phase W) :=
  (Tame.sum univ (f := fun i x => x.2 i * W x i)
    fun i _ => (Tame.coord i).mul (hw i)).neg

end

end NearTransversals.Contour
