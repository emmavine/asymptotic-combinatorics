module

/- Adapted from ProperPlex/Covariance/Gram.lean of the library ProperPlex. -/

public import Splitting.Port.Covariance.Angles
public import Splitting.Port.Covariance.Penalty

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

def gram (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (x y : Angles b V) : ℝ :=
  ∑ e ∈ D, ∑ i, p e i * form A p e i x * form A p e i y

def full (A : E → Finset V) (q w : ℕ) (D : Finset E) (p : E → Fin m → ℝ)
    (x y : Angles b V) : ℝ :=
  gram A D p x y + ∑ i, penalty A q w (x i) (y i)

def sizeSq (x : Angles b V) : ℝ := ∑ i, ∑ v, (x i v)^2

def sizeOne (x : Angles b V) : ℝ := ∑ i, ∑ v, |x i v|

theorem gram_symm (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ) (x y : Angles b V) :
    gram A D p x y = gram A D p y x :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem full_symm (A : E → Finset V) (q w : ℕ) (D : Finset E)
    (p : E → Fin m → ℝ) (x y : Angles b V) :
    full A q w D p x y = full A q w D p y x := by
  rw [full,full,gram_symm]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => penalty_symm A q w (x i) (y i))

theorem radians_add (A : E → Finset V) (x y : Angles b V) (e : E) (i : Fin m) :
    radians A (x + y) e i = radians A x e i + radians A y e i := by
  by_cases hi : i = b
  · subst i
    simp
  simp only [radians,cell,extend_ne _ hi,Pi.add_apply,cellSum,sum_add_distrib,mul_add]

theorem radians_scale (A : E → Finset V) (c : ℝ) (x : Angles b V) (e : E) (i : Fin m) :
    radians A (c • x) e i = c * radians A x e i := by
  by_cases hi : i = b
  · subst i
    simp
  simp only [radians,cell,extend_ne _ hi,Pi.smul_apply,smul_eq_mul,cellSum,← mul_sum]
  ring

theorem form_add (A : E → Finset V) (p : E → Fin m → ℝ) (e : E) (i : Fin m)
    (x y : Angles b V) :
    form A p e i (x + y) = form A p e i x + form A p e i y := by
  simp only [form,centered,mean,radians_add,mul_add,sum_add_distrib]
  ring

theorem form_scale (A : E → Finset V) (p : E → Fin m → ℝ) (e : E) (i : Fin m)
    (c : ℝ) (x : Angles b V) :
    form A p e i (c • x) = c * form A p e i x := by
  simp only [form,centered,mean,radians_scale,mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem gram_add (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ) (x y z : Angles b V) :
    gram A D p (x+y) z = gram A D p x z + gram A D p y z := by
  simp only [gram,form_add,mul_add,add_mul,sum_add_distrib]

theorem gram_scale (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (c : ℝ) (x z : Angles b V) :
    gram A D p (c • x) z = c * gram A D p x z := by
  simp only [gram,form_scale,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem full_add (A : E → Finset V) (q w : ℕ) (D : Finset E)
    (p : E → Fin m → ℝ) (x y z : Angles b V) :
    full A q w D p (x+y) z = full A q w D p x z + full A q w D p y z := by
  simp only [full,gram_add,penalty,Pi.add_apply,add_mul,sum_add_distrib]
  ring

theorem full_scale (A : E → Finset V) (q w : ℕ) (D : Finset E) (p : E → Fin m → ℝ)
    (c : ℝ) (x z : Angles b V) :
    full A q w D p (c • x) z = c * full A q w D p x z := by
  simp only [full,gram_scale,penalty,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,mul_assoc]

end

end ProperPlex.Covariance
