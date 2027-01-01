module

/- Adapted from ProperPlex/Covariance/Directions.lean of the library ProperPlex. -/

public import Splitting.Port.Covariance.Solve

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

def project (A : E → Finset V) (q w : ℕ) (x : Angles b V) : Angles b V :=
  fun i => penaltyMap A q w (x i)

theorem form_project (ht : triples A) (hl : WeightLaw A q w) (x : Angles b V)
    (p : E → Fin m → ℝ) (e : E) (i : Fin m) :
    form A p e i (project A q w x) = 0 := by
  have he (j) : radians A (project A q w x) e j = 0 := by
    by_cases hj : j = b
    · subst j
      simp
    rw [radians,cell,extend_ne _ hj,project,penalty_cells ht hl,mul_zero]
  simp [form,centered,mean,he]

theorem gram_project (ht : triples A) (hl : WeightLaw A q w) (x y : Angles b V)
    (p : E → Fin m → ℝ) (D : Finset E) :
    gram A D p x (project A q w y) = 0 := by
  simp [gram,form_project ht hl]

theorem full_project (ht : triples A) (hl : WeightLaw A q w) (x : Angles b V)
    (p : E → Fin m → ℝ) (D : Finset E) :
    full A q w D p x (project A q w x) = sizeSq (project A q w x) := by
  rw [full,gram_project ht hl,zero_add,sizeSq]
  apply sum_congr rfl
  intro i _
  rw [penalty_symm]
  simp only [project,penalty,pow_two]

theorem projected_zero {e : E} {i : Fin m}
    (ht : triples A) (hl : WeightLaw A q w)
    (hx : ∀ y, full A q w D p x y = form A p e i y) :
    project A q w x = 0 := by
  have he := hx (project A q w x)
  rw [full_project ht hl,form_project ht hl] at he
  funext j v
  exact eq_zero_of_pow_eq_zero
    (le_antisymm ((coord_sq _ j v).trans_eq he) (sq_nonneg _))

theorem full_eq (h : project A q w x = 0) (D : Finset E) (p : E → Fin m → ℝ)
    (y : Angles b V) : full A q w D p x y = gram A D p x y := by
  have hx (i v) : penaltyMap A q w (x i) v = 0 := congrFun (congrFun h i) v
  rw [full, sum_eq_zero, add_zero]
  intro i _
  rw [penalty_symm]
  simp [penalty,hx]

/-- Simultaneous solution for every evaluation functional. -/
structure Directions (b : Fin m) (A : E → Finset V) (q w : ℕ)
    (D : Finset E) (p : E → Fin m → ℝ) where
  u : E → Fin m → Angles b V
  represents : ∀ e i y, gram A D p (u e i) y = form A p e i y
  extended : ∀ e i y, full A q w D p (u e i) y = form A p e i y

theorem exists_directions (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p) :
    Nonempty (Directions b A q w (active A X) p) := by
  choose u h using solve hg hs hc ha hu hl
  refine ⟨u,?_,h⟩
  intro e i y
  rw [← full_eq (projected_zero hg.three hg.law (h e i)),h]

namespace Directions

variable (U : Directions b A q w D p)

def sigma (e : E) (i : Fin m) (f : E) (j : Fin m) : ℝ := form A p f j (U.u e i)

theorem symmetric (e : E) (i : Fin m) (f : E) (j : Fin m) :
    U.sigma e i f j = U.sigma f j e i := by
  rw [sigma,sigma,← U.represents,← U.represents,gram_symm]

end Directions

end

end ProperPlex.Covariance
