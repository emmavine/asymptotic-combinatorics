module

/- Adapted from ProperPlex/Covariance/Solve.lean of the library ProperPlex. -/

public import Splitting.Port.Covariance.Positive
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

/-- Evaluation represented by the augmented covariance. -/
def linearForm (A : E → Finset V) (p : E → Fin m → ℝ)
    (e : E) (i : Fin m) : Module.Dual ℝ (Angles b V) where
  toFun := form A p e i
  map_add' := form_add A p e i
  map_smul' := form_scale A p e i

def dualMap (A : E → Finset V) (q w : ℕ) (D : Finset E)
    (p : E → Fin m → ℝ) (x : Angles b V) : Module.Dual ℝ (Angles b V) where
  toFun y := full A q w D p x y
  map_add' y z := by
    rw [full_symm,full_add,full_symm A q w D p y,full_symm A q w D p z]
  map_smul' c y := by
    simp only [RingHom.id_apply,smul_eq_mul]
    rw [full_symm,full_scale,full_symm]

def bilinear (b : Fin m) (A : E → Finset V) (q w : ℕ) (D : Finset E)
    (p : E → Fin m → ℝ) : LinearMap.BilinForm ℝ (Angles b V) where
  toFun := dualMap A q w D p
  map_add' x y := by
    ext z
    exact full_add _ _ _ _ _ _ _ _
  map_smul' c x := by
    ext z
    exact full_scale _ _ _ _ _ _ _ _

theorem nondegenerate (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p) :
    (bilinear b A q w (active A X) p).Nondegenerate := by
  constructor
  · intro x hx
    exact definite hg hs hc ha hu hl x (hx x)
  · intro x hx
    exact definite hg hs hc ha hu hl x (hx x)

theorem solve (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G)
    (ha : 0 < α) (hu : α ≤ 1)
    (hl : Law A n r ρ α k b (active A X) G p) (e : E) (i : Fin m) :
    ∃ x : Angles b V, ∀ y, full A q w (active A X) p x y = form A p e i y := by
  let F := bilinear b A q w (active A X) p
  let f : Module.Dual ℝ (Angles b V) := linearForm A p e i
  have hn := nondegenerate hg hs hc ha hu hl
  refine ⟨(F.toDual hn).symm f,?_⟩
  intro y
  exact LinearMap.BilinForm.apply_toDual_symm_apply (B := F) (hB := hn) f y

end

end ProperPlex.Covariance
