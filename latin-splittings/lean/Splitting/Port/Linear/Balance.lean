module

/- Adapted from ProperPlex/Linear/Balance.lean of the library ProperPlex. -/

public import ProperPlex.Taylor.Product
public import Splitting.Port.Ratios.Positive

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Γ : Gauges A ok}
  {U : Directions b A q w D p} {M : ℕ} [NeZero M] {L : ℝ} {a z : Domain b V M}
  {e : E} {i j : Fin m}

variable {K : ℝ}

variable {f : E} {N R P : ℝ} {h : Fine (n : ℝ) r M}

variable {T : ℝ} {w₁ w₂ : E → ℝ}

open Transfer

variable {g : Domain b V M}

/-- Local arguments in turns, before centering by p. -/
def branch (A : E → Finset V) (a : Domain b V M) (y : Angles b V) (e : E) (i : Fin m) :=
  center (cell A (angles a) e i) + cell A y e i

@[simp] theorem branch_b (A : E → Finset V) (a : Domain b V M) (y : Angles b V) (e : E) :
    branch A a y e b = 0 := by simp [branch,center]

@[simp] theorem branch_free (A : E → Finset V) (a : Domain b V M)
    (y : Angles b V) (e : E) (i : Free b) :
    branch A a y e i.val = (Selection.residual A (angles a i) + cellSum A (y i)) e := by
  simp [branch,Selection.residual]

theorem branch_congr (A : E → Finset V) (a : Domain b V M) (y : Angles b V)
    (e : E) (i : Fin m) : Turns (cell A (angles a + y) e i) (branch A a y e i) := by
  rw [cell_add,branch]
  exact (turns_center _).add (Turns.refl _)

def imbalance (A : E → Finset V) (k : Fin m → ℕ) (D : Finset E)
    (p : E → Fin m → ℝ) (a : Domain b V M) (y : Angles b V) :=
  (∑ e ∈ D, Covariance.mean (p e) (branch A a y e)) - linear k (angles a + y)

theorem imbalance_free (hl : Law A n r ρ α k b D G p) (a : Domain b V M) (y : Angles b V) :
    imbalance A k D p a y =
      ∑ i : Free b, ((∑ e, p e i * (Selection.residual A (angles a i) + cellSum A (y i)) e) -
        k i * ∑ v, (angles a + y) i v) := by
  have he (e) : Covariance.mean (p e) (branch A a y e) =
      ∑ i : Free b, p e i * (Selection.residual A (angles a i) + cellSum A (y i)) e := by
    rw [Covariance.mean,Fintype.sum_eq_add_sum_subtype_ne _ b]
    simp only [branch_b,mul_zero,zero_add,branch_free]
  have hx (e) (_ : e ∈ (univ : Finset E)) (h : e ∉ D) :
      Covariance.mean (p e) (branch A a y e) = 0 := by
    rw [he]
    exact sum_eq_zero fun i _ => by rw [hl.zero e h i i.property,zero_mul]
  rw [imbalance,sum_subset (subset_univ D) hx,linear,sum_sub_distrib]
  simp_rw [he]
  rw [sum_comm]

theorem Low.imbalance_small (h : Low A D r a) (hl : Law A n r ρ α k b D G p)
    (y : Angles b V) :
    turnDist (imbalance A k D p a y) ≤ m/(n : ℝ)^10 := by
  rw [imbalance_free hl]
  apply (turnDist_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => 1/(n : ℝ)^10) ?_).trans
  · rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Covariance.free_card b) (by positivity)
  intro i _
  exact (h.fit hl i).shift (hl.stars i) (y i)

end

end ProperPlex.Central
