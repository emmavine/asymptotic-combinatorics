module

/- Adapted from ProperPlex/Fourier/Congruence.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Waves

/-! # Characteristic functions and congruences of angles -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset Transfer

theorem Turns.neg {x y : ℝ} (h : Turns x y) : Turns (-x) (-y) := by
  simpa only [zero_sub] using (Turns.refl 0).sub h

theorem Turns.cellSum {V E : Type} {f g : V → ℝ} (h : ∀ v, Turns (f v) (g v))
    (A : E → Finset V) (e : E) : Turns (cellSum A f e) (cellSum A g e) :=
  Turns.sum fun v _ => h v

namespace Fourier

variable {V E : Type} {m : ℕ} {b : Fin m} {θ η ξ φ : Angles b V}

@[refl] theorem Congruent.refl (θ : Angles b V) : Congruent θ θ :=
  fun _ _ => Turns.refl _

@[symm] theorem Congruent.symm (h : Congruent θ η) : Congruent η θ :=
  fun i v => (h i v).symm

theorem Congruent.trans (h : Congruent θ η) (g : Congruent η ξ) : Congruent θ ξ :=
  fun i v => (h i v).trans (g i v)

theorem Congruent.add (h : Congruent θ η) (g : Congruent ξ φ) :
    Congruent (θ + ξ) (η + φ) := fun i v => (h i v).add (g i v)

theorem Congruent.sub (h : Congruent θ η) (g : Congruent ξ φ) :
    Congruent (θ - ξ) (η - φ) := fun i v => (h i v).sub (g i v)

theorem Congruent.neg (h : Congruent θ η) : Congruent (-θ) (-η) :=
  fun i v => (h i v).neg

theorem extend_add (θ η : Angles b V) (i : Fin m) :
    extend (θ + η) i = extend θ i + extend η i := by
  by_cases hi : i = b <;> simp [extend, hi]

theorem extend_sub (θ η : Angles b V) (i : Fin m) :
    extend (θ - η) i = extend θ i - extend η i := by
  by_cases hi : i = b <;> simp [extend, hi]

theorem cell_add (A : E → Finset V) (θ η : Angles b V) (e : E) (i : Fin m) :
    cell A (θ + η) e i = cell A θ e i + cell A η e i := by
  simp only [cell, extend_add, cellSum, Pi.add_apply, sum_add_distrib]

theorem cell_sub (A : E → Finset V) (θ η : Angles b V) (e : E) (i : Fin m) :
    cell A (θ - η) e i = cell A θ e i - cell A η e i := by
  simp only [cell, extend_sub, cellSum, Pi.sub_apply, sum_sub_distrib]

theorem Congruent.extended (h : Congruent θ η) (i : Fin m) (v : V) :
    Turns (extend θ i v) (extend η i v) := by
  by_cases hi : i = b
  · subst i
    rw [extend_b, extend_b]
  · rw [extend_ne _ hi, extend_ne _ hi]
    exact h _ _

theorem Congruent.cell (h : Congruent θ η) (A : E → Finset V) (e : E) (i : Fin m) :
    Turns (cell A θ e i) (cell A η e i) :=
  Turns.cellSum (h.extended i) A e

theorem Congruent.char (h : Congruent θ η) (A : E → Finset V) (e : E) (p : Fin m → ℝ) :
    char p (Fourier.cell A θ e) = char p (Fourier.cell A η e) :=
  char_congr p (h.cell A e)

variable [Fintype V] [Fintype E]

theorem linear_add (k : Fin m → ℕ) (θ η : Angles b V) :
    linear k (θ + η) = linear k θ + linear k η := by
  simp only [linear, Pi.add_apply, sum_add_distrib, mul_add]

theorem linear_sub (k : Fin m → ℕ) (θ η : Angles b V) :
    linear k (θ - η) = linear k θ - linear k η := by
  simp only [linear, Pi.sub_apply, sum_sub_distrib, mul_sub]

theorem Congruent.linear (h : Congruent θ η) (k : Fin m → ℕ) :
    Turns (linear k θ) (linear k η) :=
  Turns.sum fun i _ => (Turns.sum fun v _ => h i v).mul_nat (k i.val)

theorem Congruent.integrand (h : Congruent θ η) (A : E → Finset V) (k : Fin m → ℕ)
    (p : E → Fin m → ℝ) : integrand A k p θ = integrand A k p η := by
  unfold Fourier.integrand
  rw [(h.linear k).neg.wave_eq, prod_congr rfl fun e _ => h.char A e (p e)]

end Fourier
end ProperPlex
end
