module

/- Adapted from ProperPlex/GridBox/Base.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Main
public import ProperPlex.Window.Base

/-! # Finite boxes modulo the grid gauges -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {m n r M ρ : ℕ} [NeZero M] {α h t : ℝ} {k : Fin m → ℕ} {b : Fin m}
    {A : E → Finset V} {p : E → Fin m → ℝ} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {D G : Finset E} {a z : Domain b V M}

/-- A point is counted once even if it has several gauge representatives. -/
def box (Γ : Gauges A ok) (b : Fin m) (M : ℕ) [NeZero M] (h : ℝ) :
    Finset (Domain b V M) := by
  classical
  exact univ.filter fun a => ∃ g, GridGauge Γ g ∧ ∀ i v, |angles (a - g) i v| ≤ h

theorem mem_box : a ∈ box Γ b M h ↔
    ∃ g, GridGauge Γ g ∧ ∀ i v, |angles (a - g) i v| ≤ h := by
  classical
  simp [box]

/-- The nonnegative weight used throughout the finite Fourier estimates. -/
def gridWeight (A : E → Finset V) (k : Fin m → ℕ) (p : E → Fin m → ℝ)
    (a : Domain b V M) : ℝ := ‖integrand A k p (angles a)‖

/-- Total weight of the box of radius h in turns. -/
def boxMass (A : E → Finset V) (k : Fin m → ℕ) (p : E → Fin m → ℝ)
    (Γ : Gauges A ok) (b : Fin m) (M : ℕ) [NeZero M] (h : ℝ) : ℝ :=
  ∑ a ∈ box Γ b M h, gridWeight A k p a

theorem gridWeight_nonneg (A : E → Finset V) (k : Fin m → ℕ) (p : E → Fin m → ℝ)
    (a : Domain b V M) : 0 ≤ gridWeight A k p a := norm_nonneg _

theorem gridWeight_zero (A : E → Finset V) (k : Fin m → ℕ) (ht : ∀ e, ∑ i, p e i = 1)
    (b : Fin m) (M : ℕ) [NeZero M] : gridWeight A k p (0 : Domain b V M) = 1 := by
  rw [gridWeight, angles_zero, integrand_zero _ _ ht b, norm_one]

theorem gridWeight_gauge (hg : GridGauge Γ z) (hk : ∀ i, ok (k i)) (p : E → Fin m → ℝ)
    (a : Domain b V M) : gridWeight A k p (a + z) = gridWeight A k p a :=
  congrArg norm (hg.integrand hk p a)

theorem gridWeight_prod [DecidableEq E] (hp : Law A n r ρ α k b D G p) (a : Domain b V M) :
    gridWeight A k p a = ∏ e ∈ D, ‖char (p e) (cell A (angles a) e)‖ := by
  rw [gridWeight, integrand_active hp, norm_mul, norm_prod, wave_norm, mul_one]

theorem mem_box_of_abs (Γ : Gauges A ok) (ha : ∀ i v, |angles a i v| ≤ h) :
    a ∈ box Γ b M h := mem_box.mpr ⟨0, GridGauge.zero Γ, by simpa using ha⟩

theorem zero_mem_box (Γ : Gauges A ok) (b : Fin m) (M : ℕ) [NeZero M] (hh : 0 ≤ h) :
    (0 : Domain b V M) ∈ box Γ b M h := mem_box_of_abs Γ (by simp [hh])

theorem box_mono (Γ : Gauges A ok) (b : Fin m) (M : ℕ) [NeZero M] (hht : h ≤ t) :
    box Γ b M h ⊆ box Γ b M t := by
  intro a ha
  obtain ⟨g, hg, hd⟩ := mem_box.mp ha
  exact mem_box.mpr ⟨g, hg, fun i v => (hd i v).trans hht⟩

theorem one_le_boxMass (A : E → Finset V) (k : Fin m → ℕ) (ht : ∀ e, ∑ i, p e i = 1)
    (Γ : Gauges A ok) (b : Fin m) (M : ℕ) [NeZero M] (hh : 0 ≤ h) :
    1 ≤ boxMass A k p Γ b M h :=
  (gridWeight_zero A k ht b M).symm.le.trans (single_le_sum (f := gridWeight A k p)
    (fun a _ => gridWeight_nonneg _ _ _ a) (zero_mem_box Γ b M hh))

theorem growth_of_scale (hs : Scale n r) : Growth n r :=
  ⟨by exact_mod_cast hs.large, by exact_mod_cast hs.lower⟩

end ProperPlex.Fourier

end
