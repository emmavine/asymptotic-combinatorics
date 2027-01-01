module

/- Adapted from ProperPlex/Fourier/Gauge.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Congruence
public import Splitting.Port.Fourier.Grid

/-! # Invariance under real and grid gauges -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Transfer

variable {V E : Type} [Fintype V] [Fintype E] {m M : ℕ} [NeZero M] {b : Fin m}
    {A : E → Finset V} {ok : ℕ → Prop} {Γ : Gauges A ok} {k : Fin m → ℕ}
    {θ γ : Angles b V} {a d : Domain b V M}

theorem cell_gauge (hg : ∀ i, Γ.mem (γ i)) (e : E) (i : Fin m) :
    Turns (cell A γ e i) 0 := by
  by_cases hi : i = b
  · subst i
    rw [cell_b]
  · rw [cell, extend_ne _ hi]
    exact Γ.cell (hg _) e

theorem linear_gauge (hg : ∀ i, Γ.mem (γ i)) (hk : ∀ i, ok (k i)) :
    Turns (linear k γ) 0 := by
  have h : Turns (linear k γ) (∑ _i : Free b, (0 : ℝ)) :=
    Turns.sum (fun i _ => Γ.total (hg i) (k i.val) (hk _))
  simpa only [sum_const_zero] using h

theorem integrand_gauge (hg : ∀ i, Γ.mem (γ i)) (hk : ∀ i, ok (k i))
    (p : E → Fin m → ℝ) (θ : Angles b V) :
    integrand A k p (θ + γ) = integrand A k p θ := by
  have hcell (e : E) (i : Fin m) : Turns (cell A (θ + γ) e i) (cell A θ e i) := by
    rw [cell_add]
    simpa only [add_zero] using (Turns.refl (cell A θ e i)).add (cell_gauge hg e i)
  have ht : Turns (linear k (θ + γ)) (linear k θ) := by
    rw [linear_add]
    simpa only [add_zero] using (Turns.refl (linear k θ)).add (linear_gauge hg hk)
  unfold integrand
  rw [ht.neg.wave_eq, prod_congr rfl fun e _ => char_congr (p e) (hcell e)]

/-- A grid gauge admits a real gauge representative on each free colour. -/
def GridGauge (Γ : Gauges A ok) (a : Domain b V M) : Prop :=
  ∃ γ : Angles b V, (∀ i, Γ.mem (γ i)) ∧ Congruent (angles a) γ

namespace GridGauge

@[simp] theorem zero (Γ : Gauges A ok) : GridGauge Γ (0 : Domain b V M) :=
  ⟨0, fun _ => Γ.zero, by rw [angles_zero]⟩

theorem add (h : GridGauge Γ a) (g : GridGauge Γ d) : GridGauge Γ (a + d) := by
  obtain ⟨γ, hg, ha⟩ := h
  obtain ⟨δ, hd, hd'⟩ := g
  exact ⟨γ + δ, fun i => Γ.add (hg i) (hd i), (angles_add a d).trans (ha.add hd')⟩

theorem sub (h : GridGauge Γ a) (g : GridGauge Γ d) : GridGauge Γ (a - d) := by
  obtain ⟨γ, hg, ha⟩ := h
  obtain ⟨δ, hd, hd'⟩ := g
  exact ⟨γ - δ, fun i => Γ.sub (hg i) (hd i), (angles_sub a d).trans (ha.sub hd')⟩

theorem neg (h : GridGauge Γ a) : GridGauge Γ (-a) := by
  simpa using (zero Γ).sub h

theorem cell (h : GridGauge Γ a) (e : E) (i : Fin m) : Turns (cell A (angles a) e i) 0 := by
  obtain ⟨γ, hg, ha⟩ := h
  exact (ha.cell A e i).trans (cell_gauge hg e i)

theorem integrand (h : GridGauge Γ a) (hk : ∀ i, ok (k i)) (p : E → Fin m → ℝ)
    (d : Domain b V M) : integrand A k p (angles (d + a)) = integrand A k p (angles d) := by
  obtain ⟨γ, hg, ha⟩ := h
  exact (((angles_add d a).trans ((Congruent.refl _).add ha)).integrand A k p).trans
    (integrand_gauge hg hk p (angles d))

end GridGauge
end ProperPlex.Fourier
end
