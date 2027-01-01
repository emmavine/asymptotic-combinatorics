module

/- Adapted from ProperPlex/Classes/Control.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Compare
public import ProperPlex.Classes.Grouping
public import Splitting.Port.Classes.Rates

/-! # Energy control and equivalence on each free coordinate -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r M ρ q w : ℕ} [NeZero M] {α K : ℝ} {k : Fin m → ℕ} {b : Fin m}
    {A : E → Finset V} {p : E → Fin m → ℝ} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {X : Finset V} {G D : Finset E} {S : Finset (Domain b V M)}

theorem component_energy (A : E → Finset V) (D : Finset E) (θ : Angles b V) (i : Free b) :
    restrictedEnergy A D (θ i) ≤ sumEnergy A D θ :=
  single_le_sum (f := fun j => restrictedEnergy A D (θ j))
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)

/-- The missing cells can be charged to one additional unit of n r. -/
theorem level_energy (hs : Scale n r) (ha : 0 < α) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    {a : Domain b V M} (h : a ∈ level A (active A X) p n r b M K) (i : Free b) :
    energy A (angles a i) ≤ classRate α K * n * r := by
  have hx : (X.card : ℝ) ^ 2 ≤ (n : ℝ) * r := by
    have hu : X.card ^ 2 ≤ n := by
      refine (Nat.pow_le_pow_left hc.letters 2).trans ?_
      rw [← pow_mul]
      exact hs.pow_le (by decide)
    exact_mod_cast hu.trans (Nat.le_mul_of_pos_right n hs.r_pos)
  have he := (action_bounds ha hp (angles a)).1.trans (mem_level.mp h)
  have hu : sumEnergy A (active A X) (angles a) ≤ K / α ^ 2 * n * r := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).le.trans he
  refine (energy_comparison hg.three hg.linear X (angles a i)).trans ?_
  refine (add_le_add hx ((component_energy A _ (angles a) i).trans hu)).trans_eq ?_
  unfold classRate
  ring

/-- All information about the level needed after the energy comparison. -/
structure Controlled (A : E → Finset V) (Γ : Gauges A ok) (n r : ℕ)
    (S : Finset (Domain b V M)) (α K : ℝ) : Prop where
  scale : Scale n r
  order : classOrder α m K ≤ r
  large : 1 ≤ K
  log_lo : Real.log n ≤ (r : ℝ)
  log_hi : (r : ℝ) ≤ 5 * Real.log n
  bounds : PhaseBounds phaseC phasec phaseLogC phaseLogOrder n A Γ
  energy_le : ∀ a ∈ S, ∀ i, energy A (angles a i) ≤ classRate α K * n * r

/-- The comparison is made on real representatives, before reduction of the difference. -/
def component (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) (i : Free b)
    (a u : Domain b V M) : Prop :=
  Close phaseC n A Γ (angles a i - angles u i)

def together (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) (a u : Domain b V M) : Prop :=
  ∀ i, component n A Γ i a u

namespace Controlled

variable (h : Controlled A Γ n r S α K)
include h

theorem quadratic {a : Domain b V M} (ha : a ∈ S) (i : Free b) :
    energy A (angles a i) ≤ phasec * (n : ℝ) ^ 2 := by
  linarith only [h.energy_le a ha i, energy_nonneg A (angles a i),
    class_quadratic h.scale h.order]

theorem diff_energy {a u : Domain b V M} (ha : a ∈ S) (hu : u ∈ S) (i : Free b) :
    energy A (angles a i - angles u i) ≤ 4 * (classRate α K * n * r) := by
  linarith only [energy_sub_le A (angles a i) (angles u i),
    h.energy_le a ha i, h.energy_le u hu i]

theorem coordinate (i : Free b) : OnLevel S (component n A Γ i) where
  refl x _ := Close.refl _ _ _ _ _
  symm _ _ hxy := Close.symm hxy
  trans hx hy hz hxy hyz :=
    h.bounds.trans _ _ _ (h.quadratic hx i) (h.quadratic hy i) (h.quadratic hz i) hxy hyz

theorem all_coordinates : OnLevel S (together n A Γ) where
  refl x hx i := (h.coordinate i).refl x hx
  symm hx hy hxy i := (h.coordinate i).symm hx hy (hxy i)
  trans hx hy hz hxy hyz i := (h.coordinate i).trans hx hy hz (hxy i) (hyz i)

end Controlled
end ProperPlex.Fourier
end
