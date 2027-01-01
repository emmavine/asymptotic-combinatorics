module

/- Adapted from ProperPlex/Classes/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Build

/-! # Phase classes for Latin squares and Steiner triple systems -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {m n r M : ℕ} [NeZero M] {α K C : ℝ} {k : Fin m → ℕ} {b : Fin m}
    {A : E → Finset V} {p : E → Fin m → ℝ} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {D : Finset E}

namespace Classes

variable (s : Classes A D p Γ n r b M K C) {u v a z : Domain b V M}

theorem center_low (hu : u ∈ s.centers) : action A D p (angles u) ≤ K * n * r :=
  s.low u hu u (s.own u hu)

theorem mem_level_iff (a : Domain b V M) : action A D p (angles a) ≤ K * n * r ↔
    ∃ u ∈ s.centers, a ∈ s.members u := by
  rw [← mem_level, ← s.cover, mem_biUnion]

theorem unique (hu : u ∈ s.centers) (hv : v ∈ s.centers)
    (ha : a ∈ s.members u) (ha' : a ∈ s.members v) : u = v := by
  by_contra hne
  exact disjoint_left.mp (s.disjoint hu hv hne) ha ha'

theorem perturb_zero (hu : u ∈ s.centers) (hz : distSq (angles z) ≤ (r : ℝ) ^ 10) :
    action A D p (angles u) ≤ action A D p (angles (u + z)) ∧
      (action A D p (angles (u + z)) ≤ K * n * r → u + z ∈ s.members u) :=
  s.perturb u hu z 0 (GridGauge.zero Γ) (by simpa using hz)

theorem central {a g : Domain b V M} (hg : GridGauge Γ g)
    (hd : distSq (angles (a - g)) ≤ (r : ℝ) ^ 10)
    (ha : action A D p (angles a) ≤ K * n * r) : a ∈ s.members 0 := by
  simpa using (s.perturb 0 s.zero a g hg hd).2 (by simpa using ha)

include s in
theorem sum_level {R : Type} [AddCommMonoid R] (f : Domain b V M → R) :
    (∑ a ∈ level A D p n r b M K, f a) = ∑ u ∈ s.centers, ∑ a ∈ s.members u, f a := by
  rw [← s.cover, sum_biUnion s.disjoint]

end Classes

variable [NeZero n]

/-- At the working scale all choices are uniform over the Latin squares. -/
def latin_classes {L : Square n} (hL : IsLatin L)
    {X : Finset (Fin 3 × Fin n)} {G : Finset (Fin n × Fin n)} {p : Fin n × Fin n → Fin m → ℝ}
    (hs : Scale n (logLevel n)) (ha : 0 < α) (hK : 1 ≤ K)
    (hr : classOrder α m K ≤ logLevel n) (hc : Common (latin L) n (logLevel n) X G)
    (hp : Law (latin L) n (logLevel n) n α k b (active (latin L) X) G p) :
    Classes (latin L) (active (latin L) X) p (latinGauges L)
      n (logLevel n) b (modulus n) K (classC α m K) :=
  logClasses hs ha hK hr (latin_geometry hL) hc hp (hL.phaseBounds (phase_parameters hs).1)
    (by simp) (latin_grid_gauges L hs.n_pos b _)

/-- The modulus is a multiple of three, so the Steiner gauges are exact. -/
def steiner_classes {B : System n} (hB : IsSteiner B)
    {X : Finset (Fin n)} {G : Finset ↥B} {p : ↥B → Fin m → ℝ}
    (hs : Scale n (logLevel n)) (ha : 0 < α) (hK : 1 ≤ K)
    (hr : classOrder α m K ≤ logLevel n) (hc : Common (steiner B) n (logLevel n) X G)
    (hp : Law (steiner B) n (logLevel n) ((n - 1) / 2) α k b (active (steiner B) X) G p) :
    Classes (steiner B) (active (steiner B) X) p (steinerGauges hB)
      n (logLevel n) b (modulus n) K (classC α m K) :=
  have hn := (phase_parameters hs).1
  logClasses hs ha hK hr (steiner_geometry hB ((by decide : 9 ≤ phaseOrder).trans hn))
    hc hp (hB.phaseBounds hn) (by rw [Fintype.card_fin]; omega)
    (steiner_grid_gauges hB hs.n_pos b (three_dvd_modulus n))

end ProperPlex.Fourier

end
