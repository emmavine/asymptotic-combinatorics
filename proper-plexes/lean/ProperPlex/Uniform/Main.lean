module

public import ProperPlex.Uniform.Families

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

variable {η : ℝ}

def Assembly : Prop :=
  ∀ α : ℝ, 0 < α → ∀ m : ℕ, 2 ≤ m → ∀ η : ℝ, 0 < η →
    ∀ L : ℝ, Adequate m α L → ∃ J : ℕ, ∀ (n r : ℕ) [NeZero n],
      Large α m η L n r → J ≤ r → Combine α m η L n r

theorem products (hc : Assembly) : CentralProducts := by
  intro α ha m hm η hη
  obtain ⟨L,hL⟩ := adequate_exists m α
  obtain ⟨J,hJ⟩ := hc α ha m hm η hη L hL
  obtain ⟨N,hN,hn⟩ := large_eventually hL η J
  refine ⟨N,hN,fun n h => ?_⟩
  obtain ⟨hd,hj⟩ := hn n h
  let _ : NeZero n := ⟨hd.scale.n_pos.ne'⟩
  have hw : Combine α m η L n (logLevel n) := hJ n (logLevel n) hd hj
  exact ⟨fun _ hS _ hk => hd.latin ha hL hη hw hS hk,
    fun _ hB _ hk => hd.steiner ha hL hη hw hB hk⟩

end

end ProperPlex.Central
