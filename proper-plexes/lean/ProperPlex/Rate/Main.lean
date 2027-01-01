module

public import ProperPlex.Rate.Binary

@[expose] public section

namespace ProperPlex.Rate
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

open Central Colors

/-- Probability before conversion to a loss per cell. -/
def Exponential (α : ℝ) (m : ℕ) (n r : ℕ) [NeZero n] : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {ρ q w : ℕ} {b : Fin m} {A : E → Finset V} {k : Fin m → ℕ} {G : Finset E}
    {X : Finset V} {p : E → Fin m → ℝ} {ok : ℕ → Prop} {Γ : Gauges A ok},
    Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)) →
    Geometry A n ρ q w → Common A n r X G → Law A n r ρ α k b (active A X) G p →
    PartSizes α ρ ok k → Fintype.card V ≤ 3*n → GridGauges Γ b (modulus n) →
    Real.exp (-(400 * (m:ℝ) + 1) * n * r) ≤ mass A k p

theorem ordered_rate
    (hmass : ∀ {α : ℝ} {m : ℕ} {L : ℝ} {n r : ℕ} [NeZero n],
      0 < α → Adequate m α L → Large α m 1 L n r →
      cost L + 100 ≤ (r : ℝ) → Exponential α m n r) : OrderedRate := by
  intro α ha m _
  obtain ⟨L,hL⟩ := adequate_exists m α
  obtain ⟨N,hN,hn⟩ := large_eventually hL 1 ⌈cost L + 100⌉₊
  refine ⟨2 * constant α m,mul_pos (by norm_num) (constant_pos ha m),N,hN,fun n h => ?_⟩
  obtain ⟨hd,hj⟩ := hn n h
  let _ : NeZero n := ⟨hd.scale.n_pos.ne'⟩
  have hw : Exponential α m n (logLevel n) :=
    hmass ha hL hd ((Nat.le_ceil _).trans (by exact_mod_cast hj))
  constructor
  · intro S hS k hk
    obtain ⟨X,G,hc,b,p,hp,_⟩ := latin_laws hS hd.scale ha hk zero_lt_one hd.colors
    have hc' := latin_classes hS hd.scale ha (cutoff_one m)
      (tailOrder_class.trans hd.tails) hc hp
    have hg := latin_geometry hS
    exact ordered ha hd hg hk hc hp (hw hc' hg hc hp hk (by simp)
      (latin_grid_gauges S hd.scale.n_pos b _))
  · intro B hB k hk
    obtain ⟨X,G,hc,b,p,hp,_⟩ := steiner_laws hB hd.scale ha hk zero_lt_one hd.colors
    have hc' := steiner_classes hB hd.scale ha (cutoff_one m)
      (tailOrder_class.trans hd.tails) hc hp
    have hg := steiner_geometry hB hd.nine
    exact ordered ha hd hg hk hc hp (hw hc' hg hc hp hk (by rw [Fintype.card_fin]; omega)
      (steiner_grid_gauges hB hd.scale.n_pos b (three_dvd_modulus n)))

end

end ProperPlex.Rate
