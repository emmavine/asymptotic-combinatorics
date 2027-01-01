module

/- Adapted from ProperPlex/Central/Control.lean of the library ProperPlex. -/

public import Splitting.Port.Central.Base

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

structure Majorizes (m : ℕ) (α L : ℝ) : Prop where
  colors : m ≤ L
  entry : 48 * pointC α ≤ L
  row : 16 * m * totalC m α ≤ L

theorem cubic_bound (hl : Law A n r ρ α k b D G p) (j : E × Fin m) :
    |cubic D p j| ≤ 1 := by
  rw [cubic]
  split
  · rw [abs_div,abs_neg,abs_of_nonneg (hl.nonneg _ _)]
    norm_num
    linarith only [hl.le_one j.1 j.2]
  · norm_num

theorem dim_bound (hg : Geometry A n ρ q w) (hm : (m : ℝ) ≤ L) :
    (Fintype.card (E × Fin m) : ℝ) ≤ L * (n : ℝ)^2 := by
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_comm]
  exact mul_le_mul hm (by exact_mod_cast hg.size_hi) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hm)

theorem controlled (Γ : Gauges A ok) (hs : Scale n r)
    (hg : Geometry A n ρ q w) (hc : Common A n r X G) (hV : Fintype.card V ≤ 3*n)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p)
    (U : Directions b A q w (active A X) p) (M : ℕ) [NeZero M] (hL : Majorizes m α L) :
    Controlled (model Γ hs hl U M) n r L := by
  refine ⟨dim_bound hg hL.colors,?_,cubic_bound hl,?_,?_,?_⟩
  · intro j a ha
    exact noise_small hs hg.three hl (in_double (growth_of_scale hs).width_pos.le ha) j.1 j.2
  · intro s t
    exact (U.entry hg hs hc ha hu hl s.1 s.2 t.1 t.2).trans
      (div_le_div_of_nonneg_right hL.entry (Nat.cast_nonneg _))
  · intro s
    rw [Fintype.sum_prod_type]
    exact (U.row hg hs hc hV ha hu hl s.1 s.2).trans hL.row
  · intro s t
    exact U.symmetric s.1 s.2 t.1 t.2

def cubicPhase (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (x : Domain b V M) := ∑ e ∈ D, ∑ i, -(p e i) / 6 * noise A p x e i ^ 3

def mixedPhase (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (a x : Domain b V M) :=
  ∑ e ∈ D, ∑ i, -(p e i) * noise A p a e i / 2 * noise A p x e i ^ 2

theorem cubic_phase (Γ : Gauges A ok) (hs : Scale n r) (hl : Law A n r ρ α k b D G p)
    (U : Directions b A q w D p) (x : Domain b V M) :
    (model Γ hs hl U M).F x = cubicPhase A D p x := by
  rw [Box.F,Fintype.sum_prod_type,cubicPhase]
  change ∑ e, ∑ i, cubic D p (e,i) * noise A p x e i ^ 3 = _
  rw [← sum_subset (subset_univ D)]
  · exact sum_congr rfl fun e he => by simp [cubic,he]
  · exact fun e _ he => by simp [cubic,he]

theorem mixed_phase (Γ : Gauges A ok) (hs : Scale n r) (hl : Law A n r ρ α k b D G p)
    (U : Directions b A q w D p) (a x : Domain b V M) :
    (model Γ hs hl U M).quad (tilt A D p a) x = mixedPhase A D p a x := by
  rw [Box.quad,Fintype.sum_prod_type,mixedPhase]
  change ∑ e, ∑ i, tilt A D p a (e,i) * noise A p x e i ^ 2 = _
  rw [← sum_subset (subset_univ D)]
  · exact sum_congr rfl fun e he => by simp [tilt,he]
  · exact fun e _ he => by simp [tilt,he]

end

end ProperPlex.Central
