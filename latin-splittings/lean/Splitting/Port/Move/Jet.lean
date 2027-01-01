module

/- Adapted from ProperPlex/Move/Jet.lean of the library ProperPlex. -/

public import Splitting.Port.Move.Lifts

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

theorem Rounded.form_close (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (ht : triples A) (hl : Law A n r ρ α k b D G p) (e : E) (i : Fin m) :
    |form A p e i (angles z) - step n * form A p e i x| ≤ 48/(M : ℝ) := by
  have hf := form_max ht hl (by have := h.pos; positivity) hz.close e i
  have hh := form_add A p e i (angles z - step n • x) (step n • x)
  rw [sub_add_cancel,form_scale] at hh
  rw [hh,add_sub_cancel_right]
  exact hf.trans_eq (by ring)

theorem Rounded.jet (hz : Rounded n (U.u e i) z) (h : Fine (n : ℝ) r M)
    (ht : triples A) (hl : Law A n r ρ α k b D G p)
    (ha : a ∈ box Γ b M (width n r)) (f : E) (j : Fin m) :
    Jet (step n) (noise A p a f j) (U.sigma e i f j) (noise A p (z+a) f j) (slack n) := by
  rw [Jet.real,hz.noise_add h ht ha,add_sub_cancel_right]
  exact (hz.form_close h ht hl f j).trans h.rounding

def Border (A : E → Finset V) (k : Fin m → ℕ) (p : E → Fin m → ℝ)
    (Γ : Gauges A ok) (n r : ℕ) (b : Fin m) (M : ℕ) [NeZero M] : Prop :=
  (∑ a ∈ box Γ b M (2*width n r) \ box Γ b M (width n r/2), gridWeight A k p a) ≤
    (1/(n : ℝ)^100) * boxMass A k p Γ b M (width n r)

def Ratio (A : E → Finset V) (k : Fin m → ℕ) (p : E → Fin m → ℝ)
    (Γ : Gauges A ok) (n r : ℕ) (z : Domain b V M) (e : E) (i : Fin m) : Prop :=
  ∀ a ∈ box Γ b M (width n r), ∃ d : ℝ,
    gridWeight A k p (z+a) = gridWeight A k p a * d ∧
    |d - 1 + step n * noise A p a e i| ≤ step n * (radius n r^3/8)

def Rounded.shift (hz : Rounded n (U.u e i) z) (h : Fine (n : ℝ) r M)
    (ht : triples A) (hs : Scale n r) (hl : Law A n r ρ α k b D G p)
    (hr : Ratio A k p Γ n r z e i) :
    Shift (model Γ hs hl U M) (step n) (slack n) (radius n r) (e,i) where
  τ := Equiv.addLeft z
  close j _ ha := hz.jet h ht hl ha j.1 j.2
  ratio a ha := by
    obtain ⟨d,hd,hj⟩ := hr a ha
    refine ⟨d,?_,?_⟩
    · change gridWeight A k p (z+a) / boxMass A k p Γ b M (width n r) =
        gridWeight A k p a / boxMass A k p Γ b M (width n r) * d
      rw [hd]; ring
    · change Jet (step n) 1 (-(noise A p a e i : ℂ)) d (radius n r^3/8)
      rw [← Complex.ofReal_neg,← Complex.ofReal_one,Jet.real,mul_neg,sub_neg_eq_add]
      exact hj
  near j a ha := (noise_small hs ht hl (hz.sum_mem h (Γ := Γ) ha) j.1 j.2).trans h.radius_le

end

end ProperPlex.Central
