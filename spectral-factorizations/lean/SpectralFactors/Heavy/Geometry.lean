module

public import SpectralFactors.Heavy.Count

@[expose] public section

/-! Adding the errors on a partition by stars. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Heavy

variable {V : Type} [Fintype V] {G H : Edges V} {A S : Finset V} {x y : V} {e : Finset V}
variable {D M U l h ε : ℝ}

/-- Upper and lower linear estimates with an additive tolerance. -/
def Range (l h N u w : ℝ) : Prop := l*N-u ≤ w ∧ w ≤ h*N+u

lemma range_sum {X : Type} (S : Finset X) (p : X → ℝ) {v u : ℝ}
    (he : |v - ∑ x ∈ S, p x| ≤ u) (hp : ∀ x ∈ S, l ≤ p x ∧ p x ≤ h) :
    Range l h S.card u v := by
  have hl := sum_le_sum (s:=S) (fun x hx => (hp x hx).1)
  have hu := sum_le_sum (s:=S) (fun x hx => (hp x hx).2)
  rw [sum_const,nsmul_eq_mul] at hl hu
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

lemma range_stars (hg : Simple G) (A : Finset V) (w : V → ℝ)
    (hε : 0 ≤ ε) (hw : ∀ x ∈ A, Range l h (deg (cut G A) x) (ε*deg G x) (w x)) :
    Range l h (∑ x ∈ A, (deg (cut G A) x : ℝ)) (2*ε*G.card) (∑ x ∈ A, w x) := by
  have hl := sum_le_sum (s:=A) (fun x hx => (hw x hx).1)
  have hu := sum_le_sum (s:=A) (fun x hx => (hw x hx).2)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hl
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hu
  have hs := mul_le_mul_of_nonneg_left (high_total hg A) hε
  constructor <;> linarith

lemma total_range (hg : Simple G) (A : Finset V) (w : Finset V → ℝ)
    (hε : 0 ≤ ε) (hl : 0 ≤ l) (hu : l ≤ U) (hh : 0 ≤ h)
    (hw : ∀ e ∈ G, 0 ≤ w e ∧ w e ≤ U)
    (hc : Range l h (light G A).card (ε*G.card) (∑ e ∈ light G A, w e))
    (hs : ∀ x ∈ A, Range l h (deg (cut G A) x) (ε*deg G x)
      (∑ e ∈ starAt (cut G A) x, w e)) :
    Range l h G.card (3*ε*G.card + U*(A.card : ℝ)^2) (∑ e ∈ G, w e) := by
  have hr := range_stars hg A _ hε hs
  have he := split_size hg A
  have ha := high_mass hg w hw (hl.trans hu) A
  have ha' : l*(induced G A).card ≤ U*(A.card : ℝ)^2 :=
    mul_le_mul hu (by exact_mod_cast induced_size hg A) (Nat.cast_nonneg _) (hl.trans hu)
  have hp := mul_nonneg hh (Nat.cast_nonneg (induced G A).card : (0:ℝ) ≤ (induced G A).card)
  rw [split hg A]
  constructor
  · linarith only [ha.1,ha',hc.1,hr.1,congrArg (l * ·) he]
  · linarith only [ha.2,hp,hc.2,hr.2,congrArg (h * ·) he]

end Heavy

end

end SpectralFactors
