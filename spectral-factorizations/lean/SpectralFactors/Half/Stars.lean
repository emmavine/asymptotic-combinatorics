module

public import SpectralFactors.Half.Counts

@[expose] public section

/-! Degrees of edges with opposite bits and the size of one class. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse Scale Bits

namespace Half

variable {V I : Type} [Fintype V] [Fintype I] {A S : Finset V} {R d k : ℕ}
variable {x y : V} {P : FinProd} {G H : Edges V} {e : Finset V} {b : V → Bool}

def Split (G : Edges V) (b : V → Bool) (R d : ℕ) :=
  ∀ x, |(deg (apart G b) x : ℝ) - (deg G x : ℝ)/2| ≤ Scale.error R*d

def Many (S : Finset V) (b : V → Bool) (R : ℕ) :=
  |((S ∩ level b true).card : ℝ) - (S.card : ℝ)/2| ≤ Scale.error R*Fintype.card V

def EvenSize (G : Edges V) (b : V → Bool) (R : ℕ) :=
  small R ≤ G.card → |((apart G b).card : ℝ) - (G.card : ℝ)/2| ≤ Scale.error R*G.card

variable (z : Large R d)
include z

lemma relax : precision R ≤ Scale.error R := z.decrease (by decide)

theorem stars (T : Code P (tile R) (plain fair (V:=V)) (slack R))
    (hg : Simple G) (hd : ∀ x, deg G x ≤ d) :
    Guard P d 4 (fun ω => Split G (fun x => T.word x ω) R d) := by
  apply (Prepared.stars z T hg hd (diff_bound z G) (diff_symm G)).imp
  intro ω h x
  have hh := h x
  rw [sum_star_apart hg,neighbors_half hg (fun y => T.word y ω)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (relax z) (Nat.cast_nonneg _))

theorem many (T : Code P (tile R) (plain fair (V:=V)) (slack R))
    (hn : d ≤ Fintype.card V) (S : Finset V) :
    Guard P d 1 (fun ω => Many S (fun x => T.word x ω) R) := by
  have hh (x : V) (_ : x ∈ S) (a : Bool) : 0 ≤ yesWeight x a ∧ yesWeight x a ≤ weight R := by
    cases a
    · exact ⟨le_rfl,z.weight_pos.le⟩
    · exact ⟨zero_le_one,z.weight_one⟩
  apply (Prepared.vertex z T S yesWeight (Nat.cast_le.mpr (card_le_univ _))
    (Nat.cast_le.mpr hn) hh).imp
  intro ω h
  simp_rw [yes_count,yes_mean] at h
  rw [sum_const,nsmul_eq_mul,mul_one_div] at h
  exact h.trans (mul_le_mul_of_nonneg_right (relax z) (Nat.cast_nonneg _))

end Half

end

end SpectralFactors
