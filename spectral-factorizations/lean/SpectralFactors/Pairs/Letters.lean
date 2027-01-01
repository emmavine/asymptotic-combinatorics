module

public import SpectralFactors.Drift.Lines

@[expose] public section

/-! Testing pairs of distinct ordinary rows. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}

abbrev Letter := Bool × Bool

def opp (a : Letter) := (!a.1,!a.2)
def meet (_ _ : V) (a b : Letter) : ℝ := if b = opp a then 1 else 0
def matchBoth (t : Letter) (_ _ : V) (a b : Letter) : ℝ :=
  if a = t ∧ b = t then 1 else 0

lemma opp_opp (a : Letter) : opp (opp a) = a := by simp [opp]

lemma opp_iff {a b : Letter} : b = opp a ↔ a = opp b := by
  constructor <;> intro he <;> rw [he,opp_opp]

lemma opp_bits {a b : Letter} : b = opp a ↔ a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  have hh (u v : Bool) : v = (!u) ↔ u ≠ v := by cases u <;> cases v <;> decide
  simp only [Prod.ext_iff,opp,hh]

lemma meet_symm (H : Edges V) : SymmetricOn H meet := by
  intro x y _ a b
  simp only [meet]
  by_cases h : b = opp a
  · rw [if_pos h,if_pos (opp_iff.mp h)]
  · rw [if_neg h,if_neg (opp_iff.not.mp h)]

lemma binary (z : Large R d) (c : Prop) [Decidable c] :
    0 ≤ (if c then (1:ℝ) else 0) ∧ (if c then (1:ℝ) else 0) ≤ weight R := by
  split
  · exact ⟨zero_le_one,z.weight_one⟩
  · exact ⟨le_rfl,z.weight_pos.le⟩

lemma meet_bound (z : Large R d) (H : Edges V) : Bounded H meet (weight R) :=
  fun _ _ _ a b => binary z (b = opp a)

lemma match_symm (H : Edges V) (t : Letter) : SymmetricOn H (matchBoth t) := by
  intro x y _ a b
  simp only [matchBoth,and_comm]

lemma match_bound (z : Large R d) (H : Edges V) (t : Letter) :
    Bounded H (matchBoth t) (weight R) :=
  fun _ _ _ a b => binary z (a = t ∧ b = t)

lemma dual_low (x : V) (a : Letter) : Scale.unit R^2/16 ≤ dual f.p x a := by
  have hp := f.scale.unit_pos
  have hh := mul_le_mul (f.interior x a.1) (f.interior x a.2) (by positivity)
    (f.side_pos x a.1).le
  unfold dual
  exact le_trans (le_of_eq (by ring)) hh

lemma dual_high (x : V) (a : Letter) : dual f.p x a ≤ 1 :=
  mul_le_one₀ (f.side_le x a.1) (f.side_pos x a.2).le (f.side_le x a.2)

lemma dual_pos (x : V) (a : Letter) : 0 < dual f.p x a :=
  mul_pos (f.side_pos x a.1) (f.side_pos x a.2)

lemma two_dual (x y : V) (a b : Letter) : 2*tiny R 5 ≤ dual f.p x a*dual f.p y b := by
  have hu := f.scale.unit_pos
  have hh := mul_le_mul (f.dual_low x a) (f.dual_low y b) (by positivity) (f.dual_pos x a).le
  apply le_trans _ hh
  have he : Scale.unit R^2/16 * (Scale.unit R^2/16) = tiny R 4/256 := by
    have := f.scale.pos
    unfold Scale.unit tiny
    field_simp
    ring
  rw [he]
  linarith only [f.scale.absorb (c:=512) (i:=4) (j:=5) (by norm_num) (by decide)]

end Zero.Frame

end

end SpectralFactors
