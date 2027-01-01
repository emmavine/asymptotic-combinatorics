module

public import SpectralFactors.Prepared.Aggregate
public import SpectralFactors.Bits.Identities

@[expose] public section

/-! Independent means for the initial uniform bisection. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse Scale Bits

namespace Half

variable {V I : Type} [Fintype V] [Fintype I] {A S : Finset V} {R d k : ℕ}
variable {x y : V} {P : FinProd} {G H : Edges V} {e : Finset V} {b : V → Bool}

def fair (_ : V) : ℝ := 1/2

def diff (_ _ : V) (a b : Bool) : ℝ := if a ≠ b then 1 else 0

def yesWeight (_ : V) (a : Bool) : ℝ := if a then 1 else 0

lemma diff_symm (G : Edges V) : SymmetricOn G diff := by
  intro x y he a b
  simp [diff,ne_comm]

lemma diff_bound (z : Large R d) (G : Edges V) : Bounded G diff (weight R) := by
  intro x y he a b
  unfold diff
  split
  · exact ⟨le_of_lt zero_lt_one,z.weight_one⟩
  · exact ⟨le_rfl,z.weight_pos.le⟩

lemma fair_margin (z : Large R d) : Margin (fair (V:=V)) (slack R) := by
  have hh : slack R ≤ 1/2 := by linarith only [z.slack_le,z.unit_le]
  exact ⟨z.tiny_pos _,by linarith,fun x => ⟨hh,by unfold fair; linarith⟩⟩

lemma yes_mean (x : V) : first (plain fair) x (yesWeight x) = 1/2 := by
  simp [first,plain,fair,yesWeight,Fintype.sum_bool]

lemma diff_mean (x y : V) (a : Bool) : first (plain fair) y (diff x y a) = 1/2 := by
  cases a <;> norm_num [first,plain,fair,diff,Fintype.sum_bool]

lemma pair_mean (x y : V) : second (plain fair) x y (diff x y) = 1/2 := by
  norm_num [second,plain,fair,first,diff,Fintype.sum_bool]

lemma targets (G : Edges V) (S : Finset V) :
    Heavy.Targets G S (plain fair) diff (1/2) (1/2) :=
  ⟨fun x y _ => ⟨(pair_mean x y).ge,(pair_mean x y).le⟩,
    fun x _ y _ _ a => ⟨(diff_mean x y a).ge,(diff_mean x y a).le⟩⟩

end Half

end

end SpectralFactors
