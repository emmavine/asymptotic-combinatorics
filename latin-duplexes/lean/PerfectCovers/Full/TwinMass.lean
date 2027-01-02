module

public import NearTransversals.TableWeights

@[expose] public section

/-! A distinguished triple may be revealed first. Each duplicate then costs at most one atom. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {w : Array3 n}

def tri (v : I → Box n) (i : I) := tagged univ (v i)

def paired (v : I → Box n) := ∀ i, Twin (tri v) i

def past (σ : Ranking I) (i : I) (v : I → Box n) := (before σ i).image v

def fee (s : Finset (Box n)) (x : Box n) : ℝ := if x ∈ s then (n:ℝ)^2 else 1

theorem fee_pos (s : Finset (Box n)) (x : Box n) : 0 ≤ fee s x := by
  unfold fee
  split <;> positivity

theorem past_update (σ : Ranking I) {i j : I} (h : σ j ≤ σ i)
    (v : I → Box n) (x : Box n) : past σ j (update v i x) = past σ j v := by
  apply image_congr
  intro t ht
  have hn : t ≠ i := fun e => (lt_of_lt_of_le (mem_before.mp ht) h).ne (congrArg σ e)
  exact update_of_ne hn x v

variable {B : ℝ} {g : Box n → ℝ} {r : I}

def tilt (r : I) (B : ℝ) (g : Box n → ℝ) (i : I) (x : Box n) :=
  if i = r then g x / B else (1:ℝ)

def ticket (w : Array3 n) (σ : Ranking I) (r : I) (B : ℝ) (g : Box n → ℝ) (i : I)
    (v : I → Box n) : ℝ :=
  probability w (v i) * fee (past σ i v) (v i) * tilt r B g i (v i)

theorem ranking_first (r : I) : ∃ σ : Ranking I, before σ r = ∅ := by
  let e := Fintype.equivFin I
  let z : Fin (Fintype.card I) := ⟨0,Fintype.card_pos_iff.mpr ⟨r⟩⟩
  let σ := e.trans (Equiv.swap (e r) z)
  have he : σ r = z := Equiv.swap_apply_left _ _
  refine ⟨σ,eq_empty_of_forall_notMem ?_⟩
  intro i hi
  rw [mem_before,he] at hi
  exact Nat.not_lt_zero (σ i).val hi

def probWord (w : Array3 n) (v : I → Box n) : ℝ := ∏ i, probability w (v i)

theorem probWord_nonneg (hw : Polystochastic w) (v : I → Box n) :
    0 ≤ probWord w v := prod_nonneg fun _ _ => hw.prob_nonneg _

end Full

end

end PerfectCovers
