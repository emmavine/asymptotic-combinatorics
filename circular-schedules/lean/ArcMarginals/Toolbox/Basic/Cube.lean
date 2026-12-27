module

public import ArcMarginals.Common.Concentration
public import ArcMarginals.Common.EdgeIsoperimetry
public import ArcMarginals.Common.FiniteProbability
public import ArcMarginals.Common.Hypercube
public import ArcMarginals.Common.LocalLemma
public import Mathlib
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.SubGaussian
public import ArcMarginals.Toolbox.Basic.Weights

@[expose] public section

/-!
# The hypercube: regions, directions and edges
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox

open Finset SimpleGraph ArcMarginals

variable {n : ℕ}

/-- `v^i`: flip the coordinate `i`. -/
abbrev fl (i : Fin n) (v : V n) : V n := ArcMarginals.flip i v

/-- The region of index `j`. -/
def region (o : Option (Fin n)) (j : Bool) : Finset (V n) :=
  univ.filter fun v => ∀ s, o = some s → v s = j

/-- Horizontal directions. -/
def hdirs (o : Option (Fin n)) : Finset (Fin n) := univ.filter fun i => o ≠ some i

/-- Size `L = 2^d` of a region. -/
def regSize (o : Option (Fin n)) : ℕ := 2 ^ (hdirs o).card

/-- `t_i(x)`: number of prescribed translates of `{x, x^i}` in the region. -/
def tcount (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i : Fin n) (x : V n) : ℕ :=
  ((hdirs o).filter fun j => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M).card

/-- The pair `{x, x^i}`, free or prescribed, is *good*: `t_i(x) ≤ d/2`. -/
def GoodPair (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i : Fin n) (x : V n) : Prop :=
  i ∈ hdirs o ∧ 2 * tcount M o i x ≤ (hdirs o).card

/-! ## Checks -/

lemma mem_region {o : Option (Fin n)} {j : Bool} {v : V n} :
    v ∈ region o j ↔ ∀ s, o = some s → v s = j := by simp [region]

@[simp] lemma region_none (j : Bool) : region (none : Option (Fin n)) j = univ := by
  ext v; simp [mem_region]

@[simp] lemma mem_region_some {s : Fin n} {j : Bool} {v : V n} :
    v ∈ region (some s) j ↔ v s = j := by simp [mem_region]

@[simp] lemma mem_hdirs {o : Option (Fin n)} {i : Fin n} : i ∈ hdirs o ↔ o ≠ some i := by
  simp [hdirs]

/-- Check: a region `region o j` has `L = regSize o` vertices. -/
theorem card_region (o : Option (Fin n)) (j : Bool) : (region o j).card = regSize o := by
  unfold regSize
  cases o with
  | none =>
    rw [region_none, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp [hdirs]
  | some s =>
    have h1 : (hdirs (some s)).card = n - 1 := by
      have : hdirs (some s) = univ.erase s := by ext i; simp [hdirs, eq_comm]
      rw [this, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
    have h2 : (region (some s) j).card = (region (some s) (!j)).card :=
      card_bij (fun v _ => ArcMarginals.flip s v)
        (fun v hv => by
          rw [mem_region_some] at hv ⊢; rw [flip_apply_self, hv])
        (fun v _ w _ h => by simpa using congrArg (ArcMarginals.flip s) h)
        (fun w hw => ⟨ArcMarginals.flip s w, by
          rw [mem_region_some] at hw ⊢; rw [flip_apply_self, hw]; simp, by simp⟩)
    have h3 : (region (some s) j).card + (region (some s) (!j)).card = 2 ^ n := by
      rw [← card_union_of_disjoint]
      · have : region (some s) j ∪ region (some s) (!j) = univ := by
          ext v; simp only [mem_union, mem_region_some, mem_univ, iff_true]
          cases v s <;> cases j <;> simp
        rw [this, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      · rw [Finset.disjoint_left]
        intro v hv hv'
        rw [mem_region_some] at hv hv'
        rw [hv] at hv'; cases j <;> simp at hv'
    have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; have := s.2; omega
    rw [h1]
    omega

/-- A horizontal direction does not change the region. -/
lemma fl_mem_region {o : Option (Fin n)} {i : Fin n} (hi : i ∈ hdirs o) {j : Bool} {v : V n} :
    fl i v ∈ region o j ↔ v ∈ region o j := by
  rw [mem_region, mem_region]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have : s ≠ i := fun h => (mem_hdirs.1 hi) (h ▸ hs)
  rw [fl, flip_apply_ne this]

/-- `t_i(x) = t_i(x^i)`: "good" depends only on the pair. -/
lemma tcount_fl (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i : Fin n) (x : V n) :
    tcount M o i (fl i x) = tcount M o i x := by
  unfold tcount
  congr 1
  refine filter_congr fun j _ => and_congr_right fun hji => ?_
  have hc : fl j (fl i x) = fl i (fl j x) := by
    funext k
    simp only [fl, ArcMarginals.flip, Function.update_apply]
    by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp_all
  rw [hc]
  simp only [fl, ArcMarginals.flip_flip]
  rw [Sym2.eq_swap]

lemma GoodPair.symm {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {i : Fin n} {x : V n}
    (h : GoodPair M o i x) : GoodPair M o i (fl i x) := ⟨h.1, by rw [tcount_fl]; exact h.2⟩

end Toolbox
