module

public import ProperPlex.LatinParity.Statement
import Mathlib.Tactic.Ring

/-! # Counting the exceptional choices of a cut in a cyclic group -/

@[expose] public section

namespace ProperPlex.LatinParity

open Finset

variable {α β γ : Type} [Fintype α] {M n : ℕ} [NeZero n]

/-- Passing to a finer partition preserves an upper bound on fibre sizes. -/
theorem fibre_le [DecidableEq β] [DecidableEq γ] (f : α → β) (g : α → γ)
    (h : ∀ u v, f u = f v → g u = g v)
    (hg : ∀ t, #{u | g u = t} ≤ M) (s : β) : #{u | f u = s} ≤ M := by
  by_cases hs : ∃ v, f v = s
  · obtain ⟨v, hv⟩ := hs
    refine le_trans (card_le_card ?_) (hg (g v))
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, h u v ((mem_filter.mp hu).2.trans hv.symm)⟩
  · have hn := not_exists.mp hs
    simp [hn]

theorem range_hits (f : α → ℕ) (hf : ∀ t, #{u | f u = t} ≤ M) (k : ℕ) :
    (∑ u, if f u < k then 1 else 0) ≤ k * M := by
  have h := sum_le_sum (s := range k) (fun t _ => hf t)
  rw [sum_card_fiberwise_eq_card_filter] at h
  rw [← sum_filter]
  simpa using h

/-- A wrap occurs exactly when subtracting the signed weight leaves
the interval of canonical representatives. -/
def wrap (n x : ℕ) (j : ℤ) : ℕ :=
  if 0 ≤ (x : ℤ) - j ∧ (x : ℤ) - j < n then 0 else 1

theorem wraps_le (f : α → ℕ) (hlt : ∀ u, f u < n)
    (hf : ∀ t, #{u | f u = t} ≤ M) (j : ℤ) :
    (∑ u, wrap n (f u) j) ≤ j.natAbs * M := by
  by_cases hj : 0 ≤ j
  · refine le_trans (sum_le_sum ?_) (range_hits f hf j.natAbs)
    intro u _
    have := hlt u
    unfold wrap
    split_ifs <;> omega
  · let g (u : α) := n - 1 - f u
    have hg : ∀ t, #{u | g u = t} ≤ M := by
      refine fibre_le g f ?_ hf
      intro u v he
      have := hlt u
      have := hlt v
      unfold g at he
      omega
    refine le_trans (sum_le_sum ?_) (range_hits g hg j.natAbs)
    intro u _
    have := hlt u
    unfold wrap g
    split_ifs <;> omega

/-- If there is no wrap, the missing summand is determined as an integer. -/
theorem pair_value (x y : ZMod n) (j : ℤ) (hs : x + y = (j : ZMod n) - 1)
    (h : wrap n x.val j = 0) :
    (x.val : ℤ) + y.val = (n : ℤ) - 1 + j := by
  let a := (n : ℤ) - 1 + j - x.val
  have ha : 0 ≤ a ∧ a < n := by
    unfold wrap at h
    unfold a
    split at h <;> omega
  have hc : (a : ZMod n) = y := by
    unfold a
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
    calc
      _ = ((j : ZMod n) - 1) - x := by ring
      _ = y := by rw [← hs]; ring
  have hy := ZMod.val_intCast (n := n) a
  rw [hc, Int.emod_eq_of_lt ha.1 ha.2] at hy
  unfold a at hy
  omega

theorem exists_half (ho : Odd n) : ∃ h : ZMod n, h + h = 1 := by
  obtain ⟨k, hk⟩ := ho
  have he : 2 * (k : ZMod n) + 1 = 0 := by
    calc
      _ = ((2 * k + 1 : ℕ) : ZMod n) := by push_cast; rfl
      _ = 0 := by rw [← hk, ZMod.natCast_self]
  refine ⟨(k : ZMod n) + 1, ?_⟩
  calc
    _ = (2 * (k : ZMod n) + 1) + 1 := by ring
    _ = 1 := by rw [he, zero_add]

/-- Cut on the type whose chosen letter has label z. -/
def cut (h x y z : ZMod n) : ZMod n := h * (1 - x - y + z)

theorem cut_double {h : ZMod n} (hh : h + h = 1) (x y z : ZMod n) :
    cut h x y z + cut h x y z = 1 - x - y + z := by
  unfold cut
  rw [← add_mul, hh, one_mul]

theorem cut_pair {h : ZMod n} (hh : h + h = 1) (x y z : ZMod n) :
    cut h x y z + cut h x z y = 1 - x := by
  unfold cut
  calc
    _ = (h + h) * (1 - x) := by ring
    _ = 1 - x := by rw [hh, one_mul]

theorem cut_swap (h x y z : ZMod n) : cut h x y z = cut h y x z := by
  unfold cut
  ring

theorem cut_wraps {h : ZMod n} (hh : h + h = 1) (x y w : ZMod n)
    (g : α → ZMod n) (hg : ∀ t, #{u | g u = t} ≤ M) (j : ℤ) :
    (∑ u, wrap n (w - cut h x y (g u)).val j) ≤ j.natAbs * M := by
  refine wraps_le _ (fun _ => ZMod.val_lt _) (fibre_le _ g ?_ hg) j
  intro u v he
  have he' : cut h x y (g u) = cut h x y (g v) :=
    by simpa using ZMod.val_injective n he
  have he'' := congrArg (fun z => z + z) he'
  simp only [cut_double hh] at he''
  exact add_left_cancel he''

end ProperPlex.LatinParity
