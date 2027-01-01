module

public import ProperPlex.LatinParity.Level
public import ProperPlex.LatinParity.Selection
import Mathlib.Tactic.Ring

/-! # Reflection of the label distributions and their concentration -/

@[expose] public section

namespace ProperPlex.LatinParity.Data

open Finset

variable {E : Type} [Fintype E] {n K : ℕ} [NeZero n] (d : Data E n K)
variable {i b c : Fin 3} {v w : Fin n}

theorem mult_total (i : Fin 3) : (∑ t, d.mult i t) = n := by
  unfold mult
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem mult_line (hib : i ≠ b) (v : Fin n) (t : ZMod n) :
    (∑ e ∈ line d.p i v, if d.ψ b (d.p b e) = t then 1 else 0) = d.mult b t := by
  rw [sum_project d.p d.hp hib v (fun u => if d.ψ b u = t then 1 else 0), ← sum_filter]
  simp [mult]

/-- Every cell of weight zero matches the reflected labels of its two
other letters. The discrepancy at any label is bounded by the star mass. -/
theorem reflect (h : Triple i b c) (hv : d.Good i v) (t : ZMod n) :
    d.mult b t ≤ d.mult c (-d.ψ i v - t) + 4 * K := by
  apply le_trans _ (Nat.add_le_add_left hv (d.mult c (-d.ψ i v - t)))
  rw [← d.mult_line h.ib v, ← d.mult_line h.ic v]
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum (fun e he => ?_)
  by_cases hb : d.ψ b (d.p b e) = t
  · rw [if_pos hb]
    by_cases hj : d.j e = 0
    · have hsum := d.label h e
      rw [mem_line.mp he, hb, hj, Int.cast_zero] at hsum
      have hc : d.ψ c (d.p c e) = -d.ψ i v - t := by
        calc
          _ = d.ψ i v + t + d.ψ c (d.p c e) - d.ψ i v - t := by ring
          _ = _ := by rw [hsum]; ring
      rw [if_pos hc]
      omega
    · omega
  · rw [if_neg hb]
    exact Nat.zero_le _

/-- Two reflections in good letters of the same type give a translation. -/
theorem shift_bound (h : Triple i b c) (hv : d.Good i v) (hw : d.Good i w) (t : ZMod n) :
    d.mult b t ≤ d.mult b (t + (d.ψ i v - d.ψ i w)) + 2 * (4 * K) := by
  have hv' := d.reflect h hv t
  have hw' := d.reflect h.swap hw (-d.ψ i v - t)
  rw [show -d.ψ i w - (-d.ψ i v - t) = t + (d.ψ i v - d.ψ i w) by ring] at hw'
  omega

/-- One high multiplicity gives a single odd multiplier under which all
good letters in each of the other two types have a common label. -/
theorem collapse_two (a : Fin 3) (x : ZMod n) (hx : n < 4 * K * d.mult a x) :
    ∃ N : ℕ, Odd N ∧ N ≤ 2 * (4 * K) ∧ ∀ i, i ≠ a → ∀ v w,
      d.Good i v → d.Good i w → (N : ZMod n) * d.ψ i v = (N : ZMod n) * d.ψ i w := by
  obtain ⟨N, ho, hs, hkill⟩ :=
    stable_level (d.mult a) (d.mult_total a).le d.wide d.ho x hx
  refine ⟨N, ho, hs, ?_⟩
  intro i hi v w hv hw
  obtain ⟨c, h⟩ := triple_of_ne hi
  have he := hkill _ (d.shift_bound h hv hw)
  rw [mul_sub] at he
  exact sub_eq_zero.mp he

/-- The good letters of all three types have constant scaled labels,
and the three constants sum to zero. -/
theorem constants (a : Fin 3) (x : ZMod n) (hx : n < 4 * K * d.mult a x) :
    ∃ N : ℕ, Odd N ∧ N ≤ 2 * (4 * K) ∧ ∃ C : Fin 3 → ZMod n,
      (∑ i, C i) = 0 ∧ ∀ i v, d.Good i v → (N : ZMod n) * d.ψ i v = C i := by
  obtain ⟨N, ho, hs, hconst⟩ := d.collapse_two a x hx
  obtain ⟨b, c, h⟩ := triple_from a
  let u (i : Fin 3) := Classical.choose (d.good_exists i)
  have hu (i : Fin 3) : d.Good i (u i) := Classical.choose_spec (d.good_exists i)
  let C (i : Fin 3) := (N : ZMod n) * d.ψ i (u i)
  have hz (v : Fin n) (hv : d.Good a v) : (N : ZMod n) * d.ψ a v + C b + C c = 0 := by
    obtain ⟨e, he, hb, hc, _, hj⟩ := d.pick h v
    have hm := d.label h e
    rw [mem_line.mp he, hj hv, Int.cast_zero] at hm
    unfold C
    rw [← hconst b h.ib.symm _ _ hb (hu b), ← hconst c h.ic.symm _ _ hc (hu c),
      ← mul_add, ← mul_add, hm, mul_zero]
  refine ⟨N, ho, hs, C, ?_, ?_⟩
  · rw [h.total]
    exact hz (u a) (hu a)
  · intro i v hv
    by_cases hi : i = a
    · subst i
      exact add_right_cancel (add_right_cancel ((hz v hv).trans (hz (u a) (hu a)).symm))
    · exact hconst i hi v (u i) hv (hu i)

end ProperPlex.LatinParity.Data
