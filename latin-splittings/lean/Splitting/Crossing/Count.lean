module

public import ProperPlex.LatinParity.Cuts
public import ProperPlex.LatinParity.Stars
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Signed crossings of a cut in a cyclic group

A label u moves to u - j. The signed number of passages over the cut s has the closed form below. -/

namespace Splitting.Crossing
open Finset ProperPlex.LatinParity

variable {n : ℕ} [NeZero n]

/-- Signed number of times the path from u to u - j crosses the cut s. -/
def cr (u : ZMod n) (j : ℤ) (s : ZMod n) : ℤ :=
  (j - ((u - s).val : ℤ) + ((u - j - s).val : ℤ)) / n

theorem cr_mul (u : ZMod n) (j : ℤ) (s : ZMod n) :
    (n : ℤ) * cr u j s = j - ((u - s).val : ℤ) + ((u - j - s).val : ℤ) := by
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

theorem pos : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n

@[simp] theorem cr_zero (u s : ZMod n) : cr u 0 s = 0 := by
  simp [cr]

theorem cr_nonneg {j : ℤ} (hj : 0 ≤ j) (u s : ZMod n) : 0 ≤ cr u j s := by
  have h := cr_mul u j s
  have h₁ : ((u - s).val : ℤ) < n := by exact_mod_cast ZMod.val_lt (u - s)
  have h₂ : (0 : ℤ) ≤ ((u - (j : ZMod n) - s).val : ℤ) := Int.natCast_nonneg _
  by_contra! hc
  nlinarith [pos (n := n)]

theorem cr_nonpos {j : ℤ} (hj : j ≤ 0) (u s : ZMod n) : cr u j s ≤ 0 := by
  have h := cr_mul u j s
  have h₁ : ((u - (j : ZMod n) - s).val : ℤ) < n := by
    exact_mod_cast ZMod.val_lt (u - (j : ZMod n) - s)
  have h₂ : (0 : ℤ) ≤ ((u - s).val : ℤ) := Int.natCast_nonneg _
  by_contra! hc
  nlinarith [pos (n := n)]

theorem sum_val (u : ZMod n) :
    ∑ s, ((u - s).val : ℤ) = ∑ s : ZMod n, (s.val : ℤ) :=
  Equiv.sum_comp (Equiv.subLeft u) (fun s => (s.val : ℤ))

/-- All passages together account for the whole move. -/
theorem sum_cr (u : ZMod n) (j : ℤ) : ∑ s, cr u j s = j := by
  have h : (n : ℤ) * ∑ s, cr u j s = n * j := by
    rw [mul_sum, sum_congr rfl fun s _ => cr_mul u j s, sum_add_distrib, sum_sub_distrib,
      sum_val, sum_val]
    simp
  exact mul_left_cancel₀ (pos (n := n)).ne' h

theorem sum_abs_cr (u : ZMod n) (j : ℤ) : ∑ s, |cr u j s| = |j| := by
  rcases le_total 0 j with hj | hj
  · rw [sum_congr rfl fun s _ => abs_of_nonneg (cr_nonneg hj u s), sum_cr, abs_of_nonneg hj]
  · rw [sum_congr rfl fun s _ => abs_of_nonpos (cr_nonpos hj u s), sum_neg_distrib, sum_cr,
      abs_of_nonpos hj]

theorem val_reflect (w : ZMod n) : ((-w - 1).val : ℤ) = n - 1 - w.val := by
  have h := pair_value w (-w - 1) 0 (by push_cast; ring) (by
    have := ZMod.val_lt w
    unfold wrap
    split_ifs <;> omega)
  linarith

/-- In a cell whose three labels add up to j, the passages of two labels correspond
to each other through the third. -/
theorem cr_align {u v x : ZMod n} {j : ℤ} (h : u + v + x = (j : ZMod n)) (s : ZMod n) :
    cr v j (1 - s - x) = cr u j s := by
  apply mul_left_cancel₀ (pos (n := n)).ne'
  rw [cr_mul, cr_mul, show v - (1 - s - x) = -(u - j - s) - 1 by rw [← h]; ring,
    show v - j - (1 - s - x) = -(u - s) - 1 by rw [← h]; ring, val_reflect, val_reflect]
  ring

/-- Labels of the three types, with integral cell sums of constant star sum. -/
structure Labels (E : Type) [Fintype E] (n : ℕ) [NeZero n] where
  p : Fin 3 → E → Fin n
  hp : ∀ i b, i ≠ b → Function.Bijective (fun e => (p i e, p b e))
  ψ : Fin 3 → Fin n → ZMod n
  J : ℤ
  j : E → ℤ
  hmod : ∀ e, (∑ i, ψ i (p i e)) = (j e : ZMod n)
  hstar : ∀ i v, ∑ e ∈ line p i v, j e = J

namespace Labels

variable {E : Type} [Fintype E] (d : Labels E n) {a b c : Fin 3}

/-- Crossings of the label of type a in the cell e. -/
def at_ (a : Fin 3) (e : E) (s : ZMod n) : ℤ := cr (d.ψ a (d.p a e)) (d.j e) s

/-- Signed crossings of the labels of type a in the star of the letter x of type c. -/
def net (c a : Fin 3) (x : Fin n) (s : ZMod n) : ℤ := ∑ e ∈ line d.p c x, d.at_ a e s

/-- Sum of the representatives of all labels of one type after a cut. -/
def reps (a : Fin 3) (s : ZMod n) : ℤ := ∑ v, ((d.ψ a v - s).val : ℤ)

theorem cell (h : Triple c a b) (e : E) :
    d.ψ a (d.p a e) + d.ψ b (d.p b e) + d.ψ c (d.p c e) = (d.j e : ZMod n) := by
  rw [← d.hmod, h.total]
  ring

theorem align (h : Triple c a b) (e : E) (s : ZMod n) :
    d.at_ b e (1 - s - d.ψ c (d.p c e)) = d.at_ a e s :=
  cr_align (d.cell h e) s

theorem net_align (h : Triple c a b) (x : Fin n) (s : ZMod n) :
    d.net c b x (1 - s - d.ψ c x) = d.net c a x s := by
  refine sum_congr rfl fun e he => ?_
  rw [← mem_line.mp he]
  exact d.align h e s

/-- The net number of crossings in a star separates into two functions of the cut. -/
theorem net_formula (h : Triple c a b) (x : Fin n) (s : ZMod n) :
    (n : ℤ) * d.net c a x s =
      d.J + n * (n - 1) - d.reps a s - d.reps b (1 - s - d.ψ c x) := by
  have hc : ((line d.p c x).card : ℤ) = n := by
    have := sum_project d.p d.hp h.ib x (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hn : (n : ℤ) * (n - 1) = ∑ _e ∈ line d.p c x, ((n : ℤ) - 1) := by
    rw [sum_const, nsmul_eq_mul, hc]
  unfold net reps
  rw [← sum_project d.p d.hp h.ib x (fun v => ((d.ψ a v - s).val : ℤ)),
    ← sum_project d.p d.hp h.ic x (fun v => ((d.ψ b v - (1 - s - d.ψ c x)).val : ℤ)),
    ← d.hstar c x, hn, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  have hm := d.cell h e
  rw [mem_line.mp he] at hm
  rw [at_, cr_mul, show d.ψ b (d.p b e) - (1 - s - d.ψ c x) =
    -(d.ψ a (d.p a e) - d.j e - s) - 1 by rw [← hm]; ring, val_reflect]
  ring

theorem sum_net (c a : Fin 3) (x : Fin n) : ∑ s, d.net c a x s = d.J := by
  unfold net at_
  rw [sum_comm, sum_congr rfl fun e _ => sum_cr _ _, d.hstar]

/-- Number of cells that cross a cut. -/
def load (a : Fin 3) (s : ZMod n) : ℕ := (univ.filter fun e => d.at_ a e s ≠ 0).card

theorem at_zero {e : E} (h : d.j e = 0) (a : Fin 3) (s : ZMod n) : d.at_ a e s = 0 := by
  rw [at_, h, cr_zero]

theorem sum_load (a : Fin 3) : (∑ s, (d.load a s : ℤ)) ≤ ∑ e, |d.j e| := by
  simp only [load, card_filter, Nat.cast_sum]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_abs_cr (d.ψ a (d.p a e)) (d.j e)]
  refine sum_le_sum fun s _ => ?_
  change ((if d.at_ a e s ≠ 0 then 1 else 0 : ℕ) : ℤ) ≤ |d.at_ a e s|
  split_ifs with h
  · exact_mod_cast Int.one_le_abs h
  · simp

/-- A star with nonzero net crossing contains a cell that crosses. -/
theorem nonzero_net (c a : Fin 3) (s : ZMod n) :
    (univ.filter fun x => d.net c a x s ≠ 0).card ≤ d.load a s := by
  classical
  refine card_le_card_of_surjOn (d.p c) ?_
  intro x hx
  have hx' : d.net c a x s ≠ 0 := by simpa using hx
  obtain ⟨e, he, hne⟩ := exists_ne_zero_of_sum_ne_zero hx'
  exact ⟨e, by simpa using hne, mem_line.mp he⟩

end Labels

end Splitting.Crossing
