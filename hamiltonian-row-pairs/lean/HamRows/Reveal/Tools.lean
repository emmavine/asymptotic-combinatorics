module

public import HamRows.Reveal.Law

/-!
# One step of the process, and exponential potentials

`mn G l f` is the mean of `f x y` over the next column `x` and its symbol `y`. The column is uniform (`mn_col`), the symbol is uniform
among the remaining symbols (`mn_sym`), and a set of pairs with at most `D` symbols for each column has probability at most `1.02 D / M`
if the remaining graph is regular (`mn_ind_le`). `tail_le`: the tail bound of a nonnegative supermartingale.
-/

@[expose] public section

namespace HamRows.Reveal

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

noncomputable section

/-! ## Potentials -/

section Potential

variable {α : Type} [Fintype α] (K : Kern α)

theorem potential {I : List α → Prop} {φ : List α → ℝ} (T : ℕ) (h0 : I [])
    (step : ∀ l a, l.length < T → I l → K.p l a ≠ 0 → I (l ++ [a]))
    (dec : ∀ l, l.length < T → I l → K.mean (fun a => φ (l ++ [a])) l ≤ φ l) : K.E T φ [] ≤ φ [] := by
  suffices H : ∀ j ≤ T, K.E j φ [] ≤ φ [] from H T le_rfl
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    rw [Kern.E_succ_real]
    refine le_trans (E_mono_inv K (I := I) j [] h0 (fun l a hl => step l a (by simp at hl; omega)) fun l hl i => ?_) (ih (by omega))
    exact dec l (by simp at hl; omega) i

theorem tail_le {I : List α → Prop} {φ : List α → ℝ} (T : ℕ) (h0 : I [])
    (step : ∀ l a, l.length < T → I l → K.p l a ≠ 0 → I (l ++ [a]))
    (dec : ∀ l, l.length < T → I l → K.mean (fun a => φ (l ++ [a])) l ≤ φ l) (pos : ∀ l, 0 ≤ φ l) {w : ℝ} (hw : 0 ≤ w)
    {Q : List α → Prop} (hQ : ∀ l, l.length = T → I l → Q l → 1 ≤ w * φ l) : K.pr T Q ≤ w * φ [] := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (potential K T h0 step dec) hw)
  rw [← K.E_mul]
  unfold Kern.pr
  refine E_mono_inv K (I := I) T [] h0 (fun l a hl => step l a (by simpa using hl)) fun l hl i => ?_
  split_ifs with q
  · exact hQ l (by simpa using hl) i q
  · exact mul_nonneg hw (pos l)

theorem pr_le_one (T : ℕ) (Q : List α → Prop) : K.pr T Q ≤ 1 := by
  unfold Kern.pr
  exact (K.E_mono (g := fun _ => (1 : ℝ)) fun l _ => by split_ifs <;> norm_num).trans (K.E_const T (1 : ℝ) []).le

/-- The union over the times. -/
theorem pr_exists_time {T : ℕ} {Q : ℕ → List α → Prop} {B : ℝ} (h : ∀ s ≤ T, K.pr s (Q s) ≤ B) :
    K.pr T (fun l => ∃ s ≤ T, Q s (l.take s)) ≤ (T + 1) * B := by
  refine (Schedules.pr_exists_le K (range (T + 1)) T (fun s l => Q s (l.take s)) _ fun l _ ⟨s, hs, q⟩ =>
    ⟨s, mem_range.2 (by omega), q⟩).trans ?_
  have : ∀ s ∈ range (T + 1), K.pr T (fun l => Q s (l.take s)) ≤ B := fun s hs => by
    have hs : s ≤ T := by have := mem_range.1 hs; omega
    rw [Schedules.pr_take K hs]; exact h s hs
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end Potential

/-! ## One step -/

variable {n : ℕ} {G : Fin n → Fin n → Prop} {l : List (Stp n)}

/-- The mean of a function of the next column and of its symbol. -/
def mn (G : Fin n → Fin n → Prop) (l : List (Stp n)) (f : Fin n → Fin n → ℝ) : ℝ :=
  (∑ x ∈ (st l).1, ∑ y ∈ syms (st l).1 (st l).2, prE G (st l).1 (st l).2 x y * f x y) / (st l).1.card

theorem prE_eq_zero {A : Finset (Fin n)} {ρ : Perm (Fin n)} {x y : Fin n} (hx : x ∈ A) (h : y ∉ syms A ρ ∨ ¬G x y) :
    prE G A ρ x y = 0 := by
  unfold prE pmE
  rw [filter_false_of_mem, card_empty, Nat.cast_zero, zero_div]
  intro σ hσ e
  rcases h with h | h
  · exact h (e ▸ pm_apply_mem hσ hx)
  · exact h (e ▸ (mem_pm.1 hσ).2 x hx)

theorem mean_le_mn (h : Ok G l) (hl : l.length < n) {φ : Stp n → ℝ} {f : Fin n → Fin n → ℝ}
    (H : ∀ x ∈ (st l).1, ∀ y ∈ syms (st l).1 (st l).2, G x y → φ (some (x, y)) ≤ f x y) : (rKern G).mean φ l ≤ mn G l f := by
  rw [mean_live (h.live hl)]
  unfold mn
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx => ?_) (Nat.cast_nonneg _)
  have e : ∑ y, prE G (st l).1 (st l).2 x y * φ (some (x, y)) =
      ∑ y ∈ syms (st l).1 (st l).2, prE G (st l).1 (st l).2 x y * φ (some (x, y)) := by
    symm
    exact sum_subset (subset_univ _) fun y _ hy => by rw [prE_eq_zero hx (.inl hy), zero_mul]
  rw [e]
  refine sum_le_sum fun y hy => ?_
  by_cases g : G x y
  · exact mul_le_mul_of_nonneg_left (H x hx y hy g) prE_nonneg
  · rw [prE_eq_zero hx (.inr g), zero_mul, zero_mul]

theorem mn_mono {f g : Fin n → Fin n → ℝ} (H : ∀ x ∈ (st l).1, ∀ y ∈ syms (st l).1 (st l).2, f x y ≤ g x y) : mn G l f ≤ mn G l g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x hx => sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (H x hx y hy) prE_nonneg)
    (Nat.cast_nonneg _)

theorem mn_add (f g : Fin n → Fin n → ℝ) : mn G l (fun x y => f x y + g x y) = mn G l f + mn G l g := by
  unfold mn; simp only [mul_add, sum_add_distrib, add_div]

theorem mn_mul (c : ℝ) (f : Fin n → Fin n → ℝ) : mn G l (fun x y => c * f x y) = c * mn G l f := by
  unfold mn
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

theorem mn_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n → Fin n → ℝ) :
    mn G l (fun x y => ∑ i ∈ s, f i x y) = ∑ i ∈ s, mn G l (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mn]
  | insert i s hi ih => simp only [sum_insert hi]; rw [mn_add, ih]

theorem sum_prE_syms (h : Ok G l) {x : Fin n} (hx : x ∈ (st l).1) :
    ∑ y ∈ syms (st l).1 (st l).2, prE G (st l).1 (st l).2 x y = 1 := by
  rw [← sum_prE_all hx h.2]
  exact sum_subset (subset_univ _) fun y _ hy => prE_eq_zero hx (.inl hy)

/-- Every remaining symbol has exactly one column. -/
theorem sum_prE_cols (h : Ok G l) {y : Fin n} (hy : y ∈ syms (st l).1 (st l).2) :
    ∑ x ∈ (st l).1, prE G (st l).1 (st l).2 x y = 1 := by
  unfold prE
  have c : (pm G (st l).1 (st l).2).card = ∑ x ∈ (st l).1, (pmE G (st l).1 (st l).2 x y).card := by
    have : ∀ x, pmE G (st l).1 (st l).2 x y = (pm G (st l).1 (st l).2).filter fun σ => σ.symm y = x := fun x => by
      unfold pmE
      exact filter_congr fun σ _ => ⟨fun q => by rw [← q, symm_apply_apply], fun q => by rw [← q, apply_symm_apply]⟩
    simp only [this]
    exact card_eq_sum_card_fiberwise fun σ hσ => symm_apply_mem hσ hy
  rw [← sum_div, ← Nat.cast_sum, ← c, div_self]
  exact_mod_cast (card_pos.2 h.2).ne'

/-- The next column is uniform. -/
theorem mn_col (h : Ok G l) (f : Fin n → ℝ) : mn G l (fun x _ => f x) = (∑ x ∈ (st l).1, f x) / (st l).1.card := by
  unfold mn
  congr 1
  exact sum_congr rfl fun x hx => by rw [← sum_mul, sum_prE_syms h hx, one_mul]

/-- The next symbol is uniform. -/
theorem mn_sym (h : Ok G l) (f : Fin n → ℝ) :
    mn G l (fun _ y => f y) = (∑ y ∈ syms (st l).1 (st l).2, f y) / (st l).1.card := by
  unfold mn
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun y hy => by rw [← sum_mul, sum_prE_cols h hy, one_mul]

theorem mn_const (h : Ok G l) (hl : l.length < n) (c : ℝ) : mn G l (fun _ _ => c) = c := by
  rw [mn_col h fun _ => c, sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc, div_self, mul_one]
  exact_mod_cast (card_pos.2 (h.live hl).1).ne'

/-! ## Regular states -/

/-- An edge has probability at most `1.02 / M`. -/
theorem prE_le_reg {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (reg : RegAt κ G l) (big : 1000 ≤ (st l).1.card) (h : Ok G l) {x y : Fin n}
    (hx : x ∈ (st l).1) (hy : y ∈ syms (st l).1 (st l).2) : prE G (st l).1 (st l).2 x y ≤ 51 / 50 / (st l).1.card := by
  set A := (st l).1
  set ρ := (st l).2
  set d : ℕ := ⌊2 * κ * A.card⌋₊ with hd
  have A0 : (1000 : ℝ) ≤ A.card := by exact_mod_cast big
  have d1 : (d : ℝ) ≤ 2 * κ * A.card := Nat.floor_le (by positivity)
  have d2 : (d : ℝ) ≤ A.card / 500 := d1.trans (by nlinarith)
  have key := card_pmE_mul_le (G := G) (d := d) hx hy (fun c hc => Nat.le_floor (reg.1 c hc)) fun s hs => Nat.le_floor (reg.2 s hs)
  have d3 : 1 + 2 * d ≤ A.card := by
    have : (1 + 2 * d : ℝ) ≤ A.card := by linarith
    exact_mod_cast this
  have cast : ((A.card - 1 - 2 * d : ℕ) : ℝ) = A.card - 1 - 2 * d := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have key : ((pmE G A ρ x y).card : ℝ) * (A.card - 1 - 2 * d) ≤ (pm G A ρ).card := by
    rw [← cast]; exact_mod_cast key
  have P0 : (0 : ℝ) < (pm G A ρ).card := by exact_mod_cast card_pos.2 h.2
  unfold prE
  rw [div_le_div_iff₀ P0 (by linarith)]
  have e0 : (0 : ℝ) ≤ (pmE G A ρ x y).card := Nat.cast_nonneg _
  have : (50 / 51 : ℝ) * A.card ≤ A.card - 1 - 2 * d := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this e0]

theorem mn_ind_le {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 1000) (reg : RegAt κ G l) (big : 1000 ≤ (st l).1.card) (h : Ok G l)
    (Q : Fin n → Fin n → Prop) [∀ x y, Decidable (Q x y)] {D : ℝ} (hD : ∀ x ∈ (st l).1, (((syms (st l).1 (st l).2).filter fun y => Q x y).card : ℝ) ≤ D) :
    mn G l (fun x y => if Q x y then 1 else 0) ≤ 51 / 50 * D / (st l).1.card := by
  have A0 : (0 : ℝ) < (st l).1.card := by exact_mod_cast (by omega : 0 < (st l).1.card)
  unfold mn
  refine div_le_div_of_nonneg_right ?_ A0.le
  have one : ∀ x ∈ (st l).1, ∑ y ∈ syms (st l).1 (st l).2, prE G (st l).1 (st l).2 x y * (if Q x y then 1 else 0) ≤
      51 / 50 / (st l).1.card * D := by
    intro x hx
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine (sum_le_sum fun y hy => prE_le_reg h0 h1 reg big h hx (mem_filter.1 hy).1).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hD x hx) (by positivity)
  refine (sum_le_sum one).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]; field_simp

/-! ## The next state -/

theorem st_some (l : List (Stp n)) (x y : Fin n) : st (l ++ [some (x, y)]) = ((st l).1.erase x, rep (st l).2 x y) := st_append l _

theorem card_next {x : Fin n} (y : Fin n) (hx : x ∈ (st l).1) : (((st (l ++ [some (x, y)])).1.card : ℕ) : ℝ) = (st l).1.card - 1 := by
  rw [st_some]
  change (((st l).1.erase x).card : ℝ) = _
  rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.2 ⟨x, hx⟩), Nat.cast_one]

theorem syms_next {x y : Fin n} (hx : x ∈ (st l).1) (hy : y ∈ syms (st l).1 (st l).2) :
    syms (st (l ++ [some (x, y)])).1 (st (l ++ [some (x, y)])).2 = (syms (st l).1 (st l).2).erase y := by
  rw [st_some]; exact syms_erase hx hy

/-- Regular at all times. -/
def Good (κ : ℝ) (G : Fin n → Fin n → Prop) (l : List (Stp n)) : Prop := ∀ s ≤ l.length, RegAt κ G (l.take s)

theorem Good.at_ {κ : ℝ} (h : Good κ G l) : RegAt κ G l := by
  have := h l.length le_rfl
  rwa [List.take_length] at this

theorem Good.of_append {κ : ℝ} {a : Stp n} (h : Good κ G (l ++ [a])) : Good κ G l := by
  intro s hs
  have := h s (by rw [List.length_append]; omega)
  rwa [List.take_append_of_le_length hs] at this

/-- The bound is trivial for a bounded number of remaining columns. -/
theorem small_m {n m : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c * m ≤ 1) (T : ℕ) (K : Kern (Stp n)) (Q : List (Stp n) → Prop) :
    K.pr T Q ≤ (n : ℝ) ^ 3 * Real.exp (-(c * m)) := by
  refine (pr_le_one K T Q).trans ?_
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have a : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) n2 3
  have b : (1 / 8 : ℝ) ≤ Real.exp (-(c * m)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(c * m)) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 / 8 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    exact h2.trans h1
  nlinarith

end

end HamRows.Reveal
