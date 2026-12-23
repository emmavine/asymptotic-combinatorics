module

public import ArcMarginals.Realization.RoutingMain.Demands
public import ArcMarginals.Realization.Routing.Corrected

@[expose] public section

/-!
# Mixing at all entries
-/

set_option linter.unusedSectionVars false

namespace Realization.Families

open Finset Toolbox Toolbox.Skel Toolbox.Paths Realization.Network

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One passage: `A` restricted to `X × Y` is doubly stochastic. -/
structure Passage (A : ι → ι → ℝ) (X Y : Finset ι) : Prop where
  nonneg : ∀ x y, 0 ≤ A x y
  row : ∀ x ∈ X, ∑ y ∈ Y, A x y = 1
  col : ∀ y ∈ Y, ∑ x ∈ X, A x y = 1

lemma contract {A : ι → ι → ℝ} {X Y : Finset ι} {c : ℝ} (h : Passage A X Y) (hc : 0 ≤ c)
    (gap : HasBlockGap A X Y c) (f : ι → ℝ) (hf : ∑ y ∈ Y, f y = 0) :
    ∑ x ∈ X, (∑ y ∈ Y, A x y * f y) = 0 ∧
      ∑ x ∈ X, (∑ y ∈ Y, A x y * f y) ^ 2 ≤ (1 - c) * ∑ y ∈ Y, f y ^ 2 := by
  set g : ι → ℝ := fun x => ∑ y ∈ Y, A x y * f y with hg
  have e1 : ∑ x ∈ X, g x = 0 := by
    simp only [hg]
    rw [sum_comm]
    calc ∑ y ∈ Y, ∑ x ∈ X, A x y * f y = ∑ y ∈ Y, f y :=
          sum_congr rfl fun y hy => by rw [← sum_mul, h.col y hy, one_mul]
      _ = 0 := hf
  refine ⟨e1, ?_⟩
  obtain ⟨m, hm⟩ := gap g f
  have ex : ∑ x ∈ X, ∑ y ∈ Y, A x y * (g x - f y) ^ 2 = ∑ y ∈ Y, f y ^ 2 - ∑ x ∈ X, g x ^ 2 := by
    have e2 : ∀ x ∈ X, ∑ y ∈ Y, A x y * (g x - f y) ^ 2 = ∑ y ∈ Y, A x y * f y ^ 2 - g x ^ 2 := by
      intro x hx
      have e3 : ∀ y ∈ Y, A x y * (g x - f y) ^ 2 =
          g x ^ 2 * A x y - 2 * g x * (A x y * f y) + A x y * f y ^ 2 := fun y _ => by ring
      rw [sum_congr rfl e3, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h.row x hx]
      change g x ^ 2 * 1 - 2 * g x * g x + _ = _
      ring
    rw [sum_congr rfl e2, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun y hy => by rw [← sum_mul, h.col y hy, one_mul]
  have lower : ∑ y ∈ Y, f y ^ 2 ≤ ∑ x ∈ X, (g x - m) ^ 2 + ∑ y ∈ Y, (f y - m) ^ 2 := by
    have e3 : ∑ y ∈ Y, (f y - m) ^ 2 = ∑ y ∈ Y, f y ^ 2 + (Y.card : ℝ) * m ^ 2 := by
      have e4 : ∀ y ∈ Y, (f y - m) ^ 2 = f y ^ 2 - 2 * m * f y + m ^ 2 := fun y _ => by ring
      rw [sum_congr rfl e4, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, sum_const, nsmul_eq_mul]
      ring
    have p1 : 0 ≤ ∑ x ∈ X, (g x - m) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have p2 : 0 ≤ (Y.card : ℝ) * m ^ 2 := by positivity
    linarith
  have := (mul_le_mul_of_nonneg_left lower hc).trans hm
  rw [ex] at this
  linarith

lemma Passage.transpose {A : ι → ι → ℝ} {X Y : Finset ι} (h : Passage A X Y) :
    Passage (fun x y => A y x) Y X :=
  ⟨fun x y => h.nonneg y x, h.col, h.row⟩

lemma gap_transpose {A : ι → ι → ℝ} {X Y : Finset ι} {c : ℝ} (h : HasBlockGap A X Y c) :
    HasBlockGap (fun x y => A y x) Y X c := by
  intro f g
  obtain ⟨m, hm⟩ := h g f
  refine ⟨m, ?_⟩
  rw [add_comm]
  refine hm.trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A chain of cells `W j`, each step of `A` going from `W j` to `W (j+1)` with contraction `1 - c`. -/
structure Chain (A : ι → ι → ℝ) (W : ℕ → Finset ι) (l : ℕ) (c : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ A x y
  card : ∀ j, (W j).card = l
  supp : ∀ j, ∀ x ∈ W j, ∀ y, A x y ≠ 0 → y ∈ W (j + 1)
  row : ∀ j, ∀ x ∈ W j, ∑ y, A x y = 1
  con : ∀ j (f : ι → ℝ), ∑ y ∈ W (j + 1), f y = 0 →
    ∑ x ∈ W j, (∑ y ∈ W (j + 1), A x y * f y) = 0 ∧
      ∑ x ∈ W j, (∑ y ∈ W (j + 1), A x y * f y) ^ 2 ≤ (1 - c) * ∑ y ∈ W (j + 1), f y ^ 2

variable {A : ι → ι → ℝ} {W : ℕ → Finset ι} {l : ℕ} {c : ℝ}

lemma Chain.iter_zero_sum (h : Chain A W l c) (hc : c ≤ 1) (f : ι → ℝ) :
    ∀ s j, ∑ y ∈ W (j + s), f y = 0 → ∑ x ∈ W j, iterP A s f x = 0 ∧
      ∑ x ∈ W j, iterP A s f x ^ 2 ≤ (1 - c) ^ s * ∑ y ∈ W (j + s), f y ^ 2 := by
  intro s
  induction s with
  | zero => intro j hf; exact ⟨hf, by rw [pow_zero, one_mul]; exact le_rfl⟩
  | succ s ih =>
    intro j hf
    have e : j + (s + 1) = j + 1 + s := by omega
    rw [e] at hf ⊢
    obtain ⟨z, n⟩ := ih (j + 1) hf
    have step : ∀ x ∈ W j, iterP A (s + 1) f x = ∑ y ∈ W (j + 1), A x y * iterP A s f y := by
      intro x hx
      refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
      have : A x y = 0 := by
        by_contra c
        exact hy (h.supp j x hx y c)
      rw [this, zero_mul]
    obtain ⟨z', n'⟩ := h.con j (iterP A s f) z
    refine ⟨(sum_congr rfl step).trans z', ?_⟩
    rw [sum_congr rfl fun x hx => by rw [step x hx]]
    refine n'.trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left n (by linarith)

lemma iter_lin (f g : ι → ℝ) (r : ℝ) : ∀ s x, iterP A s (fun y => f y - r * g y) x =
    iterP A s f x - r * iterP A s g x
  | 0, _ => rfl
  | s + 1, x => by
    change ∑ y, A x y * iterP A s _ y = (∑ y, A x y * iterP A s f y) - r * ∑ y, A x y * iterP A s g y
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by rw [iter_lin f g r s y]; ring

lemma Chain.iter_one (h : Chain A W l c) : ∀ s j, ∀ x ∈ W j, iterP A s (indS (W (j + s))) x = 1 := by
  intro s
  induction s with
  | zero => intro j x hx; exact if_pos hx
  | succ s ih =>
    intro j x hx
    change ∑ y, A x y * iterP A s (indS (W (j + (s + 1)))) y = 1
    rw [← h.row j x hx]
    refine sum_congr rfl fun y _ => ?_
    by_cases z : A x y = 0
    · rw [z, zero_mul]
    · rw [show j + (s + 1) = j + 1 + s by omega, ih (j + 1) y (h.supp j x hx y z), mul_one]

/-- **All entries are close to `1/l`** once `(1-c)^s <= (1/(2l))^2`. -/
lemma Chain.entry (h : Chain A W l c) (hl : 0 < l) (hc : c ≤ 1) {s : ℕ}
    (hs : (1 - c) ^ s ≤ (1 / (2 * (l : ℝ))) ^ 2) {x b : ι} (hx : x ∈ W 0) (hb : b ∈ W s) :
    |powM A s x b - 1 / l| ≤ 1 / (2 * (l : ℝ)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set f : ι → ℝ := fun y => indS {b} y - (1 / (l : ℝ)) * indS (W s) y with hf
  have zs : ∑ y ∈ W (0 + s), f y = 0 := by
    rw [Nat.zero_add]
    simp only [hf, sum_sub_distrib, ← mul_sum]
    have e1 : ∑ y ∈ W s, indS {b} y = 1 := by
      simp [indS, hb]
    have e2 : ∑ y ∈ W s, indS (W s) y = (l : ℝ) := by
      rw [sum_congr rfl fun y hy => show indS (W s) y = 1 from if_pos hy, sum_const, h.card, nsmul_eq_mul,
        mul_one]
    rw [e1, e2]
    field_simp
    ring
  have nf : ∑ y ∈ W (0 + s), f y ^ 2 ≤ 1 := by
    have e : ∑ y ∈ W (0 + s), f y ^ 2 = 1 - 1 / (l : ℝ) := by
      rw [Nat.zero_add]
      have e0 : ∀ y ∈ W s, f y ^ 2 = indS {b} y - (2 / (l : ℝ)) * indS {b} y + (1 / (l : ℝ)) ^ 2 := by
        intro y hy
        simp only [hf, show indS (W s) y = 1 from if_pos hy]
        unfold indS
        split_ifs <;> ring
      have e1 : ∑ y ∈ W s, indS {b} y = 1 := by
        simp [indS, hb]
      rw [sum_congr rfl e0, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, sum_const, h.card, nsmul_eq_mul]
      field_simp
      ring
    rw [e]
    have : (0 : ℝ) ≤ 1 / l := by positivity
    linarith
  obtain ⟨-, n⟩ := h.iter_zero_sum hc f s 0 zs
  have val : iterP A s f x = powM A s x b - 1 / l := by
    rw [hf, iter_lin]
    have o := h.iter_one s 0 x hx
    rw [Nat.zero_add] at o
    rw [o, mul_one]
    rfl
  have le : iterP A s f x ^ 2 ≤ (1 / (2 * (l : ℝ))) ^ 2 := by
    refine (single_le_sum (f := fun x => iterP A s f x ^ 2) (fun _ _ => sq_nonneg _) hx).trans (n.trans ?_)
    refine le_trans (mul_le_of_le_one_right (pow_nonneg (by linarith) _) nf) hs
  rw [← val]
  exact abs_le_of_sq_le_sq le (by positivity)

lemma Chain.pow_supp (h : Chain A W l c) : ∀ s j, ∀ x ∈ W j, ∀ b, powM A s x b ≠ 0 → b ∈ W (j + s) := by
  intro s
  induction s with
  | zero =>
    intro j x hx b hb
    change indS {b} x ≠ 0 at hb
    unfold indS at hb
    split_ifs at hb with z
    · rw [mem_singleton] at z; subst z; exact hx
    · exact absurd rfl hb
  | succ s ih =>
    intro j x hx b hb
    change ∑ y, A x y * powM A s y b ≠ 0 at hb
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero hb
    have := ih (j + 1) y (h.supp j x hx y (left_ne_zero_of_mul hy)) b (right_ne_zero_of_mul hy)
    rwa [show j + (s + 1) = j + 1 + s by omega]

lemma Chain.max (h : Chain A W l c) (hl : 0 < l) (hc : c ≤ 1) {s : ℕ}
    (hs : (1 - c) ^ s ≤ (1 / (2 * (l : ℝ))) ^ 2) {x b : ι} (hx : x ∈ W 0) : powM A s x b ≤ 2 / l := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  by_cases hb : b ∈ W s
  · have := (abs_le.1 (h.entry hl hc hs hx hb)).2
    have e : (2 : ℝ) / l = 1 / l + 1 / (2 * l) + 1 / (2 * l) := by field_simp; ring
    have p : (0 : ℝ) ≤ 1 / (2 * l) := by positivity
    linarith
  · have z : powM A s x b = 0 := by
      by_contra z
      have := h.pow_supp s 0 x hx b z
      rw [Nat.zero_add] at this
      exact hb this
    rw [z]; positivity

lemma Chain.low (h : Chain A W l c) (hl : 0 < l) (hc : c ≤ 1) {s : ℕ}
    (hs : (1 - c) ^ s ≤ (1 / (2 * (l : ℝ))) ^ 2) {x b : ι} (hx : x ∈ W 0) (hb : b ∈ W s) :
    1 / (4 * (l : ℝ)) ≤ powM A s x b := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have := (abs_le.1 (h.entry hl hc hs hx hb)).1
  have e : (1 : ℝ) / l = 1 / (4 * l) + 1 / (2 * l) + 1 / (4 * l) := by field_simp; ring
  have p : (0 : ℝ) ≤ 1 / (4 * l) := by positivity
  linarith

end Realization.Families
