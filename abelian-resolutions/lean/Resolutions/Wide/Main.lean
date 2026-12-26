module

public import Resolutions.Wide.Greedy

/-!
# Rectangles in tables with up to four times as many columns as rows (`StepWide`, proposition 5.4, second case)
-/

@[expose] public section

namespace Resolutions.WideP

open Finset Filter
open scoped Classical
open Groups (Rect Signs Forbidden Carried ZeroMargins Gen uses Lr)

theorem large (α : ℝ) (α0 : 0 < α) (α1 : α < 1) (Cc C : ℝ) (Cc0 : 1 ≤ Cc) (C0 : 1 ≤ C) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    1000 ≤ n ∧ 8 ≤ Real.log n ^ 2 ∧ 1 ≤ (n : ℝ) ^ (1 - α) ∧ 3 ≤ Real.log n ∧
    1000000 * Cc * ((n : ℝ) ^ (1 - α) * Real.log n) ≤ (n : ℝ) ^ (1 - 995 / 1000 * α) ∧
    1000000 * Cc * ((n : ℝ) ^ (1 - α) * Real.log n) ≤ n ∧
    1000000 * Cc * ((n : ℝ) ^ (1 - α) * Real.log n) ≤ (n : ℝ) ^ (1 - 33 / 100 * α) / 2 ∧
    C * Lr α n ≤ (n : ℝ) ^ (1 - 33 / 100 * α) ∧
    4 * C * Lr (995 / 1000 * α) n ≤ (n : ℝ) ^ (1 - 33 / 100 * α) / 2 := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have logs : ∀ (B e : ℝ) (k : ℕ), 0 < e → 0 < k → ∀ᶠ n : ℕ in atTop, B * Real.log n ^ k ≤ (n : ℝ) ^ e := by
    intro B e k e0 k0
    have k0' : (0 : ℝ) < k := by exact_mod_cast k0
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < e / k by positivity)).def
      (show (0 : ℝ) < 1 / (|B| + 1) by positivity)
    have g := (tendsto_rpow_atTop (show (0 : ℝ) < e by exact e0)).comp cast
    filter_upwards [cast.eventually h, eventually_ge_atTop 1, g.eventually_ge_atTop ((|B| + 1) ^ k)] with n hn n1 _
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    have l0 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    rw [Real.norm_of_nonneg l0, Real.norm_of_nonneg (by positivity)] at hn
    have p := pow_le_pow_left₀ l0 hn k
    have e1 : ((n : ℝ) ^ (e / k)) ^ k = (n : ℝ) ^ e := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]
      congr 1
      field_simp
    rw [mul_pow, e1] at p
    have q : |B| * (1 / (|B| + 1)) ^ k ≤ 1 := by
      have a : (1 / (|B| + 1)) ^ k ≤ 1 / (|B| + 1) := by
        refine pow_le_of_le_one (by positivity) ?_ k0.ne'
        rw [div_le_one (by positivity)]
        linarith [abs_nonneg B]
      refine (mul_le_mul_of_nonneg_left a (abs_nonneg _)).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have ne : (0 : ℝ) ≤ (n : ℝ) ^ e := by positivity
    calc B * Real.log n ^ k ≤ |B| * ((1 / (|B| + 1)) ^ k * (n : ℝ) ^ e) :=
          mul_le_mul (le_abs_self _) p (pow_nonneg l0 _) (abs_nonneg _)
      _ = |B| * (1 / (|B| + 1)) ^ k * (n : ℝ) ^ e := by ring
      _ ≤ 1 * (n : ℝ) ^ e := mul_le_mul_of_nonneg_right q ne
      _ = _ := one_mul _
  have logbig : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ Real.log n := (Real.tendsto_log_atTop.comp cast).eventually_ge_atTop 3
  have pw : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) ^ (1 - α) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - α by linarith)).comp cast).eventually_ge_atTop 1
  have e1 := logs (1000000 * Cc) (α / 200) 1 (by positivity) one_pos
  have e2 := logs (1000000 * Cc) α 1 α0 one_pos
  have e3 := logs (2000000 * Cc) (67 / 100 * α) 1 (by positivity) one_pos
  have e4 := logs C (α / 300) 2 (by positivity) two_pos
  have e5 := logs (8 * C) ((995 / 3000 - 33 / 100) * α) 2 (mul_pos (by norm_num) α0) two_pos
  obtain ⟨n0, h⟩ := eventually_atTop.1 (logbig.and (pw.and (e1.and (e2.and (e3.and (e4.and (e5.and
    (eventually_ge_atTop 1000))))))))
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨l3, p1, f1, f2, f3, f4, f5, n1000⟩ := h n hn
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [pow_one] at f1 f2 f3
  have add : ∀ x y z : ℝ, x + y = z → (n : ℝ) ^ x * (n : ℝ) ^ y = (n : ℝ) ^ z := fun x y z q => by
    rw [← Real.rpow_add np, q]
  have P : (0 : ℝ) ≤ (n : ℝ) ^ (1 - α) := by positivity
  refine ⟨n1000, by nlinarith, p1, l3, ?_, ?_, ?_, ?_, ?_⟩
  · have h' := mul_le_mul_of_nonneg_left f1 (show (0 : ℝ) ≤ (n : ℝ) ^ (1 - α) by positivity)
    rw [add (1 - α) (α / 200) (1 - 995 / 1000 * α) (by ring)] at h'
    linarith
  · have h' := mul_le_mul_of_nonneg_left f2 P
    rw [add (1 - α) α 1 (by ring), Real.rpow_one] at h'
    linarith
  · have h' := mul_le_mul_of_nonneg_left f3 P
    rw [add (1 - α) (67 / 100 * α) (1 - 33 / 100 * α) (by ring)] at h'
    linarith
  · have h' := mul_le_mul_of_nonneg_left f4 (show (0 : ℝ) ≤ (n : ℝ) ^ (1 - α / 3) by positivity)
    rw [add (1 - α / 3) (α / 300) (1 - 33 / 100 * α) (by ring)] at h'
    unfold Groups.Lr
    linarith
  · have h' := mul_le_mul_of_nonneg_left f5 (show (0 : ℝ) ≤ (n : ℝ) ^ (1 - 995 / 1000 * α / 3) by positivity)
    rw [add (1 - 995 / 1000 * α / 3) ((995 / 3000 - 33 / 100) * α) (1 - 33 / 100 * α) (by ring)] at h'
    unfold Groups.Lr
    linarith

section Emb

variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]

/-- A rectangle of a sub-table. -/
def emb {p : X → Prop} (r : Rect J {x // p x}) : Rect J X := ((r.1.1, r.1.2.1), (r.2.1, r.2.2.1))

theorem emb_inj {p : X → Prop} : Function.Injective (emb (J := J) (p := p)) := by
  rintro ⟨⟨i, x⟩, ⟨j, y⟩⟩ ⟨⟨i', x'⟩, ⟨j', y'⟩⟩ h
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  rw [a, c, Subtype.ext b, Subtype.ext d]

theorem emb_ok {p : X → Prop} {r : Rect J {x // p x}} (h : r.Ok) : (emb r).Ok :=
  ⟨h.1, fun e => h.2 (Subtype.ext e)⟩

theorem emb_rows {p : X → Prop} (r : Rect J {x // p x}) (i j : J) : (emb r).Rows i j ↔ r.Rows i j := Iff.rfl

theorem emb_pos {p : X → Prop} (r : Rect J {x // p x}) (q : J × X) :
    (emb r).Pos q ↔ ∃ h : p q.2, r.Pos (q.1, ⟨q.2, h⟩) := by
  obtain ⟨⟨i, x, hx⟩, ⟨j, y, hy⟩⟩ := r
  obtain ⟨k, z⟩ := q
  simp only [emb, Groups.Rect.Pos, Prod.mk.injEq, Subtype.mk.injEq]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨b ▸ hx, Or.inl ⟨a, b⟩⟩
    · exact ⟨b ▸ hy, Or.inr ⟨a, b⟩⟩
  · rintro ⟨_, h⟩; exact h

theorem emb_neg {p : X → Prop} (r : Rect J {x // p x}) (q : J × X) :
    (emb r).Neg q ↔ ∃ h : p q.2, r.Neg (q.1, ⟨q.2, h⟩) := by
  obtain ⟨⟨i, x, hx⟩, ⟨j, y, hy⟩⟩ := r
  obtain ⟨k, z⟩ := q
  simp only [emb, Groups.Rect.Neg, Prod.mk.injEq, Subtype.mk.injEq]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨b ▸ hy, Or.inl ⟨a, b⟩⟩
    · exact ⟨b ▸ hx, Or.inr ⟨a, b⟩⟩
  · rintro ⟨_, h⟩; exact h

theorem emb_ent {p : X → Prop} (r : Rect J {x // p x}) (i : J) (x : X) (h : p x) :
    (emb r).ent (i, x) = r.ent (i, ⟨x, h⟩) := by
  unfold Groups.Rect.ent emb
  simp only [Subtype.ext_iff]

theorem emb_ent_out {p : X → Prop} (r : Rect J {x // p x}) (i : J) (x : X) (h : ¬p x) : (emb r).ent (i, x) = 0 := by
  have a : x ≠ r.1.2.1 := fun e => h (e ▸ r.1.2.2)
  have b : x ≠ r.2.2.1 := fun e => h (e ▸ r.2.2.2)
  simp [Groups.Rect.ent, emb, a, b]

end Emb

/-- A rectangle has only the entries `1` at its positive places, `-1` at its negative places and `0` elsewhere. -/
theorem ent_pos {J X : Type} [DecidableEq J] [DecidableEq X] {r : Rect J X} (ok : r.Ok) {p : J × X} (h : r.Pos p) :
    r.ent p = 1 := by
  obtain ⟨⟨i, x⟩, ⟨j, y⟩⟩ := r
  obtain ⟨a, b⟩ := ok
  simp only [] at a b
  rcases h with rfl | rfl <;> simp [Groups.Rect.ent, a, b, a.symm, b.symm]

theorem ent_neg {J X : Type} [DecidableEq J] [DecidableEq X] {r : Rect J X} (ok : r.Ok) {p : J × X} (h : r.Neg p) :
    r.ent p = -1 := by
  obtain ⟨⟨i, x⟩, ⟨j, y⟩⟩ := r
  obtain ⟨a, b⟩ := ok
  simp only [] at a b
  rcases h with rfl | rfl <;> simp [Groups.Rect.ent, a, b, a.symm, b.symm]

theorem ent_off {J X : Type} [DecidableEq J] [DecidableEq X] {r : Rect J X} {p : J × X} (h : ¬r.Pos p) (h' : ¬r.Neg p) :
    r.ent p = 0 := by
  obtain ⟨⟨i, x⟩, ⟨j, y⟩⟩ := r
  obtain ⟨k, z⟩ := p
  simp only [Groups.Rect.Pos, Groups.Rect.Neg, Prod.mk.injEq, not_or, not_and] at h h'
  simp only [Groups.Rect.ent]
  by_cases a : k = i
  · rw [if_pos a, if_neg (h.1 a), if_neg (h'.1 a), sub_self, mul_zero]
  by_cases b : k = j
  · rw [if_neg (h'.2 b), if_neg (h.2 b), sub_self, mul_zero]
  rw [if_neg a, if_neg b, sub_self, zero_mul]

end Resolutions.WideP
