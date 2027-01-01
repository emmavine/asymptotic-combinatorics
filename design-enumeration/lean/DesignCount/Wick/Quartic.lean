module

public import Mathlib

@[expose] public section

/-!
# Moments of four Gaussian coordinates

`Rule K h m` says that the numbers `m` satisfy the recurrence of integration by parts for a covariance `K`
with constant diagonal `h`. All the moments up to degree twelve which are used for the second
correction are then explicit polynomials in the covariances.

The statements and proofs of the theorems `m2000` to `m3333` were written by a program. Lean checks each of them.
-/

namespace DesignCount

/-- The recurrence of integration by parts for the moments of four coordinates. -/
structure Rule {κ : Type} (K : κ → κ → ℝ) (h : ℝ) (m : κ → κ → κ → κ → ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  symm : ∀ B C, K B C = K C B
  diag : ∀ B, K B B = h
  one : ∀ B C D E, m B C D E 0 0 0 0 = 1
  s12 : ∀ B C D E a b c d, m B C D E a b c d = m C B D E b a c d
  s23 : ∀ B C D E a b c d, m B C D E a b c d = m B D C E a c b d
  s34 : ∀ B C D E a b c d, m B C D E a b c d = m B C E D a b d c
  stein : ∀ B C D E a b c d, m B C D E (a + 1) b c d =
    a * K B B * m B C D E (a - 1) b c d + b * K C B * m B C D E a (b - 1) c d +
    c * K D B * m B C D E a b (c - 1) d + d * K E B * m B C D E a b c (d - 1)

namespace Rule

variable {κ : Type} {K : κ → κ → ℝ} {h : ℝ} {m : κ → κ → κ → κ → ℕ → ℕ → ℕ → ℕ → ℝ} (R : Rule K h m)
include R

theorem m2000 (B C D E : κ) : m B C D E 2 0 0 0 =
    h := by
  have r0 := (R.one B C D E)
  rw [R.stein B C D E 1 0 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag]
  rw [r0]
  ring

theorem m4000 (B C D E : κ) : m B C D E 4 0 0 0 =
    3 * h ^ 2 := by
  have r0 := (R.m2000 B C D E)
  rw [R.stein B C D E 3 0 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag]
  rw [r0]
  ring

theorem m6000 (B C D E : κ) : m B C D E 6 0 0 0 =
    15 * h ^ 3 := by
  have r0 := (R.m4000 B C D E)
  rw [R.stein B C D E 5 0 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag]
  rw [r0]
  ring

theorem m1100 (B C D E : κ) : m B C D E 1 1 0 0 =
    K B C := by
  have r1 := (R.one B C D E)
  rw [R.stein B C D E 0 1 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B]
  rw [r1]
  ring

theorem m3100 (B C D E : κ) : m B C D E 3 1 0 0 =
    3 * K B C * h := by
  have r0 := (R.m1100 B C D E)
  have r1 := (R.m2000 B C D E)
  rw [R.stein B C D E 2 1 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B]
  rw [r0, r1]
  ring

theorem m2200 (B C D E : κ) : m B C D E 2 2 0 0 =
    2 * K B C ^ 2 + h ^ 2 := by
  have r0 := ((R.s12 B C D E 0 2 0 0).trans (R.m2000 C B D E))
  have r1 := (R.m1100 B C D E)
  rw [R.stein B C D E 1 2 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B]
  rw [r0, r1]
  ring

theorem m3300 (B C D E : κ) : m B C D E 3 3 0 0 =
    6 * K B C ^ 3 + 9 * K B C * h ^ 2 := by
  have r0 := ((R.s12 B C D E 1 3 0 0).trans (R.m3100 C B D E))
  have r1 := (R.m2200 B C D E)
  simp only [R.symm C B] at r0
  rw [R.stein B C D E 2 3 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B]
  rw [r0, r1]
  ring

theorem m4200 (B C D E : κ) : m B C D E 4 2 0 0 =
    12 * K B C ^ 2 * h + 3 * h ^ 3 := by
  have r0 := (R.m2200 B C D E)
  have r1 := (R.m3100 B C D E)
  rw [R.stein B C D E 3 2 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B]
  rw [r0, r1]
  ring

theorem m5300 (B C D E : κ) : m B C D E 5 3 0 0 =
    60 * K B C ^ 3 * h + 45 * K B C * h ^ 3 := by
  have r0 := (R.m3300 B C D E)
  have r1 := (R.m4200 B C D E)
  rw [R.stein B C D E 4 3 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B]
  rw [r0, r1]
  ring

theorem m4400 (B C D E : κ) : m B C D E 4 4 0 0 =
    24 * K B C ^ 4 + 72 * K B C ^ 2 * h ^ 2 + 9 * h ^ 4 := by
  have r0 := ((R.s12 B C D E 2 4 0 0).trans (R.m4200 C B D E))
  have r1 := (R.m3300 B C D E)
  simp only [R.symm C B] at r0
  rw [R.stein B C D E 3 4 0 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B]
  rw [r0, r1]
  ring

theorem m2110 (B C D E : κ) : m B C D E 2 1 1 0 =
    2 * K B C * K B D + K C D * h := by
  have r0 := ((R.s12 B C D E 0 1 1 0).trans ((R.s23 C B D E 1 0 1 0).trans (R.m1100 C D B E)))
  have r1 := ((R.s23 B C D E 1 0 1 0).trans (R.m1100 B D C E))
  have r2 := (R.m1100 B C D E)
  rw [R.stein B C D E 1 1 1 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm D C]
  rw [r0, r1, r2]
  ring

theorem m3210 (B C D E : κ) : m B C D E 3 2 1 0 =
    6 * K B C ^ 2 * K B D + 6 * K B C * K C D * h + 3 * K B D * h ^ 2 := by
  have r0 := ((R.s12 B C D E 1 2 1 0).trans (R.m2110 C B D E))
  have r1 := (R.m2110 B C D E)
  have r2 := (R.m2200 B C D E)
  simp only [R.symm C B, R.symm D B, R.symm D C] at r0
  rw [R.stein B C D E 2 2 1 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm D C]
  rw [r0, r1, r2]
  ring

theorem m2220 (B C D E : κ) : m B C D E 2 2 2 0 =
    2 * K B C ^ 2 * h + 8 * K B C * K B D * K C D + 2 * K B D ^ 2 * h + 2 * K C D ^ 2 * h + h ^ 3 := by
  have r0 := ((R.s12 B C D E 0 2 2 0).trans ((R.s23 C B D E 2 0 2 0).trans (R.m2200 C D B E)))
  have r1 := ((R.s23 B C D E 1 1 2 0).trans ((R.s12 B D C E 1 2 1 0).trans (R.m2110 D B C E)))
  have r2 := ((R.s12 B C D E 1 2 1 0).trans (R.m2110 C B D E))
  simp only [R.symm C B, R.symm D B, R.symm D C] at r1 r2
  rw [R.stein B C D E 1 2 2 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm D C]
  rw [r0, r1, r2]
  ring

theorem m3320 (B C D E : κ) : m B C D E 3 3 2 0 =
    6 * K B C ^ 3 * h + 36 * K B C ^ 2 * K B D * K C D + 18 * K B C * K B D ^ 2 * h +
    18 * K B C * K C D ^ 2 * h + 9 * K B C * h ^ 3 + 18 * K B D * K C D * h ^ 2 := by
  have r0 := ((R.s12 B C D E 1 3 2 0).trans ((R.s23 C B D E 3 1 2 0).trans (R.m3210 C D B E)))
  have r1 := (R.m2220 B C D E)
  have r2 := ((R.s12 B C D E 2 3 1 0).trans (R.m3210 C B D E))
  simp only [R.symm C B, R.symm D B, R.symm D C] at r0 r2
  rw [R.stein B C D E 2 3 2 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm D C]
  rw [r0, r1, r2]
  ring

theorem m4330 (B C D E : κ) : m B C D E 4 3 3 0 =
    72 * K B C ^ 3 * K B D * h + 216 * K B C ^ 2 * K B D ^ 2 * K C D +
    108 * K B C ^ 2 * K C D * h ^ 2 + 72 * K B C * K B D ^ 3 * h +
    216 * K B C * K B D * K C D ^ 2 * h + 108 * K B C * K B D * h ^ 3 +
    108 * K B D ^ 2 * K C D * h ^ 2 + 18 * K C D ^ 3 * h ^ 2 + 27 * K C D * h ^ 4 := by
  have r0 := ((R.s12 B C D E 2 3 3 0).trans ((R.s23 C B D E 3 2 3 0).trans (R.m3320 C D B E)))
  have r1 := ((R.s23 B C D E 3 2 3 0).trans (R.m3320 B D C E))
  have r2 := (R.m3320 B C D E)
  simp only [R.symm C B, R.symm D B, R.symm D C] at r0 r1
  rw [R.stein B C D E 3 3 3 0]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm D C]
  rw [r0, r1, r2]
  ring

theorem m1111 (B C D E : κ) : m B C D E 1 1 1 1 =
    K B C * K D E + K B D * K C E + K B E * K C D := by
  have r1 := ((R.s23 B C D E 0 0 1 1).trans ((R.s12 B D C E 0 1 0 1).trans ((R.s34 D B C E 1 0 0 1).trans ((R.s23 D B E C 1 0 1 0).trans (R.m1100 D E B C)))))
  have r2 := ((R.s12 B C D E 0 1 0 1).trans ((R.s34 C B D E 1 0 0 1).trans ((R.s23 C B E D 1 0 1 0).trans (R.m1100 C E B D))))
  have r3 := ((R.s12 B C D E 0 1 1 0).trans ((R.s23 C B D E 1 0 1 0).trans (R.m1100 C D B E)))
  rw [R.stein B C D E 0 1 1 1]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D]
  rw [r1, r2, r3]
  ring

theorem m3111 (B C D E : κ) : m B C D E 3 1 1 1 =
    6 * K B C * K B D * K B E + 3 * K B C * K D E * h + 3 * K B D * K C E * h +
    3 * K B E * K C D * h := by
  have r0 := (R.m1111 B C D E)
  have r1 := ((R.s23 B C D E 2 0 1 1).trans ((R.s34 B D C E 2 1 0 1).trans (R.m2110 B D E C)))
  have r2 := ((R.s34 B C D E 2 1 0 1).trans (R.m2110 B C E D))
  have r3 := (R.m2110 B C D E)
  rw [R.stein B C D E 2 1 1 1]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D]
  rw [r0, r1, r2, r3]
  ring

theorem m2211 (B C D E : κ) : m B C D E 2 2 1 1 =
    2 * K B C ^ 2 * K D E + 4 * K B C * K B D * K C E + 4 * K B C * K B E * K C D +
    2 * K B D * K B E * h + 2 * K C D * K C E * h + K D E * h ^ 2 := by
  have r0 := ((R.s12 B C D E 0 2 1 1).trans ((R.s23 C B D E 2 0 1 1).trans ((R.s34 C D B E 2 1 0 1).trans (R.m2110 C D E B))))
  have r1 := (R.m1111 B C D E)
  have r2 := ((R.s12 B C D E 1 2 0 1).trans ((R.s34 C B D E 2 1 0 1).trans (R.m2110 C B E D)))
  have r3 := ((R.s12 B C D E 1 2 1 0).trans (R.m2110 C B D E))
  simp only [R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D] at r2 r3
  rw [R.stein B C D E 1 2 1 1]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D]
  rw [r0, r1, r2, r3]
  ring

theorem m3311 (B C D E : κ) : m B C D E 3 3 1 1 =
    6 * K B C ^ 3 * K D E + 18 * K B C ^ 2 * K B D * K C E + 18 * K B C ^ 2 * K B E * K C D +
    18 * K B C * K B D * K B E * h + 18 * K B C * K C D * K C E * h + 9 * K B C * K D E * h ^ 2 +
    9 * K B D * K C E * h ^ 2 + 9 * K B E * K C D * h ^ 2 := by
  have r0 := ((R.s12 B C D E 1 3 1 1).trans (R.m3111 C B D E))
  have r1 := (R.m2211 B C D E)
  have r2 := ((R.s12 B C D E 2 3 0 1).trans ((R.s34 C B D E 3 2 0 1).trans (R.m3210 C B E D)))
  have r3 := ((R.s12 B C D E 2 3 1 0).trans (R.m3210 C B D E))
  simp only [R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D] at r0 r2 r3
  rw [R.stein B C D E 2 3 1 1]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D]
  rw [r0, r1, r2, r3]
  ring

theorem m3221 (B C D E : κ) : m B C D E 3 2 2 1 =
    12 * K B C ^ 2 * K B D * K D E + 6 * K B C ^ 2 * K B E * h + 12 * K B C * K B D ^ 2 * K C E +
    24 * K B C * K B D * K B E * K C D + 12 * K B C * K C D * K D E * h +
    6 * K B C * K C E * h ^ 2 + 6 * K B D ^ 2 * K B E * h + 12 * K B D * K C D * K C E * h +
    6 * K B D * K D E * h ^ 2 + 6 * K B E * K C D ^ 2 * h + 3 * K B E * h ^ 3 := by
  have r0 := ((R.s12 B C D E 1 2 2 1).trans ((R.s23 C B D E 2 1 2 1).trans (R.m2211 C D B E)))
  have r1 := ((R.s23 B C D E 2 1 2 1).trans (R.m2211 B D C E))
  have r2 := (R.m2211 B C D E)
  have r3 := (R.m2220 B C D E)
  simp only [R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D] at r0 r1
  rw [R.stein B C D E 2 2 2 1]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D]
  rw [r0, r1, r2, r3]
  ring

theorem m3331 (B C D E : κ) : m B C D E 3 3 3 1 =
    18 * K B C ^ 3 * K D E * h + 108 * K B C ^ 2 * K B D * K C D * K D E +
    54 * K B C ^ 2 * K B D * K C E * h + 54 * K B C ^ 2 * K B E * K C D * h +
    108 * K B C * K B D ^ 2 * K C D * K C E + 54 * K B C * K B D ^ 2 * K D E * h +
    108 * K B C * K B D * K B E * K C D ^ 2 + 54 * K B C * K B D * K B E * h ^ 2 +
    54 * K B C * K C D ^ 2 * K D E * h + 54 * K B C * K C D * K C E * h ^ 2 +
    27 * K B C * K D E * h ^ 3 + 18 * K B D ^ 3 * K C E * h + 54 * K B D ^ 2 * K B E * K C D * h +
    54 * K B D * K C D ^ 2 * K C E * h + 54 * K B D * K C D * K D E * h ^ 2 +
    27 * K B D * K C E * h ^ 3 + 18 * K B E * K C D ^ 3 * h + 27 * K B E * K C D * h ^ 3 := by
  have r0 := ((R.s12 B C D E 1 3 3 1).trans ((R.s23 C B D E 3 1 3 1).trans (R.m3311 C D B E)))
  have r1 := ((R.s23 B C D E 2 2 3 1).trans ((R.s12 B D C E 2 3 2 1).trans (R.m3221 D B C E)))
  have r2 := ((R.s12 B C D E 2 3 2 1).trans (R.m3221 C B D E))
  have r3 := ((R.s12 B C D E 2 3 3 0).trans ((R.s23 C B D E 3 2 3 0).trans (R.m3320 C D B E)))
  simp only [R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D] at r0 r1 r2 r3
  rw [R.stein B C D E 2 3 3 1]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D]
  rw [r0, r1, r2, r3]
  ring

theorem m2222 (B C D E : κ) : m B C D E 2 2 2 2 =
    4 * K B C ^ 2 * K D E ^ 2 + 2 * K B C ^ 2 * h ^ 2 + 8 * K B C * K B D * K C D * h +
    16 * K B C * K B D * K C E * K D E + 16 * K B C * K B E * K C D * K D E +
    8 * K B C * K B E * K C E * h + 4 * K B D ^ 2 * K C E ^ 2 + 2 * K B D ^ 2 * h ^ 2 +
    16 * K B D * K B E * K C D * K C E + 8 * K B D * K B E * K D E * h +
    4 * K B E ^ 2 * K C D ^ 2 + 2 * K B E ^ 2 * h ^ 2 + 2 * K C D ^ 2 * h ^ 2 +
    8 * K C D * K C E * K D E * h + 2 * K C E ^ 2 * h ^ 2 + 2 * K D E ^ 2 * h ^ 2 + h ^ 4 := by
  have r0 := ((R.s12 B C D E 0 2 2 2).trans ((R.s23 C B D E 2 0 2 2).trans ((R.s34 C D B E 2 2 0 2).trans (R.m2220 C D E B))))
  have r1 := ((R.s23 B C D E 1 1 2 2).trans ((R.s12 B D C E 1 2 1 2).trans ((R.s34 D B C E 2 1 1 2).trans ((R.s23 D B E C 2 1 2 1).trans (R.m2211 D E B C)))))
  have r2 := ((R.s12 B C D E 1 2 1 2).trans ((R.s34 C B D E 2 1 1 2).trans ((R.s23 C B E D 2 1 2 1).trans (R.m2211 C E B D))))
  have r3 := ((R.s12 B C D E 1 2 2 1).trans ((R.s23 C B D E 2 1 2 1).trans (R.m2211 C D B E)))
  simp only [R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D] at r1 r2 r3
  rw [R.stein B C D E 1 2 2 2]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D]
  rw [r0, r1, r2, r3]
  ring

theorem m3322 (B C D E : κ) : m B C D E 3 3 2 2 =
    12 * K B C ^ 3 * K D E ^ 2 + 6 * K B C ^ 3 * h ^ 2 + 36 * K B C ^ 2 * K B D * K C D * h +
    72 * K B C ^ 2 * K B D * K C E * K D E + 72 * K B C ^ 2 * K B E * K C D * K D E +
    36 * K B C ^ 2 * K B E * K C E * h + 36 * K B C * K B D ^ 2 * K C E ^ 2 +
    18 * K B C * K B D ^ 2 * h ^ 2 + 144 * K B C * K B D * K B E * K C D * K C E +
    72 * K B C * K B D * K B E * K D E * h + 36 * K B C * K B E ^ 2 * K C D ^ 2 +
    18 * K B C * K B E ^ 2 * h ^ 2 + 18 * K B C * K C D ^ 2 * h ^ 2 +
    72 * K B C * K C D * K C E * K D E * h + 18 * K B C * K C E ^ 2 * h ^ 2 +
    18 * K B C * K D E ^ 2 * h ^ 2 + 9 * K B C * h ^ 4 + 36 * K B D ^ 2 * K B E * K C E * h +
    36 * K B D * K B E ^ 2 * K C D * h + 36 * K B D * K C D * K C E ^ 2 * h +
    18 * K B D * K C D * h ^ 3 + 36 * K B D * K C E * K D E * h ^ 2 +
    36 * K B E * K C D ^ 2 * K C E * h + 36 * K B E * K C D * K D E * h ^ 2 +
    18 * K B E * K C E * h ^ 3 := by
  have r0 := ((R.s12 B C D E 1 3 2 2).trans ((R.s23 C B D E 3 1 2 2).trans ((R.s34 C D B E 3 2 1 2).trans (R.m3221 C D E B))))
  have r1 := (R.m2222 B C D E)
  have r2 := ((R.s12 B C D E 2 3 1 2).trans ((R.s34 C B D E 3 2 1 2).trans (R.m3221 C B E D)))
  have r3 := ((R.s12 B C D E 2 3 2 1).trans (R.m3221 C B D E))
  simp only [R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D] at r0 r2 r3
  rw [R.stein B C D E 2 3 2 2]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D]
  rw [r0, r1, r2, r3]
  ring

theorem m3333 (B C D E : κ) : m B C D E 3 3 3 3 =
    36 * K B C ^ 3 * K D E ^ 3 + 54 * K B C ^ 3 * K D E * h ^ 2 +
    324 * K B C ^ 2 * K B D * K C D * K D E * h + 324 * K B C ^ 2 * K B D * K C E * K D E ^ 2 +
    162 * K B C ^ 2 * K B D * K C E * h ^ 2 + 324 * K B C ^ 2 * K B E * K C D * K D E ^ 2 +
    162 * K B C ^ 2 * K B E * K C D * h ^ 2 + 324 * K B C ^ 2 * K B E * K C E * K D E * h +
    324 * K B C * K B D ^ 2 * K C D * K C E * h + 324 * K B C * K B D ^ 2 * K C E ^ 2 * K D E +
    162 * K B C * K B D ^ 2 * K D E * h ^ 2 + 324 * K B C * K B D * K B E * K C D ^ 2 * h +
    1296 * K B C * K B D * K B E * K C D * K C E * K D E +
    324 * K B C * K B D * K B E * K C E ^ 2 * h + 324 * K B C * K B D * K B E * K D E ^ 2 * h +
    162 * K B C * K B D * K B E * h ^ 3 + 324 * K B C * K B E ^ 2 * K C D ^ 2 * K D E +
    324 * K B C * K B E ^ 2 * K C D * K C E * h + 162 * K B C * K B E ^ 2 * K D E * h ^ 2 +
    162 * K B C * K C D ^ 2 * K D E * h ^ 2 + 324 * K B C * K C D * K C E * K D E ^ 2 * h +
    162 * K B C * K C D * K C E * h ^ 3 + 162 * K B C * K C E ^ 2 * K D E * h ^ 2 +
    54 * K B C * K D E ^ 3 * h ^ 2 + 81 * K B C * K D E * h ^ 4 + 36 * K B D ^ 3 * K C E ^ 3 +
    54 * K B D ^ 3 * K C E * h ^ 2 + 324 * K B D ^ 2 * K B E * K C D * K C E ^ 2 +
    162 * K B D ^ 2 * K B E * K C D * h ^ 2 + 324 * K B D ^ 2 * K B E * K C E * K D E * h +
    324 * K B D * K B E ^ 2 * K C D ^ 2 * K C E + 324 * K B D * K B E ^ 2 * K C D * K D E * h +
    162 * K B D * K B E ^ 2 * K C E * h ^ 2 + 162 * K B D * K C D ^ 2 * K C E * h ^ 2 +
    324 * K B D * K C D * K C E ^ 2 * K D E * h + 162 * K B D * K C D * K D E * h ^ 3 +
    54 * K B D * K C E ^ 3 * h ^ 2 + 162 * K B D * K C E * K D E ^ 2 * h ^ 2 +
    81 * K B D * K C E * h ^ 4 + 36 * K B E ^ 3 * K C D ^ 3 + 54 * K B E ^ 3 * K C D * h ^ 2 +
    54 * K B E * K C D ^ 3 * h ^ 2 + 324 * K B E * K C D ^ 2 * K C E * K D E * h +
    162 * K B E * K C D * K C E ^ 2 * h ^ 2 + 162 * K B E * K C D * K D E ^ 2 * h ^ 2 +
    81 * K B E * K C D * h ^ 4 + 162 * K B E * K C E * K D E * h ^ 3 := by
  have r0 := ((R.s12 B C D E 1 3 3 3).trans ((R.s23 C B D E 3 1 3 3).trans ((R.s34 C D B E 3 3 1 3).trans (R.m3331 C D E B))))
  have r1 := ((R.s23 B C D E 2 2 3 3).trans ((R.s12 B D C E 2 3 2 3).trans ((R.s34 D B C E 3 2 2 3).trans ((R.s23 D B E C 3 2 3 2).trans (R.m3322 D E B C)))))
  have r2 := ((R.s12 B C D E 2 3 2 3).trans ((R.s34 C B D E 3 2 2 3).trans ((R.s23 C B E D 3 2 3 2).trans (R.m3322 C E B D))))
  have r3 := ((R.s12 B C D E 2 3 3 2).trans ((R.s23 C B D E 3 2 3 2).trans (R.m3322 C D B E)))
  simp only [R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D] at r0 r1 r2 r3
  rw [R.stein B C D E 2 3 3 3]
  norm_num only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, zero_add]
  simp only [R.diag, R.symm C B, R.symm D B, R.symm E B, R.symm D C, R.symm E C, R.symm E D]
  rw [r0, r1, r2, r3]
  ring

end Rule

end DesignCount
