module

public import TwoFactorizations.DenseGen

/-! The coefficients of order 3 and 4 of `W_G` and their limits. The declarations of this file were written by a
program; Lean checks them like any other proof.

`x = 1/N`, `y = N³ c₃`, `z = N⁴ c₄`, where `cᵢ` is the probability that a 2-factor contains a given `i`-cycle. -/

@[expose] public section

namespace TwoFactorizations.Dense

open Filter
open OneFactorizations (regs Ymat)
open OneFactorizations.MeanExpansion (Weight)
open scoped Topology

noncomputable section

def g302N (x y z : ℝ) : ℝ :=
  -32*x ^ 5*y + 78*x ^ 4*y - 67*x ^ 3*y + 24*x ^ 2*y - 40*x ^ 2 - 3*x*y + 18*x - 2

def g302D (x y z : ℝ) : ℝ :=
  (6 : ℝ) * (2*x - 1) ^ 1 * (3*x - 1) ^ 1 * (4*x - 1) ^ 1 * (5*x - 1) ^ 1

def g302 (x y z : ℝ) : ℝ := g302N x y z / g302D x y z

def g301N (x y z : ℝ) : ℝ :=
  32*x ^ 5*y - 78*x ^ 4*y + 67*x ^ 3*y - 24*x ^ 2*y + 40*x ^ 2 + 3*x*y - 18*x + 2

def g301D (x y z : ℝ) : ℝ :=
  (6 : ℝ) * (2*x - 1) ^ 1 * (3*x - 1) ^ 1 * (4*x - 1) ^ 1 * (5*x - 1) ^ 1

def g301 (x y z : ℝ) : ℝ := g301N x y z / g301D x y z

def g3T0N (x y z : ℝ) : ℝ :=
  44*x ^ 5*y - 118*x ^ 4*y + 118*x ^ 3*y - 55*x ^ 2*y + 40*x ^ 2 + 12*x*y - 18*x - y + 2

def g3T0D (x y z : ℝ) : ℝ :=
  (6 : ℝ) * (x - 1) ^ 1 * (2*x - 1) ^ 1 * (3*x - 1) ^ 1 * (4*x - 1) ^ 1 * (5*x - 1) ^ 1

def g3T0 (x y z : ℝ) : ℝ := g3T0N x y z / g3T0D x y z

def g403N (x y z : ℝ) : ℝ :=
  60*x ^ 8*z + 372*x ^ 7*y - 212*x ^ 7*z - 956*x ^ 6*y + 295*x ^ 6*z + 899*x ^ 5*y - 206*x ^ 5*z - 383*x ^ 4*y + 76*x ^ 4*z + 420*x ^ 4 + 73*x ^ 3*y - 14*x ^ 3*z - 214*x ^ 3 - 5*x ^ 2*y + x ^ 2*z + 36*x ^ 2 - 2*x

def g403D (x y z : ℝ) : ℝ :=
  (2 : ℝ) * (2*x - 1) ^ 1 * (3*x - 1) ^ 1 * (4*x - 1) ^ 1 * (5*x - 1) ^ 1 * (6*x - 1) ^ 1 * (7*x - 1) ^ 1

def g403 (x y z : ℝ) : ℝ := g403N x y z / g403D x y z

def g402N (x y z : ℝ) : ℝ :=
  1932*x ^ 8*z - 2016*x ^ 7*y - 5408*x ^ 7*z + 5088*x ^ 6*y + 5947*x ^ 6*z - 4680*x ^ 5*y - 3367*x ^ 5*z + 1944*x ^ 4*y + 1076*x ^ 4*z - 1260*x ^ 4 - 360*x ^ 3*y - 200*x ^ 3*z + 222*x ^ 3 + 24*x ^ 2*y + 21*x ^ 2*z + 106*x ^ 2 - x*z - 30*x + 2

def g402D (x y z : ℝ) : ℝ :=
  (4 : ℝ) * (2*x - 1) ^ 1 * (3*x - 1) ^ 1 * (4*x - 1) ^ 1 * (5*x - 1) ^ 1 * (6*x - 1) ^ 1 * (7*x - 1) ^ 1

def g402 (x y z : ℝ) : ℝ := g402N x y z / g402D x y z

def g401N (x y z : ℝ) : ℝ :=
  60*x ^ 8*z + 372*x ^ 7*y - 212*x ^ 7*z - 956*x ^ 6*y + 295*x ^ 6*z + 899*x ^ 5*y - 206*x ^ 5*z - 383*x ^ 4*y + 76*x ^ 4*z + 420*x ^ 4 + 73*x ^ 3*y - 14*x ^ 3*z - 214*x ^ 3 - 5*x ^ 2*y + x ^ 2*z + 36*x ^ 2 - 2*x

def g401D (x y z : ℝ) : ℝ :=
  (2 : ℝ) * (2*x - 1) ^ 1 * (3*x - 1) ^ 1 * (4*x - 1) ^ 1 * (5*x - 1) ^ 1 * (6*x - 1) ^ 1 * (7*x - 1) ^ 1

def g401 (x y z : ℝ) : ℝ := g401N x y z / g401D x y z

def g4T1N (x y z : ℝ) : ℝ :=
  852*x ^ 8*z - 732*x ^ 7*y - 2312*x ^ 7*z + 1964*x ^ 6*y + 2431*x ^ 6*z - 2017*x ^ 5*y - 1284*x ^ 5*z + 1023*x ^ 4*y + 362*x ^ 4*z - 420*x ^ 4 - 273*x ^ 3*y - 52*x ^ 3*z + 214*x ^ 3 + 37*x ^ 2*y + 3*x ^ 2*z - 36*x ^ 2 - 2*x*y + 2*x

def g4T1D (x y z : ℝ) : ℝ :=
  (2 : ℝ) * (x - 1) ^ 1 * (2*x - 1) ^ 1 * (3*x - 1) ^ 1 * (4*x - 1) ^ 1 * (5*x - 1) ^ 1 * (6*x - 1) ^ 1 * (7*x - 1) ^ 1

def g4T1 (x y z : ℝ) : ℝ := g4T1N x y z / g4T1D x y z

def g4T0N (x y z : ℝ) : ℝ :=
  -852*x ^ 8*z + 732*x ^ 7*y + 2312*x ^ 7*z - 1964*x ^ 6*y - 2431*x ^ 6*z + 2017*x ^ 5*y + 1284*x ^ 5*z - 1023*x ^ 4*y - 362*x ^ 4*z + 420*x ^ 4 + 273*x ^ 3*y + 52*x ^ 3*z - 214*x ^ 3 - 37*x ^ 2*y - 3*x ^ 2*z + 36*x ^ 2 + 2*x*y - 2*x

def g4T0D (x y z : ℝ) : ℝ :=
  (2 : ℝ) * (x - 1) ^ 1 * (2*x - 1) ^ 1 * (3*x - 1) ^ 1 * (4*x - 1) ^ 1 * (5*x - 1) ^ 1 * (6*x - 1) ^ 1 * (7*x - 1) ^ 1

def g4T0 (x y z : ℝ) : ℝ := g4T0N x y z / g4T0D x y z

def g4F0N (x y z : ℝ) : ℝ :=
  328*x ^ 4*z - 72*x ^ 3*y - 334*x ^ 3*z + 36*x ^ 2*y + 119*x ^ 2*z - 4*x*y - 18*x*z + z

def g4F0D (x y z : ℝ) : ℝ :=
  (8 : ℝ) * (4*x - 1) ^ 1 * (5*x - 1) ^ 1 * (6*x - 1) ^ 1 * (7*x - 1) ^ 1

def g4F0 (x y z : ℝ) : ℝ := g4F0N x y z / g4F0D x y z

variable {N : ℕ}

lemma cast_ne {N a : ℕ} (h : a < N) : (N : ℝ) - a ≠ 0 :=
  sub_ne_zero.2 (by exact_mod_cast (show N ≠ a by omega))

lemma val_K2 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N K2 = 2 / ((N : ℝ) - 1) := by
  have hd : (N : ℝ) - 1 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 1) (by omega)
  have e := eqE1 (N := N) (by omega)
  rw [show Pp N E1 = 1 from Pp_empty (by omega) hm] at e
  rw [eq_div_iff hd]
  linear_combination e

lemma val_P2 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N P2 = Pp N K2 / ((N : ℝ) - 2) := by
  have hd : (N : ℝ) - 2 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 2) (by omega)
  have e := eqK2e (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_K22 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N K22 = (2 * Pp N K2 - 2 * Pp N P2) / ((N : ℝ) - 3) := by
  have hd : (N : ℝ) - 3 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 3) (by omega)
  have e := eqK2 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_P3 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N P3 = (Pp N P2 - Pp N C3) / ((N : ℝ) - 3) := by
  have hd : (N : ℝ) - 3 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 3) (by omega)
  have e := eqP2e (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_PK (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N PK = (2 * Pp N P2 - 2 * Pp N P3) / ((N : ℝ) - 4) := by
  have hd : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have e := eqP2 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_K32 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N K32 = (2 * Pp N K22 - 4 * Pp N PK) / ((N : ℝ) - 5) := by
  have hd : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have e := eqK22 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_CK (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N CK = 2 * Pp N C3 / ((N : ℝ) - 4) := by
  have hd : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have e := eqC3 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_P4 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N P4 = (Pp N P3 - Pp N C4) / ((N : ℝ) - 4) := by
  have hd : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have e := eqP3e (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_PPK (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N PPK = (2 * Pp N P3 - 2 * Pp N P4) / ((N : ℝ) - 5) := by
  have hd : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have e := eqP3 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_PP (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N PP = (Pp N PK - 2 * Pp N P4) / ((N : ℝ) - 5) := by
  have hd : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have e := eqPKe (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_PKK (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N PKK = (2 * Pp N PK - 2 * Pp N PPK - 2 * Pp N PP) / ((N : ℝ) - 6) := by
  have hd : (N : ℝ) - 6 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 6) (by omega)
  have e := eqPK (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

lemma val_K42 (hN : 9 ≤ N) (hm : m2 N ≠ 0) : Pp N K42 = (2 * Pp N K32 - 6 * Pp N PKK) / ((N : ℝ) - 7) := by
  have hd : (N : ℝ) - 7 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 7) (by omega)
  have e := eqK32 (N := N) (by omega)
  rw [eq_div_iff hd]
  linear_combination e

set_option maxHeartbeats 4000000 in
lemma w3_eq (hN : 9 ≤ N) (hm : m2 N ≠ 0) (G : SimpleGraph (Fin N)) (p : ℝ) (Y : Weight (Fin N))
    (hY : Y.y = Ymat G p) : (Wpoly G p).coeff 3 =
      (g301 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 1 + g302 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 2) / N +
      (g3T0 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 0) * pt Y.y C3 / (N : ℝ) ^ 3 := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h1 : (N : ℝ) - 1 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 1) (by omega)
  have h2 : (N : ℝ) - 2 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 2) (by omega)
  have h3 : (N : ℝ) - 3 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 3) (by omega)
  have h4 : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have h5 : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have h6 : (N : ℝ) - 6 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 6) (by omega)
  have h7 : (N : ℝ) - 7 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 7) (by omega)
  rw [coeff3, ← hY]
  rw [full_P3 Y, full_PK Y, full_K32 Y]
  try rw [val_K32 hN hm]
  try rw [val_PK hN hm]
  try rw [val_P3 hN hm]
  try rw [val_K22 hN hm]
  try rw [val_P2 hN hm]
  try rw [val_K2 hN hm]
  generalize Pp N C3 = c3
  generalize Pp N C4 = c4
  generalize pt Y.y C3 = T
  generalize pt Y.y C4 = F
  simp only [qD]
  generalize Y.a = κ
  simp only [g301, g301N, g301D, g302, g302N, g302D, g3T0, g3T0N, g3T0D]
  have q2 : 2 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 2) / N := by field_simp; ring
  have q3 : 3 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 3) / N := by field_simp; ring
  have q4 : 4 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 4) / N := by field_simp; ring
  have q5 : 5 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 5) / N := by field_simp; ring
  have q6 : 6 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 6) / N := by field_simp; ring
  have q7 : 7 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 7) / N := by field_simp; ring
  have q1 : (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 1) / N := by field_simp; ring
  simp only [q1, q2, q3, q4, q5, q6, q7]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
lemma w4_eq (hN : 9 ≤ N) (hm : m2 N ≠ 0) (G : SimpleGraph (Fin N)) (p : ℝ) (Y : Weight (Fin N))
    (hY : Y.y = Ymat G p) : (Wpoly G p).coeff 4 =
      (g401 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 1 + g402 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 2 + g403 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 3) / N +
      (g4T0 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 0 + g4T1 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 1) * pt Y.y C3 / (N : ℝ) ^ 3 +
      (g4F0 (N : ℝ)⁻¹ ((N : ℝ) ^ 3 * Pp N C3) ((N : ℝ) ^ 4 * Pp N C4) * Y.a ^ 0) * pt Y.y C4 / (N : ℝ) ^ 4 := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h1 : (N : ℝ) - 1 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 1) (by omega)
  have h2 : (N : ℝ) - 2 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 2) (by omega)
  have h3 : (N : ℝ) - 3 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 3) (by omega)
  have h4 : (N : ℝ) - 4 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 4) (by omega)
  have h5 : (N : ℝ) - 5 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 5) (by omega)
  have h6 : (N : ℝ) - 6 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 6) (by omega)
  have h7 : (N : ℝ) - 7 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 7) (by omega)
  rw [coeff4, ← hY]
  rw [full_CK Y, full_P4 Y, full_PPK Y, full_PP Y, full_PKK Y, full_K42 Y]
  try rw [val_K42 hN hm]
  try rw [val_PKK hN hm]
  try rw [val_PP hN hm]
  try rw [val_PPK hN hm]
  try rw [val_P4 hN hm]
  try rw [val_CK hN hm]
  try rw [val_K32 hN hm]
  try rw [val_PK hN hm]
  try rw [val_P3 hN hm]
  try rw [val_K22 hN hm]
  try rw [val_P2 hN hm]
  try rw [val_K2 hN hm]
  generalize Pp N C3 = c3
  generalize Pp N C4 = c4
  generalize pt Y.y C3 = T
  generalize pt Y.y C4 = F
  simp only [qD]
  generalize Y.a = κ
  simp only [g401, g401N, g401D, g402, g402N, g402D, g403, g403N, g403D, g4F0, g4F0N, g4F0D, g4T0, g4T0N, g4T0D, g4T1, g4T1N, g4T1D]
  have q2 : 2 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 2) / N := by field_simp; ring
  have q3 : 3 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 3) / N := by field_simp; ring
  have q4 : 4 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 4) / N := by field_simp; ring
  have q5 : 5 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 5) / N := by field_simp; ring
  have q6 : 6 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 6) / N := by field_simp; ring
  have q7 : 7 * (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 7) / N := by field_simp; ring
  have q1 : (N : ℝ)⁻¹ - 1 = -((N : ℝ) - 1) / N := by field_simp; ring
  simp only [q1, q2, q3, q4, q5, q6, q7]
  field_simp
  ring

lemma lim_g302 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g302 q.1 q.2.1 q.2.2) (0, 1, 1) ∧
    g302 0 1 1 = (-1 : ℝ) / 3 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g302N q.1 q.2.1 q.2.2) := by unfold g302N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g302D q.1 q.2.1 q.2.2) := by unfold g302D; fun_prop
  have h0 : g302D 0 1 1 ≠ 0 := by norm_num [g302D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g302, g302N, g302D]⟩

lemma lim_g301 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g301 q.1 q.2.1 q.2.2) (0, 1, 1) ∧
    g301 0 1 1 = (1 : ℝ) / 3 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g301N q.1 q.2.1 q.2.2) := by unfold g301N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g301D q.1 q.2.1 q.2.2) := by unfold g301D; fun_prop
  have h0 : g301D 0 1 1 ≠ 0 := by norm_num [g301D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g301, g301N, g301D]⟩

lemma lim_g3T0 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g3T0 q.1 q.2.1 q.2.2) (0, 1, 1) ∧
    g3T0 0 1 1 = (-1 : ℝ) / 6 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g3T0N q.1 q.2.1 q.2.2) := by unfold g3T0N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g3T0D q.1 q.2.1 q.2.2) := by unfold g3T0D; fun_prop
  have h0 : g3T0D 0 1 1 ≠ 0 := by norm_num [g3T0D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g3T0, g3T0N, g3T0D]⟩

lemma lim_g403 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g403 q.1 q.2.1 q.2.2) (0, 1, 1) ∧
    g403 0 1 1 = (0 : ℝ) / 1 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g403N q.1 q.2.1 q.2.2) := by unfold g403N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g403D q.1 q.2.1 q.2.2) := by unfold g403D; fun_prop
  have h0 : g403D 0 1 1 ≠ 0 := by norm_num [g403D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g403, g403N, g403D]⟩

lemma lim_g402 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g402 q.1 q.2.1 q.2.2) (0, 1, 1) ∧
    g402 0 1 1 = (1 : ℝ) / 2 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g402N q.1 q.2.1 q.2.2) := by unfold g402N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g402D q.1 q.2.1 q.2.2) := by unfold g402D; fun_prop
  have h0 : g402D 0 1 1 ≠ 0 := by norm_num [g402D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g402, g402N, g402D]⟩

lemma lim_g401 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g401 q.1 q.2.1 q.2.2) (0, 1, 1) ∧
    g401 0 1 1 = (0 : ℝ) / 1 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g401N q.1 q.2.1 q.2.2) := by unfold g401N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g401D q.1 q.2.1 q.2.2) := by unfold g401D; fun_prop
  have h0 : g401D 0 1 1 ≠ 0 := by norm_num [g401D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g401, g401N, g401D]⟩

lemma lim_g4T1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g4T1 q.1 q.2.1 q.2.2) (0, 1, 1) ∧
    g4T1 0 1 1 = (0 : ℝ) / 1 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g4T1N q.1 q.2.1 q.2.2) := by unfold g4T1N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g4T1D q.1 q.2.1 q.2.2) := by unfold g4T1D; fun_prop
  have h0 : g4T1D 0 1 1 ≠ 0 := by norm_num [g4T1D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g4T1, g4T1N, g4T1D]⟩

lemma lim_g4T0 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g4T0 q.1 q.2.1 q.2.2) (0, 1, 1) ∧
    g4T0 0 1 1 = (0 : ℝ) / 1 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g4T0N q.1 q.2.1 q.2.2) := by unfold g4T0N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g4T0D q.1 q.2.1 q.2.2) := by unfold g4T0D; fun_prop
  have h0 : g4T0D 0 1 1 ≠ 0 := by norm_num [g4T0D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g4T0, g4T0N, g4T0D]⟩

lemma lim_g4F0 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g4F0 q.1 q.2.1 q.2.2) (0, 1, 1) ∧
    g4F0 0 1 1 = (1 : ℝ) / 8 := by
  have hN : Continuous (fun q : ℝ × ℝ × ℝ => g4F0N q.1 q.2.1 q.2.2) := by unfold g4F0N; fun_prop
  have hD : Continuous (fun q : ℝ × ℝ × ℝ => g4F0D q.1 q.2.1 q.2.2) := by unfold g4F0D; fun_prop
  have h0 : g4F0D 0 1 1 ≠ 0 := by norm_num [g4F0D]
  exact ⟨hN.continuousAt.div hD.continuousAt h0, by norm_num [g4F0, g4F0N, g4F0D]⟩

end

end TwoFactorizations.Dense
