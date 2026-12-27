module

public import HamRows.Steps
public import HamRows.Det.Near
public import HamRows.Norm.Main

/-!
# The determinant of the last row by `T_2` and `T_3`

`h` is the past, `σ` the new row, `s` the length of `h`, `j = n - s - 1`; `j X = M + (I - J / n)` with `M = A° σᵀ`.
-/

@[expose] public section

namespace HamRows.Msq

open Finset Equiv Intercalates

variable {n : ℕ}

/-- `I - J / n`. -/
noncomputable def EE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun c d => (if c = d then 1 else 0) - 1 / n

/-- `A° σᵀ`. -/
noncomputable def MM (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ := fun c d => Ac h c (σ d)

section
variable {h : List (Perm (Fin n))} {σ : Perm (Fin n)} (hh : Rect h) (n0 : 0 < n) (hσ : σ ∈ matchings (hostG h))

theorem sum_cnt_col (hh : Rect h) (s : Fin n) : ∑ c, cnt h c s = h.length := by
  have H := isHost_of_rect hh
  simp only [Det.cnt_eq hh]
  have : ∀ c, (if hostG h c s then (0 : ℝ) else 1) = if ¬hostG h c s then 1 else 0 := fun c => by split_ifs <;> simp_all
  rw [sum_congr rfl fun c _ => this c, sum_boole]
  have := H.sym s
  unfold fS at this
  exact_mod_cast (by convert this : (univ.filter fun c => ¬hostG h c s).card = h.length)

include hh n0 in
theorem MM_row (c : Fin n) : ∑ d, MM h σ c d = 0 := by
  have nR : (n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  unfold MM
  rw [Equiv.sum_comp σ fun s => Ac h c s]
  unfold Ac
  rw [sum_sub_distrib, Det.sum_cnt hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

include hh n0 in
theorem MM_col (d : Fin n) : ∑ c, MM h σ c d = 0 := by
  have nR : (n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  unfold MM Ac
  rw [sum_sub_distrib, sum_cnt_col hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

include hh n0 in
theorem MM_EE : MM h σ * EE n = MM h σ := by
  ext c d
  rw [Matrix.mul_apply]
  unfold EE
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [MM_row hh n0]; ring

include hh n0 in
theorem EE_MM : EE n * MM h σ = MM h σ := by
  ext c d
  rw [Matrix.mul_apply]
  unfold EE
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [MM_col hh n0]; ring

include n0 in
theorem EE_EE : EE n * EE n = EE n := by
  have nR : (n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  ext c d
  rw [Matrix.mul_apply]
  unfold EE
  have e : ∀ x : Fin n, ((if c = x then (1 : ℝ) else 0) - 1 / n) * ((if x = d then 1 else 0) - 1 / n) =
      (if c = x then (if x = d then (1 : ℝ) else 0) else 0) - 1 / n * (if c = x then 1 else 0) - 1 / n * (if x = d then 1 else 0) + 1 / n * (1 / n) := by
    intro x; split_ifs <;> ring
  rw [sum_congr rfl fun x _ => e x, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq, sum_ite_eq, sum_ite_eq',
    if_pos (mem_univ _), if_pos (mem_univ _), if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

include n0 in
theorem tr_EE : (EE n).trace = (n : ℝ) - 1 := by
  have nR : (n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  unfold Matrix.trace Matrix.diag EE
  simp only [if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

include hh n0 hσ in
theorem tr_MM : (MM h σ).trace = -(h.length : ℝ) := by
  have nR : (n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  unfold Matrix.trace Matrix.diag MM
  have e : ∀ c, Ac h c (σ c) = -((h.length : ℝ) / n) := fun c => by
    unfold Ac
    rw [Det.cnt_eq hh, if_pos (mem_matchings.1 hσ c)]; ring
  rw [sum_congr rfl fun c _ => e c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

include hh n0 hσ in
/-- The traces of the powers of `M + I - J / n`. -/
theorem tr_pow : ((MM h σ + EE n) ^ 2).trace = Tr 2 h σ - 2 * h.length + (n - 1) ∧
    ((MM h σ + EE n) ^ 3).trace = Tr 3 h σ + 3 * Tr 2 h σ - 3 * h.length + (n - 1) := by
  have t2 : Tr 2 h σ = (MM h σ ^ 2).trace := rfl
  have t3 : Tr 3 h σ = (MM h σ ^ 3).trace := rfl
  have p2 : (MM h σ + EE n) ^ 2 = MM h σ ^ 2 + 2 • MM h σ + EE n := by
    rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, MM_EE hh n0, EE_MM hh n0, EE_EE n0, sq]; abel
  have p3 : (MM h σ + EE n) ^ 3 = MM h σ ^ 3 + 3 • MM h σ ^ 2 + 3 • MM h σ + EE n := by
    rw [pow_succ, p2, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, EE_EE n0, EE_MM hh n0, smul_mul_assoc,
      smul_mul_assoc, MM_EE hh n0, sq (MM h σ), Matrix.mul_assoc _ _ (EE n), MM_EE hh n0, ← sq, pow_succ (MM h σ) 2]
    abel
  rw [t2, t3, p2, p3]
  have sm : ∀ (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), (k • M).trace = (k : ℝ) * M.trace := fun k M => by rw [Matrix.trace_smul, nsmul_eq_mul]
  simp only [Matrix.trace_add, sm, tr_MM hh n0 hσ, tr_EE n0]
  constructor <;> push_cast <;> ring

include hh n0 hσ in
/-- `X` for the last row. -/
theorem Xz_last (hl : h.length + 1 < n) : Xz (h ++ [σ]) h.length = ((n : ℝ) - h.length - 1)⁻¹ • (MM h σ + EE n) := by
  have nR : (n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  have hh' : Rect (h ++ [σ]) := rect_snoc hh hσ
  ext c d
  rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  unfold Xz MM EE Ac
  rw [row_last, Det.cnt_eq hh', Det.cnt_eq hh, List.length_append, List.length_singleton]
  have q : hostG (h ++ [σ]) c (σ d) ↔ hostG h c (σ d) ∧ ¬c = d := by
    rw [hostG_snoc]; exact and_congr_right fun _ => not_congr σ.injective.eq_iff
  have q2 : c = d → hostG h c (σ d) := fun e => e ▸ mem_matchings.1 hσ c
  push_cast
  rw [inv_mul_eq_div, sub_sub]
  congr 1
  by_cases a : hostG h c (σ d) <;> by_cases b : c = d
  · rw [if_neg (fun x => (q.1 x).2 b), if_pos a, if_pos b]; field_simp; ring
  · rw [if_pos (q.2 ⟨a, b⟩), if_pos a, if_neg b]; field_simp; ring
  · exact absurd (q2 b) a
  · rw [if_neg (fun x => a (q.1 x).1), if_neg a, if_neg b]; field_simp; ring

end

/-- `X` is a contraction if the norm of `A°` is `O(√n)`. -/
theorem op_Xz {h : List (Perm (Fin n))} {C : ℝ} (C0 : 0 < C) (n0 : 0 < n) (ht : 1000 * h.length ≤ n) (sp : Spec C h) (r : ℕ) :
    Det.Op (Xz h r) (2 * C / √n) := by
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 nR
  have ss : √(n : ℝ) * √n = n := Real.mul_self_sqrt nR.le
  have tR : 1000 * (h.length : ℝ) ≤ n := by exact_mod_cast ht
  have j0 : 0 < (n : ℝ) - h.length := by linarith
  intro v
  obtain ⟨w, hw⟩ : ∃ w, w = (Xz h r).mulVec v := ⟨_, rfl⟩
  rw [← hw]
  have w0 := Det.norm2_nonneg w
  have v0 := Det.norm2_nonneg v
  have a := sp w (fun s => v ((row h r).symm s))
  have nv : Spectre.norm2 (fun s => v ((row h r).symm s)) = Spectre.norm2 v := by
    unfold Spectre.norm2
    rw [Equiv.sum_comp (row h r).symm fun d => v d ^ 2]
  have e : ∑ c, ∑ s, w c * Ac h c s * v ((row h r).symm s) = ((n : ℝ) - h.length) * Spectre.norm2 w ^ 2 := by
    rw [Det.norm2_sq, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp (row h r)]
    simp only [Equiv.symm_apply_apply]
    have : w c = (∑ d, Ac h c (row h r d) * v d) / ((n : ℝ) - h.length) := by
      rw [hw]
      unfold Matrix.mulVec dotProduct
      rw [sum_div]
      refine sum_congr rfl fun d _ => ?_
      unfold Xz Ac; ring
    have e2 : ∑ d, w c * Ac h c (row h r d) * v d = w c * ∑ d, Ac h c (row h r d) * v d := by
      rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
    rw [e2]
    have e3 : ∑ d, Ac h c (row h r d) * v d = w c * ((n : ℝ) - h.length) := by rw [this]; field_simp
    rw [e3]; ring
  rw [e, nv] at a
  have h1 := (le_abs_self _).trans a
  have h2 : (n : ℝ) / 2 * (Spectre.norm2 w * Spectre.norm2 w) ≤ C * √n * Spectre.norm2 v * Spectre.norm2 w := by
    have : (n : ℝ) / 2 * (Spectre.norm2 w * Spectre.norm2 w) ≤ ((n : ℝ) - h.length) * (Spectre.norm2 w * Spectre.norm2 w) :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg h.length : (0 : ℝ) ≤ h.length)]) (mul_nonneg w0 w0)
    calc _ ≤ _ := this
      _ = ((n : ℝ) - h.length) * Spectre.norm2 w ^ 2 := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  rcases w0.eq_or_lt with z | z
  · rw [← z]; positivity
  · have h3 : (n : ℝ) / 2 * Spectre.norm2 w ≤ C * √n * Spectre.norm2 v := by
      refine le_of_mul_le_mul_right ?_ z
      calc _ = (n : ℝ) / 2 * (Spectre.norm2 w * Spectre.norm2 w) := by ring
        _ ≤ _ := h2
    have e4 : (n : ℝ) / 2 * (2 * C / √n * Spectre.norm2 v) = C * √n * Spectre.norm2 v := by
      calc _ = n / √n * C * Spectre.norm2 v := by ring
        _ = _ := by rw [Real.div_sqrt]; ring
    rw [← e4] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)

/-- **The logarithm of the determinant of the last row.** -/
theorem log_last {C : ℝ} (C0 : 0 < C) : ∃ K > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → 1000 * (h.length + 1) ≤ n →
    ∀ σ ∈ matchings (hostG h), Spec C (h ++ [σ]) → 0 < detL (h ++ [σ]) h.length ∧ |Real.log (detL (h ++ [σ]) h.length) - 1| ≤ 1 ∧
      |Real.log (detL (h ++ [σ]) h.length) - 1| ≤ K * (1 / n + |Tr 2 h σ| / (n : ℝ) ^ 2 + |Tr 3 h σ| / (n : ℝ) ^ 3) := by
  refine ⟨4 * C ^ 2 + 20, by positivity, max ⌈16 * C ^ 2⌉₊ 1000, fun n hn h hh ht σ hσ sp => ?_⟩
  have hn1 : 1000 ≤ n := (le_max_right _ _).trans hn
  have hn2 : 16 * C ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have nR : (1000 : ℝ) ≤ n := by exact_mod_cast hn1
  have n0 : (0 : ℝ) < n := by linarith
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have hh' : Rect (h ++ [σ]) := rect_snoc hh hσ
  have len : (h ++ [σ]).length = h.length + 1 := by simp
  have ht' : 1000 * (h ++ [σ]).length ≤ n := by rw [len]; exact ht
  have tR : 1000 * ((h.length : ℝ) + 1) ≤ n := by exact_mod_cast ht
  have l0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  have op := op_Xz C0 (by omega) ht' sp h.length
  have a1 : 2 * C / √(n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ s0]
    have : 4 * C ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  obtain ⟨p, l1, l⟩ := Det.logDet n (Xz (h ++ [σ]) h.length) (2 * C / √n) (by positivity) a1 op
  have F := Det.F2_Xz hh' (by omega) ht' h.length
  unfold Det.F2 at F
  refine ⟨p, ?_, ?_⟩
  · rw [Det.trace_Xz hh' (by omega) ht' (by rw [len]; omega), F, len] at l1
    refine l1.trans ?_
    push_cast
    rw [div_le_one (by linarith)]; linarith
  rw [Det.trace_Xz hh' (by omega) ht' (by rw [len]; omega), F, len] at l
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = (n : ℝ) - h.length - 1 := ⟨_, rfl⟩
  have j2 : (n : ℝ) / 2 ≤ j := by rw [hj]; linarith
  have j0 : 0 < j := by linarith
  have X := Xz_last hh (by omega) hσ (by omega)
  rw [← hj] at X
  obtain ⟨p2, p3⟩ := tr_pow hh (by omega) hσ
  have x2 : (Xz (h ++ [σ]) h.length ^ 2).trace = (Tr 2 h σ - 2 * h.length + (n - 1)) / j ^ 2 := by
    rw [X, smul_pow, Matrix.trace_smul, p2, smul_eq_mul, inv_pow]; ring
  have x3 : (Xz (h ++ [σ]) h.length ^ 3).trace = (Tr 3 h σ + 3 * Tr 2 h σ - 3 * h.length + (n - 1)) / j ^ 3 := by
    rw [X, smul_pow, Matrix.trace_smul, p3, smul_eq_mul, inv_pow]; ring
  rw [x2, x3] at l
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = |Tr 2 h σ| := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = |Tr 3 h σ| := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; exact abs_nonneg _
  have b0 : 0 ≤ b := by rw [hb]; exact abs_nonneg _
  have e2 : |(Tr 2 h σ - 2 * h.length + (n - 1)) / j ^ 2| ≤ 4 * (a + n) / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < j ^ 2)]
    have num : |Tr 2 h σ - 2 * h.length + (n - 1)| ≤ a + n := by
      have := abs_le.1 ha.ge
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ (a + n) / ((n : ℝ) / 2) ^ 2 := div_le_div₀ (by linarith) num (by positivity) (pow_le_pow_left₀ (by linarith) j2 2)
      _ = _ := by field_simp; norm_num
  have e3 : |(Tr 3 h σ + 3 * Tr 2 h σ - 3 * h.length + (n - 1)) / j ^ 3| ≤ 8 * (b + 3 * a + n) / (n : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < j ^ 3)]
    have num : |Tr 3 h σ + 3 * Tr 2 h σ - 3 * h.length + (n - 1)| ≤ b + 3 * a + n := by
      have h1 := abs_le.1 ha.ge
      have h2 := abs_le.1 hb.ge
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ (b + 3 * a + n) / ((n : ℝ) / 2) ^ 3 := div_le_div₀ (by linarith) num (by positivity) (pow_le_pow_left₀ (by linarith) j2 3)
      _ = _ := by field_simp; norm_num
  have e4 : (2 * C / √(n : ℝ)) ^ 2 * (((h.length + 1 : ℕ) : ℝ) / ((n : ℝ) - ((h.length + 1 : ℕ) : ℝ))) ≤ 4 * C ^ 2 / n := by
    rw [div_pow, Real.sq_sqrt n0.le, mul_pow]
    have : ((h.length + 1 : ℕ) : ℝ) / ((n : ℝ) - ((h.length + 1 : ℕ) : ℝ)) ≤ 1 := by
      push_cast
      rw [div_le_one (by linarith)]; linarith
    calc _ ≤ 2 ^ 2 * C ^ 2 / n * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have l := l.trans e4
  unfold detL
  rw [← ha, ← hb]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (Tr 2 h σ - 2 * h.length + (n - 1)) / j ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (Tr 3 h σ + 3 * Tr 2 h σ - 3 * h.length + (n - 1)) / j ^ 3 := ⟨_, rfl⟩
  rw [← hu] at e2 l
  rw [← hv] at e3 l
  have main : |Real.log (1 + Xz (h ++ [σ]) h.length).det - 1| ≤ 4 * C ^ 2 / n + 4 * (a + n) / (n : ℝ) ^ 2 + 8 * (b + 3 * a + n) / (n : ℝ) ^ 3 := by
    rw [abs_le] at l e2 e3 ⊢
    constructor <;> linarith [l.1, l.2, e2.1, e2.2, e3.1, e3.2]
  refine main.trans ?_
  have i1 : a / (n : ℝ) ^ 3 ≤ a / (n : ℝ) ^ 2 / 1000 := by
    rw [div_div]
    refine div_le_div_of_nonneg_left a0 (by positivity) ?_
    calc (n : ℝ) ^ 2 * 1000 ≤ (n : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_left nR (by positivity)
      _ = _ := by ring
  have i2 : (n : ℝ) / (n : ℝ) ^ 3 ≤ 1 / n / 1000 := by
    have : (n : ℝ) / (n : ℝ) ^ 3 = 1 / n / n := by field_simp
    rw [this]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) nR
  have i3 : (n : ℝ) / (n : ℝ) ^ 2 = 1 / n := by field_simp
  have pa : 0 ≤ a / (n : ℝ) ^ 2 := by positivity
  have pb : 0 ≤ b / (n : ℝ) ^ 3 := by positivity
  have pn : 0 ≤ 1 / (n : ℝ) := by positivity
  have C2 : 0 ≤ C ^ 2 := sq_nonneg C
  calc _ = 4 * C ^ 2 * (1 / n) + 4 * (a / (n : ℝ) ^ 2) + 4 * (n / (n : ℝ) ^ 2) + 8 * (b / (n : ℝ) ^ 3) + 24 * (a / (n : ℝ) ^ 3) + 8 * (n / (n : ℝ) ^ 3) := by ring
    _ ≤ (4 * C ^ 2 + 20) * (1 / n + a / (n : ℝ) ^ 2 + b / (n : ℝ) ^ 3) := by
        rw [i3]
        nlinarith [mul_nonneg C2 pa, mul_nonneg C2 pb]

end HamRows.Msq
