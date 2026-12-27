module

public import HamRows.Trace.Sums
public import HamRows.Det.Near
public import HamRows.Norm.Main

/-!
# `T_2` and `T_3` as polynomials in the centred indicators

`A° Mᵀ = -P + A° ξᵀ`, `P = A° A°ᵀ / j`, for each perfect matching `M` of the host.
-/

@[expose] public section

namespace HamRows.Trc

open Finset Equiv Intercalates

variable {n : ℕ}

/-- The centred indicator, zero outside the host. -/
noncomputable def ce (h : List (Perm (Fin n))) (e : Fin n × Fin n) (σ : Perm (Fin n)) : ℝ :=
  if hostG h e.1 e.2 then me ((n : ℝ) - h.length) e σ else 0

/-- `A - (t / n) J` as a matrix. -/
noncomputable def AA (h : List (Perm (Fin n))) : Matrix (Fin n) (Fin n) ℝ := fun c s => Ac h c s

/-- `P = A° A°ᵀ / j`. -/
noncomputable def PP (h : List (Perm (Fin n))) : Matrix (Fin n) (Fin n) ℝ := fun c d => (∑ s, Ac h c s * Ac h d s) / ((n : ℝ) - h.length)

/-- `B ξᵀ`. -/
noncomputable def YY (h : List (Perm (Fin n))) (σ : Perm (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun c d => ∑ s, B c s * ce h (d, s) σ

section
variable {h : List (Perm (Fin n))} {σ : Perm (Fin n)}

theorem sum_Ac (hh : Rect h) (n0 : 0 < n) (c : Fin n) : ∑ s, Ac h c s = 0 := by
  have nR : (n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  unfold Ac
  rw [sum_sub_distrib, Det.sum_cnt hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

/-- **The decomposition.** -/
theorem decomp (hh : Rect h) (n0 : 0 < n) (hσ : σ ∈ matchings (hostG h)) :
    (show Matrix (Fin n) (Fin n) ℝ from fun c d => Ac h c (σ d)) = -PP h + YY h σ (AA h) := by
  ext c d
  rw [Matrix.add_apply, Matrix.neg_apply]
  unfold PP YY AA
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = 1 / ((n : ℝ) - h.length) := ⟨_, rfl⟩
  have e : ∀ s, Ac h c s * ce h (d, s) σ = (if σ d = s then Ac h c s else 0) - i * (Ac h c s * (1 - (h.length : ℝ) / n)) + i * (Ac h c s * Ac h d s) := by
    intro s
    have q : Ac h d s = (if hostG h d s then 0 else 1) - (h.length : ℝ) / n := by unfold Ac; rw [Det.cnt_eq hh]
    rw [q]
    unfold ce me
    rw [← hi]
    simp only
    by_cases g : hostG h d s
    · rw [if_pos g, if_pos g]; split_ifs <;> ring
    · have ne : ¬σ d = s := fun e => g (e ▸ mem_matchings.1 hσ d)
      rw [if_neg g, if_neg g, if_neg ne]; ring
  rw [sum_congr rfl fun s _ => e s, sum_add_distrib, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _), ← mul_sum, ← mul_sum, ← sum_mul,
    sum_Ac hh n0]
  show Ac h c (σ d) = _
  rw [hi]; ring

/-! ## Traces -/

theorem YY_eq (B : Matrix (Fin n) (Fin n) ℝ) : YY h σ B = B * (show Matrix (Fin n) (Fin n) ℝ from fun s d => ce h (d, s) σ) := by
  ext c d; rw [Matrix.mul_apply]; rfl

theorem mul_YY (Q B : Matrix (Fin n) (Fin n) ℝ) : Q * YY h σ B = YY h σ (Q * B) := by rw [YY_eq, YY_eq, Matrix.mul_assoc]

theorem trace_YY (B : Matrix (Fin n) (Fin n) ℝ) : (YY h σ B).trace = ∑ e : Fin n × Fin n, B e.1 e.2 * ce h e σ := by
  rw [Fintype.sum_prod_type]; rfl

theorem YY_mul (B D : Matrix (Fin n) (Fin n) ℝ) (c s : Fin n) : (YY h σ B * D) c s = ∑ a : Fin n × Fin n, B c a.2 * D a.1 s * ce h a σ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  unfold YY
  rw [sum_mul]
  exact sum_congr rfl fun s' _ => by ring

theorem trace_YYYY (B D : Matrix (Fin n) (Fin n) ℝ) : (YY h σ B * YY h σ D).trace =
    ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, B b.1 a.2 * D a.1 b.2 * (ce h a σ * ce h b σ) := by
  rw [mul_YY, trace_YY, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [YY_mul, sum_mul]
  exact sum_congr rfl fun a _ => by ring

theorem trace_three (B : Matrix (Fin n) (Fin n) ℝ) : (YY h σ B * YY h σ B * YY h σ B).trace =
    ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n, B c.1 a.2 * B a.1 b.2 * B b.1 c.2 * (ce h a σ * ce h b σ * ce h c σ) := by
  rw [mul_YY, trace_YY, mul_YY]
  have e : ∀ c : Fin n × Fin n, (YY h σ (YY h σ B * B) * B) c.1 c.2 * ce h c σ =
      ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, B c.1 a.2 * B a.1 b.2 * B b.1 c.2 * (ce h a σ * ce h b σ * ce h c σ) := by
    intro c
    rw [YY_mul, sum_mul, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [YY_mul, sum_mul, sum_mul, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [sum_congr rfl fun c _ => e c, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

theorem Tr_two (hh : Rect h) (n0 : 0 < n) (hσ : σ ∈ matchings (hostG h)) : Tr 2 h σ =
    (PP h * PP h).trace - 2 * ∑ e : Fin n × Fin n, (PP h * AA h) e.1 e.2 * ce h e σ +
      ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, AA h b.1 a.2 * AA h a.1 b.2 * (ce h a σ * ce h b σ) := by
  unfold Tr
  rw [decomp hh n0 hσ, ← trace_YYYY, ← trace_YY, ← mul_YY]
  generalize PP h = P
  generalize YY h σ (AA h) = Y
  have e : (-P + Y) ^ 2 = P * P - P * Y - Y * P + Y * Y := by noncomm_ring
  rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Y P]; ring

theorem Tr_three (hh : Rect h) (n0 : 0 < n) (hσ : σ ∈ matchings (hostG h)) : Tr 3 h σ =
    -(PP h * (PP h * PP h)).trace + 3 * ∑ e : Fin n × Fin n, (PP h * PP h * AA h) e.1 e.2 * ce h e σ -
      3 * ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, (PP h * AA h) b.1 a.2 * AA h a.1 b.2 * (ce h a σ * ce h b σ) +
      ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n, AA h c.1 a.2 * AA h a.1 b.2 * AA h b.1 c.2 *
        (ce h a σ * ce h b σ * ce h c σ) := by
  unfold Tr
  rw [decomp hh n0 hσ, ← trace_three, ← trace_YYYY, ← trace_YY, ← mul_YY, ← mul_YY]
  generalize PP h = P
  generalize YY h σ (AA h) = Y
  have e : (-P + Y) ^ 3 = -(P * (P * P)) + P * P * Y + P * Y * P + Y * P * P - P * Y * Y - Y * P * Y - Y * Y * P + Y * Y * Y := by noncomm_ring
  have t1 : (P * Y * P).trace = (P * P * Y).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have t2 : (Y * P * P).trace = (P * P * Y).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have t3 : (Y * P * Y).trace = (P * Y * Y).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have t4 : (Y * Y * P).trace = (P * Y * Y).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, t1, t2, t3, t4]; ring

end

end HamRows.Trc
