module

public import RuskeySavage.Statements.Tools
public import RuskeySavage.Tools.SpectralGap

@[expose] public section

/-!
# The walk of a weight
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- One step of a kernel: `(P f)(u) = ∑_v P_{uv} f_v`. -/
def pstep (P : α → α → ℝ) (f : α → ℝ) (u : α) : ℝ := ∑ v, P u v * f v

lemma iterP_succ (P : α → α → ℝ) (j : ℕ) (f : α → ℝ) :
    iterP P (j + 1) f = pstep P (iterP P j f) := rfl

lemma iterP_succ' (P : α → α → ℝ) (j : ℕ) (f : α → ℝ) :
    iterP P (j + 1) f = iterP P j (pstep P f) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterP_succ, ih]; rfl

lemma pstep_add (P : α → α → ℝ) (f g : α → ℝ) :
    pstep P (fun v => f v + g v) = fun u => pstep P f u + pstep P g u := by
  funext u; unfold pstep; rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring

lemma pstep_sub (P : α → α → ℝ) (f g : α → ℝ) :
    pstep P (fun v => f v - g v) = fun u => pstep P f u - pstep P g u := by
  funext u; unfold pstep; rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring

lemma pstep_smul (P : α → α → ℝ) (c : ℝ) (f : α → ℝ) :
    pstep P (fun v => c * f v) = fun u => c * pstep P f u := by
  funext u; unfold pstep; rw [mul_sum]; exact sum_congr rfl fun v _ => by ring

lemma iterP_sub (P : α → α → ℝ) (j : ℕ) (f g : α → ℝ) :
    iterP P j (fun v => f v - g v) = fun u => iterP P j f u - iterP P j g u := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterP_succ, ih, pstep_sub]; rfl

/-- `(P^j f)(u) = ∑_w (P^j)_{uw} f_w`. -/
lemma iterP_eq_sum (P : α → α → ℝ) (j : ℕ) (f : α → ℝ) (u : α) :
    iterP P j f u = ∑ w, iterP P j (fun v => if v = w then 1 else 0) u * f w := by
  induction j generalizing u with
  | zero => simp [iterP]
  | succ j ih =>
    simp only [iterP_succ, pstep]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [ih v, mul_sum]
    exact sum_congr rfl fun w _ => by ring

/-! ## Substochastic kernels -/

section Sub

variable {P : α → α → ℝ}

lemma pstep_mono (hP : ∀ u v, 0 ≤ P u v) {f g : α → ℝ} (h : ∀ v, f v ≤ g v) (u : α) :
    pstep P f u ≤ pstep P g u := sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (hP u v)

lemma pstep_nonneg (hP : ∀ u v, 0 ≤ P u v) {f : α → ℝ} (h : ∀ v, 0 ≤ f v) (u : α) :
    0 ≤ pstep P f u := sum_nonneg fun v _ => mul_nonneg (hP u v) (h v)

lemma iterP_nonneg (hP : ∀ u v, 0 ≤ P u v) {f : α → ℝ} (h : ∀ v, 0 ≤ f v) (j : ℕ) (u : α) :
    0 ≤ iterP P j f u := by
  induction j generalizing u with
  | zero => exact h u
  | succ j ih => exact pstep_nonneg hP ih u

lemma abs_pstep_le (hP : ∀ u v, 0 ≤ P u v) (h1 : ∀ u, ∑ v, P u v ≤ 1) {f : α → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (h : ∀ v, |f v| ≤ m) (u : α) : |pstep P f u| ≤ m := by
  unfold pstep
  calc |∑ v, P u v * f v| ≤ ∑ v, |P u v * f v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, P u v * m := sum_le_sum fun v _ => by
        rw [abs_mul, abs_of_nonneg (hP u v)]; exact mul_le_mul_of_nonneg_left (h v) (hP u v)
    _ = (∑ v, P u v) * m := by rw [sum_mul]
    _ ≤ 1 * m := mul_le_mul_of_nonneg_right (h1 u) hm
    _ = m := one_mul m

lemma abs_iterP_le (hP : ∀ u v, 0 ≤ P u v) (h1 : ∀ u, ∑ v, P u v ≤ 1) {f : α → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (h : ∀ v, |f v| ≤ m) (j : ℕ) (u : α) : |iterP P j f u| ≤ m := by
  induction j generalizing u with
  | zero => exact h u
  | succ j ih => exact abs_pstep_le hP h1 hm ih u

/-- Jensen: `(P f)² ≤ P (f²)`. -/
lemma pstep_sq_le (hP : ∀ u v, 0 ≤ P u v) (h1 : ∀ u, ∑ v, P u v ≤ 1) (f : α → ℝ) (u : α) :
    pstep P f u ^ 2 ≤ pstep P (fun v => f v ^ 2) u := by
  set m := pstep P f u with hm
  have h2 : 0 ≤ ∑ v, P u v * (f v - m) ^ 2 :=
    sum_nonneg fun v _ => mul_nonneg (hP u v) (sq_nonneg _)
  have h3 : ∑ v, P u v * (f v - m) ^ 2 =
      pstep P (fun v => f v ^ 2) u - 2 * m * pstep P f u + (∑ v, P u v) * m ^ 2 := by
    unfold pstep
    rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [h3, ← hm] at h2
  nlinarith [mul_le_mul_of_nonneg_right (h1 u) (sq_nonneg m)]

lemma iterP_sq_le (hP : ∀ u v, 0 ≤ P u v) (h1 : ∀ u, ∑ v, P u v ≤ 1) (f : α → ℝ) (j : ℕ) (u : α) :
    iterP P j f u ^ 2 ≤ iterP P j (fun v => f v ^ 2) u := by
  induction j generalizing u with
  | zero => exact le_rfl
  | succ j ih => exact (pstep_sq_le hP h1 _ u).trans (pstep_mono hP ih u)

end Sub

/-! ## The walk of a weight -/

section Weight

variable {E : Finset (Sym2 α)} {Y : Sym2 α → ℝ}

lemma walkOf_nonneg (hY : IsWeight E Y) (u v : α) : 0 ≤ walkOf Y u v :=
  div_nonneg (hY.nonneg _) (hY.wdeg_nonneg u)

lemma eq_zero_of_wdeg (hY : IsWeight E Y) {u : α} (h : wdeg Y u = 0) (v : α) : Y s(u, v) = 0 :=
  le_antisymm ((hY.le_wdeg u v).trans_eq h) (hY.nonneg _)

lemma wdeg_mul_walkOf (hY : IsWeight E Y) (u v : α) : wdeg Y u * walkOf Y u v = Y s(u, v) := by
  unfold walkOf
  by_cases h : wdeg Y u = 0
  · rw [h, zero_mul, eq_zero_of_wdeg hY h]
  · exact mul_div_cancel₀ _ h

lemma sum_walkOf_le (_hY : IsWeight E Y) (u : α) : ∑ v, walkOf Y u v ≤ 1 := by
  unfold walkOf
  rw [← sum_div]
  exact div_self_le_one (wdeg Y u)

lemma sum_walkOf_eq {u : α} (h : wdeg Y u ≠ 0) : ∑ v, walkOf Y u v = 1 := by
  unfold walkOf
  rw [← sum_div]
  exact div_self h

lemma wdeg_mul_pstep (hY : IsWeight E Y) (f : α → ℝ) (u : α) :
    wdeg Y u * pstep (walkOf Y) f u = ∑ v, Y s(u, v) * f v := by
  unfold pstep
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by rw [← mul_assoc, wdeg_mul_walkOf hY]

/-- The bilinear form `∑_u ∑_v Y_{uv} f_u g_v` is symmetric. -/
lemma sum_sum_swap (Y : Sym2 α → ℝ) (f g : α → ℝ) :
    ∑ u, ∑ v, Y s(u, v) * (f u * g v) = ∑ u, ∑ v, Y s(u, v) * (g u * f v) := by
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [Sym2.eq_swap]; ring

/-- Reversibility: `⟨f, P g⟩_r = ⟨P f, g⟩_r`. -/
lemma pstep_symm (hY : IsWeight E Y) (f g : α → ℝ) :
    ∑ u, wdeg Y u * (f u * pstep (walkOf Y) g u) =
      ∑ u, wdeg Y u * (pstep (walkOf Y) f u * g u) := by
  have h1 : ∀ f g : α → ℝ, ∑ u, wdeg Y u * (f u * pstep (walkOf Y) g u) =
      ∑ u, ∑ v, Y s(u, v) * (f u * g v) := fun f g => sum_congr rfl fun u _ => by
    rw [mul_left_comm, wdeg_mul_pstep hY, mul_sum]
    exact sum_congr rfl fun v _ => by ring
  rw [h1, sum_sum_swap, ← h1]
  exact sum_congr rfl fun u _ => by ring

lemma iterP_symm (hY : IsWeight E Y) (j : ℕ) (f g : α → ℝ) :
    ∑ u, wdeg Y u * (f u * iterP (walkOf Y) j g u) =
      ∑ u, wdeg Y u * (iterP (walkOf Y) j f u * g u) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [iterP_succ, pstep_symm hY, ih, iterP_succ']

/-- The walk preserves `∑_u r_u f_u`. -/
lemma sum_wdeg_pstep (hY : IsWeight E Y) (f : α → ℝ) :
    ∑ u, wdeg Y u * pstep (walkOf Y) f u = ∑ u, wdeg Y u * f u := by
  simp only [wdeg_mul_pstep hY]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul]
  unfold wdeg
  congr 1
  exact sum_congr rfl fun u _ => by rw [Sym2.eq_swap]

lemma sum_wdeg_iterP (hY : IsWeight E Y) (f : α → ℝ) (j : ℕ) :
    ∑ u, wdeg Y u * iterP (walkOf Y) j f u = ∑ u, wdeg Y u * f u := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterP_succ, sum_wdeg_pstep hY, ih]

/-- `∑_u ∑_v Y_{uv} f_u² = ∑_u r_u f_u²`, and the same with `f_v²`. -/
lemma sum_sum_sq (Y : Sym2 α → ℝ) (f : α → ℝ) :
    ∑ u, ∑ v, Y s(u, v) * f u ^ 2 = ∑ u, wdeg Y u * f u ^ 2 ∧
      ∑ u, ∑ v, Y s(u, v) * f v ^ 2 = ∑ u, wdeg Y u * f u ^ 2 := by
  have h : ∑ u, ∑ v, Y s(u, v) * f u ^ 2 = ∑ u, wdeg Y u * f u ^ 2 :=
    sum_congr rfl fun u _ => by rw [← sum_mul]; rfl
  refine ⟨h, ?_⟩
  rw [← h, sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Sym2.eq_swap]

lemma sum_inner_pstep (hY : IsWeight E Y) (f : α → ℝ) :
    ∑ u, wdeg Y u * (f u * pstep (walkOf Y) f u) = ∑ u, ∑ v, Y s(u, v) * (f u * f v) :=
  sum_congr rfl fun u _ => by
    rw [mul_left_comm, wdeg_mul_pstep hY, mul_sum]
    exact sum_congr rfl fun v _ => by ring

/-- `E_Y(f) = ⟨f, (I - P) f⟩_r`. -/
lemma energy_eq_inner (hY : IsWeight E Y) (f : α → ℝ) :
    energy Y f = ∑ u, wdeg Y u * f u ^ 2 - ∑ u, wdeg Y u * (f u * pstep (walkOf Y) f u) := by
  have h1 := two_mul_energy Y f
  have h2 : ∑ u, ∑ v, Y s(u, v) * (f u - f v) ^ 2 =
      ∑ u, ∑ v, Y s(u, v) * f u ^ 2 - 2 * ∑ u, ∑ v, Y s(u, v) * (f u * f v) +
        ∑ u, ∑ v, Y s(u, v) * f v ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [h2, (sum_sum_sq Y f).1, (sum_sum_sq Y f).2] at h1
  rw [sum_inner_pstep hY]
  linarith

/-- `⟨f, (I + P) f⟩_r ≥ 0`. -/
lemma inner_add_nonneg (hY : IsWeight E Y) (f : α → ℝ) :
    0 ≤ ∑ u, wdeg Y u * f u ^ 2 + ∑ u, wdeg Y u * (f u * pstep (walkOf Y) f u) := by
  have h2 : ∑ u, ∑ v, Y s(u, v) * (f u + f v) ^ 2 =
      ∑ u, ∑ v, Y s(u, v) * f u ^ 2 + 2 * ∑ u, ∑ v, Y s(u, v) * (f u * f v) +
        ∑ u, ∑ v, Y s(u, v) * f v ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  have h3 : 0 ≤ ∑ u, ∑ v, Y s(u, v) * (f u + f v) ^ 2 :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (hY.nonneg _) (sq_nonneg _)
  rw [h2, (sum_sum_sq Y f).1, (sum_sum_sq Y f).2] at h3
  rw [sum_inner_pstep hY]
  linarith

lemma energy_nonneg (hY : IsWeight E Y) (f : α → ℝ) : 0 ≤ energy Y f :=
  sum_nonneg fun e _ => mul_nonneg (hY.nonneg e) (sqDiff_nonneg f e)

/-- `‖P f‖_r ≤ ‖f‖_r`. -/
lemma norm_pstep_le (hY : IsWeight E Y) (f : α → ℝ) :
    ∑ u, wdeg Y u * pstep (walkOf Y) f u ^ 2 ≤ ∑ u, wdeg Y u * f u ^ 2 := by
  rw [← sum_wdeg_pstep hY (fun v => f v ^ 2)]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (pstep_sq_le (walkOf_nonneg hY) (sum_walkOf_le hY) f u) (hY.wdeg_nonneg u)

lemma norm_iterP_le (hY : IsWeight E Y) (f : α → ℝ) (j : ℕ) :
    ∑ u, wdeg Y u * iterP (walkOf Y) j f u ^ 2 ≤ ∑ u, wdeg Y u * f u ^ 2 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (norm_pstep_le hY _).trans ih

/-- `‖f - P f‖_r² ≤ 2 E_Y(f)`. -/
lemma norm_sub_pstep_le (hY : IsWeight E Y) (f : α → ℝ) :
    ∑ u, wdeg Y u * (f u - pstep (walkOf Y) f u) ^ 2 ≤ 2 * energy Y f := by
  rw [← two_mul_energy]
  refine sum_le_sum fun u _ => ?_
  by_cases h : wdeg Y u = 0
  · rw [h, zero_mul]
    exact sum_nonneg fun v _ => mul_nonneg (hY.nonneg _) (sq_nonneg _)
  · have h1 : f u - pstep (walkOf Y) f u = pstep (walkOf Y) (fun v => f u - f v) u := by
      unfold pstep
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, sum_walkOf_eq h, one_mul]
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (pstep_sq_le (walkOf_nonneg hY) (sum_walkOf_le hY) _ u)
      (hY.wdeg_nonneg u)).trans_eq ?_
    rw [wdeg_mul_pstep hY]

/-- `‖f - P^j f‖_r² ≤ 2 j² E_Y(f)`. -/
lemma norm_sub_iterP_le (hY : IsWeight E Y) (f : α → ℝ) (j : ℕ) :
    ∑ u, wdeg Y u * (f u - iterP (walkOf Y) j f u) ^ 2 ≤ 2 * (j : ℝ) ^ 2 * energy Y f := by
  have h1 : ∀ u, f u - iterP (walkOf Y) j f u =
      ∑ i ∈ range j, iterP (walkOf Y) i (fun v => f v - pstep (walkOf Y) f v) u := by
    intro u
    have h2 : ∀ i, iterP (walkOf Y) i (fun v => f v - pstep (walkOf Y) f v) u =
        iterP (walkOf Y) i f u - iterP (walkOf Y) (i + 1) f u := fun i => by
      rw [iterP_sub, iterP_succ']
    simp only [h2]
    rw [sum_range_sub' (fun i => iterP (walkOf Y) i f u)]
    rfl
  calc ∑ u, wdeg Y u * (f u - iterP (walkOf Y) j f u) ^ 2
      ≤ ∑ u, wdeg Y u * (j * ∑ i ∈ range j,
          iterP (walkOf Y) i (fun v => f v - pstep (walkOf Y) f v) u ^ 2) :=
        sum_le_sum fun u _ => by
          rw [h1 u]
          refine mul_le_mul_of_nonneg_left ?_ (hY.wdeg_nonneg u)
          have := sq_sum_le_card_mul_sum_sq (s := range j)
            (f := fun i => iterP (walkOf Y) i (fun v => f v - pstep (walkOf Y) f v) u)
          rwa [card_range] at this
    _ = j * ∑ i ∈ range j, ∑ u, wdeg Y u *
          iterP (walkOf Y) i (fun v => f v - pstep (walkOf Y) f v) u ^ 2 := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ j * ∑ _i ∈ range j, 2 * energy Y f := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg j)
        exact (norm_iterP_le hY _ i).trans (norm_sub_pstep_le hY f)
    _ = 2 * (j : ℝ) ^ 2 * energy Y f := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ## Centered functions and the gap -/

/-- For a centered function the constant in `HasGap` can be taken to be zero. -/
lemma gap_centered (hY : IsWeight E Y) {l : ℝ} (hl : 0 ≤ l) (hg : HasGap Y l) {f : α → ℝ}
    (h0 : ∑ u, wdeg Y u * f u = 0) : l * ∑ u, wdeg Y u * f u ^ 2 ≤ energy Y f := by
  obtain ⟨a, ha⟩ := hg f
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hl) ha
  have h1 : ∑ u, wdeg Y u * (f u - a) ^ 2 =
      ∑ u, wdeg Y u * f u ^ 2 - 2 * a * ∑ u, wdeg Y u * f u + (∑ u, wdeg Y u) * a ^ 2 := by
    rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [h1, h0]
  have : 0 ≤ (∑ u, wdeg Y u) * a ^ 2 :=
    mul_nonneg (sum_nonneg fun u _ => hY.wdeg_nonneg u) (sq_nonneg a)
  linarith

/-- `D = (I + P) / 2`. -/
noncomputable def half (Y : Sym2 α → ℝ) (f : α → ℝ) (u : α) : ℝ :=
  (f u + pstep (walkOf Y) f u) / 2

lemma sum_wdeg_half (hY : IsWeight E Y) (f : α → ℝ) :
    ∑ u, wdeg Y u * half Y f u = ∑ u, wdeg Y u * f u := by
  have h : ∀ u, wdeg Y u * half Y f u =
      (wdeg Y u * f u + wdeg Y u * pstep (walkOf Y) f u) / 2 := fun u => by unfold half; ring
  simp only [h]
  rw [← sum_div, sum_add_distrib, sum_wdeg_pstep hY]
  ring

/-- **Contraction without eigenvalues.** If `λ(Y) ≥ l` with `0 ≤ l ≤ 1` and `f` is centered, then
`‖D f‖_r² ≤ (1 - l/2)² ‖f‖_r²`. Expand `⟨f - t D f, D (f - t D f)⟩_r ≥ 0` at `t = 1/(1 - l/2)`. -/
lemma half_sq_le (hY : IsWeight E Y) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hg : HasGap Y l)
    {f : α → ℝ} (h0 : ∑ u, wdeg Y u * f u = 0) :
    ∑ u, wdeg Y u * half Y f u ^ 2 ≤ (1 - l / 2) ^ 2 * ∑ u, wdeg Y u * f u ^ 2 := by
  set q : (α → ℝ) → (α → ℝ) → ℝ := fun a b => ∑ u, wdeg Y u * (a u * half Y b u) with hq
  have hθ : 0 < 1 - l / 2 := by linarith
  -- `q` is symmetric and nonnegative, and `q f f ≤ θ ‖f‖²` for centered `f`
  have hsplit : ∀ a b, q a b =
      (∑ u, wdeg Y u * (a u * b u) + ∑ u, wdeg Y u * (a u * pstep (walkOf Y) b u)) / 2 := by
    intro a b
    simp only [hq, half]
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun u _ => by ring
  have hsymm : ∀ a b, q a b = ∑ u, wdeg Y u * (half Y a u * b u) := by
    intro a b
    rw [hsplit, pstep_symm hY, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun u _ => by unfold half; ring
  have hpos : ∀ a, 0 ≤ q a a := fun a => by
    rw [hsplit]
    have := inner_add_nonneg hY a
    have e : ∑ u, wdeg Y u * (a u * a u) = ∑ u, wdeg Y u * a u ^ 2 :=
      sum_congr rfl fun u _ => by ring
    rw [e]; linarith
  have hle : ∀ a, ∑ u, wdeg Y u * a u = 0 →
      q a a ≤ (1 - l / 2) * ∑ u, wdeg Y u * a u ^ 2 := fun a ha => by
    have h1 := gap_centered hY hl hg ha
    rw [energy_eq_inner hY] at h1
    rw [hsplit]
    have e : ∑ u, wdeg Y u * (a u * a u) = ∑ u, wdeg Y u * a u ^ 2 :=
      sum_congr rfl fun u _ => by ring
    rw [e]; linarith
  set F := ∑ u, wdeg Y u * f u ^ 2
  set N := ∑ u, wdeg Y u * half Y f u ^ 2 with hN
  have hfD : q f (half Y f) = N := by
    rw [hsymm]; exact sum_congr rfl fun u _ => by ring
  have hDf : q (half Y f) f = N := sum_congr rfl fun u _ => by ring
  set t := (1 - l / 2)⁻¹ with ht
  have hexp : q (fun u => f u - t * half Y f u) (fun u => f u - t * half Y f u) =
      q f f - 2 * t * N + t ^ 2 * q (half Y f) (half Y f) := by
    have hlin : ∀ u, half Y (fun u => f u - t * half Y f u) u =
        half Y f u - t * half Y (half Y f) u := fun u => by
      change (f u - t * half Y f u + pstep (walkOf Y) (fun u => f u - t * half Y f u) u) / 2 =
        (f u + pstep (walkOf Y) f u) / 2 - t * ((half Y f u + pstep (walkOf Y) (half Y f) u) / 2)
      rw [pstep_sub, pstep_smul]
      ring
    have : q (fun u => f u - t * half Y f u) (fun u => f u - t * half Y f u) =
        q f f - t * q f (half Y f) - t * q (half Y f) f + t ^ 2 * q (half Y f) (half Y f) := by
      simp only [hq, hlin]
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by ring
    rw [this, hfD, hDf]; ring
  have h1 := hpos fun u => f u - t * half Y f u
  rw [hexp] at h1
  have h2 := hle f h0
  have h3 := hle (half Y f) (by rw [sum_wdeg_half hY, h0])
  have ht0 : 0 < t := inv_pos.2 hθ
  have htθ : t * (1 - l / 2) = 1 := inv_mul_cancel₀ hθ.ne'
  have h4 : t ^ 2 * q (half Y f) (half Y f) ≤ t * N := by
    calc t ^ 2 * q (half Y f) (half Y f) ≤ t ^ 2 * ((1 - l / 2) * N) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
      _ = t * (t * (1 - l / 2)) * N := by ring
      _ = t * N := by rw [htθ, mul_one]
  have h5 : t * N ≤ (1 - l / 2) * F := by linarith
  calc N = (1 - l / 2) * (t * N) := by rw [← mul_assoc, mul_comm (1 - l / 2) t, htθ, one_mul]
    _ ≤ (1 - l / 2) * ((1 - l / 2) * F) := mul_le_mul_of_nonneg_left h5 hθ.le
    _ = (1 - l / 2) ^ 2 * F := by ring

lemma half_iter_sq_le (hY : IsWeight E Y) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hg : HasGap Y l)
    {f : α → ℝ} (h0 : ∑ u, wdeg Y u * f u = 0) (s : ℕ) :
    ∑ u, wdeg Y u * ((half Y)^[s] f) u ^ 2 ≤
      ((1 - l / 2) ^ s) ^ 2 * ∑ u, wdeg Y u * f u ^ 2 ∧
      ∑ u, wdeg Y u * ((half Y)^[s] f) u = 0 := by
  induction s with
  | zero => simpa using h0
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, by rw [sum_wdeg_half hY]; exact ih.2⟩
    refine (half_sq_le hY hl hl1 hg ih.2).trans ?_
    refine (mul_le_mul_of_nonneg_left ih.1 (sq_nonneg _)).trans_eq ?_
    ring

end Weight

end Combined.Proofs
