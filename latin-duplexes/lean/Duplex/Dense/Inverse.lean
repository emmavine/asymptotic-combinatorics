module

public import Duplex.Dense.Basic

@[expose] public section

/-!
# The inverse of the degrees on a dense domain

`Dense L act D ρ g` collects the hypotheses: a domain `D` inside the active letters, a reference density `ρ` on the whole
square with sums `n` at the active letters, a small loss outside `D`, and a spectral gap `g`. Then the degrees of a weight
on `D` can be corrected by additive functions, with bounds in maximum norm and in norm one.
-/

namespace Duplex
open Finset ProperPlex ProperPlex.LatinParity
open _root_.Duplex.Dense (Letter Cell Phase)

noncomputable section

variable {n : ℕ} {L : Square n}

/-- The sum of the products of the values at two different letters of a cell, over ordered pairs. -/
def Dense.cross (L : Square n) (X : Letter n → ℝ) (e : Cell n) : ℝ :=
  cellSum (latin L) X e ^ 2 - ∑ v ∈ latin L e, X v ^ 2

structure Dense (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) (ρ : Cell n → ℝ) (g : ℝ) : Prop where
  square : Duplex.IsLatin L
  pos : 0 < n
  gap_pos : 0 < g
  gap_le : g ≤ 1
  /-- The cells of the domain have three active letters. -/
  inside : ∀ e ∈ D, latin L e ⊆ act
  many : ∀ i, (n : ℝ) / 2 ≤ #{v ∈ act | v.1 = i}
  nonneg : ∀ e, 0 ≤ ρ e
  le : ∀ e, ρ e ≤ 7
  /-- Sums over the whole square, before the losses. -/
  degree : ∀ v ∈ act, ∑ e with v ∈ latin L e, ρ e = n
  loss : ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, ρ e ≤ g * n / 10
  gap : ∀ X : Letter n → ℝ, (∀ v ∉ act, X v = 0) → -((1 - g) * n * ∑ v, X v ^ 2) ≤ ∑ e, (ρ e - 1) * Dense.cross L X e

namespace Dense

/-! ## Balanced functions -/

/-- Functions on the active letters with the same total on the three types. -/
def balanced (act : Finset (Letter n)) : Submodule ℝ (Letter n → ℝ) where
  carrier := {y | (∀ v ∉ act, y v = 0) ∧ ∀ i j, ∑ x, y (i, x) = ∑ x, y (j, x)}
  zero_mem' := by simp
  add_mem' := by
    rintro y z ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun v hv => by simp [h1 v hv, h3 v hv], fun i j => by simp only [Pi.add_apply, sum_add_distrib, h2 i j, h4 i j]⟩
  smul_mem' := by
    rintro c y ⟨h1, h2⟩
    exact ⟨fun v hv => by simp [h1 v hv], fun i j => by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h2 i j]⟩

/-- Sums at the letters of a function on the domain. -/
def sums (L : Square n) (D : Finset (Cell n)) : (Cell n → ℝ) →ₗ[ℝ] (Letter n → ℝ) where
  toFun z v := ∑ e ∈ D with v ∈ latin L e, z e
  map_add' _ _ := by ext; simp [sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum]

theorem sums_apply (D : Finset (Cell n)) (z : Cell n → ℝ) (v : Letter n) :
    sums L D z v = ∑ e ∈ D with v ∈ latin L e, z e := rfl

/-- Summation by parts. -/
theorem pairing (D : Finset (Cell n)) (z : Cell n → ℝ) (b : Letter n → ℝ) :
    ∑ v, b v * sums L D z v = ∑ e ∈ D, z e * cellSum (latin L) b e := by
  simp only [cellSum, mul_sum, sums_apply]
  rw [swap D fun e v => z e * b v]
  exact sum_congr rfl fun v _ => sum_congr rfl fun e _ => mul_comm _ _

theorem sums_total (D : Finset (Cell n)) (z : Cell n → ℝ) (i : Fin 3) :
    ∑ x, sums L D z (i, x) = ∑ e ∈ D, z e := by
  simp only [sums_apply, sum_filter, mem_latin]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by simp

theorem sum_pair (hL : Duplex.IsLatin L) {i b : Fin 3} (h : i ≠ b) (f k : Fin n → ℝ) :
    ∑ e, f (label L i e) * k (label L b e) = (∑ x, f x) * ∑ y, k y := by
  rw [((proper hL).labels i b h).sum_comp fun p : Fin n × Fin n => f p.1 * k p.2, Fintype.sum_prod_type, sum_mul_sum]

theorem cross_eq (X : Letter n → ℝ) (e : Cell n) : cross L X e =
    2 * (X (0, label L 0 e) * X (1, label L 1 e)) + 2 * (X (1, label L 1 e) * X (2, label L 2 e)) +
      2 * (X (0, label L 0 e) * X (2, label L 2 e)) := by
  have h := cell_total (L := L) (fun v => X v ^ 2) e
  rw [cellSum] at h
  rw [cross, h, cell_total, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

theorem sum_cross (hL : Duplex.IsLatin L) {X : Letter n → ℝ} (h : ∀ i j, ∑ x, X (i, x) = ∑ x, X (j, x)) :
    0 ≤ ∑ e, cross L X e := by
  have h1 {i b : Fin 3} (hib : i ≠ b) := sum_pair hL hib (fun x => X (i, x)) (fun x => X (b, x))
  simp only [cross_eq, sum_add_distrib, ← mul_sum]
  rw [h1 (by decide : (0 : Fin 3) ≠ 1), h1 (by decide : (1 : Fin 3) ≠ 2), h1 (by decide : (0 : Fin 3) ≠ 2), h 1 0, h 2 0]
  nlinarith [mul_self_nonneg (∑ x, X (0, x))]

theorem sq_cell_le (X : Letter n → ℝ) (e : Cell n) : cellSum (latin L) X e ^ 2 ≤ 3 * ∑ v ∈ latin L e, X v ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := latin L e) (f := X)
  rw [three] at h
  exact_mod_cast h

variable {act : Finset (Letter n)} {D : Finset (Cell n)} {ρ : Cell n → ℝ} {g : ℝ}

theorem sums_balanced (h : Dense L act D ρ g) (z : Cell n → ℝ) : sums L D z ∈ balanced act := by
  refine ⟨fun v hv => ?_, fun i j => by rw [sums_total, sums_total]⟩
  rw [sums_apply, filter_false_of_mem fun e he hm => hv (h.inside e he hm), sum_empty]

theorem npos (h : Dense L act D ρ g) : (0 : ℝ) < n := by exact_mod_cast h.pos

/-- The quadratic form of the degrees is bounded below on balanced functions. -/
theorem coercive (h : Dense L act D ρ g) {w : Cell n → ℝ} (hw : ∀ e ∈ D, ρ e / 7 ≤ w e) {X : Letter n → ℝ}
    (hX : X ∈ balanced act) : g * n / 10 * ∑ v, X v ^ 2 ≤ ∑ e ∈ D, w e * cellSum (latin L) X e ^ 2 := by
  have hn := h.npos
  have h1 : ∑ e, ρ e * ∑ v ∈ latin L e, X v ^ 2 = n * ∑ v, X v ^ 2 := by
    simp only [mul_sum]
    rw [swap]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_mul]
    by_cases hv : v ∈ act
    · rw [h.degree v hv]
    · rw [hX.1 v hv]; simp
  have h2 : ∑ e, ρ e * cellSum (latin L) X e ^ 2 =
      ∑ e, ρ e * (∑ v ∈ latin L e, X v ^ 2) + ∑ e, (ρ e - 1) * cross L X e + ∑ e, cross L X e := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [cross]; ring
  have h3 : ∑ e with e ∉ D, ρ e * cellSum (latin L) X e ^ 2 ≤ 3 * (g * n / 10) * ∑ v, X v ^ 2 := by
    calc _ ≤ ∑ e with e ∉ D, ∑ v ∈ latin L e, 3 * (ρ e * X v ^ 2) := by
          refine sum_le_sum fun e _ => ?_
          rw [← mul_sum, ← mul_sum]
          nlinarith [mul_le_mul_of_nonneg_left (sq_cell_le (L := L) X e) (h.nonneg e)]
      _ = ∑ v, 3 * ((∑ e with v ∈ latin L e ∧ e ∉ D, ρ e) * X v ^ 2) := by
          rw [swap]
          refine sum_congr rfl fun v _ => ?_
          rw [sum_mul, mul_sum, filter_filter]
          exact sum_congr (by ext; simp [and_comm]) fun _ _ => rfl
      _ ≤ _ := by
          rw [mul_assoc, mul_sum, mul_sum]
          refine sum_le_sum fun v _ => ?_
          by_cases hv : v ∈ act
          · nlinarith [mul_le_mul_of_nonneg_right (h.loss v hv) (sq_nonneg (X v))]
          · rw [hX.1 v hv]; simp
  have h4 : ∑ e, ρ e * cellSum (latin L) X e ^ 2 =
      ∑ e ∈ D, ρ e * cellSum (latin L) X e ^ 2 + ∑ e with e ∉ D, ρ e * cellSum (latin L) X e ^ 2 := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ D)]
    simp
  have h5 : ∑ e ∈ D, ρ e * cellSum (latin L) X e ^ 2 ≤ 7 * ∑ e ∈ D, w e * cellSum (latin L) X e ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun e he => by nlinarith [mul_le_mul_of_nonneg_right (hw e he) (sq_nonneg (cellSum (latin L) X e))]
  have h6 := h.gap X hX.1
  have h7 := sum_cross h.square hX.2
  have h8 : 0 ≤ g * n * ∑ v, X v ^ 2 := mul_nonneg (mul_nonneg h.gap_pos.le hn.le) (sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith

/-- The degrees of an additive function with weight `w`. -/
def act_map (L : Square n) (D : Finset (Cell n)) (w : Cell n → ℝ) : (Letter n → ℝ) →ₗ[ℝ] (Letter n → ℝ) where
  toFun b := sums L D fun e => w e * cellSum (latin L) b e
  map_add' a b := by
    rw [← map_add]
    congr 1
    ext e
    simp [cell_add, mul_add]
  map_smul' c b := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext e
    simp only [cellSum, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem act_map_apply (D : Finset (Cell n)) (w : Cell n → ℝ) (b : Letter n → ℝ) :
    act_map L D w b = sums L D fun e => w e * cellSum (latin L) b e := rfl

theorem quad (D : Finset (Cell n)) (w : Cell n → ℝ) (a b : Letter n → ℝ) :
    ∑ v, a v * act_map L D w b v = ∑ e ∈ D, w e * (cellSum (latin L) b e * cellSum (latin L) a e) := by
  rw [act_map_apply, pairing]
  exact sum_congr rfl fun _ _ => by ring

theorem quad_symm (D : Finset (Cell n)) (w : Cell n → ℝ) (a b : Letter n → ℝ) :
    ∑ v, a v * act_map L D w b v = ∑ v, act_map L D w a v * b v := by
  rw [quad, sum_congr rfl fun v _ => mul_comm (act_map L D w a v) (b v), quad]
  exact sum_congr rfl fun _ _ => by ring

theorem eq_zero (h : Dense L act D ρ g) {w : Cell n → ℝ} (hw : ∀ e ∈ D, ρ e / 7 ≤ w e) {X : Letter n → ℝ}
    (hX : X ∈ balanced act) (h0 : act_map L D w X = 0) : X = 0 := by
  have h1 := h.coercive hw hX
  have h2 := quad (L := L) D w X X
  simp only [h0, Pi.zero_apply, mul_zero, sum_const_zero] at h2
  have h3 : ∑ e ∈ D, w e * cellSum (latin L) X e ^ 2 = 0 := by
    rw [h2]
    exact sum_congr rfl fun _ _ => by ring
  rw [h3] at h1
  have h4 : 0 < g * n / 10 := by have := h.npos; have := h.gap_pos; positivity
  have h5 : ∑ v, X v ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 h4) (sum_nonneg fun _ _ => sq_nonneg _)
  funext v
  exact pow_eq_zero_iff two_ne_zero |>.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h5 v (mem_univ v))

/-- Constant of the bounds of the inverse. -/
def bound (g : ℝ) : ℝ := 7000 / g

theorem bound_pos (h : Dense L act D ρ g) : 0 < bound g := div_pos (by norm_num) h.gap_pos

theorem card_letters_real : ((Fintype.card (Letter n) : ℕ) : ℝ) = 3 * n := by simp

/-- The bound in maximum norm, for a balanced solution. -/
theorem sup_le (h : Dense L act D ρ g) {w : Cell n → ℝ} (hw : ∀ e ∈ D, ρ e / 7 ≤ w e) (hw' : ∀ e ∈ D, w e ≤ 7)
    {b : Letter n → ℝ} (hb : b ∈ balanced act) {M : ℝ} (hM : ∀ v, |act_map L D w b v| ≤ M) (v : Letter n) :
    |b v| ≤ 1700 / g / n * M := by
  have hn := h.npos
  have hg := h.gap_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM v)
  have hw0 : ∀ e ∈ D, 0 ≤ w e := fun e he => (div_nonneg (h.nonneg e) (by norm_num)).trans (hw e he)
  set y := act_map L D w b with hy
  set B := ∑ v, b v ^ 2 with hB
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hv : v ∈ act
  swap
  · rw [hb.1 v hv, abs_zero]; positivity
  have h1 : g * n / 10 * B ≤ ∑ v, b v * y v := by
    refine (h.coercive hw hb).trans_eq ?_
    rw [hy, quad]
    exact sum_congr rfl fun _ _ => by ring
  have h2 : ∑ v, b v * y v ≤ g * n / 20 * B + 5 / (g * n) * (3 * n * M ^ 2) := by
    have : ∀ v, b v * y v ≤ g * n / 20 * b v ^ 2 + 5 / (g * n) * M ^ 2 := fun v => by
      have h3 : y v ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM v) 2
      have h4 : 5 / (g * n) * y v ^ 2 ≤ 5 / (g * n) * M ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : 0 ≤ g * n / 20 * (b v - 10 / (g * n) * y v) ^ 2 := by positivity
      have h6 : g * n / 20 * (b v - 10 / (g * n) * y v) ^ 2 = g * n / 20 * b v ^ 2 - b v * y v + 5 / (g * n) * y v ^ 2 := by
        field_simp
        ring
      linarith
    refine (sum_le_sum fun v _ => this v).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, card_letters_real]
    ring
  have h3 : B ≤ 300 * M ^ 2 / (g ^ 2 * n) := by
    rw [le_div_iff₀ (by positivity)]
    have h4 : g * n / 20 * B ≤ 15 * M ^ 2 / g := by
      have : 5 / (g * n) * (3 * n * M ^ 2) = 15 * M ^ 2 / g := by field_simp; ring
      linarith
    rw [le_div_iff₀ hg] at h4
    nlinarith
  have h4 : ∑ v, |b v| ≤ 30 * M / g := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => |b v|)
    simp only [sq_abs, card_univ, card_letters_real] at h5
    refine h5.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_)
    field_simp
    ring
  have h5 : y v = b v * (∑ e ∈ D with v ∈ latin L e, w e) +
      ∑ e ∈ D with v ∈ latin L e, w e * ∑ u ∈ (latin L e).erase v, b u := by
    rw [hy, act_map_apply, sums_apply, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    rw [cellSum, ← add_sum_erase _ _ (mem_filter.mp he).2]
    ring
  have h6 : |∑ e ∈ D with v ∈ latin L e, w e * ∑ u ∈ (latin L e).erase v, b u| ≤ 7 * (30 * M / g) := by
    calc _ ≤ ∑ e ∈ D with v ∈ latin L e, 7 * ∑ u ∈ (latin L e).erase v, |b u| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
          have he' := (mem_filter.mp he).1
          rw [abs_mul, abs_of_nonneg (hw0 e he')]
          exact mul_le_mul (hw' e he') (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ((others_le h.square v (fun e he => (mem_filter.mp he).2)
            fun u => abs_nonneg (b u)).trans h4) (by norm_num)
  have h7 : (n : ℝ) / 8 ≤ ∑ e ∈ D with v ∈ latin L e, w e := by
    have h8 := h.degree v hv
    have h9 := h.loss v hv
    rw [← sum_filter_add_sum_filter_not _ (· ∈ D), filter_filter, filter_filter] at h8
    have h10 : ∑ e with v ∈ latin L e ∧ e ∈ D, ρ e ≤ 7 * ∑ e ∈ D with v ∈ latin L e, w e := by
      rw [mul_sum, show ({e | v ∈ latin L e ∧ e ∈ D} : Finset (Cell n)) = {e ∈ D | v ∈ latin L e} by ext; simp [and_comm]]
      exact sum_le_sum fun e he => by linarith [hw e (mem_filter.mp he).1]
    nlinarith [mul_le_mul_of_nonneg_right h.gap_le hn.le]
  have h8 : |b v| * (n / 8) ≤ M + 7 * (30 * M / g) := by
    have h9 : |b v| * (n / 8) ≤ |b v * ∑ e ∈ D with v ∈ latin L e, w e| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h7.trans (le_abs_self _)) (abs_nonneg _)
    have h10 : b v * (∑ e ∈ D with v ∈ latin L e, w e) =
        y v - ∑ e ∈ D with v ∈ latin L e, w e * ∑ u ∈ (latin L e).erase v, b u := by rw [h5]; ring
    rw [h10] at h9
    exact h9.trans ((abs_sub _ _).trans (add_le_add (hM v) h6))
  have h9 : M ≤ M / g := le_div_self hM0 hg h.gap_le
  rw [show 1700 / g / n * M = (1700 * (M / g)) / n by ring, le_div_iff₀ hn]
  have h10 : 7 * (30 * M / g) = 210 * (M / g) := by ring
  have h11 : 0 ≤ M / g := by positivity
  nlinarith

/-- Every function on the active letters is balanced up to a gauge. -/
theorem exists_balance (h : Dense L act D ρ g) (s : Letter n → ℝ) :
    ∃ γ : Fin 3 → ℝ, ∑ i, γ i = 0 ∧ (fun v => if v ∈ act then s v - γ v.1 else 0) ∈ balanced act ∧
      ∀ M, (∀ v, |s v| ≤ M) → ∀ i, |γ i| ≤ 3 * M := by
  have hn := h.npos
  let a (i : Fin 3) : ℝ := #{x | (i, x) ∈ act}
  let S (i : Fin 3) : ℝ := ∑ x with (i, x) ∈ act, s (i, x)
  have ha (i : Fin 3) : (n : ℝ) / 2 ≤ a i := by
    refine (h.many i).trans_eq ?_
    change ((#{v ∈ act | v.1 = i} : ℕ) : ℝ) = ((#{x | (i, x) ∈ act} : ℕ) : ℝ)
    refine congrArg Nat.cast (card_bij (s := {x | (i, x) ∈ act}) (fun x _ => (i, x)) (fun x hx => by simpa using hx) (fun _ _ _ _ he => (Prod.ext_iff.mp he).2)
      fun v hv => ?_).symm
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    exact ⟨v.2, by simpa [← h2] using h1, by rw [← h2]⟩
  have ha' (i : Fin 3) : a i ≤ n := by
    have := card_le_univ ({x | (i, x) ∈ act} : Finset (Fin n))
    rw [Fintype.card_fin] at this
    exact Nat.cast_le.mpr this
  have ha0 (i : Fin 3) : 0 < a i := lt_of_lt_of_le (by positivity) (ha i)
  have hq : 0 < ∑ i, 1 / a i := sum_pos (fun i _ => one_div_pos.mpr (ha0 i)) univ_nonempty
  set t := (∑ i, S i / a i) / ∑ i, 1 / a i with ht
  refine ⟨fun i => (S i - t) / a i, ?_, ⟨fun v hv => if_neg hv, ?_⟩, ?_⟩
  · have h1 : t * ∑ i, 1 / a i = ∑ i, S i / a i := div_mul_cancel₀ _ hq.ne'
    simp only [sub_div, sum_sub_distrib]
    rw [← h1, mul_sum, sub_eq_zero]
    exact sum_congr rfl fun _ _ => by ring
  · have h1 (i : Fin 3) : ∑ x, (if (i, x) ∈ act then s (i, x) - (S i - t) / a i else 0) = t := by
      rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul]
      change S i - a i * ((S i - t) / a i) = t
      rw [mul_div_cancel₀ _ (ha0 i).ne']
      ring
    exact fun i j => (h1 i).trans (h1 j).symm
  · intro M hM i
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (i, ⟨0, h.pos⟩))
    have h1 (i : Fin 3) : |S i / a i| ≤ M := by
      rw [abs_div, abs_of_pos (ha0 i), div_le_iff₀ (ha0 i)]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hM (i, x)).trans_eq ?_)
      rw [sum_const, nsmul_eq_mul, mul_comm]
    have h2 : |t| ≤ n * M := by
      have h3 : 3 / (n : ℝ) ≤ ∑ i, 1 / a i := by
        refine le_trans (by simp [div_eq_mul_inv]) (sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) =>
          one_div_le_one_div_of_le (ha0 i) (ha' i))
      have h4 : |∑ i, S i / a i| ≤ 3 * M :=
        (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h1 i).trans_eq (by simp))
      rw [ht, abs_div, abs_of_pos hq, div_le_iff₀ hq]
      refine h4.trans ?_
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hn.le hM0)
      have h6 : n * M * (3 / (n : ℝ)) = 3 * M := by field_simp
      linarith
    have h3 : |t / a i| ≤ 2 * M := by
      rw [abs_div, abs_of_pos (ha0 i), div_le_iff₀ (ha0 i)]
      nlinarith [ha i]
    change |(S i - t) / a i| ≤ _
    rw [sub_div]
    linarith [abs_sub (S i / a i) (t / a i), h1 i]

theorem sum_gauge {y : Letter n → ℝ} (hy : y ∈ balanced act) {γ : Fin 3 → ℝ} (h : ∑ i, γ i = 0) :
    ∑ v, y v * γ v.1 = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul]
  rw [sum_congr rfl fun i _ => by rw [hy.2 i 0], ← mul_sum, h, mul_zero]

/-- The bound in norm one, by duality. -/
theorem one_le (h : Dense L act D ρ g) {w : Cell n → ℝ} (hw : ∀ e ∈ D, ρ e / 7 ≤ w e) (hw' : ∀ e ∈ D, w e ≤ 7)
    (hs : ∀ y ∈ balanced act, ∃ c ∈ balanced act, act_map L D w c = y)
    {b : Letter n → ℝ} (hb : b ∈ balanced act) : ∑ v, |b v| ≤ bound g / n * ∑ v, |act_map L D w b v| := by
  have hn := h.npos
  have hg := h.gap_pos
  let s (v : Letter n) : ℝ := SignType.sign (b v)
  have hs1 (v) : |s v| ≤ 1 := by
    rcases lt_trichotomy (b v) 0 with h1 | h1 | h1 <;> simp [s, h1]
  obtain ⟨γ, h1, h2, h3⟩ := h.exists_balance s
  obtain ⟨c, h4, h5⟩ := hs _ h2
  have h6 (v) : |c v| ≤ 1700 / g / n * 4 := by
    refine h.sup_le hw hw' h4 (fun u => ?_) v
    rw [h5]
    dsimp only
    split_ifs
    · linarith [abs_sub (s u) (γ u.1), hs1 u, h3 1 hs1 u.1]
    · simp
  calc ∑ v, |b v| = ∑ v, b v * (if v ∈ act then s v - γ v.1 else 0) := by
        rw [← sub_zero (∑ v, |b v|), ← sum_gauge hb h1, ← sum_sub_distrib]
        refine sum_congr rfl fun v _ => ?_
        split_ifs with hv
        · rw [mul_sub, show b v * s v = |b v| from self_mul_sign _]
        · simp [hb.1 v hv]
    _ = ∑ v, act_map L D w b v * c v := by rw [← quad_symm, h5]
    _ ≤ ∑ v, |act_map L D w b v| * (1700 / g / n * 4) := sum_le_sum fun v _ =>
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h6 v) (abs_nonneg _))
    _ ≤ _ := by
        rw [← sum_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => abs_nonneg _)
        rw [bound, show 1700 / g / (n : ℝ) * 4 = 6800 / g / n by ring]
        gcongr
        norm_num

/-- **Inverse of the degrees.** The weight `w` is between `ρ / 7` and `7` on the domain: this covers `w = ρ` and `w = 1`. -/
theorem exists_inverse (h : Dense L act D ρ g) {w : Cell n → ℝ} (hw : ∀ e ∈ D, ρ e / 7 ≤ w e) (hw' : ∀ e ∈ D, w e ≤ 7) :
    ∃ J : (Letter n → ℝ) →ₗ[ℝ] (Letter n → ℝ), ∀ y ∈ balanced act, J y ∈ balanced act ∧
      (∀ v, ∑ e ∈ D with v ∈ latin L e, w e * cellSum (latin L) (J y) e = y v) ∧
      (∀ M, (∀ v, |y v| ≤ M) → ∀ v, |J y v| ≤ bound g / n * M) ∧ ∑ v, |J y v| ≤ bound g / n * ∑ v, |y v| := by
  have hn := h.npos
  have hg := h.gap_pos
  let T : balanced act →ₗ[ℝ] balanced act := (act_map L D w).restrict fun b _ => h.sums_balanced _
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun b hb => Subtype.ext (h.eq_zero hw b.2 (congrArg Subtype.val hb))
  have hs : Function.Surjective T := LinearMap.injective_iff_surjective.mp hi
  let T' := LinearEquiv.ofBijective T ⟨hi, hs⟩
  obtain ⟨P, hP⟩ := (balanced act).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨(balanced act).subtype ∘ₗ T'.symm.toLinearMap ∘ₗ P, fun y hy => ?_⟩
  have h1 : P y = ⟨y, hy⟩ := LinearMap.congr_fun hP ⟨y, hy⟩
  set b := T'.symm ⟨y, hy⟩ with hb
  have h2 : ((balanced act).subtype ∘ₗ T'.symm.toLinearMap ∘ₗ P) y = b.1 := by simp [h1, hb]
  have h3 : act_map L D w b.1 = y := congrArg Subtype.val (T'.apply_symm_apply ⟨y, hy⟩)
  rw [h2]
  refine ⟨b.2, fun v => congrFun h3 v, fun M hM v => ?_, ?_⟩
  · refine (h.sup_le hw hw' b.2 (M := M) (by rw [h3]; exact hM) v).trans ?_
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM v)
    rw [bound]
    gcongr
    norm_num
  · have h4 := h.one_le hw hw' (fun y hy => by
      obtain ⟨c, hc⟩ := hs ⟨y, hy⟩
      exact ⟨c.1, c.2, congrArg Subtype.val hc⟩) b.2
    rwa [h3] at h4

end Dense

end

end Duplex
