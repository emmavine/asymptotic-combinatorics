module

public import HamRows.Squares.Reverse

/-!
# The martingales of the reversed sum

`Dt a h s` is the martingale part of `D_s`, `S2` the sum of its squares, `Vt` the sum of the conditional variances, `Rr = S2 - Vt`.
The increments of `Rr` are linear in the centred indicators of the new row (`Rr_snoc`), so only the pair probabilities matter:
`E Rr² ≤ m B (8 m² q + 2 m)`, `B = q + m (b + q²)`, where `q` bounds the conditional probabilities and `b` those of two events.
-/

@[expose] public section

namespace HamRows.Squares

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- The centred indicator for the next row `σ` and the row `s`. -/
def chi (h : List (Perm (Fin n))) (s : ℕ) (σ : Perm (Fin n)) : ℝ := hamI (row h s) σ - pH h s

def Dt (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) (s : ℕ) : ℝ :=
  ∑ r ∈ range h.length, if s < r then a r s * chi (h.take r) s (row h r) else 0

def S2 (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ℝ := ∑ s ∈ range h.length, Dt a h s ^ 2

def Vt (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ℝ :=
  ∑ r ∈ range h.length, ∑ s ∈ range r, a r s ^ 2 * (pH (h.take r) s * (1 - pH (h.take r) s))

def Rr (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ℝ := S2 a h - Vt a h

/-- The coefficients of the increment of `Rr`. -/
def alp (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) (s : ℕ) : ℝ :=
  2 * a h.length s * Dt a h s + a h.length s ^ 2 * (1 - 2 * pH h s)

/-! ## One more row -/

theorem Dt_snoc (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) (s : ℕ) :
    Dt a (h ++ [σ]) s = Dt a h s + if s < h.length then a h.length s * chi h s σ else 0 := by
  unfold Dt
  rw [List.length_append, List.length_singleton, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.1 hr
    rw [List.take_append_of_le_length hr.le, row_append _ hr]
  · rw [List.take_left' rfl, row_last]

theorem Dt_last (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) {s : ℕ} (hs : h.length ≤ s) : Dt a h s = 0 :=
  sum_eq_zero fun r hr => if_neg (by have := mem_range.1 hr; omega)

theorem S2_snoc (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) :
    S2 a (h ++ [σ]) = ∑ s ∈ range h.length, (Dt a h s + a h.length s * chi h s σ) ^ 2 := by
  unfold S2
  rw [List.length_append, List.length_singleton, sum_range_succ, Dt_snoc a h σ h.length, Dt_last a h le_rfl, if_neg (lt_irrefl _)]
  rw [add_zero, zero_pow two_ne_zero, add_zero]
  exact sum_congr rfl fun s hs => by rw [Dt_snoc, if_pos (mem_range.1 hs)]

theorem Vt_snoc (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) :
    Vt a (h ++ [σ]) = Vt a h + ∑ s ∈ range h.length, a h.length s ^ 2 * (pH h s * (1 - pH h s)) := by
  unfold Vt
  rw [List.length_append, List.length_singleton, sum_range_succ, List.take_left' rfl]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [List.take_append_of_le_length (mem_range.1 hr).le]

theorem chi_sq (h : List (Perm (Fin n))) (s : ℕ) (σ : Perm (Fin n)) :
    chi h s σ ^ 2 = pH h s * (1 - pH h s) + (1 - 2 * pH h s) * chi h s σ := by
  unfold chi
  linear_combination hamI_sq (row h s) σ

theorem Rr_snoc (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) :
    Rr a (h ++ [σ]) = Rr a h + ∑ s ∈ range h.length, alp a h s * chi h s σ := by
  unfold Rr
  rw [S2_snoc, Vt_snoc]
  have : ∑ s ∈ range h.length, (Dt a h s + a h.length s * chi h s σ) ^ 2 =
      S2 a h + ∑ s ∈ range h.length, a h.length s ^ 2 * (pH h s * (1 - pH h s)) + ∑ s ∈ range h.length, alp a h s * chi h s σ := by
    unfold S2
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold alp
    linear_combination a h.length s ^ 2 * chi_sq h s σ
  rw [this]; ring

/-! ## Conditional means -/

theorem pH_nonneg (h : List (Perm (Fin n))) (s : ℕ) : 0 ≤ pH h s := ex_nonneg fun _ => hamI_nonneg _ _

section Means

variable {h : List (Perm (Fin n))} (ne : (nextSet h).Nonempty)

include ne

theorem pH_le_one (s : ℕ) : pH h s ≤ 1 := ex_le_of_le ne fun _ _ => hamI_le_one _ _

theorem ex_chi (s : ℕ) : ex (hostG h) (chi h s) = 0 := by
  have : chi h s = fun σ => hamI (row h s) σ - pH h s := rfl
  rw [this, ex_sub, ex_const ne]
  exact sub_self _

theorem ex_chi_sq (s : ℕ) : ex (hostG h) (fun σ => chi h s σ * chi h s σ) = pH h s * (1 - pH h s) := by
  have : (fun σ => chi h s σ * chi h s σ) = fun σ => pH h s * (1 - pH h s) + (1 - 2 * pH h s) * chi h s σ :=
    funext fun σ => by rw [← chi_sq, sq]
  rw [this, ex_add, ex_const ne, ex_const_mul, ex_chi ne, mul_zero, add_zero]

theorem ex_chi_two {q b : ℝ} (hq : ∀ s < h.length, pH h s ≤ q) {s s' : ℕ} (hs : s < h.length) (hs' : s' < h.length)
    (hb0 : 0 ≤ b) (hb : ex (hostG h) (fun σ => hamI (row h s) σ * hamI (row h s') σ) ≤ b) :
    |ex (hostG h) (fun σ => chi h s σ * chi h s' σ)| ≤ b + q ^ 2 := by
  have e : (fun σ => chi h s σ * chi h s' σ) = fun σ => hamI (row h s) σ * hamI (row h s') σ -
      (pH h s' * hamI (row h s) σ + (pH h s * hamI (row h s') σ - pH h s * pH h s')) := funext fun σ => by unfold chi; ring
  rw [e, ex_sub, ex_add, ex_sub, ex_const_mul, ex_const_mul, ex_const ne]
  change |_ - (pH h s' * pH h s + (pH h s * pH h s' - pH h s * pH h s'))| ≤ _
  have p0 := pH_nonneg h s
  have p0' := pH_nonneg h s'
  have pq : pH h s * pH h s' ≤ q ^ 2 := by
    rw [sq]; exact mul_le_mul (hq s hs) (hq s' hs') p0' (p0.trans (hq s hs))
  have z : 0 ≤ ex (hostG h) (fun σ => hamI (row h s) σ * hamI (row h s') σ) := ex_nonneg fun _ => mul_nonneg (hamI_nonneg _ _) (hamI_nonneg _ _)
  have := mul_nonneg p0 p0'
  rw [abs_le]
  constructor <;> nlinarith

/-- The second moment of a linear combination of the centred indicators, plus a constant. -/
theorem ex_square {q b : ℝ} (hq0 : 0 ≤ q) (hq : ∀ s < h.length, pH h s ≤ q) (hb0 : 0 ≤ b)
    (hb : ∀ s < h.length, ∀ s' < h.length, s ≠ s' → ex (hostG h) (fun σ => hamI (row h s) σ * hamI (row h s') σ) ≤ b) (c : ℝ) (A : ℕ → ℝ) :
    ex (hostG h) (fun σ => (c + ∑ s ∈ range h.length, A s * chi h s σ) ^ 2) ≤
      c ^ 2 + (q + h.length * (b + q ^ 2)) * ∑ s ∈ range h.length, A s ^ 2 := by
  have e : (fun σ => (c + ∑ s ∈ range h.length, A s * chi h s σ) ^ 2) = fun σ => c ^ 2 + ((∑ s ∈ range h.length, 2 * c * A s * chi h s σ) +
      ∑ s ∈ range h.length, ∑ s' ∈ range h.length, A s * A s' * (chi h s σ * chi h s' σ)) := funext fun σ => by
    have : (∑ s ∈ range h.length, A s * chi h s σ) ^ 2 =
        ∑ s ∈ range h.length, ∑ s' ∈ range h.length, A s * A s' * (chi h s σ * chi h s' σ) := by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [← this, add_sq, add_assoc, mul_sum]
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  rw [e, ex_add, ex_const ne, ex_add, ex_sum, ex_sum]
  simp only [ex_sum, ex_const_mul, ex_chi ne, mul_zero, sum_const_zero, zero_add]
  refine add_le_add le_rfl ?_
  have g : 0 ≤ b + q ^ 2 := by positivity
  have term : ∀ s ∈ range h.length, ∀ s' ∈ range h.length, A s * A s' * ex (hostG h) (fun σ => chi h s σ * chi h s' σ) ≤
      (if s = s' then q * A s ^ 2 else 0) + (b + q ^ 2) * (|A s| * |A s'|) := by
    intro s hs s' hs'
    have hs := mem_range.1 hs
    have hs' := mem_range.1 hs'
    have ab := mul_nonneg (abs_nonneg (A s)) (abs_nonneg (A s'))
    split_ifs with ss
    · subst ss
      rw [ex_chi_sq ne]
      have a : pH h s * (1 - pH h s) ≤ q := by nlinarith [pH_nonneg h s, hq s hs]
      have a' := mul_le_mul_of_nonneg_left a (mul_self_nonneg (A s))
      have := mul_nonneg g ab
      nlinarith
    · rw [zero_add]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (ex_chi_two ne hq hs hs' hb0 (hb s hs s' hs' ss)) ab
  refine (sum_le_sum fun s hs => sum_le_sum (term s hs)).trans ?_
  simp only [sum_add_distrib, sum_ite_eq, ← mul_sum]
  have d : ∑ s ∈ range h.length, (if s ∈ range h.length then q * A s ^ 2 else 0) = q * ∑ s ∈ range h.length, A s ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun s hs => if_pos hs
  rw [d, ← sum_mul, ← sq]
  have cs := sq_sum_le_card_mul_sum_sq (s := range h.length) (f := fun s => |A s|)
  simp only [sq_abs, card_range] at cs
  have := mul_le_mul_of_nonneg_left cs g
  linarith

end Means

/-! ## The growth of the moments -/

/-- What is used about the conditional probabilities. -/
structure Hyp (n m : ℕ) (q b : ℝ) : Prop where
  q0 : 0 ≤ q
  b0 : 0 ≤ b
  small : 2 * m < n
  one : ∀ h : List (Perm (Fin n)), Rect h → h.length ≤ m → ∀ s < h.length, pH h s ≤ q
  two : ∀ h : List (Perm (Fin n)), Rect h → h.length ≤ m → ∀ s < h.length, ∀ s' < h.length, s ≠ s' →
    ex (hostG h) (fun σ => hamI (row h s) σ * hamI (row h s') σ) ≤ b

variable {m : ℕ} {q b : ℝ} {a : ℕ → ℕ → ℝ}

theorem Hyp.next (H : Hyp n m q b) {h : List (Perm (Fin n))} (hh : Rect h) (hl : h.length ≤ m) : (nextSet h).Nonempty :=
  nextSet_nonempty hh (by have := H.small; omega)

theorem S2_mean (H : Hyp n m q b) (ha : ∀ r s, |a r s| ≤ 1) {h : List (Perm (Fin n))} (hh : Rect h) (hl : h.length ≤ m) :
    (qKern n).mean (fun σ => S2 a (h ++ [σ])) h ≤ S2 a h + m * q := by
  have ne := H.next hh hl
  rw [mean_ex ne]
  simp only [S2_snoc]
  rw [ex_sum]
  have one : ∀ s ∈ range h.length, ex (hostG h) (fun σ => (Dt a h s + a h.length s * chi h s σ) ^ 2) ≤ Dt a h s ^ 2 + q := by
    intro s hs
    have e : (fun σ => (Dt a h s + a h.length s * chi h s σ) ^ 2) = fun σ => Dt a h s ^ 2 + (2 * Dt a h s * a h.length s * chi h s σ +
        a h.length s ^ 2 * (chi h s σ * chi h s σ)) := funext fun σ => by ring
    rw [e, ex_add, ex_const ne, ex_add, ex_const_mul, ex_const_mul, ex_chi ne, ex_chi_sq ne, mul_zero, zero_add]
    have p0 := pH_nonneg h s
    have p1 := H.one h hh hl s (mem_range.1 hs)
    have a1 : a h.length s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (ha _ _)
    have x : pH h s * (1 - pH h s) ≤ q := by nlinarith
    have y : 0 ≤ pH h s * (1 - pH h s) := mul_nonneg p0 (by linarith [pH_le_one ne s])
    have := mul_le_mul a1 x y zero_le_one
    linarith
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have : (h.length : ℝ) ≤ m := Nat.cast_le.2 hl
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this H.q0)

theorem S2_E (H : Hyp n m q b) (ha : ∀ r s, |a r s| ≤ 1) : ∀ j ≤ m, (qKern n).E j (S2 a) [] ≤ j * (m * q) := by
  intro j
  induction j with
  | zero => intro _; simp [Kern.E, S2]
  | succ j ih =>
    intro hj
    have := H.small
    rw [Kern.E_succ_real]
    refine (E_mono_rect (g := fun h => S2 a h + m * q) (by omega) fun h hl hh => S2_mean H ha hh (by omega)).trans ?_
    rw [Kern.E_add, Kern.E_const]
    have := ih (by omega)
    push_cast; linarith

theorem alp_sq (H : Hyp n m q b) (ha : ∀ r s, |a r s| ≤ 1) {h : List (Perm (Fin n))} (hh : Rect h) (hl : h.length ≤ m) :
    ∑ s ∈ range h.length, alp a h s ^ 2 ≤ 8 * S2 a h + 2 * m := by
  have ne := H.next hh hl
  have one : ∀ s ∈ range h.length, alp a h s ^ 2 ≤ 8 * Dt a h s ^ 2 + 2 := by
    intro s _
    have p0 := pH_nonneg h s
    have p1 := pH_le_one ne s
    have a1 : a h.length s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (ha _ _)
    have a0 := sq_nonneg (a h.length s)
    have x : (2 * a h.length s * Dt a h s) ^ 2 ≤ 4 * Dt a h s ^ 2 := by
      have := mul_le_mul_of_nonneg_right a1 (sq_nonneg (Dt a h s)); linarith
    have y : (a h.length s ^ 2 * (1 - 2 * pH h s)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_nonneg a0]
      exact mul_le_one₀ a1 (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    unfold alp
    have := add_sq_le (a := 2 * a h.length s * Dt a h s) (b := a h.length s ^ 2 * (1 - 2 * pH h s))
    linarith
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have : (h.length : ℝ) ≤ m := Nat.cast_le.2 hl
  unfold S2; linarith

theorem Rr_mean (H : Hyp n m q b) (ha : ∀ r s, |a r s| ≤ 1) {h : List (Perm (Fin n))} (hh : Rect h) (hl : h.length ≤ m) :
    (qKern n).mean (fun σ => Rr a (h ++ [σ]) ^ 2) h ≤ Rr a h ^ 2 + (q + m * (b + q ^ 2)) * (8 * S2 a h + 2 * m) := by
  have ne := H.next hh hl
  rw [mean_ex ne]
  simp only [Rr_snoc]
  refine (ex_square ne H.q0 (H.one h hh hl) H.b0 (H.two h hh hl) (Rr a h) (alp a h)).trans (add_le_add le_rfl ?_)
  have l : (h.length : ℝ) ≤ m := Nat.cast_le.2 hl
  have q0 := H.q0
  have b0 := H.b0
  exact mul_le_mul (by gcongr) (alp_sq H ha hh hl) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem Rr_E (H : Hyp n m q b) (ha : ∀ r s, |a r s| ≤ 1) :
    (qKern n).E m (fun h => Rr a h ^ 2) [] ≤ m * ((q + m * (b + q ^ 2)) * (8 * (m * (m * q)) + 2 * m)) := by
  have q0 := H.q0
  have b0 := H.b0
  suffices S : ∀ j ≤ m, (qKern n).E j (fun h => Rr a h ^ 2) [] ≤ j * ((q + m * (b + q ^ 2)) * (8 * (m * (m * q)) + 2 * m)) from S m le_rfl
  intro j
  induction j with
  | zero => intro _; simp [Kern.E, Rr, S2, Vt]
  | succ j ih =>
    intro hj
    have := H.small
    rw [Kern.E_succ_real]
    refine (E_mono_rect (g := fun h => Rr a h ^ 2 + (q + m * (b + q ^ 2)) * (8 * S2 a h + 2 * m)) (by omega) fun h hl hh =>
      Rr_mean H ha hh (by omega)).trans ?_
    rw [Kern.E_add, Kern.E_mul, Kern.E_add, Kern.E_mul, Kern.E_const]
    have i := ih (by omega)
    have s := S2_E H ha j (by omega)
    have jm : (j : ℝ) * (m * q) ≤ m * (m * q) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
    have t : (q + m * (b + q ^ 2)) * (8 * (qKern n).E j (S2 a) [] + 2 * m) ≤ (q + m * (b + q ^ 2)) * (8 * (m * (m * q)) + 2 * m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast; linarith

end

end HamRows.Squares
