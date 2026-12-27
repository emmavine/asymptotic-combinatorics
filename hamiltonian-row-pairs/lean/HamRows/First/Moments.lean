module

public import HamRows.Squares.Main
public import Intercalates.Blocks.Base

/-!
# One new row: conditional mean, variance and fourth moment

`xi u h` is the increment of the martingale. For every history with few rows: the conditional variance is `(e / n) ∑ u²` up to the errors of
the pair probabilities and the covariances (`var_close`), and the fourth moment is `O(m / n)` up to small terms (`fourth_le`): since
`W⁴ ≤ W + 2 w² W (W - 1) + m⁴ 1_{W ≥ w}`, no truncation is needed.
-/

@[expose] public section

namespace HamRows.First

open Finset Equiv Intercalates HamRows.Squares
open Schedules (Kern pathSum)
open scoped Classical

noncomputable section

variable {n m : ℕ} {q b : ℝ} {u : ℕ → ℕ → ℝ} {h : List (Perm (Fin n))}

/-- The conditional mean of the contribution of the next row. -/
def mu (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ℝ := (qKern n).mean (Yu u h) h

/-- The increment of the martingale. -/
def xi (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : ℝ := Yu u h σ - mu u h

/-- `∑ |p_{r,s} - e / n|` for the next row. -/
def Gh (h : List (Perm (Fin n))) : ℝ := ∑ r ∈ range h.length, |pH h r - Real.exp 1 / n|

theorem Gh_nonneg (h : List (Perm (Fin n))) : 0 ≤ Gh h := sum_nonneg fun _ _ => abs_nonneg _

theorem mean_xi (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : (qKern n).mean (xi u h) h = 0 := by
  have : xi u h = fun σ => Yu u h σ - mu u h := rfl
  rw [this, Kern.mean_sub, Kern.mean_const]; exact sub_self _

theorem ex_Yu (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ex (hostG h) (Yu u h) = ∑ r ∈ range h.length, u r h.length * pH h r := by
  have : Yu u h = fun σ => ∑ r ∈ range h.length, u r h.length * hamI (row h r) σ := rfl
  rw [this, ex_sum]
  exact sum_congr rfl fun r _ => ex_const_mul _ _

theorem mu_eq (ne : (nextSet h).Nonempty) : mu u h = ∑ r ∈ range h.length, u r h.length * pH h r := by
  unfold mu; rw [mean_ex ne, ex_Yu]

theorem xi_eq (ne : (nextSet h).Nonempty) (σ : Perm (Fin n)) : xi u h σ = ∑ r ∈ range h.length, u r h.length * chi h r σ := by
  unfold xi Yu chi
  rw [mu_eq ne, ← sum_sub_distrib]
  exact sum_congr rfl fun r _ => by ring

theorem DeltaL_eq (h : List (Perm (Fin n))) : DeltaL h = ∑ s ∈ range h.length, Gh (h.take s) := by
  unfold DeltaL Gh
  exact sum_congr rfl fun s hs => by rw [take_len (mem_range.1 hs)]

/-! ## The variance -/

theorem ex_sq_close (ne : (nextSet h).Nonempty) (hq : ∀ s < h.length, pH h s ≤ q) (hb0 : 0 ≤ b)
    (hb : ∀ s < h.length, ∀ s' < h.length, s ≠ s' → ex (hostG h) (fun σ => hamI (row h s) σ * hamI (row h s') σ) ≤ b) {A : ℕ → ℝ}
    (hA : ∀ s, |A s| ≤ 1) :
    |ex (hostG h) (fun σ => (∑ s ∈ range h.length, A s * chi h s σ) ^ 2) - ∑ s ∈ range h.length, A s ^ 2 * (pH h s * (1 - pH h s))| ≤
      (h.length : ℝ) ^ 2 * (b + q ^ 2) := by
  have e : (fun σ => (∑ s ∈ range h.length, A s * chi h s σ) ^ 2) = fun σ =>
      ∑ s ∈ range h.length, ∑ s' ∈ range h.length, A s * A s' * (chi h s σ * chi h s' σ) := funext fun σ => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e, ex_sum]
  simp only [ex_sum, ex_const_mul]
  have g : 0 ≤ b + q ^ 2 := by positivity
  have d : ∑ s ∈ range h.length, A s ^ 2 * (pH h s * (1 - pH h s)) = ∑ s ∈ range h.length, ∑ s' ∈ range h.length,
      if s = s' then A s ^ 2 * (pH h s * (1 - pH h s)) else 0 := sum_congr rfl fun s hs => by
    rw [sum_ite_eq, if_pos hs]
  rw [d, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  have one : ∀ s ∈ range h.length, ∀ s' ∈ range h.length, |A s * A s' * ex (hostG h) (fun σ => chi h s σ * chi h s' σ) -
      (if s = s' then A s ^ 2 * (pH h s * (1 - pH h s)) else 0)| ≤ b + q ^ 2 := by
    intro s hs s' hs'
    split_ifs with ss
    · subst ss
      rw [ex_chi_sq ne, ← sq, sub_self, abs_zero]; exact g
    · rw [sub_zero, abs_mul]
      have a : |A s * A s'| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (hA s) (abs_nonneg _) (hA s')
      exact (mul_le_of_le_one_left (abs_nonneg _) a).trans (ex_chi_two ne hq (mem_range.1 hs) (mem_range.1 hs') hb0
        (hb s (mem_range.1 hs) s' (mem_range.1 hs') ss))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s hs => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (one s hs))).trans (le_of_eq ?_))
  simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- The conditional variance of the next row. -/
def cv (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ℝ := (qKern n).mean (fun σ => xi u h σ ^ 2) h

/-- `(e / n) ∑ u²` for the next row. -/
def tv (u : ℕ → ℕ → ℝ) (n s : ℕ) : ℝ := Real.exp 1 / n * ∑ r ∈ range s, u r s ^ 2

theorem var_close (H : Hyp n m q b) (hu : Coef u) (hh : Rect h) (hl : h.length ≤ m) :
    |cv u h - tv u n h.length| ≤ Gh h + (m * q ^ 2 + (m : ℝ) ^ 2 * (b + q ^ 2)) := by
  have ne := H.next hh hl
  have lm : (h.length : ℝ) ≤ m := Nat.cast_le.2 hl
  have g : 0 ≤ b + q ^ 2 := by have := H.b0; positivity
  unfold cv tv
  rw [mean_ex ne]
  simp only [xi_eq ne]
  have a := ex_sq_close ne (H.one h hh hl) H.b0 (H.two h hh hl) (A := fun r => u r h.length) fun r => hu r _
  have a' : (h.length : ℝ) ^ 2 * (b + q ^ 2) ≤ (m : ℝ) ^ 2 * (b + q ^ 2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) lm 2) g
  have c : |∑ s ∈ range h.length, u s h.length ^ 2 * (pH h s * (1 - pH h s)) - Real.exp 1 / n * ∑ r ∈ range h.length, u r h.length ^ 2| ≤
      Gh h + m * q ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    have two : ∀ s ∈ range h.length, |u s h.length ^ 2 * (pH h s * (1 - pH h s)) - Real.exp 1 / n * u s h.length ^ 2| ≤
        |pH h s - Real.exp 1 / n| + q ^ 2 := by
      intro s hs
      have p0 := pH_nonneg h s
      have p1 := H.one h hh hl s (mem_range.1 hs)
      have e : u s h.length ^ 2 * (pH h s * (1 - pH h s)) - Real.exp 1 / n * u s h.length ^ 2 =
          u s h.length ^ 2 * ((pH h s - Real.exp 1 / n) - pH h s ^ 2) := by ring
      have a1 : u s h.length ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hu _ _)
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) a1).trans ((abs_sub _ _).trans ?_)
      rw [abs_of_nonneg (sq_nonneg (pH h s))]
      exact add_le_add le_rfl (pow_le_pow_left₀ p0 p1 2)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum two).trans ?_)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right lm (sq_nonneg q))
  have t := abs_sub_le (ex (hostG h) (fun σ => (∑ r ∈ range h.length, u r h.length * chi h r σ) ^ 2))
    (∑ s ∈ range h.length, u s h.length ^ 2 * (pH h s * (1 - pH h s))) (Real.exp 1 / n * ∑ r ∈ range h.length, u r h.length ^ 2)
  linarith

/-! ## Simple bounds -/

theorem abs_Yu_le (hu : Coef u) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : |Yu u h σ| ≤ Wh h σ := by
  unfold Yu Wh
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [abs_mul, abs_of_nonneg (hamI_nonneg _ _)]
  exact mul_le_of_le_one_left (hamI_nonneg _ _) (hu _ _)

theorem ex_Wh (h : List (Perm (Fin n))) : ex (hostG h) (Wh h) = ∑ r ∈ range h.length, pH h r := by
  have : Wh h = fun σ => ∑ r ∈ range h.length, hamI (row h r) σ := rfl
  rw [this, ex_sum]; rfl

theorem sum_pH_le (H : Hyp n m q b) (hh : Rect h) (hl : h.length ≤ m) : ∑ r ∈ range h.length, pH h r ≤ m * q := by
  refine (sum_le_sum fun r hr => H.one h hh hl r (mem_range.1 hr)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hl) H.q0

theorem abs_mu_le (H : Hyp n m q b) (hu : Coef u) (hh : Rect h) (hl : h.length ≤ m) : |mu u h| ≤ m * q := by
  rw [mu_eq (H.next hh hl)]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun r _ => ?_) (sum_pH_le H hh hl))
  rw [abs_mul, abs_of_nonneg (pH_nonneg _ _)]
  exact mul_le_of_le_one_left (pH_nonneg _ _) (hu _ _)

/-- `μ_s` and the conditional mean. -/
theorem mu_close (ne : (nextSet h).Nonempty) (hu : Coef u) : |mu u h - Real.exp 1 / n * ∑ r ∈ range h.length, u r h.length| ≤ Gh h := by
  rw [mu_eq ne, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  have e : u r h.length * pH h r - Real.exp 1 / n * u r h.length = u r h.length * (pH h r - Real.exp 1 / n) := by ring
  rw [e, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu _ _)

/-! ## The fourth moment -/

theorem Wh_sq (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : Wh h σ ^ 2 - Wh h σ =
    ∑ r ∈ range h.length, ∑ r' ∈ range h.length, if r ≠ r' then hamI (row h r) σ * hamI (row h r') σ else 0 := by
  unfold Wh
  rw [sq, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [← add_sum_erase _ _ hr, ← add_sum_erase _ (fun r' => if r ≠ r' then hamI (row h r) σ * hamI (row h r') σ else 0) hr,
    if_neg (not_not.2 rfl), ← sq, hamI_sq, zero_add, add_sub_cancel_left]
  exact sum_congr rfl fun r' hr' => (if_pos (mem_erase.1 hr').1.symm).symm

theorem Wh_four {w : ℝ} (hw : 0 ≤ w) (hl : h.length ≤ m) (σ : Perm (Fin n)) :
    Wh h σ ^ 4 ≤ Wh h σ + (2 * w ^ 2 * (Wh h σ ^ 2 - Wh h σ) + (m : ℝ) ^ 4 * if w ≤ Wh h σ then 1 else 0) := by
  have le_m : Wh h σ ≤ m := (Reveal.Wh_le h σ).trans (Nat.cast_le.2 hl)
  rw [Reveal.Wh_eq] at le_m ⊢
  set k := (Reveal.Hs h σ).card
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have k1 : 0 ≤ (k : ℝ) ^ 2 - k := by
    rcases Nat.eq_zero_or_pos k with z | z
    · rw [z]; simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast z
      nlinarith
  split_ifs with c
  · have : (k : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ k0 le_m 4
    have : 0 ≤ 2 * w ^ 2 * ((k : ℝ) ^ 2 - k) := by positivity
    linarith
  · push Not at c
    rcases Nat.lt_or_ge k 2 with z | z
    · interval_cases k <;> simp
    · have k2 : (2 : ℝ) ≤ k := by exact_mod_cast z
      have a : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) ^ 2 - k) := by nlinarith
      have b : (k : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ k0 c.le 2
      have : (k : ℝ) ^ 4 ≤ w ^ 2 * (2 * ((k : ℝ) ^ 2 - k)) := by
        rw [show (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 by ring]
        exact mul_le_mul b a (sq_nonneg _) (sq_nonneg _)
      linarith

/-- The bound for the fourth moment of one increment. -/
def F4 (m : ℕ) (q b w P : ℝ) : ℝ := 8 * (m * q + (2 * w ^ 2 * ((m : ℝ) ^ 2 * b) + (m : ℝ) ^ 4 * P) + (m * q) ^ 4)

theorem fourth_le (H : Hyp n m q b) (hu : Coef u) (hh : Rect h) (hl : h.length ≤ m) {w P : ℝ} (hw : 0 ≤ w)
    (hP : ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ P) : (qKern n).mean (fun σ => xi u h σ ^ 4) h ≤ F4 m q b w P := by
  have ne := H.next hh hl
  have b0 := H.b0
  have mq : 0 ≤ (m : ℝ) * q := mul_nonneg (Nat.cast_nonneg m) H.q0
  have lm : (h.length : ℝ) ≤ m := Nat.cast_le.2 hl
  have pt : ∀ σ ∈ matchings (hostG h), xi u h σ ^ 4 ≤ 8 * (Wh h σ + (2 * w ^ 2 * (Wh h σ ^ 2 - Wh h σ) +
      (m : ℝ) ^ 4 * if w ≤ Wh h σ then 1 else 0)) + 8 * (m * q) ^ 4 := by
    intro σ _
    have a : |xi u h σ| ≤ Wh h σ + m * q := (abs_sub _ _).trans (add_le_add (abs_Yu_le hu h σ) (abs_mu_le H hu hh hl))
    have W0 : 0 ≤ Wh h σ := sum_nonneg fun _ _ => hamI_nonneg _ _
    have c : xi u h σ ^ 4 ≤ (Wh h σ + m * q) ^ 4 := by
      rw [← (by decide : Even 4).pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a 4
    have d : (Wh h σ + m * q) ^ 4 ≤ 8 * Wh h σ ^ 4 + 8 * (m * q) ^ 4 := by
      have := add_pow_le W0 mq 4
      norm_num at this; linarith
    have := Wh_four hw hl σ
    linarith
  rw [mean_ex ne]
  refine (ex_mono pt).trans ?_
  rw [ex_add, ex_const ne, ex_const_mul, ex_add, ex_add, ex_const_mul, ex_const_mul]
  have w1 : ex (hostG h) (fun σ => Wh h σ) ≤ m * q := (ex_Wh h).le.trans (sum_pH_le H hh hl)
  have w2 : ex (hostG h) (fun σ => Wh h σ ^ 2 - Wh h σ) ≤ (m : ℝ) ^ 2 * b := by
    simp only [Wh_sq]
    rw [ex_sum]
    simp only [ex_sum]
    have one : ∀ r ∈ range h.length, ∀ r' ∈ range h.length,
        ex (hostG h) (fun σ => if r ≠ r' then hamI (row h r) σ * hamI (row h r') σ else 0) ≤ b := by
      intro r hr r' hr'
      by_cases c : r = r'
      · have : (fun σ => if r ≠ r' then hamI (row h r) σ * hamI (row h r') σ else 0) = fun _ => (0 : ℝ) := funext fun σ => if_neg (not_not.2 c)
        rw [this, ex_const ne]; exact b0
      · have : (fun σ => if r ≠ r' then hamI (row h r) σ * hamI (row h r') σ else 0) = fun σ => hamI (row h r) σ * hamI (row h r') σ :=
          funext fun σ => if_pos c
        rw [this]; exact H.two h hh hl r (mem_range.1 hr) r' (mem_range.1 hr') c
    refine (sum_le_sum fun r hr => sum_le_sum (one r hr)).trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) lm 2) b0
  have w2' := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ 2 * w ^ 2)
  have w3 := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (m : ℝ) ^ 4)
  unfold F4
  linarith

end

end HamRows.First
