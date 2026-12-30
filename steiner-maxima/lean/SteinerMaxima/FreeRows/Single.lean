module

public import SteinerMaxima.FreeRows.Pile
public import SteinerMaxima.Pinned.Induction

@[expose] public section

/-! Approximation on words with a repeated letter. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace FreeRows

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R P : ℝ} {H : Site n}
  {l : List (Fin n)} {x y z w : Fin n} {a : Tail n}

lemma act_perm (u : Phase n) {a b : List (Fin n)} (e : a.Perm b) :
    act (D u) a = act (D u) b := by
  induction e with
  | nil => rfl
  | cons x _ ih => rw [act_cons, act_cons, ih]
  | swap x y l =>
    simp only [act_cons]
    rw [← mul_assoc, ← mul_assoc, (D_comm u y x).eq]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

lemma long_repeat (h : Small u F L C E) (hl : H.card+4 ≤ L)
    (x y : Fin n) (a : Tail n) (ha : a ≠ none) :
    ‖act (D u) (row x y a) F H ∅‖ ≤
      81 * (losses u H (row x y a)*C + E + pile x y a*C) := by
  have hc := h.nonneg
  have he := h.pos
  have hp := pile_nonneg x y a
  have ha' := losses_nonneg u H (row x y a)
  have hk : (row x y a).length ≤ 4 := by
    have := suffix_le a
    simp only [row, List.length_cons]; omega
  rcases single_or_pile x y a ha with h₀|⟨z,l,hp',hz⟩
  · have hb := h.raw (H:=H) (S:=∅) (l:=row x y a) (by rw [card_empty]; omega)
    have h₁ : (3:ℝ)^(row x y a).length ≤ 81 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans (by norm_num)
    linarith only [hb, mul_le_mul_of_nonneg_right h₁ hc, mul_le_mul_of_nonneg_right h₀ hc,
      mul_nonneg ha' hc, he]
  · have hk' := hp'.length_eq
    have hk'' : l.length ≤ 3 := by rw [List.length_cons] at hk'; omega
    rw [act_perm u hp']
    have h₀ : losses u H (row x y a) = losses u H (z :: l) :=
      (hp'.map (loss u H)).sum_eq
    rw [h₀, losses_cons]
    have hb := h.single (H:=H) hz (by omega)
    have h₁ : (3:ℝ)^l.length ≤ 27 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk'').trans (by norm_num)
    have hx := loss_nonneg u H z
    linarith only [hb, mul_le_mul_of_nonneg_right h₁ (show 0 ≤ loss u H z*C+E by positivity),
      mul_nonneg hx hc, he, mul_nonneg hp hc, mul_nonneg (losses_nonneg u H l) hc]

def main (u : Phase n) (t : Table n) (F G : Field n) (H : Site n)
    (x y : Fin n) (a : Tail n) : ℂ :=
  match a with
  | none => if x = y then -(u x)^2 * F H ∅ else 0
  | some (z,none) => U u [x,y,z] *
      (6 * three t x y z * G (insert x (insert y (insert z H))) ∅)
  | some (_,some _) => 0

def twoCost (a : Tail n) : ℝ := if a = none then 1 else 0

lemma twoCost_nonneg (a : Tail n) : 0 ≤ twoCost a := by
  unfold twoCost; split <;> norm_num

lemma main_long (h : Small u F L C (C/n)) (hm : Mass t)
    (g : ∀ I : Site n, I.card ≤ L → ‖G I ∅‖ ≤ C)
    (hl : H.card+4 ≤ L) (x y : Fin n) (a : Tail n) (ha : a ≠ none) :
    ‖main u t F G H x y a‖ ≤ 4800000 * (C/n) := by
  have hc := h.nonneg
  rcases a with _|⟨z, _|w⟩
  · exact (ha rfl).elim
  · have hz : (insert x (insert y (insert z H))).card ≤ L := by
      have := card_insert_le z H
      have := card_insert_le y (insert z H)
      have := card_insert_le x (insert y (insert z H))
      omega
    have ht : ‖three t x y z‖ ≤ 100000 / (n:ℝ) :=
      (single_le_sum (f:=fun i => ‖three t x y i‖) (fun _ _ => norm_nonneg _)
        (mem_univ z)).trans (pair_parts hm x y).2.1
    have hu : ‖U u [x,y,z]‖ ≤ 8 := by convert norm_U h.phase [x,y,z] using 1; norm_num
    rw [main, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    refine (mul_le_mul hu (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num :
      (0:ℝ) ≤ 6)) (g _ hz) (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)).trans ?_
    exact le_of_eq (by ring)
  · rw [main, norm_zero]
    positivity

end FreeRows

end

end SteinerMaxima
