module

public import Mathlib

@[expose] public section

/-!
# A bound for families of unimodular functions linked by a walk

The steps `p` act on a finite set by permutations `σ p`. For each member `a` of a family, `f a (σ p y)` is close to
`g a p * f a y`, in mean over a dense set of steps, and the functions `g a` are almost orthogonal. Then the family has at most
a constant times as many members as the set has points. The moment of order two is taken over words of `J` steps.
-/

namespace Duplex.Dense.Walk
open Finset
open scoped ComplexConjugate

variable {S P X I : Type} [Fintype S] [Fintype P] [Fintype X] [Fintype I]

/-- The end of the walk from `y` with the steps `w`. -/
def last (σ : S → Equiv.Perm X) : ∀ J : ℕ, (Fin J → S) → X → X
  | 0, _, y => y
  | J + 1, w, y => last σ J (fun j => w j.succ) (σ (w 0) y)

theorem sum_words {J : ℕ} (F : (Fin (J + 1) → S) → ℝ) :
    ∑ w, F w = ∑ p : S, ∑ w : Fin J → S, F (Fin.cons p w) := by
  rw [← (Fin.consEquiv fun _ : Fin (J + 1) => S).sum_comp, Fintype.sum_prod_type]
  rfl

theorem error_le (σ : S → Equiv.Perm X) {g : S → ℂ} {f : X → ℂ} (hg : ∀ p, ‖g p‖ = 1) {q : ℝ}
    (h : ∑ p, ∑ y, ‖f (σ p y) - g p * f y‖ ≤ q * Fintype.card S) (J : ℕ) :
    ∑ w : Fin J → S, ∑ y, ‖f (last σ J w y) - (∏ j, g (w j)) * f y‖ ≤ J * q * Fintype.card S ^ J := by
  induction J with
  | zero => simp [last]
  | succ J ih =>
    rw [sum_words]
    have h1 (p : S) (w : Fin J → S) : ∑ y, ‖f (last σ (J + 1) (Fin.cons p w) y) -
        (∏ j, g ((Fin.cons p w : Fin (J + 1) → S) j)) * f y‖ ≤
        ∑ y, ‖f (last σ J w y) - (∏ j, g (w j)) * f y‖ + ∑ y, ‖f (σ p y) - g p * f y‖ := by
      rw [← Equiv.sum_comp (σ p) (fun y => ‖f (last σ J w y) - (∏ j, g (w j)) * f y‖), ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have h2 : f (last σ (J + 1) (Fin.cons p w) y) - (∏ j, g ((Fin.cons p w : Fin (J + 1) → S) j)) * f y =
          (f (last σ J w (σ p y)) - (∏ j, g (w j)) * f (σ p y)) + (∏ j, g (w j)) * (f (σ p y) - g p * f y) := by
        rw [Fin.prod_univ_succ]
        simp only [last, Fin.cons_zero, Fin.cons_succ]
        ring
      rw [h2]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_prod]
      simp [hg]
    refine (sum_le_sum fun p _ => sum_le_sum fun w _ => h1 p w).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Fintype.card_pi, prod_const, Fintype.card_fin]
    push_cast
    have h3 := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) (Fintype.card S))
    have h4 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (Fintype.card S : ℝ) ^ J)
    refine (add_le_add h3 h4).trans_eq ?_
    ring

/-- Expansion of the second moment over all words. -/
theorem moment_le {g : I → P → ℂ} {f : I → X → ℂ} (hg : ∀ a p, ‖g a p‖ = 1) (hf : ∀ a y, ‖f a y‖ = 1) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ a b, a ≠ b → ‖∑ p, g a p * conj (g b p)‖ ≤ κ * Fintype.card P) (J : ℕ) :
    ∑ w : Fin J → P, ∑ y, ∑ u, ‖∑ a, (∏ j, g a (w j)) * f a y * conj (f a u)‖ ^ 2 ≤
      Fintype.card I * (Fintype.card P ^ J * Fintype.card X ^ 2) +
        Fintype.card I ^ 2 * ((κ * Fintype.card P) ^ J * Fintype.card X ^ 2) := by
  classical
  let c (a b : I) : ℂ := ∑ p, g a p * conj (g b p)
  let d (a b : I) : ℂ := ∑ y, f a y * conj (f b y)
  have h1 : ((∑ w : Fin J → P, ∑ y, ∑ u, ‖∑ a, (∏ j, g a (w j)) * f a y * conj (f a u)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, c a b ^ J * d a b * d b a := by
    push_cast
    simp only [← Complex.mul_conj', map_sum, sum_mul_sum, c, d, Fintype.sum_pow]
    simp only [sum_mul, mul_sum]
    have h2 : ∀ F : I → I → (Fin J → P) → X → X → ℂ, ∑ w, ∑ y, ∑ u, ∑ a, ∑ b, F a b w y u =
        ∑ a, ∑ b, ∑ w, ∑ y, ∑ u, F a b w y u := fun F => by
      calc _ = ∑ w, ∑ y, ∑ a, ∑ u, ∑ b, F a b w y u := by
            refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => sum_comm
        _ = ∑ w, ∑ a, ∑ y, ∑ u, ∑ b, F a b w y u := sum_congr rfl fun w _ => sum_comm
        _ = ∑ a, ∑ w, ∑ y, ∑ u, ∑ b, F a b w y u := sum_comm
        _ = ∑ a, ∑ w, ∑ y, ∑ b, ∑ u, F a b w y u :=
            sum_congr rfl fun a _ => sum_congr rfl fun w _ => sum_congr rfl fun y _ => sum_comm
        _ = ∑ a, ∑ w, ∑ b, ∑ y, ∑ u, F a b w y u :=
            sum_congr rfl fun a _ => sum_congr rfl fun w _ => sum_comm
        _ = _ := sum_congr rfl fun a _ => sum_comm
    rw [h2]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
    simp only [map_mul, map_prod, Complex.conj_conj, prod_mul_distrib]
    ring
  have hd (a b : I) : ‖d a b‖ ≤ Fintype.card X := (norm_sum_le _ _).trans_eq (by simp [hf])
  have h2 (a b : I) : ‖c a b ^ J * d a b * d b a‖ ≤
      (if a = b then (Fintype.card P : ℝ) ^ J * Fintype.card X ^ 2 else 0) +
        (if a = b then 0 else (κ * Fintype.card P) ^ J * Fintype.card X ^ 2) := by
    rw [norm_mul, norm_mul, norm_pow, mul_assoc, pow_two (Fintype.card X : ℝ)]
    have h3 := mul_le_mul (hd a b) (hd b a) (norm_nonneg _) (Nat.cast_nonneg _)
    split_ifs with hab
    · rw [add_zero]
      have h4 : ‖c a b‖ ≤ Fintype.card P := (norm_sum_le _ _).trans_eq (by simp [hg])
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h4 J) h3 (by positivity) (by positivity)
    · rw [zero_add]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (hκ a b hab) J
      exact mul_le_mul h4 h3 (by positivity) ((by positivity : (0 : ℝ) ≤ ‖c a b‖ ^ J).trans h4)
  have h3 : ∑ w : Fin J → P, ∑ y, ∑ u, ‖∑ a, (∏ j, g a (w j)) * f a y * conj (f a u)‖ ^ 2 =
      ‖∑ a, ∑ b, c a b ^ J * d a b * d b a‖ := by
    rw [← h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h3]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => h2 a b)).trans ?_)
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  refine add_le_add_right ?_ _
  calc _ ≤ ∑ _a : I, ∑ _b : I, (κ * Fintype.card P) ^ J * (Fintype.card X : ℝ) ^ 2 :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => by
          split_ifs
          · positivity
          · exact le_rfl
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The part of the second moment carried by the words of good steps and by the ends of the walks. -/
theorem moment_ge [Nonempty X] (σ : S → Equiv.Perm X) {g : I → S → ℂ} {f : I → X → ℂ} (hg : ∀ a p, ‖g a p‖ = 1)
    (hf : ∀ a y, ‖f a y‖ = 1) {q : ℝ} (h : ∀ a, ∑ p, ∑ y, ‖f a (σ p y) - g a p * f a y‖ ≤ q * Fintype.card S) {J : ℕ}
    (hJ : 2 * (J * q) ≤ Fintype.card X) :
    (Fintype.card I : ℝ) ^ 2 * (Fintype.card S ^ J * Fintype.card X) ≤
      4 * ∑ w : Fin J → S, ∑ y, ∑ u, ‖∑ a, (∏ j, g a (w j)) * f a y * conj (f a u)‖ ^ 2 := by
  set N := (Fintype.card I : ℝ)
  set M : ℝ := (Fintype.card S : ℝ) ^ J * Fintype.card X with hM
  have hM0 : 0 ≤ M := by positivity
  let s (t : (Fin J → S) × X) : ℝ := ‖∑ a, (∏ j, g a (t.1 j)) * f a t.2 * conj (f a (last σ J t.1 t.2))‖
  let r (a : I) (t : (Fin J → S) × X) : ℝ := ‖f a (last σ J t.1 t.2) - (∏ j, g a (t.1 j)) * f a t.2‖
  have h1 (t) : N - ∑ a, r a t ≤ s t := by
    have h2 : ∑ a, (1 - (∏ j, g a (t.1 j)) * f a t.2 * conj (f a (last σ J t.1 t.2))) =
        (Fintype.card I : ℂ) - ∑ a, (∏ j, g a (t.1 j)) * f a t.2 * conj (f a (last σ J t.1 t.2)) := by
      rw [sum_sub_distrib]; simp
    have h3 (a : I) : ‖1 - (∏ j, g a (t.1 j)) * f a t.2 * conj (f a (last σ J t.1 t.2))‖ = r a t := by
      have h4 : f a (last σ J t.1 t.2) * conj (f a (last σ J t.1 t.2)) = 1 := by simp [Complex.mul_conj', hf]
      have h5 : 1 - (∏ j, g a (t.1 j)) * f a t.2 * conj (f a (last σ J t.1 t.2)) =
          (f a (last σ J t.1 t.2) - (∏ j, g a (t.1 j)) * f a t.2) * conj (f a (last σ J t.1 t.2)) := by
        rw [sub_mul, h4]
      rw [h5, norm_mul, RCLike.norm_conj, hf, mul_one]
    have h4 : ‖(Fintype.card I : ℂ) - ∑ a, (∏ j, g a (t.1 j)) * f a t.2 * conj (f a (last σ J t.1 t.2))‖ ≤ ∑ a, r a t := by
      rw [← h2]
      exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => h3 a)
    have h5 := (norm_sub_norm_le _ _).trans h4
    rw [Complex.norm_natCast] at h5
    change (Fintype.card I : ℝ) - _ ≤ _
    linarith
  have h2 : ∑ t, ∑ a, r a t ≤ N * (M / 2) := by
    rw [sum_comm]
    refine (sum_le_sum fun a _ => show ∑ t, r a t ≤ M / 2 from ?_).trans_eq (by simp [N])
    rw [Fintype.sum_prod_type]
    refine (error_le σ (hg a) (h a) J).trans ?_
    rw [hM]
    have h3 := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ (Fintype.card S : ℝ) ^ J)
    linarith
  have hc : ((Fintype.card ((Fin J → S) × X) : ℕ) : ℝ) = M := by simp [hM]
  have h3 : N * (M / 2) ≤ ∑ t, s t := by
    have h4 := sum_le_sum fun t (_ : t ∈ univ) => h1 t
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc] at h4
    linarith
  have h4 : (N * (M / 2)) ^ 2 ≤ M * ∑ t, s t ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) h3 2).trans ?_
    have h5 := sq_sum_le_card_mul_sum_sq (s := univ) (f := s)
    rwa [card_univ, hc] at h5
  have h5 : ∑ t, s t ^ 2 ≤ ∑ w : Fin J → S, ∑ y, ∑ u, ‖∑ a, (∏ j, g a (w j)) * f a y * conj (f a u)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun w _ => sum_le_sum fun y _ =>
      single_le_sum (f := fun u => ‖∑ a, (∏ j, g a (w j)) * f a y * conj (f a u)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  rcases hM0.eq_or_lt with h6 | h6
  · rw [← h6, mul_zero]; positivity
  · refine le_of_mul_le_mul_left ?_ h6
    have h7 := mul_le_mul_of_nonneg_left h5 hM0
    nlinarith

/-- **Bound for the family.** `R` is the set of good steps. -/
theorem card_le [Nonempty X] (σ : P → Equiv.Perm X) (R : Finset P) {g : I → P → ℂ} {f : I → X → ℂ}
    (hg : ∀ a p, ‖g a p‖ = 1) (hf : ∀ a y, ‖f a y‖ = 1) {q r κ : ℝ} (hr : 0 < r) (hκ0 : 0 ≤ κ)
    (hR : r * Fintype.card P ≤ #R) (hP : 0 < Fintype.card P)
    (h : ∀ a, ∑ p ∈ R, ∑ y, ‖f a (σ p y) - g a p * f a y‖ ≤ q * #R)
    (hκ : ∀ a b, a ≠ b → ‖∑ p, g a p * conj (g b p)‖ ≤ κ * Fintype.card P) {J : ℕ}
    (hJ : 2 * (J * q) ≤ Fintype.card X) (hJ' : 8 * κ ^ J * Fintype.card X ≤ r ^ J) :
    r ^ J * Fintype.card I ≤ 8 * Fintype.card X := by
  have h1 := moment_ge (S := R) (fun p => σ p) (g := fun a p => g a p) (fun a p => hg a p) hf (q := q) (J := J)
    (fun a => by
      rw [Fintype.card_coe]
      exact (sum_coe_sort R fun p => ∑ y, ‖f a (σ p y) - g a p * f a y‖).trans_le (h a)) hJ
  have h2 := moment_le hg hf hκ0 hκ J
  have h3 : ∑ w : Fin J → R, ∑ y, ∑ u, ‖∑ a, (∏ j, g a (w j)) * f a y * conj (f a u)‖ ^ 2 ≤
      ∑ w : Fin J → P, ∑ y, ∑ u, ‖∑ a, (∏ j, g a (w j)) * f a y * conj (f a u)‖ ^ 2 := by
    have hi : Function.Injective fun (w : Fin J → R) j => (w j : P) :=
      fun w w' he => funext fun j => Subtype.ext (congrFun he j)
    classical
    rw [← sum_image (s := univ) (g := fun (w : Fin J → R) j => (w j : P))
      (f := fun w => ∑ y, ∑ u, ‖∑ a, (∏ j, g a (w j)) * f a y * conj (f a u)‖ ^ 2) fun _ _ _ _ he => hi he]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  rw [Fintype.card_coe] at h1
  set N := (Fintype.card I : ℝ)
  set p : ℝ := (Fintype.card P : ℝ) ^ J with hp
  set x := (Fintype.card X : ℝ) with hx
  have hp0 : 0 < p := pow_pos (Nat.cast_pos.mpr hP) _
  have hx0 : 0 < x := Nat.cast_pos.mpr Fintype.card_pos
  have h4 : r ^ J * p ≤ (#R : ℝ) ^ J := by rw [hp, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hR J
  have h5 : N ^ 2 * (r ^ J * p * x) ≤ 4 * (N * (p * x ^ 2) + N ^ 2 * (κ ^ J * p * x ^ 2)) := by
    rw [mul_pow] at h2
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_left (h3.trans h2) (by norm_num)))
    gcongr
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h6 : N ^ 2 * (κ ^ J * p * x ^ 2) * 8 ≤ N ^ 2 * (r ^ J * p * x) := by
    have h7 := mul_le_mul_of_nonneg_left hJ' (by positivity : 0 ≤ N ^ 2 * p * x)
    linarith
  rcases hN.eq_or_lt with h7 | h7
  · rw [← h7, mul_zero]; positivity
  · refine le_of_mul_le_mul_left (a := N * p * x) ?_ (by positivity)
    nlinarith

end Duplex.Dense.Walk
