module

public import LatinSeq.MeanUpper.Tools

@[expose] public section

/-!
# The exceptional graphs

A `j`-regular graph is exceptional (`Exc`) if the norm bound fails or if the combination `lin` of the centred counts
exceeds `1` in absolute value.

* `exc_point`: an exceptional graph, seen at the degree `j - 1`;
* `exc_prob`: the probability of the exceptional graphs, seen at the degree `j - 1`, is `O (n^{-4} + j^{-3})`.
-/

namespace LatinSeq.MeanUpper

open Finset Equiv Filter LatinSeq.Moments
open LatinSeq.Counting (mg)
open scoped Classical Topology

noncomputable section

variable {n j m : ℕ} {v w : Fin m → ℕ}

/-- The combination of the counts, centred at the degree `i`. -/
def lin (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (i : ℕ) (G : Bip n) : ℝ :=
  ∑ a, c a * (inj (H a) G - EL n i (inj (H a)))

/-- The exceptional graphs. -/
def Exc (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (j : ℕ) (G : Bip n) : Prop :=
  ¬NormBound 2 n j G ∨ 1 < |lin H c j G|

lemma lin_dec (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (j : ℕ) (K : Bip n) (σ : Perm (Fin n)) :
    lin H c j (G' K σ) = lin H c (j - 1) Kᶜ +
      (∑ a, c a * (EL n (j - 1) (inj (H a)) - EL n j (inj (H a))) + ∑ a, c a * newc (H a) Kᶜ σ) := by
  unfold lin
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold newc G'
  ring

lemma exc_point (hj : 2 ≤ j) (hjn : j ≤ n) (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ)
    (shift : ∑ a, |c a| * |EL n (j - 1) (inj (H a)) - EL n j (inj (H a))| ≤ 1 / 3) {K : Bip n} {σ : Perm (Fin n)}
    (hσ : σ ∈ PM K) : (if Exc H c j (G' K σ) then (1 : ℝ) else 0) ≤
      ((if NormBound (1 / 2) n (j - 1) Kᶜ then 0 else 1) + 9 * lin H c (j - 1) Kᶜ ^ 2) +
        81 * (m : ℝ) ^ 3 * ∑ a, |c a| ^ 4 * newc (H a) Kᶜ σ ^ 4 := by
  set X := lin H c (j - 1) Kᶜ with hX
  have r1 : (0 : ℝ) ≤ if NormBound (1 / 2) n (j - 1) Kᶜ then 0 else 1 := by split_ifs <;> norm_num
  have r2 : 0 ≤ 9 * X ^ 2 := by positivity
  have r3 : 0 ≤ 81 * (m : ℝ) ^ 3 * ∑ a, |c a| ^ 4 * newc (H a) Kᶜ σ ^ 4 :=
    mul_nonneg (by positivity) (sum_nonneg fun a _ => mul_nonneg (by positivity) (pow_nonneg (newc_nonneg _ _ _) _))
  by_cases he : Exc H c j (G' K σ)
  swap
  · rw [if_neg he]; linarith
  rw [if_pos he]
  rcases he with he | he
  · have : ¬NormBound (1 / 2) n (j - 1) Kᶜ := fun h =>
      he (norm_transfer hj hjn (fun c hc => hc (mem_PM.1 hσ c)) h)
    rw [if_neg this]; linarith
  set y := ∑ a, |c a| * newc (H a) Kᶜ σ with hy
  have b1 : |∑ a, c a * (EL n (j - 1) (inj (H a)) - EL n j (inj (H a)))| ≤ 1 / 3 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) shift)
    exact sum_congr rfl fun a _ => abs_mul _ _
  have b2 : |∑ a, c a * newc (H a) Kᶜ σ| ≤ y := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (newc_nonneg _ _ _)]
  have b3 : 1 < |X| + (1 / 3 + y) := by
    rw [lin_dec, ← hX] at he
    exact he.trans_le ((abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add b1 b2))))
  by_cases h1 : 1 / 3 < |X|
  · have : 1 ≤ 9 * X ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  · have h2 : 1 / 3 ≤ y := by push Not at h1; linarith
    have h3 : (1 / 3 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
    have h4 := sum_pow_four fun a => |c a| * newc (H a) Kᶜ σ
    rw [Fintype.card_fin] at h4
    simp only [mul_pow] at h4
    rw [← hy] at h4
    have h5 : (1 / 3 : ℝ) ^ 4 = 1 / 81 := by norm_num
    rw [h5] at h3
    have : 1 ≤ 81 * (m : ℝ) ^ 3 * ∑ a, |c a| ^ 4 * newc (H a) Kᶜ σ ^ 4 := by
      rw [mul_assoc]; linarith
    linarith

/-- The size `n^χ i^e / n` of the variations of the number of copies. -/
def sz (n i : ℕ) {v w : ℕ} (H : Pat v w) : ℝ := (n : ℝ) ^ comps H * (i : ℝ) ^ H.card / n

lemma sz_nonneg (n i : ℕ) {v w : ℕ} (H : Pat v w) : 0 ≤ sz n i H := by unfold sz; positivity

lemma sz_mono {i i' : ℕ} (h : i ≤ i') {v w : ℕ} (H : Pat v w) : sz n i H ≤ sz n i' H := by
  have : (i : ℝ) ≤ i' := by exact_mod_cast h
  unfold sz; gcongr

/-- The variance term. -/
lemma lin_sq (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) {i : ℕ} (hij : i ≤ j) {CT : ℝ}
    (hcT : ∀ a, |c a| * sz n j (H a) ≤ CT) {Dv : Fin m → ℝ} (hD0 : ∀ a, 0 ≤ Dv a)
    (hDv : ∀ a, EL n i (fun G => (inj (H a) G - EL n i (inj (H a))) ^ 2) ≤ Dv a * sz n i (H a) ^ 2 * ((i : ℝ)⁻¹) ^ 3) :
    (EL n i fun G => lin H c i G ^ 2) ≤ m * (∑ a, CT ^ 2 * Dv a) * ((i : ℝ)⁻¹) ^ 3 := by
  have cs : ∀ G : Bip n, lin H c i G ^ 2 ≤ m * ∑ a, c a ^ 2 * (inj (H a) G - EL n i (inj (H a))) ^ 2 := by
    intro G
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [card_univ, Fintype.card_fin]
    simp only [mul_pow]
  refine (EL_mono fun G _ => cs G).trans ?_
  rw [P_mul _ _ fun G => ∑ a, c a ^ 2 * (inj (H a) G - EL n i (inj (H a))) ^ 2,
    P_sum _ _ fun a G => c a ^ 2 * (inj (H a) G - EL n i (inj (H a))) ^ 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [P_mul _ _ fun G => (inj (H a) G - EL n i (inj (H a))) ^ 2]
  have g2 : (|c a| * sz n i (H a)) ^ 2 ≤ CT ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (sz_nonneg _ _ _))
      ((mul_le_mul_of_nonneg_left (sz_mono hij _) (abs_nonneg _)).trans (hcT a)) 2
  have d0 := hD0 a
  calc c a ^ 2 * EL n i (fun G => (inj (H a) G - EL n i (inj (H a))) ^ 2)
      ≤ c a ^ 2 * (Dv a * sz n i (H a) ^ 2 * ((i : ℝ)⁻¹) ^ 3) := mul_le_mul_of_nonneg_left (hDv a) (sq_nonneg _)
    _ = (|c a| * sz n i (H a)) ^ 2 * (Dv a * ((i : ℝ)⁻¹) ^ 3) := by rw [mul_pow, sq_abs]; ring
    _ ≤ CT ^ 2 * (Dv a * ((i : ℝ)⁻¹) ^ 3) := mul_le_mul_of_nonneg_right g2 (by positivity)
    _ = _ := by ring

/-- The constant of `new_moment`. -/
def Cw {v w : ℕ} (H : Pat v w) : ℝ :=
  16 ^ H.card * 8 ^ (4 * H.card) * (((4 * H.card : ℕ) + 1 : ℝ) ^ (v + w)) ^ 4

lemma Cw_nonneg {v w : ℕ} (H : Pat v w) : 0 ≤ Cw H := by unfold Cw; positivity

/-- The new copies. -/
lemma new_sum (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hj : 2 ≤ j) (hjn : 4 * j ≤ n) {CT : ℝ}
    (hcT : ∀ a, |c a| * sz n j (H a) ≤ CT) (hex : ∀ a, v a + w a + 1 ≤ (H a).card + comps (H a))
    (e1 : ∀ a, 1 ≤ (H a).card) (hn : ∀ a, 32 * (H a).card ≤ n) :
    ∑ a, EL n (n + 1 - j) (fun K => |c a| ^ 4 * PA K fun σ => newc (H a) Kᶜ σ ^ 4) ≤
      (∑ a, CT ^ 4 * Cw (H a)) * ((j : ℝ)⁻¹) ^ 3 := by
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [P_mul _ _ fun K : Bip n => PA K fun σ => newc (H a) Kᶜ σ ^ 4]
  have g : EL n (n + 1 - j) (fun K => PA K fun σ => newc (H a) Kᶜ σ ^ 4) ≤ Cw (H a) * (sz n j (H a) / j) ^ 4 :=
    new_moment (hex a) (e1 a) hj hjn (hn a)
  have g2 : (|c a| * sz n j (H a)) ^ 4 ≤ CT ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (sz_nonneg _ _ _)) (hcT a) 4
  have g3 : ((j : ℝ)⁻¹) ^ 4 ≤ ((j : ℝ)⁻¹) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hj1r) (by norm_num)
  have w0 := Cw_nonneg (H a)
  calc |c a| ^ 4 * EL n (n + 1 - j) (fun K => PA K fun σ => newc (H a) Kᶜ σ ^ 4)
      ≤ |c a| ^ 4 * (Cw (H a) * (sz n j (H a) / j) ^ 4) := mul_le_mul_of_nonneg_left g (by positivity)
    _ = (|c a| * sz n j (H a)) ^ 4 * (Cw (H a) * ((j : ℝ)⁻¹) ^ 4) := by rw [div_eq_mul_inv _ (j : ℝ)]; ring
    _ ≤ CT ^ 4 * (Cw (H a) * ((j : ℝ)⁻¹) ^ 3) :=
        mul_le_mul g2 (mul_le_mul_of_nonneg_left g3 w0) (by positivity) (by positivity)
    _ = _ := by ring

/-- **The probability of the exceptional graphs**, one degree below. -/
lemma exc_prob (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hj : 2 ≤ j) (hjn : 4 * j ≤ n) {CT : ℝ}
    (hcT : ∀ a, |c a| * sz n j (H a) ≤ CT) (hex : ∀ a, v a + w a + 1 ≤ (H a).card + comps (H a))
    (e1 : ∀ a, 1 ≤ (H a).card) (hn : ∀ a, 32 * (H a).card ≤ n)
    (shift : ∑ a, |c a| * |EL n (j - 1) (inj (H a)) - EL n j (inj (H a))| ≤ 1 / 3)
    {Dv : Fin m → ℝ} (hD0 : ∀ a, 0 ≤ Dv a)
    (hDv : ∀ a, EL n (j - 1) (fun G => (inj (H a) G - EL n (j - 1) (inj (H a))) ^ 2) ≤
      Dv a * sz n (j - 1) (H a) ^ 2 * (((j - 1 : ℕ) : ℝ)⁻¹) ^ 3)
    {CN : ℝ} (hCN : 0 ≤ CN)
    (nt : (EL n (j - 1) fun G => if NormBound (1 / 2) n (j - 1) G then (0 : ℝ) else 1) ≤ CN * ((n : ℝ) ^ 4)⁻¹) :
    (EL n (n + 1 - j) fun K => PA K fun σ => if Exc H c j (G' K σ) then (1 : ℝ) else 0) ≤
      (CN + 72 * (m * ∑ a, CT ^ 2 * Dv a) + 81 * ((m : ℝ) ^ 3 * ∑ a, CT ^ 4 * Cw (H a))) *
        (((n : ℝ) ^ 4)⁻¹ + ((j : ℝ)⁻¹) ^ 3) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hi0 : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
  have hi2 : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * (j - 1))
  have T3 : (((j - 1 : ℕ) : ℝ)⁻¹) ^ 3 ≤ 8 * ((j : ℝ)⁻¹) ^ 3 := by
    have : ((j - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (j : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_comm₀ hi0 (by positivity), inv_div, div_le_iff₀ two_pos]; linarith
    refine (pow_le_pow_left₀ (by positivity) this 3).trans_eq ?_
    ring
  set X2 := ∑ a, CT ^ 2 * Dv a with hX2
  set X4 := ∑ a, CT ^ 4 * Cw (H a) with hX4
  have X20 : 0 ≤ X2 := sum_nonneg fun a _ => mul_nonneg (by positivity) (hD0 a)
  have X40 : 0 ≤ X4 := sum_nonneg fun a _ => mul_nonneg (by positivity) (Cw_nonneg _)
  have s1 : (EL n (n + 1 - j) fun K => PA K fun σ => if Exc H c j (G' K σ) then (1 : ℝ) else 0) ≤
      EL n (n + 1 - j) fun K =>
        ((if NormBound (1 / 2) n (j - 1) Kᶜ then (0 : ℝ) else 1) + 9 * lin H c (j - 1) Kᶜ ^ 2) +
          81 * (m : ℝ) ^ 3 * ∑ a, |c a| ^ 4 * PA K fun σ => newc (H a) Kᶜ σ ^ 4 := by
    refine EL_mono fun K hK => (PA_mono fun σ hσ => exc_point hj (by omega) H c shift hσ).trans_eq ?_
    rw [PA_add, PA_const (Z_pos_of_regs hK (by omega)), PA_mul, PA_sum]
    simp only [PA_mul]
  refine s1.trans ?_
  rw [P_add _ fun K : Bip n => (if NormBound (1 / 2) n (j - 1) Kᶜ then (0 : ℝ) else 1) + 9 * lin H c (j - 1) Kᶜ ^ 2,
    EL_compl' (by omega) (by omega)
      fun G => (if NormBound (1 / 2) n (j - 1) G then (0 : ℝ) else 1) + 9 * lin H c (j - 1) G ^ 2,
    P_add _ (fun G : Bip n => if NormBound (1 / 2) n (j - 1) G then (0 : ℝ) else 1),
    P_mul _ _ fun G => lin H c (j - 1) G ^ 2,
    P_mul _ _ fun K : Bip n => ∑ a, |c a| ^ 4 * PA K fun σ => newc (H a) Kᶜ σ ^ 4,
    P_sum _ _ fun a (K : Bip n) => |c a| ^ 4 * PA K fun σ => newc (H a) Kᶜ σ ^ 4]
  have q2 := (lin_sq H c (Nat.sub_le j 1) hcT hD0 hDv).trans (mul_le_mul_of_nonneg_left T3 (by positivity))
  have q3 := mul_le_mul_of_nonneg_left (new_sum H c hj hjn hcT hex e1 hn) (by positivity : (0 : ℝ) ≤ 81 * (m : ℝ) ^ 3)
  rw [← hX2] at q2
  rw [← hX4] at q3
  have z1 : 0 ≤ CN * ((j : ℝ)⁻¹) ^ 3 := by positivity
  have z2 : 0 ≤ (72 * (m * X2) + 81 * ((m : ℝ) ^ 3 * X4)) * ((n : ℝ) ^ 4)⁻¹ := by positivity
  have e : (CN + 72 * (m * X2) + 81 * ((m : ℝ) ^ 3 * X4)) * (((n : ℝ) ^ 4)⁻¹ + ((j : ℝ)⁻¹) ^ 3) =
      CN * ((n : ℝ) ^ 4)⁻¹ + 9 * (m * X2 * (8 * ((j : ℝ)⁻¹) ^ 3)) + 81 * (m : ℝ) ^ 3 * (X4 * ((j : ℝ)⁻¹) ^ 3) +
        (CN * ((j : ℝ)⁻¹) ^ 3 + (72 * (m * X2) + 81 * ((m : ℝ) ^ 3 * X4)) * ((n : ℝ) ^ 4)⁻¹) := by ring
  rw [e]
  linarith

end

end LatinSeq.MeanUpper
