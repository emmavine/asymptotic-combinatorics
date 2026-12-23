module

public import RuskeySavage.Statements.CircuitsAndSquares

@[expose] public section

/-!
# Marking and spacing (proof of the lemma on distant squares)

Finitely many indices are marked independently, `x` with probability `p x`; a marked index is retained if no other
marked index is a neighbour of it for a symmetric relation `N`, whose balls have at most `b` elements. `marking`:
if `b · max p ≤ 1/10`, some outcome satisfies finitely many tests at once: for every test weight `w θ`, the sum of
`w θ` over the retained indices is within `z` of its mean, which lies between `0.9 ∑ w p` and `∑ w p`.

The concentration comes from McDiarmid's inequality (proved in `RS`). The article uses a colouring and Hoeffding's
inequality; the condition `hsmall` below is weaker than what the article needs.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset RuskeySavage
open Classical

/-- McDiarmid's inequality with an upper bound `S` for the sum of the squares. -/
lemma mcDiarmid' (P : FinProd) [Nonempty P.ι] (f : P.Outcome → ℝ) (c : P.ι → ℝ)
    (h : ∀ i (ω ω' : P.Outcome), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i) {S z : ℝ}
    (hS : ∑ i, c i ^ 2 ≤ S) (hz : 0 < z) :
    P.prob (fun ω => z ≤ |f ω - P.expect f|) ≤ 2 * Real.exp (-2 * z ^ 2 / S) := by
  have hc0 : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  -- enlarge one of the constants
  obtain ⟨i₀⟩ := ‹Nonempty P.ι›
  let c' : P.ι → ℝ := fun i => if i = i₀ then √(c i₀ ^ 2 + (S - ∑ i, c i ^ 2)) else c i
  have hc' : ∑ i, c' i ^ 2 = S := by
    have h1 : ∀ i, c' i ^ 2 = c i ^ 2 + if i = i₀ then S - ∑ i, c i ^ 2 else 0 := by
      intro i
      simp only [c']
      split_ifs with hi
      · rw [Real.sq_sqrt (by nlinarith [sq_nonneg (c i₀)]), hi]
      · ring
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_ite_eq' univ i₀ _]
    simp
  have h2 := mcDiarmid P f c' (fun i ω ω' hj => (h i ω ω' hj).trans ?_) z hz
  · rwa [hc'] at h2
  · simp only [c']
    split_ifs with hi
    · rw [hi]; exact Real.le_sqrt_of_sq_le (by linarith)
    · exact le_rfl

section Marking

variable {I : Type} [Fintype I] (p : I → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)

/-- Independent marks. -/
noncomputable def markP : FinProd where
  ι := I
  Ω := fun _ => Bool
  p := fun x b => if b then p x else 1 - p x
  p_nonneg := fun x b => by
    cases b
    · simpa using hp1 x
    · simpa using hp0 x
  p_sum := fun x => by simp

variable (N : I → I → Prop)

/-- `x` is retained. -/
def Kept (ω : I → Bool) (x : I) : Prop := ω x = true ∧ ∀ y, y ≠ x → N x y → ω y = false

/-- Indicator of a proposition. -/
noncomputable def ind (A : Prop) : ℝ := if A then 1 else 0

lemma ind_nonneg (A : Prop) : 0 ≤ ind A := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (A : Prop) : ind A ≤ 1 := by unfold ind; split_ifs <;> norm_num

variable {p hp0 hp1}

/-- Expectation, for functions of `ω : I → Bool`. -/
noncomputable def EE (p : I → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (f : (I → Bool) → ℝ) : ℝ :=
  (markP p hp0 hp1).expect f

lemma EE_mono {f g : (I → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) : EE p hp0 hp1 f ≤ EE p hp0 hp1 g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) ((markP p hp0 hp1).weight_nonneg ω)

lemma EE_sub (f g : (I → Bool) → ℝ) :
    EE p hp0 hp1 (fun ω => f ω - g ω) = EE p hp0 hp1 f - EE p hp0 hp1 g := by
  unfold EE FinProd.expect
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => mul_sub _ _ _

lemma EE_sum (s : Finset I) (c : I → ℝ) (f : I → (I → Bool) → ℝ) :
    EE p hp0 hp1 (fun ω => ∑ x ∈ s, c x * f x ω) = ∑ x ∈ s, c x * EE p hp0 hp1 (f x) :=
  (markP p hp0 hp1).expect_sum s c f

/-- Indicator of a mark. -/
noncomputable def mk (x : I) (ω : I → Bool) : ℝ := ind (ω x = true)

lemma expect_mark (x : I) : EE p hp0 hp1 (mk x) = p x := by
  refine ((markP p hp0 hp1).expect_average x (mk x)).symm.trans ?_
  have h : (markP p hp0 hp1).average x (mk x) = fun _ => p x := by
    funext ω
    refine (Fintype.sum_bool _).trans ?_
    have e : ∀ b : Bool, mk x (Function.update (β := fun _ : I => Bool) ω x b) = ind (b = true) := fun b =>
      congrArg (fun c : Bool => ind (c = true)) (Function.update_self (β := fun _ : I => Bool) x b ω)
    refine (congrArg₂ (fun s t : ℝ => p x * s + (1 - p x) * t) (e true) (e false)).trans ?_
    simp [ind]
  rw [h]
  exact (markP p hp0 hp1).expect_const _

lemma dep_mark (x : I) (S : Finset I) (hx : x ∈ S) (ω ω' : I → Bool) (h : ∀ i ∈ (S : Set I), ω i = ω' i) :
    mk x ω = mk x ω' := by
  unfold mk; rw [h x (mem_coe.2 hx)]

lemma expect_mark₂ {x y : I} (hxy : x ≠ y) :
    EE p hp0 hp1 (fun ω => mk x ω * mk y ω) = p x * p y := by
  have hd : Disjoint ({x} : Finset I) {y} := disjoint_singleton.2 hxy
  have h := (markP p hp0 hp1).expect_independent (S := ({x} : Finset I)) (T := ({y} : Finset I))
    (f := mk x) (g := mk y) (dep_mark x {x} (mem_singleton_self x))
    (dep_mark y {y} (mem_singleton_self y)) hd
  refine h.trans ?_
  exact congrArg₂ (· * ·) (expect_mark (hp0 := hp0) (hp1 := hp1) x) (expect_mark (hp0 := hp0) (hp1 := hp1) y)

/-- Indicator of retention. -/
noncomputable def kp (x : I) (ω : I → Bool) : ℝ := ind (Kept N ω x)

/-- Probability of retention. -/
lemma expect_kept (x : I) {q : ℝ} (hq : ∑ y ∈ univ.filter (fun y => N x y), p y ≤ q) :
    (1 - q) * p x ≤ EE p hp0 hp1 (kp N x) ∧ EE p hp0 hp1 (kp N x) ≤ p x := by
  constructor
  · -- `R ≥ X_x - ∑ X_x X_y`
    let B : Finset I := univ.filter fun y => y ≠ x ∧ N x y
    have h1 : ∀ ω : I → Bool, mk x ω - ∑ y ∈ B, 1 * (mk x ω * mk y ω) ≤ kp N x ω := by
      intro ω
      simp only [one_mul]
      have h0 : 0 ≤ ∑ y ∈ B, mk x ω * mk y ω :=
        sum_nonneg fun y _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
      have h8 : 0 ≤ kp N x ω := ind_nonneg _
      by_cases hx : ω x = true
      · have h7 : mk x ω = 1 := if_pos hx
        by_cases hk : Kept N ω x
        · have : kp N x ω = 1 := if_pos hk
          rw [this]; linarith
        · have h2 : ∃ y, y ≠ x ∧ N x y ∧ ω y = true := by
            by_contra hcon
            push Not at hcon
            exact hk ⟨hx, fun y h3 h4 => by simpa using hcon y h3 h4⟩
          obtain ⟨y, h3, h4, h5⟩ := h2
          have h6 : mk x ω * mk y ω ≤ ∑ y ∈ B, mk x ω * mk y ω :=
            single_le_sum (f := fun y => mk x ω * mk y ω)
              (fun y _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))
              (mem_filter.2 ⟨mem_univ y, h3, h4⟩ : y ∈ B)
          have h9 : mk y ω = 1 := if_pos h5
          rw [h9, mul_one] at h6
          linarith
      · have h7 : mk x ω = 0 := if_neg hx
        linarith
    refine le_trans ?_ (EE_mono h1)
    rw [EE_sub, expect_mark, EE_sum B (fun _ => 1) (fun y ω => mk x ω * mk y ω)]
    have h2 : ∑ y ∈ B, (1 : ℝ) * EE p hp0 hp1 (fun ω => mk x ω * mk y ω) = p x * ∑ y ∈ B, p y := by
      rw [mul_sum]
      exact sum_congr rfl fun y hy => by rw [expect_mark₂ (mem_filter.1 hy).2.1.symm, one_mul]
    rw [h2]
    have h4 : ∑ y ∈ B, p y ≤ q := (sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_filter.2 ⟨mem_univ y, (mem_filter.1 hy).2.2⟩) fun y _ _ => hp0 y).trans hq
    nlinarith [hp0 x]
  · refine (EE_mono fun ω => ?_).trans (le_of_eq (expect_mark x))
    by_cases hk : Kept N ω x
    · rw [show kp N x ω = 1 from if_pos hk, show mk x ω = 1 from if_pos hk.1]
    · rw [show kp N x ω = 0 from if_neg hk]; exact ind_nonneg _

/-- **Marking and spacing.** -/
theorem marking [Nonempty I] (hsymm : ∀ x y, N x y → N y x) (hrefl : ∀ x, N x x) {b : ℕ}
    (hb : ∀ x, (univ.filter fun y => N x y).card ≤ b) {pm : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hpm : ∀ x, p x ≤ pm)
    (hbp : b * pm ≤ 1 / 10) {Θ : Type} [Fintype Θ] (w : Θ → I → ℝ) {m s z : ℝ} (hm : 0 < m)
    (hz : 0 < z) (hw0 : ∀ θ x, 0 ≤ w θ x) (hwm : ∀ θ x, w θ x ≤ m) (hws : ∀ θ, ∑ x, w θ x ≤ s)
    (hsmall : Fintype.card Θ * (2 * Real.exp (-2 * z ^ 2 / (b ^ 2 * m * s))) < 1) :
    ∃ S : Finset I, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ N x y) ∧ (∀ x ∈ S, p x ≠ 0) ∧
      ∀ θ, 9 / 10 * ∑ x, w θ x * p x - z ≤ ∑ x ∈ S, w θ x ∧ ∑ x ∈ S, w θ x ≤ ∑ x, w θ x * p x + z := by
  obtain ⟨x₀⟩ := ‹Nonempty I›
  have hb1 : 1 ≤ b := (card_pos.2 ⟨x₀, mem_filter.2 ⟨mem_univ _, hrefl x₀⟩⟩).trans_le (hb x₀)
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hpm0 : 0 ≤ pm := (hp0 x₀).trans (hpm x₀)
  have hp1 : ∀ x, p x ≤ 1 := fun x => (hpm x).trans (by nlinarith)
  let P : FinProd := markP p hp0 hp1
  have : Nonempty P.ι := ⟨x₀⟩
  let F : Θ → (I → Bool) → ℝ := fun θ ω => ∑ x, w θ x * kp N x ω
  -- means
  have hball : ∀ x, ∑ y ∈ univ.filter (fun y => N x y), p y ≤ 1 / 10 := by
    intro x
    refine (sum_le_card_nsmul _ _ pm fun y _ => hpm y).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hb x) hpm0).trans hbp
  have hmean : ∀ θ, 9 / 10 * ∑ x, w θ x * p x ≤ P.expect (F θ) ∧
      P.expect (F θ) ≤ ∑ x, w θ x * p x := by
    intro θ
    have h1 : P.expect (F θ) = ∑ x, w θ x * EE p hp0 hp1 (kp N x) := EE_sum univ (w θ) (kp N)
    rw [h1, mul_sum]
    constructor
    · refine sum_le_sum fun x _ => ?_
      have h2 := (expect_kept (hp0 := hp0) (hp1 := hp1) N x (hball x)).1
      calc 9 / 10 * (w θ x * p x) = w θ x * ((1 - 1 / 10) * p x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (hw0 θ x)
    · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (expect_kept (hp0 := hp0) (hp1 := hp1) N x (hball x)).2 (hw0 θ x)
  -- concentration
  let c : Θ → I → ℝ := fun θ y => ∑ x ∈ univ.filter (fun x => N y x), w θ x
  have hc0 : ∀ θ y, 0 ≤ c θ y := fun θ y => sum_nonneg fun x _ => hw0 θ x
  have hlip : ∀ θ y (ω ω' : I → Bool), (∀ j, j ≠ y → ω j = ω' j) → |F θ ω - F θ ω'| ≤ c θ y := by
    intro θ y ω ω' h
    have h1 : F θ ω - F θ ω' = ∑ x ∈ univ.filter (fun x => N y x),
        w θ x * (kp N x ω - kp N x ω') := by
      have h0 : F θ ω - F θ ω' = ∑ x, w θ x * (kp N x ω - kp N x ω') := by
        simp only [F, mul_sub, sum_sub_distrib]
      rw [h0]
      refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
      have hx' : ¬ N y x := fun h' => hx (mem_filter.2 ⟨mem_univ x, h'⟩)
      have hxy : x ≠ y := by rintro rfl; exact hx' (hrefl x)
      have h2 : Kept N ω x ↔ Kept N ω' x := by
        unfold Kept
        have e1 : ω x = ω' x := h x hxy
        rw [e1]
        refine and_congr_right fun _ => forall_congr' fun j => ?_
        refine imp_congr_right fun _ => ?_
        by_cases hj : j = y
        · subst hj
          exact ⟨fun _ h' => absurd (hsymm _ _ h') hx', fun _ h' => absurd (hsymm _ _ h') hx'⟩
        · have e2 : ω j = ω' j := h j hj
          rw [e2]
      have h3 : kp N x ω = kp N x ω' := by unfold kp; rw [propext h2]
      rw [h3, sub_self, mul_zero]
    rw [h1]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 θ x)]
    refine mul_le_of_le_one_right (hw0 θ x) (abs_le.2 ⟨?_, ?_⟩)
    · have h2 : 0 ≤ kp N x ω := ind_nonneg _
      have h3 : kp N x ω' ≤ 1 := ind_le_one _
      linarith
    · have h2 : 0 ≤ kp N x ω' := ind_nonneg _
      have h3 : kp N x ω ≤ 1 := ind_le_one _
      linarith
  have hsq : ∀ θ, ∑ y, c θ y ^ 2 ≤ b ^ 2 * m * s := by
    intro θ
    have h1 : ∀ y, c θ y ≤ b * m := fun y => by
      refine (sum_le_card_nsmul _ _ m fun x _ => hwm θ x).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb y) hm.le
    have h2 : ∑ y, c θ y ≤ b * s := by
      calc ∑ y, c θ y = ∑ y, ∑ x, if N y x then w θ x else 0 :=
            sum_congr rfl fun y _ => sum_filter _ _
        _ = ∑ x, ∑ y, if N y x then w θ x else 0 := sum_comm
        _ ≤ ∑ x, b * w θ x := by
            refine sum_le_sum fun x _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (hw0 θ x)
            have h3 : (univ.filter fun y => N y x) = univ.filter fun y => N x y := by
              ext y; simp only [mem_filter, mem_univ, true_and]; exact ⟨hsymm _ _, hsymm _ _⟩
            rw [h3]; exact_mod_cast hb x
        _ = b * ∑ x, w θ x := (mul_sum _ _ _).symm
        _ ≤ b * s := mul_le_mul_of_nonneg_left (hws θ) (by linarith)
    calc ∑ y, c θ y ^ 2 ≤ ∑ y, b * m * c θ y := sum_le_sum fun y _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (h1 y) (hc0 θ y)
      _ = b * m * ∑ y, c θ y := (mul_sum _ _ _).symm
      _ ≤ b * m * (b * s) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hconc : ∀ θ, P.prob (fun ω => z ≤ |F θ ω - P.expect (F θ)|) ≤
      2 * Real.exp (-2 * z ^ 2 / (b ^ 2 * m * s)) := fun θ =>
    mcDiarmid' P (F θ) (c θ) (hlip θ) (hsq θ) hz
  -- a good outcome of positive weight
  have hgood : ∃ ω, P.weight ω ≠ 0 ∧ ∀ θ, |F θ ω - P.expect (F θ)| < z := by
    by_contra hcon
    push Not at hcon
    have h1 : (1 : ℝ) ≤ ∑ θ, P.prob (fun ω => z ≤ |F θ ω - P.expect (F θ)|) := by
      rw [← P.sum_weight]
      unfold FinProd.prob
      rw [sum_comm]
      refine sum_le_sum fun ω _ => ?_
      have hite : ∀ A : Prop, 0 ≤ if A then P.weight ω else 0 := fun A => by
        split_ifs
        · exact P.weight_nonneg ω
        · exact le_rfl
      by_cases h0 : P.weight ω = 0
      · rw [h0]; exact sum_nonneg fun θ _ => by split_ifs <;> exact le_rfl
      · obtain ⟨θ, hθ⟩ := hcon ω h0
        refine le_trans (le_of_eq (if_pos hθ).symm) (single_le_sum
          (f := fun θ => if z ≤ |F θ ω - P.expect (F θ)| then P.weight ω else 0) (fun θ _ => hite _) (mem_univ θ))
    have h2 : ∑ θ, P.prob (fun ω => z ≤ |F θ ω - P.expect (F θ)|) ≤
        Fintype.card Θ * (2 * Real.exp (-2 * z ^ 2 / (b ^ 2 * m * s))) := by
      refine (sum_le_card_nsmul univ _ _ fun θ _ => hconc θ).trans ?_
      rw [nsmul_eq_mul, card_univ]
    linarith
  obtain ⟨ω, hω, hF⟩ := hgood
  refine ⟨univ.filter fun x => Kept N ω x, fun x hx y hy hxy hN => ?_, fun x hx h0 => ?_, fun θ => ?_⟩
  · have h1 := (mem_filter.1 hx).2.2 y hxy.symm hN
    rw [(mem_filter.1 hy).2.1] at h1
    exact Bool.noConfusion h1
  · refine hω (prod_eq_zero (mem_univ x) ?_)
    have h1 : ω x = true := (mem_filter.1 hx).2.1
    have h2 : ∀ b : Bool, b = true → (markP p hp0 hp1).p x b = p x := by
      rintro b rfl; simp [markP]
    exact (h2 _ h1).trans h0
  · have h1 : ∑ x ∈ univ.filter (fun x => Kept N ω x), w θ x = F θ ω := by
      show _ = ∑ x, w θ x * kp N x ω
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hk : Kept N ω x
      · rw [if_pos hk, show kp N x ω = 1 from if_pos hk, mul_one]
      · rw [if_neg hk, show kp N x ω = 0 from if_neg hk, mul_zero]
    rw [h1]
    have h2 := abs_lt.1 (hF θ)
    have h3 := hmean θ
    exact ⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩

end Marking

end Combined.Skel
