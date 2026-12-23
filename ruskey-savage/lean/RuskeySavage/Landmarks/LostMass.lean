module

public import RuskeySavage.Landmarks.SegmentDraw

@[expose] public section

/-!
# The landmark theorem: the mass lost by forbidding a small set of arrivals
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset Combined Proofs RuskeySavage

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma seqP_eq_iterP (P : ι → ι → ℝ) (m : ℕ) (f : ι → ℝ) (u : ι) :
    seqP (fun _ => P) m f u = iterP P m f u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [seqP_succ]
    exact sum_congr rfl fun v _ => by rw [ih]

lemma iterP_add (P : ι → ι → ℝ) (i j : ℕ) (f : ι → ℝ) :
    iterP P (i + j) f = iterP P i (iterP P j f) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    funext u
    rw [Nat.add_right_comm]
    change ∑ v, P u v * iterP P (i + j) f v = _
    rw [ih]; rfl

/-- First passage through `F0`. -/
lemma loss_tele (P : ι → ι → ℝ) (P0 : ∀ x y, 0 ≤ P x y) (F0 : Finset ι) (f : ι → ℝ)
    (f0 : ∀ x, 0 ≤ f x) (t : ℕ) (u : ι) :
    iterP P t f u - iterP (restr P F0) t f u ≤
      ∑ j ∈ range t, iterP P (j + 1) (fun v => if v ∈ F0 then iterP P (t - (j + 1)) f v else 0) u := by
  induction t generalizing u with
  | zero => simp [iterP]
  | succ t ih =>
    have e : iterP P (t + 1) f u - iterP (restr P F0) (t + 1) f u =
        (∑ v, P u v * (if v ∈ F0 then iterP P t f v else 0)) +
          ∑ v, P u v * (if v ∈ F0 then 0 else iterP P t f v - iterP (restr P F0) t f v) := by
      change ∑ v, P u v * iterP P t f v - ∑ v, restr P F0 u v * iterP (restr P F0) t f v = _
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      unfold restr
      split_ifs <;> ring
    rw [e, sum_range_succ', add_comm]
    refine add_le_add ?_ (le_of_eq ?_)
    swap
    · change _ = ∑ v, P u v * (if v ∈ F0 then iterP P (t + 1 - (0 + 1)) f v else 0)
      simp
    have h1 : ∀ v, (if v ∈ F0 then 0 else iterP P t f v - iterP (restr P F0) t f v) ≤
        ∑ j ∈ range t, iterP P (j + 1)
          (fun w => if w ∈ F0 then iterP P (t - (j + 1)) f w else 0) v := by
      intro v
      split_ifs
      · refine sum_nonneg fun j _ => iterP_nn P0 (fun w => ?_) _ v
        split_ifs
        · exact iterP_nn P0 f0 _ w
        · exact le_rfl
      · exact ih v
    refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (P0 u v)).trans_eq ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [show t + 1 - (j + 1 + 1) = t - (j + 1) by omega]
    rfl

variable {n : ℕ}

/-- The whole loss summed over a set of `R` starts. -/
lemma loss_bound {η δ χ C : ℝ} (P : ι → ι → ℝ) (pd pa : ι → V n) (hP : StepHyp n 2 η P pd pa)
    (η0 : 0 ≤ η) (hn : 1 ≤ n) (outdeg : ∀ u, (Nat.card {v // P u v ≠ 0} : ℝ) ≤ 2 * n)
    (X : Finset ι) (t R : ℕ) (R1 : 1 ≤ R) (θ : ℝ)
    (hθ : 8 * 2 ^ 2 * Real.logb 2 (2 * (R * (2 * n) ^ t)) * η ≤ θ) (θ1 : θ ≤ 1)
    (δ0 : 0 ≤ δ) (χ0 : 0 ≤ χ) (C0 : 0 ≤ C) (small : θ ≤ δ ^ 2) (deep : θ ^ (t / 2) ≤ (δ * χ) ^ 2)
    (sup : ∀ j, t ≤ 2 * j → j ≤ t → ∀ v, iterP P j (ind X) v ≤ C * χ)
    (U F0 : Finset ι) (hU : U.card ≤ R) (hF : F0.card ≤ 4 * R) :
    ∑ u ∈ U, (iterP P t (ind X) u - iterP (restr P F0) t (ind X) u) ≤
      t * (2 * R * (δ * χ * (C + 1))) := by
  have ind0 : ∀ x, 0 ≤ ind X x := fun x => by unfold ind; split_ifs <;> norm_num
  have ind1 : ∀ x, ind X x ≤ 1 := fun x => by unfold ind; split_ifs <;> norm_num
  have P0 := hP.nonneg
  have le1 : ∀ (m : ℕ) (v : ι), iterP P m (ind X) v ≤ 1 := by
    intro m
    induction m with
    | zero => exact ind1
    | succ m ih =>
      intro v
      exact (sum_le_sum fun y _ => mul_le_of_le_one_right (P0 v y) (ih y)).trans (hP.row v)
  refine le_trans (sum_le_sum fun u _ => loss_tele P P0 F0 (ind X) ind0 t u) ?_
  rw [sum_comm]
  have term : ∀ j ∈ range t, ∑ u ∈ U, iterP P (j + 1)
      (fun v => if v ∈ F0 then iterP P (t - (j + 1)) (ind X) v else 0) u ≤
      2 * R * (δ * χ * (C + 1)) := by
    intro j hj
    rw [mem_range] at hj
    set h : ι → ℝ := fun v => if v ∈ F0 then iterP P (t - (j + 1)) (ind X) v else 0 with hh
    set D : ℝ := 2 * n with hD
    have D1 : 1 ≤ D := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    set N₁ : ℝ := R * D ^ t with hN
    have N1 : 1 ≤ N₁ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast R1) (one_le_pow₀ D1)
    obtain ⟨y, _, hy, hyn⟩ := seq_forward (n := n) (c₀ := 2) η0 D1 (N₁ := N₁) N1 (j + 1)
      (fun _ => P) (fun _ => pd) (fun _ => pa) (fun _ => hP) (fun _ => outdeg) U
      (by
        refine mul_le_mul (by exact_mod_cast hU) (pow_le_pow_right₀ D1 (by omega))
          (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
      (ind U) (fun u => by unfold ind; split_ifs <;> norm_num) (fun u hu => if_neg hu)
    have e1 : ∑ u ∈ U, iterP P (j + 1) h u = ∑ v, y v * h v := by
      have := hy 0 h
      simp only [Nat.add_zero, seqP_eq_iterP] at this
      refine Eq.trans ?_ this
      rw [← sum_subset (subset_univ U) (fun u _ hu => by simp [ind, hu])]
      exact sum_congr rfl fun u hu => by simp [ind, hu]
    rw [e1]
    have e2 : ∑ u, ind U u ^ 2 = U.card := by
      simp [ind]
    set θ' := 8 * 2 ^ 2 * Real.logb 2 (2 * N₁) * η with hθ'
    have θ'0 : 0 ≤ θ' := by
      have : 0 ≤ Real.logb 2 (2 * N₁) := Real.logb_nonneg (by norm_num) (by linarith)
      positivity
    have θ0 : 0 ≤ θ := θ'0.trans hθ
    have hy2 : ∑ v, y v ^ 2 ≤ θ ^ (j + 1) * R := by
      refine hyn.trans ?_
      rw [e2]
      exact mul_le_mul (pow_le_pow_left₀ θ'0 hθ _) (by exact_mod_cast hU) (Nat.cast_nonneg _)
        (pow_nonneg θ0 _)
    -- the two regimes
    obtain ⟨β, β0, hβ, main⟩ : ∃ β : ℝ, 0 ≤ β ∧ (∀ v, h v ≤ β) ∧
        θ ^ (j + 1) * β ^ 2 ≤ (δ * χ * (C + 1)) ^ 2 := by
      have CC : (δ * χ) ^ 2 ≤ (δ * χ * (C + 1)) ^ 2 := by
        refine pow_le_pow_left₀ (mul_nonneg δ0 χ0) (le_mul_of_one_le_right (mul_nonneg δ0 χ0)
          (by linarith)) 2
      by_cases hc : t ≤ 2 * (t - (j + 1))
      · refine ⟨C * χ, mul_nonneg C0 χ0, fun v => ?_, ?_⟩
        · simp only [hh]; split_ifs
          · exact sup _ hc (by omega) v
          · exact mul_nonneg C0 χ0
        · have h1 : θ ^ (j + 1) ≤ δ ^ 2 :=
            (pow_le_of_le_one θ0 θ1 (by omega)).trans small
          calc θ ^ (j + 1) * (C * χ) ^ 2 ≤ δ ^ 2 * (C * χ) ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ = (δ * χ * C) ^ 2 := by ring
            _ ≤ (δ * χ * (C + 1)) ^ 2 := pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) 2
      · refine ⟨1, by norm_num, fun v => ?_, ?_⟩
        · simp only [hh]; split_ifs
          · exact le1 _ _
          · norm_num
        · rw [one_pow, mul_one]
          exact (pow_le_pow_of_le_one θ0 θ1 (by omega : t / 2 ≤ j + 1)).trans (deep.trans CC)
    have h0 : ∀ v, 0 ≤ h v := fun v => by
      simp only [hh]; split_ifs
      · exact iterP_nn P0 ind0 _ v
      · exact le_rfl
    have hh2 : ∑ v, h v ^ 2 ≤ (4 * R) * β ^ 2 := by
      have : ∑ v, h v ^ 2 = ∑ v ∈ F0, h v ^ 2 := by
        symm
        refine sum_subset (subset_univ _) fun v _ hv => ?_
        simp [hh, hv]
      rw [this]
      refine (sum_le_sum fun v _ => pow_le_pow_left₀ (h0 v) (hβ v) 2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (sq_nonneg _)
    have cs := sum_mul_sq_le_sq_mul_sq univ y h
    have tot : (∑ v, y v * h v) ^ 2 ≤ (2 * R * (δ * χ * (C + 1))) ^ 2 := by
      refine cs.trans ((mul_le_mul hy2 hh2 (sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (pow_nonneg θ0 _) (Nat.cast_nonneg _))).trans ?_)
      calc θ ^ (j + 1) * R * (4 * R * β ^ 2) = 4 * R ^ 2 * (θ ^ (j + 1) * β ^ 2) := by ring
        _ ≤ 4 * R ^ 2 * (δ * χ * (C + 1)) ^ 2 := mul_le_mul_of_nonneg_left main (by positivity)
        _ = _ := by ring
    exact le_of_abs_le (abs_le_of_sq_le_sq tot (by positivity))
  refine (sum_le_sum term).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end

end Combined.Landmarks
