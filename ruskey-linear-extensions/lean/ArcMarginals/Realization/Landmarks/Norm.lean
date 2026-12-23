module

public import ArcMarginals.Realization.Statement
public import ArcMarginals.Toolbox.Landmarks.Loss

@[expose] public section

/-!
# Walk estimates from the local norm
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Landmarks

open Finset Toolbox Toolbox.Landmarks

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A sub-stochastic sparse matrix with local norm at most `b` on sets of at most `n^Cn` elements. -/
structure LocalWalk (P : ι → ι → ℝ) (n : ℕ) (D b : ℝ) (Cn : ℕ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y ≤ 1
  deg : ∀ x, ((univ.filter fun y => P x y ≠ 0).card : ℝ) ≤ (n : ℝ) ^ D
  norm : ∀ S T : Finset ι, (S.card : ℝ) ≤ (n : ℝ) ^ Cn → (T.card : ℝ) ≤ (n : ℝ) ^ Cn →
    LocalNormLE P S T b

variable {P : ι → ι → ℝ} {n : ℕ} {D b : ℝ} {Cn : ℕ}

lemma norm_apply {S T : Finset ι} (h : LocalNormLE P S T b) (g : ι → ℝ) :
    ∑ x ∈ S, (∑ y ∈ T, P x y * g y) ^ 2 ≤ b ^ 2 * ∑ y ∈ T, g y ^ 2 := by
  set f : ι → ℝ := fun x => ∑ y ∈ T, P x y * g y with hf
  have h1 := h f g
  have e : ∑ x ∈ S, ∑ y ∈ T, P x y * f x * g y = ∑ x ∈ S, f x ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    have : ∑ y ∈ T, P x y * f x * g y = f x * ∑ y ∈ T, P x y * g y := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [this, sq]
  rw [e] at h1
  set s := ∑ x ∈ S, f x ^ 2 with hs
  have s0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  rcases s0.eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  · have : s * s ≤ (b ^ 2 * ∑ y ∈ T, g y ^ 2) * s := by
      rw [← sq]; refine h1.trans_eq ?_; ring
    exact le_of_mul_le_mul_right this h0

/-- `l²` decay of the iterates, on polynomially many starting points. -/
lemma sq_iterP (W : LocalWalk P n D b Cn) (n1 : 1 ≤ n) (D0 : 0 ≤ D) (j : ℕ) :
    ∀ (e : ℝ), 0 ≤ e → e + D * j ≤ Cn → ∀ U : Finset ι, (U.card : ℝ) ≤ (n : ℝ) ^ e → ∀ h : ι → ℝ,
      ∑ u ∈ U, (iterP P j h u) ^ 2 ≤ (b ^ 2) ^ j * ∑ v, h v ^ 2 := by
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have x0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one x1
  induction j with
  | zero =>
    intro e _ _ U _ h
    rw [pow_zero, one_mul]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  | succ j ih =>
    intro e e0 he U hU h
    set T : Finset ι := U.biUnion fun u => univ.filter fun y => P u y ≠ 0 with hT
    have Tc : (T.card : ℝ) ≤ (n : ℝ) ^ (e + D) := by
      have h1 : (T.card : ℝ) ≤ ∑ u ∈ U, ((univ.filter fun y => P u y ≠ 0).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      refine h1.trans ((sum_le_sum fun u _ => W.deg u).trans ?_)
      rw [sum_const, nsmul_eq_mul, Real.rpow_add x0]
      exact mul_le_mul_of_nonneg_right hU (Real.rpow_nonneg x0.le _)
    have jD : 0 ≤ D * j := mul_nonneg D0 (Nat.cast_nonneg _)
    have he' : e + D + D * j ≤ Cn := by
      rw [Nat.cast_succ, mul_add, mul_one] at he; linarith
    have eC : (n : ℝ) ^ e ≤ (n : ℝ) ^ Cn := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
    have eDC : (n : ℝ) ^ (e + D) ≤ (n : ℝ) ^ Cn := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
    have e1 : ∀ u ∈ U, iterP P (j + 1) h u = ∑ y ∈ T, P u y * iterP P j h y := by
      intro u hu
      change ∑ v, P u v * iterP P j h v = _
      symm
      refine sum_subset (subset_univ _) fun y _ hy => ?_
      have : P u y = 0 := by
        by_contra c
        exact hy (mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, c⟩⟩)
      rw [this, zero_mul]
    rw [sum_congr rfl fun u hu => by rw [e1 u hu]]
    refine (norm_apply (W.norm U T (hU.trans eC) (Tc.trans eDC)) _).trans ?_
    rw [pow_succ' (b ^ 2) j, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (e + D) (by linarith) he' T Tc h) (sq_nonneg _)

/-- Decay of the transition probabilities. -/
lemma disp_of_norm (W : LocalWalk P n D b Cn) (n1 : 1 ≤ n) (D0 : 0 ≤ D) (b0 : 0 ≤ b) (r0 : ℕ)
    (hC : D * r0 ≤ Cn) {η : ℝ} (hη : b ^ r0 ≤ η) :
    ∀ j ≥ r0, ∀ u z : ι, iterP P j (dlt z) u ≤ η := by
  have base : ∀ v z : ι, iterP P r0 (dlt z) v ≤ η := by
    intro v z
    have h := sq_iterP W n1 D0 r0 0 le_rfl (by simpa using hC) {v} (by simp) (dlt z)
    rw [sum_singleton] at h
    have e : ∑ w, dlt z w ^ 2 = (1 : ℝ) := by simp [dlt, ite_pow]
    rw [e, mul_one, ← pow_mul, mul_comm, pow_mul] at h
    exact (le_of_abs_le (abs_le_of_sq_le_sq h (pow_nonneg b0 _))).trans hη
  have η0 : 0 ≤ η := (pow_nonneg b0 _).trans hη
  have step : ∀ m : ℕ, ∀ v z : ι, iterP P m (iterP P r0 (dlt z)) v ≤ η := by
    intro m
    induction m with
    | zero => exact base
    | succ m ih =>
      intro v z
      change ∑ w, P v w * iterP P m (iterP P r0 (dlt z)) w ≤ η
      refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w z) (W.nonneg v w)).trans ?_
      rw [← sum_mul]
      exact mul_le_of_le_one_left η0 (W.row v)
  intro j hj u z
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, iterP_add]
  exact step m u z

/-- The whole loss summed over a set of `R` starts. -/
lemma loss_bound' (W : LocalWalk P n D b Cn) (n1 : 1 ≤ n) (D0 : 0 ≤ D) {δ χ C θ e : ℝ}
    (X : Finset ι) (t R : ℕ) (e0 : 0 ≤ e) (hR : (R : ℝ) ≤ (n : ℝ) ^ e) (hC : e + D * t ≤ Cn)
    (hθ : b ^ 2 ≤ θ) (θ1 : θ ≤ 1)
    (δ0 : 0 ≤ δ) (χ0 : 0 ≤ χ) (C0 : 0 ≤ C) (small : θ ≤ δ ^ 2) (deep : θ ^ (t / 2) ≤ (δ * χ) ^ 2)
    (sup : ∀ j, t ≤ 2 * j → j ≤ t → ∀ v, iterP P j (ind X) v ≤ C * χ)
    (U F0 : Finset ι) (hU : U.card ≤ R) (hF : F0.card ≤ 4 * R) :
    ∑ u ∈ U, (iterP P t (ind X) u - iterP (restr P F0) t (ind X) u) ≤
      t * (2 * R * (δ * χ * (C + 1))) := by
  have ind0 : ∀ x, 0 ≤ ind X x := fun x => by unfold ind; split_ifs <;> norm_num
  have ind1 : ∀ x, ind X x ≤ 1 := fun x => by unfold ind; split_ifs <;> norm_num
  have P0 := W.nonneg
  have θ0 : 0 ≤ θ := (sq_nonneg _).trans hθ
  have le1 : ∀ (m : ℕ) (v : ι), iterP P m (ind X) v ≤ 1 := by
    intro m
    induction m with
    | zero => exact ind1
    | succ m ih =>
      intro v
      exact (sum_le_sum fun y _ => mul_le_of_le_one_right (P0 v y) (ih y)).trans (W.row v)
  refine le_trans (sum_le_sum fun u _ => loss_tele P P0 F0 (ind X) ind0 t u) ?_
  rw [sum_comm]
  have term : ∀ j ∈ range t, ∑ u ∈ U, iterP P (j + 1)
      (fun v => if v ∈ F0 then iterP P (t - (j + 1)) (ind X) v else 0) u ≤
      2 * R * (δ * χ * (C + 1)) := by
    intro j hj
    rw [mem_range] at hj
    set h : ι → ℝ := fun v => if v ∈ F0 then iterP P (t - (j + 1)) (ind X) v else 0 with hh
    have hUr : (U.card : ℝ) ≤ (n : ℝ) ^ e := le_trans (by exact_mod_cast hU) hR
    have jt : e + D * ((j + 1 : ℕ) : ℝ) ≤ Cn := by
      refine le_trans ?_ hC
      have : ((j + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast (show j + 1 ≤ t by omega)
      have := mul_le_mul_of_nonneg_left this D0
      linarith
    have l2 := sq_iterP W n1 D0 (j + 1) e e0 jt U hUr h
    have l2' : ∑ u ∈ U, (iterP P (j + 1) h u) ^ 2 ≤ θ ^ (j + 1) * ∑ v, h v ^ 2 :=
      l2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hθ _)
        (sum_nonneg fun _ _ => sq_nonneg _))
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
    have tot : (∑ u ∈ U, iterP P (j + 1) h u) ^ 2 ≤ (2 * R * (δ * χ * (C + 1))) ^ 2 := by
      refine (sq_sum_le_card_mul_sum_sq (s := U) (f := iterP P (j + 1) h)).trans ?_
      have h1 : (U.card : ℝ) ≤ R := by exact_mod_cast hU
      have h2 : θ ^ (j + 1) * ∑ v, h v ^ 2 ≤ θ ^ (j + 1) * ((4 * R) * β ^ 2) :=
        mul_le_mul_of_nonneg_left hh2 (pow_nonneg θ0 _)
      refine (mul_le_mul h1 (l2'.trans h2) (sum_nonneg fun _ _ => sq_nonneg _)
        (Nat.cast_nonneg _)).trans ?_
      calc (R : ℝ) * (θ ^ (j + 1) * (4 * R * β ^ 2)) = 4 * R ^ 2 * (θ ^ (j + 1) * β ^ 2) := by ring
        _ ≤ 4 * R ^ 2 * (δ * χ * (C + 1)) ^ 2 := mul_le_mul_of_nonneg_left main (by positivity)
        _ = _ := by ring
    exact le_of_abs_le (abs_le_of_sq_le_sq tot (by positivity))
  refine (sum_le_sum term).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end

end Realization.Landmarks
