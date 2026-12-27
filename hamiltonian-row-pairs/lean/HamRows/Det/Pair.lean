module

public import HamRows.Det.Ratio
public import HamRows.Det.Hadamard
public import HamRows.Det.Liu
public import HamRows.Det.Minor
public import HamRows.Det.Log

/-!
# Proposition 3.1 of the article (`StepPair`, `StepNear`)
-/

@[expose] public section

namespace HamRows.Det

open Finset Equiv Intercalates
open scoped Classical

variable {n t : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] (β : Perm (Fin n))

/-- The doubly stochastic matrix `G β⁻¹ / j`: columns `c`, `d`, with the entry `1 / j` if `(c, β d)` is an edge. -/
noncomputable def WW (G : Fin n → Fin n → Prop) [DecidableRel G] (β : Perm (Fin n)) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun c d => if G c (β d) then ((n : ℝ) - t)⁻¹ else 0

/-- The weight of a permutation. -/
theorem prod_WW (σ : Perm (Fin n)) : ∏ c, WW G β t c (σ c) = if ∀ c, G c (β (σ c)) then (((n : ℝ) - t)⁻¹) ^ n else 0 := by
  unfold WW
  split_ifs with h
  · rw [prod_congr rfl fun c _ => if_pos (h c), prod_const, card_univ, Fintype.card_fin]
  · push Not at h
    obtain ⟨c, hc⟩ := h
    exact prod_eq_zero (mem_univ c) (if_neg hc)

/-- The permanent of `W[Sᶜ]` counts the matchings after the removal of `S` and `β(S)`. -/
theorem per_WW (S : Finset (Fin n)) : ((WW G β t).submatrix (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n) Subtype.val).permanent =
    (((n : ℝ) - t)⁻¹) ^ (n - S.card) * Zs G β S := by
  rw [← Matrix.permanent_transpose]
  unfold Matrix.permanent
  have e : ∀ τ : Perm (Sᶜ : Finset (Fin n)), ∏ i, ((WW G β t).submatrix (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n) Subtype.val).transpose (τ i) i =
      if ∀ i : (Sᶜ : Finset (Fin n)), G i.1 (β (τ i).1) then (((n : ℝ) - t)⁻¹) ^ (n - S.card) else 0 := by
    intro τ
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    unfold WW
    split_ifs with h
    · rw [prod_congr rfl fun c _ => if_pos (h c), prod_const, card_univ, Fintype.card_coe, card_compl, Fintype.card_fin]
    · push Not at h
      obtain ⟨c, hc⟩ := h
      exact prod_eq_zero (mem_univ c) (if_neg hc)
  rw [sum_congr rfl fun τ _ => e τ, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  unfold Zs
  -- `τ` corresponds to `β` on `S` and `β τ` elsewhere
  refine card_bij (fun τ _ => β * Perm.ofSubtype τ) (fun τ hτ => ?_) (fun τ _ τ' _ h => ?_) fun σ hσ => ?_
  · have hτ := (mem_filter.1 hτ).2
    refine mem_pm.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rw [Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem _ hc]
    · rw [Perm.mul_apply, Perm.ofSubtype_apply_of_mem _ hc]; exact hτ ⟨c, hc⟩
  · exact Perm.ofSubtype_injective (mul_left_cancel h)
  · obtain ⟨h1, h2⟩ := mem_pm.1 hσ
    have fix : ∀ c, (β⁻¹ * σ) c ≠ c → c ∈ Sᶜ := fun c ne => by
      by_contra hc
      exact ne (by rw [Perm.mul_apply, h1 c hc]; simp)
    have inv : ∀ c, (β⁻¹ * σ) c ∈ Sᶜ ↔ c ∈ Sᶜ := by
      intro c
      by_cases q : (β⁻¹ * σ) c = c
      · rw [q]
      · refine ⟨fun _ => fix c q, fun _ => fix _ fun q' => q ((β⁻¹ * σ).injective q')⟩
    have e' := Perm.ofSubtype_subtypePerm (f := β⁻¹ * σ) inv fix
    refine ⟨(β⁻¹ * σ).subtypePerm inv, mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, ?_⟩
    · rw [Perm.subtypePerm_apply]
      have : β ((β⁻¹ * σ) i.1) = σ i.1 := by simp
      simp only [this]
      exact h2 i.1 i.2
    · rw [e', mul_inv_cancel_left]

/-- The conditional probability, by Liu's identity. -/
theorem prob_eq (L : Liu) (H : IsHost G n t) (hn : 1000000 ≤ n) (ht : 1000 * t ≤ n) :
    (n : ℝ) * ex G (fun σ => hamI β σ) = -∑ S : Finset (Fin n), (-1) ^ S.card * (S.card : ℝ) *
      ((WW G β t).submatrix (Subtype.val : S → Fin n) Subtype.val).det * RS G β t S := by
  have tR : 1000 * (t : ℝ) ≤ n := by exact_mod_cast ht
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have j0 : 0 < (n : ℝ) - t := by linarith
  have z0 : (0 : ℝ) < Zs G β ∅ := by exact_mod_cast Zs_pos β H (S := ∅) (by rw [card_empty]; omega)
  have m : (matchings G).card = Zs G β ∅ := by unfold Zs; rw [compl_empty, pm_univ]
  -- the left side of the identity
  have left : ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => LongCycle.Long σ), ∏ c, WW G β t c (σ c) =
      (((n : ℝ) - t)⁻¹) ^ n * ∑ σ ∈ matchings G, hamI β σ := by
    simp only [prod_WW]
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    unfold hamI matchings
    rw [sum_boole, filter_filter]
    congr 1
    refine card_equiv (Equiv.mulLeft β) fun σ => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, Perm.mul_apply]
    rw [and_comm]
    refine and_congr Iff.rfl ?_
    unfold LongCycle.Long IsHam
    rw [inv_mul_cancel_left]
  have id := L n (WW G β t)
  rw [left] at id
  have e : ∀ S : Finset (Fin n), (-1 : ℝ) ^ S.card * (S.card : ℝ) * ((WW G β t).submatrix (Subtype.val : S → Fin n) Subtype.val).det *
      ((WW G β t).submatrix (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n) Subtype.val).permanent =
        ((((n : ℝ) - t)⁻¹) ^ n * Zs G β ∅) * ((-1) ^ S.card * (S.card : ℝ) * ((WW G β t).submatrix (Subtype.val : S → Fin n) Subtype.val).det *
          RS G β t S) := by
    intro S
    rw [per_WW]
    have kn : S.card ≤ n := by have := card_le_univ S; rwa [Fintype.card_fin] at this
    have p : (((n : ℝ) - t)⁻¹) ^ (n - S.card) = (((n : ℝ) - t)⁻¹) ^ n * ((n : ℝ) - t) ^ S.card := by
      have h1 : (((n : ℝ) - t)⁻¹) ^ n = (((n : ℝ) - t)⁻¹) ^ (n - S.card) * (((n : ℝ) - t)⁻¹) ^ S.card := by
        rw [← pow_add]; congr 1; omega
      rw [h1, mul_assoc, ← mul_pow, inv_mul_cancel₀ j0.ne', one_pow, mul_one]
    rw [p]
    unfold RS
    field_simp
  rw [sum_congr rfl fun S _ => e S, ← mul_sum, ← mul_neg] at id
  unfold ex
  rw [m]
  have q0 : (((n : ℝ) - t)⁻¹) ^ n ≠ 0 := by positivity
  have id2 : (n : ℝ) * ∑ σ ∈ matchings G, hamI β σ = Zs G β ∅ * -∑ S : Finset (Fin n), (-1) ^ S.card * (S.card : ℝ) *
      ((WW G β t).submatrix (Subtype.val : S → Fin n) Subtype.val).det * RS G β t S := by
    refine mul_left_cancel₀ q0 ?_
    linear_combination id
  rw [mul_div_assoc', id2, mul_div_cancel_left₀ _ z0.ne']

/-- **The error**: the quotients `R_S` may be replaced by `1`. -/
theorem error_le (H : IsHost G n t) (hn : 1000000 ≤ n) (ht : 1000 * t ≤ n) :
    |∑ S : Finset (Fin n), (-1) ^ S.card * (S.card : ℝ) * ((WW G β t).submatrix (Subtype.val : S → Fin n) Subtype.val).det *
      (RS G β t S - 1)| ≤ 300 * (∑' k, tm (2 * Real.exp 300) k) / n := by
  have tR : 1000 * (t : ℝ) ≤ n := by exact_mod_cast ht
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have j0 : 0 < (n : ℝ) - t := by linarith
  have nj : (n : ℝ) / (n - t) ≤ 2 := by rw [div_le_iff₀ j0]; linarith
  have M0 : (0 : ℝ) ≤ 2 * Real.exp 300 := by positivity
  let f : ℕ → ℝ := fun k => (k : ℝ) * (√k * ((n : ℝ) - t)⁻¹) ^ k * (300 * (k : ℝ) ^ 2 / n * Real.exp 300 ^ k)
  have each : ∀ S : Finset (Fin n), |(-1) ^ S.card * (S.card : ℝ) * ((WW G β t).submatrix (Subtype.val : S → Fin n) Subtype.val).det *
      (RS G β t S - 1)| ≤ f S.card := by
    intro S
    have h1 : |((WW G β t).submatrix (Subtype.val : S → Fin n) Subtype.val).det| ≤ (√S.card * ((n : ℝ) - t)⁻¹) ^ S.card := by
      have := hadamard ((WW G β t).submatrix (Subtype.val : S → Fin n) Subtype.val) (b := ((n : ℝ) - t)⁻¹) fun i j => by
        rw [Matrix.submatrix_apply]
        unfold WW
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_zero]; positivity
      rwa [Fintype.card_coe] at this
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (RS_near β H hn ht S) (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S _ => each S).trans ?_)
  rw [← powerset_univ, sum_powerset_apply_card f, card_univ, Fintype.card_fin]
  have term : ∀ k ∈ range (n + 1), n.choose k • f k ≤ 300 / n * tm (2 * Real.exp 300) k := by
    intro k _
    rw [nsmul_eq_mul]
    have c : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
    have fk : 0 ≤ f k := by simp only [f]; positivity
    refine (mul_le_mul_of_nonneg_right c fk).trans ?_
    have e : (n : ℝ) ^ k / k.factorial * f k = 300 / n * ((k : ℝ) ^ 3 * (((n : ℝ) / (n - t)) * Real.exp 300) ^ k * √k ^ k / k.factorial) := by
      simp only [f, mul_pow, div_pow, inv_pow]
      field_simp
    rw [e]
    unfold tm
    gcongr
  refine (sum_le_sum term).trans ?_
  rw [← mul_sum, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) n0.le
  exact (summable_tm M0).sum_le_tsum _ fun k _ => tm_nonneg M0 k

/-! ## Histories -/

theorem cnt_eq {h : List (Perm (Fin n))} (hh : Rect h) (c s : Fin n) : cnt h c s = if hostG h c s then 0 else 1 := by
  unfold cnt
  split_ifs with g
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro i hi e
    exact row_used (mem_range.1 hi) c (e ▸ g)
  · obtain ⟨i, hi, e⟩ := exists_row g
    rw [Nat.cast_eq_one, card_eq_one]
    refine ⟨i, ext fun k => ?_⟩
    rw [mem_filter, mem_singleton, mem_range]
    constructor
    · rintro ⟨hk, e'⟩
      by_contra ne
      exact row_ne hh hk hi ne c (e'.trans e.symm)
    · rintro rfl; exact ⟨hi, e⟩

/-- The determinant of the article is that of the matrix `W`. -/
theorem detL_eq {h : List (Perm (Fin n))} (hh : Rect h) (hn : 0 < n) (ht : 1000 * h.length ≤ n) (r : ℕ) :
    detL h r = (1 - WW (hostG h) (row h r) h.length + Matrix.of fun _ _ => (n : ℝ)⁻¹).det := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have tR : 1000 * (h.length : ℝ) ≤ n := by exact_mod_cast ht
  have j0 : (n : ℝ) - h.length ≠ 0 := by
    have : 0 < (n : ℝ) - h.length := by linarith
    exact this.ne'
  unfold detL
  congr 1
  ext c d
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply]
  unfold Xz WW
  rw [cnt_eq hh]
  split_ifs <;> field_simp <;> ring

theorem stepPair : StepPair := by
  intro L MS _
  refine ⟨300 * ∑' k, tm (2 * Real.exp 300) k, 1000000, fun n hn h hh ht r hr => ?_⟩
  have H := isHost_of_rect hh
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have tR : 1000 * (h.length : ℝ) ≤ n := by exact_mod_cast ht
  have j0 : (n : ℝ) - h.length ≠ 0 := by
    have : 0 < (n : ℝ) - h.length := by linarith
    exact this.ne'
  have jn : ∀ m : ℕ, m + h.length = n → (m : ℝ) * ((n : ℝ) - h.length)⁻¹ = 1 := fun m hm => by
    have hm : (m : ℝ) + h.length = n := by exact_mod_cast hm
    have : (m : ℝ) = (n : ℝ) - h.length := by linarith
    rw [this, mul_inv_cancel₀ j0]
  have rows : ∀ c, ∑ d, WW (hostG h) (row h r) h.length c d = 1 := by
    intro c
    unfold WW
    rw [Equiv.sum_comp (row h r) fun s => if hostG h c s then ((n : ℝ) - h.length)⁻¹ else 0, ← sum_filter, sum_const, nsmul_eq_mul]
    exact jn _ (card_col H c)
  have cols : ∀ d, ∑ c, WW (hostG h) (row h r) h.length c d = 1 := by
    intro d
    unfold WW
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact jn _ (card_sym H _)
  have a := prob_eq (row h r) L H hn ht
  have b := MS n (by omega) (WW (hostG h) (row h r) h.length) rows cols
  have e := error_le (row h r) H hn ht
  have p : pH h r = ex (hostG h) fun σ => hamI (row h r) σ := rfl
  rw [p, a, detL_eq hh (by omega) ht, ← b, neg_sub_neg, ← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) e
  rw [← abs_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun S _ => by ring

end HamRows.Det
