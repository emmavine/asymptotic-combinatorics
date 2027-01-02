module

public import Duplex.Dense.Dichotomy
public import Duplex.Dense.Walk

@[expose] public section

/-!
# Families of phases which are far from each other

The walk on the columns goes from a column to the symbol in the row `s`, then back to a column in the row `t`. If both rows
are hot, the two cells are controlled by the cost.
-/

namespace Duplex.Dense
open Finset ProperPlex ProperPlex.LatinParity
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {L : Square n}

/-- From the column `y` to the column with the same symbol, in another row. -/
def turnBack (hL : Duplex.IsLatin L) (p : Fin n × Fin n) : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective _ ((proper hL).1 p.1)).trans (Equiv.ofBijective _ ((proper hL).1 p.2)).symm

theorem turnBack_spec (hL : Duplex.IsLatin L) (p : Fin n × Fin n) (y : Fin n) : L p.2 (turnBack hL p y) = L p.1 y :=
  (Equiv.ofBijective _ ((proper hL).1 p.2)).apply_symm_apply (L p.1 y)

namespace Hot

variable {hot : Finset (Letter n)} {D : Finset (Cell n)} {δ : ℝ}

/-- A phase which is not close to a gauge has small means. -/
theorem signal_far (h : Hot L hot D δ) (hδ : δ ≤ 1 / 10 ^ 12) {θ : Phase n} (hc : cost L D θ ≤ δ * n ^ 2) (hf : ¬ Near θ)
    (i : Fin 3) : ‖signal θ i‖ ^ 2 ≤ hotC * δ * n ^ 2 := by
  rcases h.dichotomy hc with h1 | ⟨γ, h1, h2⟩
  · exact h1 i
  · refine (hf ⟨γ, h1, h2.trans_lt ?_⟩).elim
    have hn := h.npos
    rw [hotC]
    have h3 : δ * n ≤ 1 / 10 ^ 12 * n := by gcongr
    linarith

/-- A close phase of small cost is very close. -/
theorem near_improve (h : Hot L hot D δ) (hδ : δ ≤ 1 / 10 ^ 12) {θ : Phase n} (hc : cost L D θ ≤ δ * n ^ 2) (hθ : Near θ) :
    ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∑ v, ‖θ v - γ v.1‖ ^ 2 ≤ hotC * δ * n := by
  have hn := h.npos
  rcases h.dichotomy hc with h1 | h1
  swap
  · exact h1
  exfalso
  obtain ⟨γ, -, h2⟩ := hθ
  have h3 : ∑ x, ‖θ (0, x) - γ 0‖ ^ 2 ≤ 3 * n / 10 ^ 4 := by
    refine le_trans ?_ h2.le
    rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun i => ∑ x, ‖θ (i, x) - γ i‖ ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ 0)
  have h4 := signal_ge (hot := univ) (θ := θ) 0 (γ 0) (η := 1 / 50) (by norm_num) (by
    rw [show row (univ : Finset (Letter n)) 0 = univ by ext; simp [row]]
    linarith)
  rw [show row (univ : Finset (Letter n)) 0 = univ by ext; simp [row], card_univ, Fintype.card_fin] at h4
  have h5 := (pow_le_pow_left₀ (by positivity : 0 ≤ 0.8 * (n : ℝ)) (by linarith) 2).trans (h1 0)
  rw [hotC] at h5
  have h6 : δ * (n : ℝ) ^ 2 ≤ 1 / 10 ^ 12 * n ^ 2 := by gcongr
  have h7 : 0 < (n : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Number of phases far from each other.** In the application `δ` is a negative power of `n` and `J` is a constant. -/
theorem card_le_family (h : Hot L hot D δ) {I : Type} [Fintype I] (θ : I → Phase n)
    (hc : ∀ a, cost L D (θ a) ≤ δ * n ^ 2) (hf : ∀ a b, a ≠ b → ¬ Near (θ a - θ b)) {J : ℕ} (hJ : 0 < J)
    (hδ : (10 ^ 13 * J * δ) ^ J * n ≤ 1) : (Fintype.card I : ℝ) ≤ 8 * 12 ^ J * n := by
  have hn := h.npos
  have hδ0 := h.nonneg
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.pos
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have : NeZero n := ⟨h.pos.ne'⟩
  have h1 : 10 ^ 13 * J * δ ≤ 1 := by
    by_contra! hlt
    have := one_lt_pow₀ hlt hJ.ne'
    nlinarith
  have h2 : 10 ^ 13 * δ ≤ 1 := by nlinarith
  set R := row hot 0 with hR
  set H := (#R : ℝ) with hH
  have hH1 : 0.3 * (n : ℝ) ≤ H := h.row_ge 0
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH1
  have key := Walk.card_le (I := I) (X := Fin n) (turnBack h.square) (R ×ˢ R)
    (g := fun a p => wave (θ a (0, p.1) - θ a (0, p.2))) (f := fun a y => wave (θ a (1, y))) (by simp) (by simp)
    (q := 80 * δ * n) (r := 0.09) (κ := hotC * (2 * δ)) (by norm_num) (by rw [hotC]; positivity) ?_
    (by simpa using h.pos.ne') ?_ ?_ (J := J) ?_ ?_
  · rw [Fintype.card_fin] at key
    have h3 : (1 : ℝ) ≤ 12 ^ J * 0.09 ^ J := by rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 12 ^ J)
    have h5 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    linarith
  · rw [Fintype.card_prod, Fintype.card_fin, card_product]
    push_cast
    nlinarith
  · -- the error of one step
    intro a
    let T (s : Fin n) : ℝ := ∑ y, ‖cellSum (latin L) (θ a) (s, y)‖
    have h3 : ∑ s ∈ R, T s ≤ 1.5 * δ * n ^ 2 := by
      have h4 := h.cost_part (hc a) (s := R ×ˢ univ) fun e he => ⟨0, mem_row.mp (mem_product.mp he).1⟩
      rwa [sum_product] at h4
    have h4 (p : Fin n × Fin n) : ∑ y, ‖wave (θ a (1, turnBack h.square p y)) -
        wave (θ a (0, p.1) - θ a (0, p.2)) * wave (θ a (1, y))‖ ≤ 8 * T p.1 + 8 * T p.2 := by
      have h5 : T p.2 = ∑ y, ‖cellSum (latin L) (θ a) (p.2, turnBack h.square p y)‖ :=
        (Equiv.sum_comp (turnBack h.square p) fun y => ‖cellSum (latin L) (θ a) (p.2, y)‖).symm
      rw [h5, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      rw [← wave_add]
      refine (chord_le _ _).trans ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h6 : θ a (1, turnBack h.square p y) - (θ a (0, p.1) - θ a (0, p.2) + θ a (1, y)) =
          cellSum (latin L) (θ a) (p.2, turnBack h.square p y) - cellSum (latin L) (θ a) (p.1, y) := by
        rw [latin_sum, latin_sum]
        simp only [turnBack_spec]
        abel
      rw [h6, add_comm]
      exact norm_sub_le _ _
    refine (sum_le_sum fun p _ => h4 p).trans ?_
    rw [sum_product]
    simp only [sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul, card_product]
    push_cast
    rw [← hH]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 * H)
    have h6 : 0 ≤ δ * n * H := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hH1 h6]
  · -- almost orthogonality on the steps
    intro a b hab
    have h3 := (h.mono (subset_refl D) (by linarith : δ ≤ 2 * δ)).signal_far (by linarith) (θ := θ a - θ b)
      ((cost_sub_le D _ _).trans (by linarith [hc a, hc b])) (hf a b hab) 0
    have h4 : ∑ p : Fin n × Fin n, wave (θ a (0, p.1) - θ a (0, p.2)) * conj (wave (θ b (0, p.1) - θ b (0, p.2))) =
        signal (θ a - θ b) 0 * conj (signal (θ a - θ b) 0) := by
      rw [signal, map_sum, sum_mul_sum, Fintype.sum_prod_type]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      rw [← wave_sub, ← wave_sub, Pi.sub_apply, Pi.sub_apply]
      congr 1
      abel
    rw [h4, norm_mul, RCLike.norm_conj, ← pow_two, Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [← pow_two]
    exact h3
  · rw [Fintype.card_fin]
    have h3 := mul_le_mul_of_nonneg_right h1 hn.le
    nlinarith
  · rw [Fintype.card_fin]
    have h3 : 8 * (hotC * (2 * δ)) ^ J ≤ 0.09 ^ J * (10 ^ 13 * J * δ) ^ J := by
      have h4 : (8 : ℝ) ≤ 8 ^ J := le_self_pow₀ (by norm_num) hJ.ne'
      calc _ ≤ (8 : ℝ) ^ J * (hotC * (2 * δ)) ^ J := by
            refine mul_le_mul_of_nonneg_right h4 (pow_nonneg ?_ _)
            rw [hotC]; positivity
        _ = (8 * (hotC * (2 * δ))) ^ J := (mul_pow _ _ _).symm
        _ ≤ (0.09 * (10 ^ 13 * J * δ)) ^ J := by
            rw [hotC]
            refine pow_le_pow_left₀ (by positivity) ?_ _
            nlinarith
        _ = _ := mul_pow _ _ _
    calc _ ≤ 0.09 ^ J * (10 ^ 13 * J * δ) ^ J * (n : ℝ) := mul_le_mul_of_nonneg_right h3 hn.le
      _ = 0.09 ^ J * ((10 ^ 13 * J * δ) ^ J * n) := mul_assoc _ _ _
      _ ≤ 0.09 ^ J * 1 := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ = _ := mul_one _

/-- The same bound for a finite set of phases. -/
theorem card_le (h : Hot L hot D δ) (T : Finset (Phase n)) (hc : ∀ θ ∈ T, cost L D θ ≤ δ * n ^ 2)
    (hf : ∀ θ ∈ T, ∀ ψ ∈ T, θ ≠ ψ → ¬ Near (θ - ψ)) {J : ℕ} (hJ : 0 < J) (hδ : (10 ^ 13 * J * δ) ^ J * n ≤ 1) :
    (#T : ℝ) ≤ 8 * 12 ^ J * n := by
  have h1 := h.card_le_family (I := T) (fun θ => θ.1) (fun θ => hc _ θ.2)
    (fun θ ψ hne => hf _ θ.2 _ ψ.2 fun he => hne (Subtype.ext he)) hJ hδ
  rwa [Fintype.card_coe] at h1

end Hot

end

end Duplex.Dense
