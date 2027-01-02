module

public import Duplex.Gains.Sums
public import Duplex.Words.Scales

@[expose] public section

/-!
# The gain of the triples with powers of the order

`J` bounds the number of rows, as in `Words.word_bound_scaled`. Each row outside the isolated pairs gains `m ^ (-κ / 100)`.
-/

namespace Duplex.Gains
open Finset NearTransversals NearTransversals.Reveal PerfectCovers PerfectCovers.Full Duplex.Scales Duplex.Words
open scoped BigOperators Classical

noncomputable section

lemma pow_ratio {b J : ℕ} (hb : 0 < b) : ((J : ℝ) / b) ^ b ≤ Real.exp J := by
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (J : ℝ) (Nat.cast_nonneg _) b)
  rw [div_pow]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact_mod_cast Nat.factorial_le_pow b

/-- The words without an isolated pair, with powers of the order. -/
theorem free_scaled {κ η : ℝ} (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (p : Box m → ℝ) (D : Coord m → ℝ), RowLaw (m ^ᵣ η) p → (∀ v, 0 ≤ D v) → (∀ v, D v ≤ 3) →
      ∀ J b : ℕ, 1 ≤ J → J ≤ cutoff κ m → b ≤ J → ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = b →
        (m : ℝ) ^ b / b.factorial * layer p (fun v => D v + m ^ᵣ η * √(J / m)) I 0 ≤
          (m ^ᵣ (-κ / 100)) ^ b * Real.exp ((2 + Real.log (2 ^ 20)) * J + m ^ᵣ (-κ / 8) * ∑ v, D v) := by
  obtain ⟨m₀, hm⟩ := exists_large hη 16
  refine ⟨m₀, fun m hm₀ p D hp hD hD3 J b hJ hJK hbJ I _ _ hI => ?_⟩
  have h := hm m hm₀
  have m0 := h.n_pos
  have S0 : 0 ≤ ∑ v, D v := sum_nonneg fun v _ => hD v
  have L0 : 0 ≤ Real.log (2 ^ 20) := Real.log_nonneg (by norm_num)
  have J0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [layer_empty I hI]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_mul]
    exact Real.one_le_exp (by have := h.pos (-κ / 8); positivity)
  subst hI
  set b := Fintype.card I
  have b0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have bJ : (b : ℝ) ≤ J := by exact_mod_cast hbJ
  have root (a : ℝ) : √(m ^ᵣ a) = m ^ᵣ (a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul m0.le]; congr 1; ring
  have ratio : (J : ℝ) / m ≤ m ^ᵣ (-κ / 2) := by
    rw [div_le_iff₀ m0]
    have h1 : (J : ℝ) ≤ m ^ᵣ (1 - κ / 2) :=
      (show (J : ℝ) ≤ cutoff κ m by exact_mod_cast hJK).trans (Nat.floor_le (h.pos _).le)
    refine h1.trans_eq ?_
    conv_rhs => rw [show (m ^ᵣ (-κ / 2)) * (m : ℝ) = m ^ᵣ (-κ / 2) * m ^ᵣ 1 by rw [← h.self]]
    rw [h.mul]; congr 1; ring
  set β := √((b : ℝ) / m) with hβ
  have βpos : 0 < β := Real.sqrt_pos.mpr (div_pos b0 m0)
  have βsq : β ^ 2 = b / m := Real.sq_sqrt (div_pos b0 m0).le
  have βJ : β ≤ √((J : ℝ) / m) := Real.sqrt_le_sqrt (by gcongr)
  have βle : β ≤ m ^ᵣ (-κ / 4) :=
    (βJ.trans (Real.sqrt_le_sqrt ratio)).trans ((root _).le.trans (h.mono (by linarith)))
  have e1 : 1 ≤ m ^ᵣ η := h.one_le_pow hη.le
  have hs : SmallScale m b β := by
    refine ⟨h.one, hb, βpos, ?_, by rw [βsq]; field_simp⟩
    have h2 : m ^ᵣ (-η) ≤ 1 / 16 := by
      rw [← h.inv, one_div]
      exact inv_anti₀ (by norm_num) h.const
    exact (βle.trans (h.mono (by linarith))).trans h2
  have R1 : 1 ≤ m ^ᵣ (κ / 10) := h.one_le_pow (by linarith)
  have Rβ : m ^ᵣ (κ / 10) * β ≤ m ^ᵣ (-κ / 8) := by
    refine (mul_le_mul_of_nonneg_left βle (h.pos _).le).trans ?_
    rw [h.mul]; exact h.mono (by linarith)
  have hρ : β ≤ m ^ᵣ η * √((J : ℝ) / m) := βJ.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) e1)
  have key := free_bound hp hD hD3 hs R1 (Rβ.trans (h.pow_le_one (by linarith))) hρ
  rw [← layer_zero (c := fun v => D v + m ^ᵣ η * √((J : ℝ) / m))] at key
  have q0 : 0 ≤ (J : ℝ) / b := by positivity
  have q1 : 1 ≤ (J : ℝ) / b := (one_le_div b0).mpr bJ
  have rb : m ^ᵣ η * √((J : ℝ) / m) / β = m ^ᵣ η * √((J : ℝ) / b) := by
    rw [mul_div_assoc, hβ, ← Real.sqrt_div (by positivity)]
    congr 2; field_simp
  have er : Real.exp (Real.log (m ^ᵣ (κ / 10)) / 6) = m ^ᵣ (κ / 60) := by
    rw [Real.log_rpow m0, Real.rpow_def_of_pos m0]; congr 1; ring
  have sq3 : √((J : ℝ) / b) ^ 3 = J / b * √((J : ℝ) / b) := by
    rw [pow_succ, Real.sq_sqrt q0]
  have base : 2 ^ 20 * m ^ᵣ η * (m ^ᵣ η * √((J : ℝ) / m) / β) ^ 3 * β ^ 2 / Real.exp (Real.log (m ^ᵣ (κ / 10)) / 6) ≤
      2 ^ 20 * m ^ᵣ (-κ / 100) * (J / b) * (J / m) := by
    have e2 : m ^ᵣ η * (m ^ᵣ η) ^ 3 / m ^ᵣ (κ / 60) ≤ m ^ᵣ (-κ / 100) := by
      rw [h.pow, h.mul, h.div]; exact h.mono (by push_cast; linarith)
    have e3 : √((J : ℝ) / b) ≤ J / b := Real.sqrt_le_iff.mpr ⟨q0, by nlinarith⟩
    rw [rb, er, mul_pow, sq3, βsq]
    calc _ = 2 ^ 20 * (m ^ᵣ η * (m ^ᵣ η) ^ 3 / m ^ᵣ (κ / 60)) * √((J : ℝ) / b) * (J / m) := by field_simp
      _ ≤ _ := by gcongr
  have pq := pow_ratio (J := J) hb
  have pf := Real.pow_div_factorial_le_exp (J : ℝ) J0 b
  have p2 : ((2 : ℝ) ^ 20) ^ b ≤ Real.exp (Real.log (2 ^ 20) * J) := by
    calc ((2 : ℝ) ^ 20) ^ b ≤ (2 ^ 20) ^ J := pow_le_pow_right₀ (by norm_num) hbJ
      _ = _ := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have pe : Real.exp (m ^ᵣ (κ / 10) * (∑ v, D v) * β / 8) ≤ Real.exp (m ^ᵣ (-κ / 8) * ∑ v, D v) := by
    refine Real.exp_le_exp.mpr ?_
    have h3 := mul_le_mul_of_nonneg_right Rβ S0
    have h4 : 0 ≤ m ^ᵣ (κ / 10) * β * ∑ v, D v := by have := h.pos (κ / 10); positivity
    linarith
  have base0 : 0 ≤ 2 ^ 20 * m ^ᵣ η * (m ^ᵣ η * √((J : ℝ) / m) / β) ^ 3 * β ^ 2 / Real.exp (Real.log (m ^ᵣ (κ / 10)) / 6) := by
    positivity
  have ε0 := (h.pos (-κ / 100)).le
  calc _ ≤ (m : ℝ) ^ b / b.factorial * ((2 ^ 20 * m ^ᵣ (-κ / 100) * (J / b) * (J / m)) ^ b *
        Real.exp (m ^ᵣ (-κ / 8) * ∑ v, D v)) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ base0 base b) pe (Real.exp_pos _).le (by positivity)
    _ = (2 ^ 20) ^ b * (m ^ᵣ (-κ / 100)) ^ b * ((J : ℝ) / b) ^ b * ((J : ℝ) ^ b / b.factorial) *
        Real.exp (m ^ᵣ (-κ / 8) * ∑ v, D v) := by
        rw [mul_pow, mul_pow, mul_pow, div_pow (J : ℝ) m]
        field_simp
    _ ≤ Real.exp (Real.log (2 ^ 20) * J) * (m ^ᵣ (-κ / 100)) ^ b * Real.exp J * Real.exp J *
        Real.exp (m ^ᵣ (-κ / 8) * ∑ v, D v) := by gcongr
    _ = (m ^ᵣ (-κ / 100)) ^ b * (Real.exp (Real.log (2 ^ 20) * J) * Real.exp J * Real.exp J *
        Real.exp (m ^ᵣ (-κ / 8) * ∑ v, D v)) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

/-- **Words with `2 l` rows in isolated pairs and `b` other rows.** -/
theorem layer_scaled {κ η : ℝ} (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (p : Box m → ℝ) (D : Coord m → ℝ), RowLaw (m ^ᵣ η) p → (∀ v, 0 ≤ D v) → (∀ v, D v ≤ 3) →
      ∀ J l b : ℕ, 1 ≤ J → J ≤ cutoff κ m → 2 * l + b ≤ J → ∀ (I : Type) [Fintype I] [DecidableEq I],
        Fintype.card I = 2 * l + b →
        (m : ℝ) ^ (2 * l + b) / (2 * l + b).factorial * layer p (fun v => D v + m ^ᵣ η * √(J / m)) I l ≤
          ((m : ℝ) ^ 2 * (∑ v, p v ^ 2) / 2) ^ l / l.factorial * (m ^ᵣ (-κ / 100)) ^ b *
            Real.exp ((2 + Real.log (2 ^ 20)) * J + m ^ᵣ (-κ / 8) * ∑ v, D v) := by
  obtain ⟨m₀, hm⟩ := free_scaled hη hκ hκ1
  refine ⟨max m₀ 1, fun m hm₀ p D hp hD hD3 J l b hJ hJK hlb I _ _ hI => ?_⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast (le_of_max_le_right hm₀ : 1 ≤ m)
  have c0 : ∀ v, 0 ≤ D v + m ^ᵣ η * √((J : ℝ) / m) := fun v => by have := hD v; positivity
  set E := (m ^ᵣ (-κ / 100)) ^ b * Real.exp ((2 + Real.log (2 ^ 20)) * J + m ^ᵣ (-κ / 8) * ∑ v, D v)
  have key := layer_bound (B := b.factorial / (m : ℝ) ^ b * E) hp.nonneg c0 (b := b) (by
    intro I' _ _ hI'
    have := hm m (le_of_max_le_left hm₀) p D hp hD hD3 J b hJ hJK (by omega) I' hI'
    calc _ = b.factorial / (m : ℝ) ^ b * ((m : ℝ) ^ b / b.factorial *
          layer p (fun v => D v + m ^ᵣ η * √((J : ℝ) / m)) I' 0) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)) l I hI
  calc _ ≤ (m : ℝ) ^ (2 * l + b) / (2 * l + b).factorial * _ := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by
      have h1 : (2 * l + b).factorial ≠ 0 := Nat.factorial_ne_zero _
      rw [pow_add, pow_mul, div_pow, mul_pow]
      simp only [E]
      field_simp

/-- **The sum over the words of `j` triples**, with the charges of `word_bound_scaled`. -/
theorem triples_scaled {κ η : ℝ} (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (p : Box m → ℝ) (a : Coord m → ℝ), RowLaw (m ^ᵣ η) p → (∀ v, 0 ≤ a v) → (∀ v, a v ≤ 2) →
      ∀ J j : ℕ, 1 ≤ J → J ≤ cutoff κ m → j ≤ J →
        (m : ℝ) ^ j / j.factorial * ∑ f : Fin j → Box m, (∏ t, p (f t)) *
            ∏ v ∈ ones (tally f), (drop a v + m ^ᵣ η * √(J / m)) ≤
          Real.exp ((2 + Real.log (2 ^ 20)) * J + m ^ᵣ (-κ / 8) * ∑ v, drop a v) *
            ∑ l ∈ range (j / 2 + 1), ((m : ℝ) ^ 2 * (∑ v, p v ^ 2) / 2) ^ l / l.factorial * (m ^ᵣ (-κ / 100)) ^ (j - 2 * l) := by
  obtain ⟨m₀, hm⟩ := layer_scaled hη hκ hκ1
  refine ⟨m₀, fun m hm₀ p a hp ha ha2 J j hJ hJK hj => ?_⟩
  have d3 : ∀ v, drop a v ≤ 3 := fun v => abs_le.mpr ⟨by nlinarith [ha v], by nlinarith [ha v, ha2 v]⟩
  simp only [charge_ones]
  rw [sum_layers, Fintype.card_fin, mul_sum, mul_sum]
  refine sum_le_sum fun l hl => ?_
  have h2 : 2 * l + (j - 2 * l) = j := by have := mem_range.mp hl; omega
  have := hm m hm₀ p (drop a) hp (fun v => abs_nonneg _) d3 J l (j - 2 * l) hJ hJK (by omega) (Fin j)
    (by rw [Fintype.card_fin, h2])
  rw [h2] at this
  refine this.trans_eq ?_
  ring

end

end Duplex.Gains
