module

public import Duplex.Words.Principal
public import Duplex.Scales.Exponents

@[expose] public section

/-!
# The bounds for one word with powers of the order

The cut is `m ^ (1 - κ / 2)`, the entries of the matrix are at most `C₁ m ^ (2 η - 1)`. The constants are chosen before the order.
-/

namespace Duplex.Words
open Finset Duplex.Pairs Duplex.Scales
open scoped BigOperators Classical

noncomputable section

/-- The cut of the perpendicular degree. -/
def cutoff (κ : ℝ) (m : ℕ) : ℕ := ⌊m ^ᵣ (1 - κ / 2)⌋₊

/-- The radius of the variable of the pairs. -/
def ray (θ : ℝ) : ℝ := 2 / (1 + θ)

lemma one_lt_ray {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : 1 < ray θ := by
  rw [ray, lt_div_iff₀ (by linarith)]; linarith

lemma ray_mul {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : ray θ * θ < 1 := by
  rw [ray, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith

/-- The constant of the entries after the resummation. -/
def growthCost (θ C₁ : ℝ) : ℝ := 25 + 8 * C₁ * (ray θ + ray θ ^ 2 * (1 - ray θ * θ)⁻¹)

/-- All relations between the sizes hold for a large order. -/
theorem sizes {θ C₁ κ η : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hC : 0 ≤ C₁) (hη : 0 < η) (hκ : 64 * η ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 1 ≤ m ∧ 1 ≤ cutoff κ m ∧ cutoff κ m ≤ m ∧
      2 * letterCost * radius (growthCost θ C₁ * m ^ᵣ (2 * η)) m (cutoff κ m) ≤ m ^ᵣ (-κ / 8) ∧
      6 * letterCost * (growthCost θ C₁ * m ^ᵣ (2 * η)) *
        (m ^ᵣ (-κ / 8) + radius (growthCost θ C₁ * m ^ᵣ (2 * η)) m (cutoff κ m)) ≤ m ^ᵣ (-κ / 16) ∧
      8 * entryCost θ (C₁ * m ^ᵣ (2 * η - 1)) (ray θ) * m ≤ growthCost θ C₁ * m ^ᵣ (2 * η) ∧
      ∀ J : ℕ, 1 ≤ J → J ≤ cutoff κ m →
        Room m J (cutoff κ m) (√(J / m)) (m ^ᵣ (-κ / 8)) (growthCost θ C₁ * m ^ᵣ (2 * η)) := by
  have r1 := one_lt_ray h0 h1
  have rt := ray_mul h0 h1
  have i0 : 0 ≤ (1 - ray θ * θ)⁻¹ := inv_nonneg.2 (by linarith)
  have G25 : 25 ≤ growthCost θ C₁ := by
    have : 0 ≤ 8 * C₁ * (ray θ + ray θ ^ 2 * (1 - ray θ * θ)⁻¹) := by positivity
    unfold growthCost; linarith
  set G := growthCost θ C₁ with hG
  have L := letterCost_ge
  obtain ⟨m₀, hm⟩ := exists_large (η := η) hη (10 + 200 * letterCost * G)
  refine ⟨m₀, fun m hm₀ => ?_⟩
  have h := hm m hm₀
  have LG : 32 * 25 ≤ letterCost * G := mul_le_mul L G25 (by norm_num) (by linarith)
  have q10 : (10 : ℝ) ≤ 10 + 200 * letterCost * G := by nlinarith
  have qG : G ≤ 10 + 200 * letterCost * G := by nlinarith
  have qL : 2 * letterCost ≤ 10 + 200 * letterCost * G := by nlinarith
  have qLG : 8 * (6 * letterCost * G) ≤ 10 + 200 * letterCost * G := by nlinarith
  have m0 := h.n_pos
  have cutle : (cutoff κ m : ℝ) ≤ m ^ᵣ (1 - κ / 2) := Nat.floor_le (h.pos _).le
  have c1 : 1 ≤ cutoff κ m := by
    rw [cutoff, Nat.one_le_floor_iff]; exact h.one_le_pow (by linarith)
  have cm : cutoff κ m ≤ m := by
    have : (cutoff κ m : ℝ) ≤ m := cutle.trans ((h.mono (by linarith : 1 - κ / 2 ≤ 1)).trans h.self.ge)
    exact_mod_cast this
  have W1 : G * m ^ᵣ (2 * η) ≤ m ^ᵣ (3 * η) := h.absorb qG (by linarith)
  have W0 : 0 ≤ G * m ^ᵣ (2 * η) := mul_nonneg (by linarith) (h.pos _).le
  have ratio : (cutoff κ m : ℝ) / m ≤ m ^ᵣ (-κ / 2) := by
    rw [div_le_iff₀ m0]
    refine cutle.trans ?_
    conv_rhs => rw [show (m ^ᵣ (-κ / 2)) * (m : ℝ) = m ^ᵣ (-κ / 2) * m ^ᵣ 1 by rw [← h.self]]
    rw [h.mul]; exact h.mono (by linarith)
  have root (a : ℝ) : √(m ^ᵣ a) = m ^ᵣ (a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul m0.le]; congr 1; ring
  have rad : radius (G * m ^ᵣ (2 * η)) m (cutoff κ m) ≤ m ^ᵣ (-κ / 4 + 2 * η) := by
    rw [radius]
    refine (Real.sqrt_le_sqrt (show _ ≤ m ^ᵣ (3 * η + -κ / 2) from ?_)).trans ((root _).le.trans (h.mono (by linarith)))
    rw [mul_div_assoc, ← h.mul]
    exact mul_le_mul W1 ratio (by positivity) (h.pos _).le
  have rad8 : radius (G * m ^ᵣ (2 * η)) m (cutoff κ m) ≤ m ^ᵣ (-κ / 8) := rad.trans (h.mono (by linarith))
  have gain : 8 * (6 * letterCost * (G * m ^ᵣ (2 * η)) *
      (m ^ᵣ (-κ / 8) + radius (G * m ^ᵣ (2 * η)) m (cutoff κ m))) ≤ m ^ᵣ (-κ / 16) := by
    have s : m ^ᵣ (-κ / 8) + radius (G * m ^ᵣ (2 * η)) m (cutoff κ m) ≤ m ^ᵣ (-κ / 8 + η) :=
      h.le_add le_rfl rad8 le_rfl le_rfl
    calc _ = 8 * (6 * letterCost * G) * (m ^ᵣ (2 * η) * (m ^ᵣ (-κ / 8) + radius (G * m ^ᵣ (2 * η)) m (cutoff κ m))) := by ring
      _ ≤ 8 * (6 * letterCost * G) * (m ^ᵣ (2 * η) * m ^ᵣ (-κ / 8 + η)) := by
          have := h.pos (2 * η)
          have : 0 ≤ 8 * (6 * letterCost * G) := by nlinarith
          gcongr
      _ ≤ _ := by rw [h.mul]; exact h.absorb qLG (by linarith)
  have k0 : 0 ≤ 6 * letterCost * (G * m ^ᵣ (2 * η)) *
      (m ^ᵣ (-κ / 8) + radius (G * m ^ᵣ (2 * η)) m (cutoff κ m)) := by
    have := (h.pos (-κ / 8)).le
    have : 0 ≤ radius (G * m ^ᵣ (2 * η)) m (cutoff κ m) := Real.sqrt_nonneg _
    have := letterCost_pos
    positivity
  refine ⟨h.one, c1, cm, ?_, by linarith, ?_, fun J hJ hJK => ⟨h.one, hJ, hJK, rfl, ?_, h.pow_le_one (by linarith), ?_, ?_⟩⟩
  · exact h.le_const_mul qL rad (Real.sqrt_nonneg _) (by linarith)
  · have e : m ^ᵣ (2 * η - 1) * (m : ℝ) = m ^ᵣ (2 * η) := by
      conv_lhs => rw [show (m ^ᵣ (2 * η - 1)) * (m : ℝ) = m ^ᵣ (2 * η - 1) * m ^ᵣ 1 by rw [← h.self]]
      rw [h.mul]; congr 1; ring
    calc _ = 8 * C₁ * (ray θ + ray θ ^ 2 * (1 - ray θ * θ)⁻¹) * (m ^ᵣ (2 * η - 1) * m) := by rw [entryCost]; ring
      _ ≤ _ := by
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ (h.pos _).le
        rw [hG, growthCost]; linarith
  · have a := (Real.sqrt_le_sqrt ratio).trans (root _).le
    exact h.le_const_mul q10 a (Real.sqrt_nonneg _) (by linarith)
  · have := h.one_le_pow (show 0 ≤ 2 * η by linarith)
    nlinarith
  · have := h.pow_le_one (show -κ / 16 ≤ 0 by linarith)
    linarith

/-- **The bound for one word, with powers of the order.** -/
theorem word_bound_scaled {θ E C₁ κ η : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hC : 0 ≤ C₁) (hη : 0 < η) (hκ : 64 * η ≤ κ)
    (hκ1 : κ ≤ 1) : ∃ r C : ℝ, 1 < r ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (σ : Type) [Fintype σ] (b : σ → Fin 3) (a : σ → ℝ)
      (B : Matrix σ σ ℂ), Fintype.card σ = 3 * m → Axis b a B θ E (C₁ * m ^ᵣ (2 * η - 1)) →
      ∀ (J h : ℕ) (k : σ → ℕ), 1 ≤ J → J ≤ cutoff κ m → 2 * h ≤ cutoff κ m → (∀ i, ∑ v with b v = i, k v ≤ J) →
        ‖moment m (cutoff κ m) (level (lift B) h (word (cutoff κ m) b a k))‖ ≤
          (r ^ h)⁻¹ * Real.exp (C * J + m ^ᵣ (-κ / 8) * ∑ v, drop a v) * ∏ v ∈ ones k, (drop a v + m ^ᵣ η * √(J / m)) := by
  have r1 := one_lt_ray h0 h1
  have rt := ray_mul h0 h1
  obtain ⟨m₀, hm⟩ := sizes h0 h1 hC hη hκ hκ1
  set G := growthCost θ C₁ with hG
  have G1 : 1 ≤ √G := by
    have i0 : 0 ≤ (1 - ray θ * θ)⁻¹ := inv_nonneg.2 (by linarith)
    have : 0 ≤ 8 * C₁ * (ray θ + ray θ ^ 2 * (1 - ray θ * θ)⁻¹) := by positivity
    rw [Real.one_le_sqrt, hG, growthCost]; linarith
  have L := letterCost_ge
  have d0 : 0 < factorCost E θ (ray θ) := Real.exp_pos _
  set l := Real.log (8 * letterCost * √G) with hl
  have big : 1 ≤ 8 * letterCost * √G := by nlinarith
  have l0 : 0 ≤ l := Real.log_nonneg big
  have d1 : 0 ≤ |Real.log (2 * factorCost E θ (ray θ))| := abs_nonneg _
  refine ⟨ray θ, 3 * l + 9 / 2 + |Real.log (2 * factorCost E θ (ray θ))|, r1, by positivity, m₀, ?_⟩
  intro m hm₀ σ _ b a B hσ x J h k hJ hJK hh hk
  obtain ⟨m1, -, -, rad, -, ent, room⟩ := hm m hm₀
  have o := room J hJ hJK
  have w := x.word_bound (M := cutoff κ m) o hσ (by linarith) rt ent hk hh hh
  have rp : 0 < ray θ ^ h := by positivity
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have P0 : 0 < m ^ᵣ η := Real.rpow_pos_of_pos (by exact_mod_cast m1) _
  have sW : √(G * m ^ᵣ (2 * η)) = √G * m ^ᵣ η := by
    have : m ^ᵣ (2 * η) = (m ^ᵣ η) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1; push_cast; ring
    rw [this, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq P0.le]
  have D0 (v) : 0 ≤ drop a v := abs_nonneg _
  have sk : ∑ v, k v ≤ 3 * J := by
    rw [← sum_fiberwise univ b k]
    exact (sum_le_sum fun i _ => hk i).trans (by simp)
  have on : #(ones k) ≤ 3 * J := by
    refine le_trans ?_ sk
    rw [ones, card_filter]
    exact sum_le_sum fun v _ => by split_ifs <;> omega
  set β := √((J : ℝ) / m) with hβ
  have β0 : 0 ≤ β := Real.sqrt_nonneg _
  have pr : ∏ v ∈ ones k, (drop a v + √(G * m ^ᵣ (2 * η)) * β) ≤ √G ^ (3 * J) * ∏ v ∈ ones k, (drop a v + m ^ᵣ η * β) := by
    calc _ ≤ ∏ v ∈ ones k, √G * (drop a v + m ^ᵣ η * β) := by
          refine prod_le_prod₀ (fun v _ => by have := D0 v; positivity) fun v _ => ?_
          rw [sW]; nlinarith [mul_le_mul_of_nonneg_right G1 (D0 v)]
      _ = √G ^ #(ones k) * ∏ v ∈ ones k, (drop a v + m ^ᵣ η * β) := by rw [prod_mul_distrib, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ G1 on) (prod_nonneg fun v _ => by have := D0 v; positivity)
  have R0 : 0 ≤ ∏ v ∈ ones k, (drop a v + m ^ᵣ η * β) := prod_nonneg fun v _ => by have := D0 v; positivity
  have S0 : 0 ≤ ∑ v, drop a v := sum_nonneg fun v _ => D0 v
  have e1 : (8 * letterCost) ^ (∑ v, k v) * √G ^ (3 * J) ≤ Real.exp (3 * l * J) := by
    calc _ ≤ (8 * letterCost) ^ (3 * J) * √G ^ (3 * J) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) sk) (by positivity)
      _ = (8 * letterCost * √G) ^ (3 * J) := by rw [← mul_pow]
      _ = Real.exp l ^ (3 * J) := by rw [hl, Real.exp_log (by linarith)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : 2 * factorCost E θ (ray θ) ≤ Real.exp (|Real.log (2 * factorCost E θ (ray θ))| * J) := by
    calc _ = Real.exp (Real.log (2 * factorCost E θ (ray θ))) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 ((le_abs_self _).trans (le_mul_of_one_le_right d1 J1))
  have e3 : Real.exp (2 * letterCost * radius (G * m ^ᵣ (2 * η)) m (cutoff κ m) * ∑ v, drop a v) ≤
      Real.exp (m ^ᵣ (-κ / 8) * ∑ v, drop a v) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right rad S0)
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ rp]
  refine w.trans ?_
  rw [main]
  calc _ ≤ 2 * factorCost E θ (ray θ) * ((8 * letterCost) ^ (∑ v, k v) * Real.exp (9 / 2 * J) *
        Real.exp (2 * letterCost * radius (G * m ^ᵣ (2 * η)) m (cutoff κ m) * ∑ v, drop a v) *
          (√G ^ (3 * J) * ∏ v ∈ ones k, (drop a v + m ^ᵣ η * β))) := by
        have := letterCost_pos
        gcongr
    _ = 2 * factorCost E θ (ray θ) * ((8 * letterCost) ^ (∑ v, k v) * √G ^ (3 * J)) * Real.exp (9 / 2 * J) *
        Real.exp (2 * letterCost * radius (G * m ^ᵣ (2 * η)) m (cutoff κ m) * ∑ v, drop a v) *
          ∏ v ∈ ones k, (drop a v + m ^ᵣ η * β) := by ring
    _ ≤ Real.exp (|Real.log (2 * factorCost E θ (ray θ))| * J) * Real.exp (3 * l * J) * Real.exp (9 / 2 * J) *
        Real.exp (m ^ᵣ (-κ / 8) * ∑ v, drop a v) * ∏ v ∈ ones k, (drop a v + m ^ᵣ η * β) := by
        have := letterCost_pos
        gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- **The main term of a word without simple letters, with powers of the order.** -/
theorem word_main_scaled {θ E C₁ κ η : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hC : 0 ≤ C₁) (hη : 0 < η) (hκ : 64 * η ≤ κ)
    (hκ1 : κ ≤ 1) : ∃ r C : ℝ, 1 < r ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (σ : Type) [Fintype σ] (b : σ → Fin 3) (a : σ → ℝ)
      (B : Matrix σ σ ℂ), Fintype.card σ = 3 * m → Axis b a B θ E (C₁ * m ^ᵣ (2 * η - 1)) →
      ∀ (J h : ℕ) (k : σ → ℕ), 1 ≤ J → J ≤ cutoff κ m → 2 * h ≤ cutoff κ m → (∀ i, ∑ v with b v = i, k v ≤ J) →
        (∀ v, k v ≠ 1) → m ^ᵣ (-κ / 16) * (1 + ∑ v, drop a v + ∑ v, k v) ≤ 1 / 4 →
        ‖moment m (cutoff κ m) (level (lift B) h (word (cutoff κ m) b a k)) -
            PowerSeries.coeff h (factor B) * moment m (cutoff κ m) (∏ v, PowerSeries.coeff 0 (letters b a k v))‖ ≤
          (r ^ h)⁻¹ * (C ^ (∑ v, k v + 1) * (m ^ᵣ (-κ / 16) * (1 + ∑ v, drop a v + ∑ v, k v))) := by
  have r1 := one_lt_ray h0 h1
  have rt := ray_mul h0 h1
  obtain ⟨m₀, hm⟩ := sizes h0 h1 hC hη hκ hκ1
  have L := letterCost_ge
  have d0 : 0 < factorCost E θ (ray θ) := Real.exp_pos _
  refine ⟨ray θ, 8 * letterCost + factorCost E θ (ray θ), r1, by linarith, m₀, ?_⟩
  intro m hm₀ σ _ b a B hσ x J h k hJ hJK hh hk hk1 small
  obtain ⟨m1, -, -, rad, gain, ent, room⟩ := hm m hm₀
  have o := room J hJ hJK
  have rp : 0 < ray θ ^ h := by positivity
  have S0 : 0 ≤ ∑ v, drop a v := sum_nonneg fun v _ => abs_nonneg _
  have k0 : (0 : ℝ) ≤ (∑ v, k v : ℕ) := Nat.cast_nonneg _
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have le : m ^ᵣ (-κ / 8) ≤ m ^ᵣ (-κ / 16) := Real.rpow_le_rpow_of_exponent_le m1' (by linarith)
  have R0 : 0 ≤ radius (growthCost θ C₁ * m ^ᵣ (2 * η)) m (cutoff κ m) := Real.sqrt_nonneg _
  have d : defect a k m (cutoff κ m) (m ^ᵣ (-κ / 8)) (growthCost θ C₁ * m ^ᵣ (2 * η)) ≤
      m ^ᵣ (-κ / 16) * (1 + ∑ v, drop a v + ∑ v, k v) := by
    have a1 := mul_le_mul_of_nonneg_right (rad.trans le) S0
    have a2 := mul_le_mul_of_nonneg_right ((show radius (growthCost θ C₁ * m ^ᵣ (2 * η)) m (cutoff κ m) ≤
      2 * letterCost * radius (growthCost θ C₁ * m ^ᵣ (2 * η)) m (cutoff κ m) from
        le_mul_of_one_le_left R0 (by linarith)).trans (rad.trans le)) k0
    have e : m ^ᵣ (-κ / 16) * (1 + ∑ v, drop a v + (∑ v, k v : ℕ)) = m ^ᵣ (-κ / 16) + m ^ᵣ (-κ / 16) * (∑ v, drop a v) +
        m ^ᵣ (-κ / 16) * (∑ v, k v : ℕ) := by ring
    rw [defect, e]
    linarith
  have w := x.word_main (M := cutoff κ m) o hσ (by linarith) rt ent hk hk1 (d.trans small) hh hh
  rw [inv_mul_eq_div, le_div_iff₀ rp]
  refine w.trans ?_
  have e0 : 0 ≤ defect a k m (cutoff κ m) (m ^ᵣ (-κ / 8)) (growthCost θ C₁ * m ^ᵣ (2 * η)) := o.defect_nonneg
  have c1 : 8 * letterCost ≤ 8 * letterCost + factorCost E θ (ray θ) := by linarith
  have c2 : factorCost E θ (ray θ) ≤ 8 * letterCost + factorCost E θ (ray θ) := by linarith
  calc _ ≤ (8 * letterCost + factorCost E θ (ray θ)) * ((8 * letterCost + factorCost E θ (ray θ)) ^ (∑ v, k v) *
        (m ^ᵣ (-κ / 16) * (1 + ∑ v, drop a v + ∑ v, k v))) := by
        have := letterCost_pos
        gcongr
    _ = _ := by rw [pow_succ]; ring

end

end Duplex.Words
