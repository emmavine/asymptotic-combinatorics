module

public import PerfectCovers.Full.Cost

@[expose] public section

/-! A power saving off the isolated pairs of triples. The bonus excludes all copies. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

variable {A : I → Finset L} {i : I} {β R : ℝ} {D : L → ℝ}

def Wide (A : I → Finset L) : Prop := ∀ i, (A i).card = 2 ∨ (A i).card = 3

theorem Wide.short (h : Wide A) : Short A := by
  intro i
  rcases h i with hi|hi <;> omega

/-- Only new pairs and triples with three singleton letters earn a bonus. -/
def freshBonus (A : I → Finset L) (σ : Ranking I) (i : I) :=
  ((A i).card = 2 ∧ (old A σ i).card = 0) ∨
    ((A i).card = 3 ∧ (lone A i).card = 3)

def degreeScore (β R : ℝ) (A : I → Finset L) (σ : Ranking I) (i : I) :=
  gain A σ i * log β⁻¹ + flag (freshBonus A σ i) * log R

theorem fresh_mean (ha : Wide A) (i : I) :
    2 ≤ meanGain A i ∧ 2+flag (¬Twin A i)/6 ≤
      meanGain A i + (𝔼 σ : Ranking I, flag (freshBonus A σ i)) := by
  have hb : (0:ℝ) ≤ 𝔼 σ : Ranking I, flag (freshBonus A σ i) :=
    expect_nonneg fun _ _ => flag_nonneg _
  have hx := flag_le (¬Twin A i)
  rcases ha i with hc|hc
  · have hu := gain_short_le hc.le
    rw [hc, Nat.cast_ofNat] at hu
    have hh : meanBonus A i ≤ 𝔼 σ : Ranking I, flag (freshBonus A σ i) := by
      refine expect_le_expect fun σ _ => flag_mono ?_
      rintro (h|⟨he,_⟩)
      · exact Or.inl h
      · omega
    exact ⟨hu, by linarith [gain_pair hc]⟩
  obtain ⟨h1,h2⟩ := gain_triple ha.short hc
  refine ⟨h1,?_⟩
  by_cases ht : Twin A i
  · rw [flag_neg (not_not.mpr ht)]
    linarith
  by_cases hs : (lone A i).card = 0
  · linarith [gain_ordinary hc hs ht]
  have hh : meanBonus A i ≤ 𝔼 σ : Ranking I, flag (freshBonus A σ i) := by
    refine expect_le_expect fun σ _ => flag_mono ?_
    rintro (h|⟨h3,he|he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h3,he⟩
    · have hl := old_lone_le A σ i
      rw [copied_old he] at hl
      omega
  linarith

theorem mean_score (h : Charge β R D) (ha : Wide A) (i : I) :
    2 * log β⁻¹ + flag (¬Twin A i) * (log R / 6) ≤
      𝔼 σ : Ranking I, degreeScore β R A σ i := by
  obtain ⟨h1,h2⟩ := fresh_mean ha i
  simp only [degreeScore, expect_add_distrib, ← expect_mul]
  change 2 * log β⁻¹ + flag (¬Twin A i) * (log R/6) ≤ meanGain A i * log β⁻¹ + _
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h.log_le),
    mul_le_mul_of_nonneg_right h2 (log_nonneg h.one)]

theorem no_twins_score (h : Charge β R D) (ha : Wide A) (ht : ¬∀ i, Twin A i) :
    (β⁻¹)^(2*Fintype.card I) * exp (log R/6) ≤
      𝔼 σ : Ranking I, exp (∑ i, degreeScore β R A σ i) := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have hp := inv_pos.mpr h.pos
  have he := sum_le_sum (s := univ) fun i _ => mean_score h ha i
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← expect_sum_comm] at he
  obtain ⟨i,hi⟩ := not_forall.mp ht
  have hs : (1:ℝ) ≤ ∑ t, flag (¬Twin A t) :=
    (flag_pos hi).ge.trans (single_le_sum (f := fun t => flag (¬Twin A t))
      (fun _ _ => flag_nonneg _) (mem_univ i))
  have hl := mul_le_mul_of_nonneg_right hs (div_nonneg (log_nonneg h.one) (by norm_num : (0:ℝ) ≤ 6))
  have hu : ((2*Fintype.card I:ℕ):ℝ) * log β⁻¹ + log R/6 ≤
      𝔼 σ : Ranking I, ∑ i, degreeScore β R A σ i := by
    push_cast
    linarith
  have hb := (exp_le_exp.mpr hu).trans (exp_expect_le _)
  rw [exp_add, exp_nat_mul, exp_log hp] at hb
  exact hb

theorem row_payment (h : Charge β R D) (ha : Wide A) (σ : Ranking I) (i : I) :
    exp (degreeScore β R A σ i) * isolatedWeight β D (lone A i) ≤
      16 * scanCost β R D σ A i := by
  have ht : 0 ≤ scanCost β R D σ A i := unitCost_nonneg h _ _
  have hp : packet (cost β R D (visited (history A σ i))) (A i) ≤ scanCost β R D σ A i :=
    le_add_of_nonneg_right (mul_nonneg (flag_nonneg _) h.rpos.le)
  have hl := old_lone_le A σ i
  rw [degreeScore, exp_add, exp_nat_mul, exp_log (inv_pos.mpr h.pos)]
  by_cases hb : freshBonus A σ i
  · rw [flag_pos hb, one_mul, exp_log h.rpos, mul_comm _ R, mul_assoc]
    rcases hb with ⟨h2,h0⟩ | ⟨h3,hs⟩
    · have hs : (lone A i).card ≤ 2 := by omega
      rw [gain, credit_short (by omega), h0, mul_zero, zero_add]
      refine (h.pair_empty (E := visited (history A σ i)) (lone_subset _ _) hs).trans ?_
      apply le_trans _ (le_mul_of_one_le_left ht (by norm_num : (1:ℝ) ≤ 16))
      rw [scanCost, unitCost, flag_pos h2, one_mul]
    · have h0 : (old A σ i).card = 0 := by omega
      rw [gain, h0, hs, show credit 0 3 = 2 by decide]
      refine (h.triple_singles (E := visited (history A σ i)) (lone_subset _ _) hs).trans ?_
      exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 10)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) ht)
  rw [flag_neg hb, zero_mul, exp_zero, mul_one]
  rw [visited_eq] at hp
  exact (h.payment inter_subset_left (lone_subset _ _) inter_subset_right
    (old_disjoint _ _ _) (hl.trans (ha.short i))).trans
    (mul_le_mul (by norm_num) hp (packet_nonneg (h.pos_cost _) _) (by norm_num))

def soloProduct (β : ℝ) (D : L → ℝ) (A : I → Finset L) :=
  ∏ i, isolatedWeight β D (lone A i)

theorem score_payment (h : Charge β R D) (ha : Wide A) (σ : Ranking I) :
    exp (∑ i, degreeScore β R A σ i) * soloProduct β D A ≤
      16^Fintype.card I * ∏ i, scanCost β R D σ A i := by
  rw [exp_sum, soloProduct, ← prod_mul_distrib,
    ← card_univ (α := I), ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (exp_pos _).le (h.weight_nonneg _))
    (fun i _ => row_payment h ha σ i)

theorem remainder_payment (h : Charge β R D) (ha : Wide A) (ht : ¬∀ i, Twin A i) :
    ((β⁻¹)^(2*Fintype.card I) * exp (log R/6)) * soloProduct β D A ≤
      16^Fintype.card I * (𝔼 σ : Ranking I, ∏ i, scanCost β R D σ A i) := by
  have hp : 0 ≤ soloProduct β D A := prod_nonneg fun _ _ => h.weight_nonneg _
  refine (mul_le_mul_of_nonneg_right (no_twins_score h ha ht) hp).trans ?_
  rw [expect_mul, mul_expect]
  exact expect_le_expect fun σ _ => score_payment h ha σ

end Full

end

end PerfectCovers
