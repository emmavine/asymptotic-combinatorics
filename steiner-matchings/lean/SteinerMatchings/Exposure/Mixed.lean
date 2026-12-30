module

public import SteinerMatchings.Exposure.Measure

@[expose] public section

/-! Summation in reverse order and the mixed estimate in arbitrary degree. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

variable {β H : ℝ} {D : Fin n → ℝ} {w : Laws.Table d n} {a : I → ℝ}
    {S : I → Finset (Fin d)} {μ : I → Laws.Table d n}

open Function

theorem seen_card (S : I → Finset (Fin d)) (v : I → Word d n) (σ : Ranking I) (i : I) :
    (seen (supports S v) σ i).card ≤ d * Fintype.card I := by
  have hh (j : I) : (supports S v j).card ≤ d :=
    card_image_le.trans ((card_le_univ (S j)).trans_eq (Fintype.card_fin _))
  rw [seen]
  refine card_biUnion_le.trans ((sum_le_sum (s := before σ i) (fun j _ => hh j)).trans ?_)
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_univ _)

theorem seen_update (S : I → Finset (Fin d)) (v : I → Word d n) (σ : Ranking I)
    {i j : I} (h : σ j ≤ σ i) (u : Word d n) :
    seen (supports S (update v i u)) σ j = seen (supports S v) σ j := by
  ext x
  rw [seen,seen,mem_biUnion,mem_biUnion]
  apply exists_congr
  intro l
  apply and_congr_right
  intro hl
  have hn : l ≠ i := fun e => (lt_of_lt_of_le (mem_before.mp hl) h).ne (congrArg σ e)
  rw [supports,supports,update_of_ne hn]

def exposure (β H : ℝ) (D : Fin n → ℝ) (a : I → ℝ) (S : I → Finset (Fin d))
    (μ : I → Laws.Table d n) (σ : Ranking I) (i : I) (v : I → Word d n) :=
  μ i (v i) * factors β H D a S v σ i

theorem sequential (h : ∀ i, Measure w (Fintype.card I) H (a i) (S i) (μ i))
    (hw : Laws.Balanced w) (hc : Repetition w) (b : Funds d n (Fintype.card I) β H D)
    (σ : Ranking I) : Sequential σ (rowConstant d) (exposure β H D a S μ σ) where
  nonneg i v := mul_nonneg ((h i).nonneg _) (conditional_nonneg b.toCharge _ _ _ _)
  past i j hij v u := by
    have hn : j ≠ i := fun e => hij.ne (congrArg σ e)
    simp only [exposure,factors,seen_update S v σ hij.le,update_of_ne hn]
  bound i v := by
    have he (u : Word d n) := seen_update S v σ (i := i) le_rfl u
    simp only [exposure,factors,he,update_self]
    exact (h i).average hw hc b (seen_card S v σ i)

theorem fixed_sum (h : ∀ i, Measure w (Fintype.card I) H (a i) (S i) (μ i))
    (hw : Laws.Balanced w) (hc : Repetition w) (b : Funds d n (Fintype.card I) β H D)
    (σ : Ranking I) :
    ∑ v, (∏ i, μ i (v i)) * ∏ i, factors β H D a S v σ i ≤
      (rowConstant d)^Fintype.card I := by
  let _ : Nonempty (Fin n) := ⟨⟨0,b.order⟩⟩
  simp only [← prod_mul_distrib]
  exact (sequential h hw hc b σ).sum (rowConstant_pos _).le

theorem all_orders (h : ∀ i, Measure w (Fintype.card I) H (a i) (S i) (μ i))
    (hw : Laws.Balanced w) (hc : Repetition w) (b : Funds d n (Fintype.card I) β H D) :
    ∑ v, (∏ i, μ i (v i)) * (𝔼 σ : Ranking I, ∏ i, factors β H D a S v σ i) ≤
      (rowConstant d)^Fintype.card I := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  exact expect_le univ_nonempty fun σ _ => fixed_sum h hw hc b σ

def constant (d : ℕ) := 4^d * rowConstant d

theorem constant_pos (d : ℕ) : 0 < constant d :=
  mul_pos (by positivity) (rowConstant_pos d)

theorem mixed (h : ∀ i, Measure w (Fintype.card I) H (a i) (S i) (μ i))
    (hw : Laws.Balanced w) (hc : Repetition w) (b : Funds d n (Fintype.card I) β H D)
    (hs : ∀ i, (S i).Nonempty) (ha : ∀ i, Allow β H (a i) (S i).card) :
    (∏ i, a i) * (∑ v, (∏ i, μ i (v i)) * weight β D S v) ≤
    (constant d)^Fintype.card I * β^(∑ i, width (S i).card) := by
  have hp := b.pos
  have ht := mul_le_mul_of_nonneg_left (all_orders h hw hc b)
    (show (0:ℝ) ≤ (4^d)^Fintype.card I by positivity)
  rw [← mul_pow] at ht
  rw [← div_le_iff₀ (by positivity : 0 < β^(∑ i, width (S i).card)),div_eq_inv_mul,
    ← inv_pow,← mul_assoc]
  refine le_trans ?_ ht
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_left_comm _ (∏ i, μ i (v i)),mul_left_comm ((4^d)^_) (∏ i, μ i (v i))]
  exact mul_le_mul_of_nonneg_left (jensen b.dim b.toCharge hs ha v)
    (prod_nonneg fun i _ => (h i).nonneg _)

end Exposure

end

end SteinerMatchings
