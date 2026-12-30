module

public import ArrayPermanents.Tagged.Average

@[expose] public section

/-! Sequential summation and the mixed estimate for disjoint parts. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal SteinerMatchings SteinerMatchings.Exposure Real

namespace Tagged

variable {d n N : ℕ} {β H : ℝ} {D : Fin (d*n) → ℝ} {w : Weights d n}
variable {I : Type} [Fintype I] [DecidableEq I] {a : I → ℝ}
    {S : I → Finset (Fin d)} {μ : I → Weights d n}

open Function

def liftWords (v : I → Cell d n) : I → Word d (d*n) := fun i => letters (v i)

theorem lift_update (v : I → Cell d n) (i : I) (x : Cell d n) :
    liftWords (update v i x) = update (liftWords v) i (letters x) := by
  ext j t
  by_cases hj : j = i
  · subst j; simp [liftWords]
  · simp [liftWords,hj]

def exposure (β H : ℝ) (D : Fin (d*n) → ℝ) (a : I → ℝ) (S : I → Finset (Fin d))
    (μ : I → Weights d n) (σ : Ranking I) (i : I) (v : I → Cell d n) :=
  μ i (v i) * factors β H D a S (liftWords v) σ i

theorem sequential (h : ∀ i, Row w H (S i) (μ i))
    (hw : Polystochastic w) (b : Funds d (d*n) (Fintype.card I) β H D)
    (σ : Ranking I) : Sequential σ (rowPrice d) (exposure β H D a S μ σ) where
  nonneg i v := mul_nonneg ((h i).nonneg _) (conditional_nonneg b.toCharge _ _ _ _)
  past i j hij v u := by
    have hn : j ≠ i := fun e => hij.ne (congrArg σ e)
    simp only [exposure,factors,lift_update,seen_update S (liftWords v) σ hij.le,update_of_ne hn]
  bound i v := by
    have he (u : Word d (d*n)) := seen_update S (liftWords v) σ (i := i) le_rfl u
    simp only [exposure,factors,lift_update,he,update_self]
    exact (h i).average hw b (seen_card S (liftWords v) σ i) _

theorem fixed_sum (h : ∀ i, Row w H (S i) (μ i))
    (hw : Polystochastic w) (b : Funds d (d*n) (Fintype.card I) β H D)
    (σ : Ranking I) :
    ∑ v, (∏ i, μ i (v i)) * ∏ i, factors β H D a S (liftWords v) σ i ≤
      (rowPrice d)^Fintype.card I := by
  let _ : Nonempty (Fin n) := ⟨⟨0,(Nat.mul_pos_iff_of_pos_left (show 0 < d by have := b.dim; omega)).mp b.order⟩⟩
  simp only [← prod_mul_distrib]
  exact (sequential h hw b σ).sum (rowPrice_pos _).le

theorem all_orders (h : ∀ i, Row w H (S i) (μ i))
    (hw : Polystochastic w) (b : Funds d (d*n) (Fintype.card I) β H D) :
    ∑ v, (∏ i, μ i (v i)) * (𝔼 σ : Ranking I, ∏ i, factors β H D a S (liftWords v) σ i) ≤
      (rowPrice d)^Fintype.card I := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  exact expect_le univ_nonempty fun σ _ => fixed_sum h hw b σ

def price (d : ℕ) := 4^d * rowPrice d

theorem price_pos (d : ℕ) : 0 < price d :=
  mul_pos (by positivity) (rowPrice_pos d)

theorem mixed (h : ∀ i, Row w H (S i) (μ i))
    (hw : Polystochastic w) (b : Funds d (d*n) (Fintype.card I) β H D)
    (hs : ∀ i, (S i).Nonempty) (ha : ∀ i, Allow β H (a i) (S i).card) :
    (∏ i, a i) * (∑ v, (∏ i, μ i (v i)) * Exposure.weight β D S (liftWords v)) ≤
    (price d)^Fintype.card I * β^(∑ i, width (S i).card) := by
  have hp := b.pos
  have ht := mul_le_mul_of_nonneg_left (all_orders (a := a) h hw b)
    (show (0:ℝ) ≤ (4^d)^Fintype.card I by positivity)
  rw [← mul_pow] at ht
  rw [← div_le_iff₀ (by positivity : 0 < β^(∑ i, width (S i).card)),div_eq_inv_mul,
    ← inv_pow,← mul_assoc]
  refine le_trans ?_ ht
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_left_comm _ (∏ i, μ i (v i)),mul_left_comm ((4^d)^_) (∏ i, μ i (v i))]
  exact mul_le_mul_of_nonneg_left (jensen b.dim b.toCharge hs ha (liftWords v))
    (prod_nonneg fun i _ => (h i).nonneg _)

end Tagged

end

end ArrayPermanents
