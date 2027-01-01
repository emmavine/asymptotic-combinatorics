module

public import ArrayPermanents.Extrema.Stationary

@[expose] public section

/-! Two finite telescoping bounds, one for signed averages and one for absolute errors. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

namespace Local

variable {w : Weights d n} {U v : Point d n} {C : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G} {χ : AddChar G ℂ}

variable {S : Finset (Cell d n)} {T : Finset (Fin d)} {e : Point d n} {B : ℝ}

theorem factors_insert (e : Point d n) {i : Fin d} (hi : i ∉ T) (x : Cell d n) :
    factors e (insert i T) x = (1-row e i x)*factors e T x := prod_insert hi

theorem signed_sum (w : Weights d n) (S : Finset (Cell d n)) (f : Cell d n → ℂ)
    (e : Point d n) (T : Finset (Fin d)) (hB : 0 ≤ B)
    (h : ∀ i ∈ T, ∀ R ⊆ T.erase i,
      ‖moment w S (fun x => f x * row e i x * factors e R x)‖ ≤ B) :
    ‖moment w S (fun x => f x * factors e T x) - moment w S f‖ ≤ d*B := by
  suffices hh : ‖moment w S (fun x => f x * factors e T x) - moment w S f‖ ≤ T.card*B by
    exact hh.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_univ T).trans_eq (Fintype.card_fin _))) hB)
  induction T using Finset.induction_on with
  | empty => simp [factors]
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (moment w S (fun x => f x * factors e T x)) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev,moment_sub]
      have he (x : Cell d n) : f x * factors e T x - f x * factors e (insert i T) x =
          f x * row e i x * factors e T x := by rw [factors_insert _ hi]; ring
      simp only [he]
      exact h i (mem_insert_self _ _) T (by simp [hi])
    exact ih fun j hj R hr => h j (mem_insert_of_mem hj) R
      (hr.trans (erase_subset_erase _ (subset_insert _ _)))

theorem mixed_sum (hw : Polystochastic w) (f : Cell d n → ℂ) (e : Point d n)
    (he : ∀ p, ‖1-e p‖ ≤ 2) (T : Finset (Fin d)) (hB : 0 ≤ B)
    (h : ∀ i ∈ T, ∑ x ∈ S, toss w x * (‖f x‖ * ‖row e i x‖) ≤ B) :
    ‖moment w S (fun x => f x * factors e T x) - moment w S f‖ ≤ d*(2^d*B) := by
  apply signed_sum _ _ _ _ _ (by positivity)
  intro i hi R hr
  have hu (x : Cell d n) : ‖factors e R x‖ ≤ 2^d := by
    rw [factors,norm_prod]
    refine (prod_le_prod₀ (s:=R) (fun _ _ => norm_nonneg _)
      (fun j _ => (show ‖1-row e j x‖ ≤ 2 from he _))).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) ((card_le_univ R).trans_eq (Fintype.card_fin _))
  refine (moment_bound hw _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (h i hi) (by positivity : 0 ≤ (2:ℝ)^d)))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,norm_mul,mul_left_comm ((2:ℝ)^d),mul_comm ((2:ℝ)^d)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hu x) (by positivity)) (toss_nonneg hw _)

theorem weighted_drift (hw : Polystochastic w) (f : Cell d n → ℂ) (v : Point d n)
    (S : Finset (Cell d n)) :
    ‖moment w S (fun x => monomial v x * f x)‖ ≤ ‖moment w S f‖ +
      ∑ x ∈ S, toss w x * (‖drift v x‖ * ‖f x‖) := by
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
  rw [moment_sub]
  refine (moment_bound hw _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [← norm_mul,drift,sub_mul,one_mul]

theorem cancellation (h : Input w U v C) (i : Fin d) :
    moment w univ (fun x => monomial v x * row (error U v) i x *
      factors (error U v) (univ.erase i) x) = 0 := by
  have hh := (h.omitted i).trans h.complete.symm
  rw [← sub_eq_zero,moment_sub] at hh
  refine Eq.trans ?_ hh
  unfold moment
  refine sum_congr rfl fun x _ => ?_
  have he : factors (error U v) univ x = (1 - row (error U v) i x) *
      factors (error U v) (univ.erase i) x :=
    (mul_prod_erase _ (fun j => 1 - row (error U v) j x) (mem_univ i)).symm
  dsimp only
  rw [he]
  ring

end Local

end

end ArrayPermanents.Extrema
