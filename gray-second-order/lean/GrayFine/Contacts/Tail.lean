module

public import Mathlib
public import RS.LocalLemma

/-!
# Independent uniform variables

An exponential bound for sums of independent indicators, and a lower bound for the probability that none of many unlikely
local events occurs.
-/

@[expose] public section

open Finset
open RuskeySavage
open scoped Classical

noncomputable section

namespace GrayFine.Contact

section Unif
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- Independent uniform variables. -/
def unif (ι Ω : Type) [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] : FinProd where
  ι := ι
  Ω := fun _ => Ω
  p := fun _ _ => (Fintype.card Ω : ℝ)⁻¹
  p_nonneg := fun _ _ => by positivity
  p_sum := fun _ => by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- A probability is a proportion. -/
lemma unif_prob (A : (ι → Ω) → Prop) : (unif ι Ω).prob A = ((univ.filter A).card : ℝ) / (Fintype.card Ω : ℝ) ^ Fintype.card ι := by
  have h : ∀ ω : ι → Ω, (unif ι Ω).weight ω = ((Fintype.card Ω : ℝ) ^ Fintype.card ι)⁻¹ := by
    intro ω
    change ∏ _i : ι, (Fintype.card Ω : ℝ)⁻¹ = _
    rw [prod_const, card_univ, inv_pow]
  unfold FinProd.prob
  change ∑ ω : ι → Ω, (if A ω then (unif ι Ω).weight ω else 0) = _
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The exponential bound for a sum of independent variables. -/
theorem chernoff (S : Finset ι) (X : Ω → ℝ) (lam t b : ℝ) (ht : 0 ≤ t)
    (hb : (∑ a, Real.exp (t * X a)) / Fintype.card Ω ≤ Real.exp b) :
    (unif ι Ω).prob (fun ω : ι → Ω => lam ≤ ∑ y ∈ S, X (ω y)) ≤ Real.exp (-(t * lam) + S.card * b) := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set g : ι → Ω → ℝ := fun y a => (Fintype.card Ω : ℝ)⁻¹ * if y ∈ S then Real.exp (t * X a) else 1
  have h1 : (unif ι Ω).prob (fun ω : ι → Ω => lam ≤ ∑ y ∈ S, X (ω y)) ≤
      ∑ ω : ι → Ω, (∏ y, g y (ω y)) * Real.exp (-(t * lam)) := by
    unfold FinProd.prob
    refine sum_le_sum fun ω _ => ?_
    have h2 : ∏ y, g y (ω y) = (unif ι Ω).weight ω * Real.exp (t * ∑ y ∈ S, X (ω y)) := by
      rw [prod_mul_distrib, prod_ite_mem, univ_inter, ← Real.exp_sum, ← mul_sum]
      rfl
    have hw := (unif ι Ω).weight_nonneg ω
    rw [h2, mul_assoc, ← Real.exp_add]
    split
    · next h =>
      refine le_mul_of_one_le_right hw (Real.one_le_exp ?_)
      have := mul_le_mul_of_nonneg_left h ht
      linarith
    · positivity
  refine h1.trans ?_
  rw [← sum_mul, ← Fintype.prod_sum g]
  have h3 : ∀ y, ∑ a, g y a ≤ if y ∈ S then Real.exp b else 1 := by
    intro y
    simp only [g]
    rw [← mul_sum]
    split
    · rw [← div_eq_inv_mul]
      exact hb
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc.ne']
  have h4 : ∏ y, ∑ a, g y a ≤ Real.exp (S.card * b) := by
    refine (Finset.prod_le_prod₀ (fun y _ => sum_nonneg fun a _ => ?_) fun y _ => h3 y).trans_eq ?_
    · simp only [g]
      split <;> positivity
    · rw [prod_ite_mem, univ_inter, prod_const, ← Real.exp_nat_mul]
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

/-- The exponential moment of a centered indicator. -/
lemma moment (E : Finset Ω) {η : ℝ} (hE : (E.card : ℝ) = η * Fintype.card Ω) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ a, Real.exp (t * ((if a ∈ E then 1 else 0) - η))) / Fintype.card Ω ≤ Real.exp (η * t ^ 2) := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hη : 0 ≤ η := by
    have : 0 ≤ η * Fintype.card Ω := hE ▸ Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_left this hc
  have h1 (a : Ω) : Real.exp (t * ((if a ∈ E then 1 else 0) - η)) =
      Real.exp (-(t * η)) * (1 + (Real.exp t - 1) * if a ∈ E then 1 else 0) := by
    split
    · rw [mul_one, add_sub_cancel, ← Real.exp_add]; congr 1; ring
    · rw [mul_zero, add_zero, mul_one]; congr 1; ring
  simp_rw [h1]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter, hE, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  have h2 : Real.exp (-(t * η)) * (Fintype.card Ω + (Real.exp t - 1) * (η * Fintype.card Ω)) / Fintype.card Ω =
      Real.exp (-(t * η)) * (1 + (Real.exp t - 1) * η) := by field_simp
  rw [h2]
  have h3 : 1 + (Real.exp t - 1) * η ≤ Real.exp ((Real.exp t - 1) * η) := by
    linarith [Real.add_one_le_exp ((Real.exp t - 1) * η)]
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h4 := Real.abs_exp_sub_one_sub_id_le ht
  have h5 := (abs_le.mp h4).2
  nlinarith

/-- Upper and lower tails for a sum of independent indicators. -/
theorem indicator_tail (S : Finset ι) (E : Finset Ω) {η : ℝ} (hE : (E.card : ℝ) = η * Fintype.card Ω) {t lam : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (unif ι Ω).prob (fun ω : ι → Ω => lam ≤ ∑ y ∈ S, ((if ω y ∈ E then 1 else 0) - η)) ≤
      Real.exp (-(t * lam) + S.card * (η * t ^ 2)) ∧
    (unif ι Ω).prob (fun ω : ι → Ω => lam ≤ ∑ y ∈ S, -((if ω y ∈ E then 1 else 0) - η)) ≤
      Real.exp (-(t * lam) + S.card * (η * t ^ 2)) := by
  constructor
  · exact chernoff S (fun a => (if a ∈ E then 1 else 0) - η) lam t (η * t ^ 2) ht
      (moment E hE (by rwa [abs_of_nonneg ht]))
  · refine chernoff S (fun a => -((if a ∈ E then 1 else 0) - η)) lam t (η * t ^ 2) ht ?_
    have h := moment E hE (t := -t) (by rwa [abs_neg, abs_of_nonneg ht])
    rw [neg_sq] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    exact sum_congr rfl fun a _ => by congr 1; ring

end Unif

/-- **The local lemma**, with a lower bound for the probability. -/
theorem avoid_all (P : FinProd) {E : Type} [Fintype E] [DecidableEq E] (A : E → P.Outcome → Prop)
    (dep : E → Finset P.ι) (ha : ∀ e, P.DependsOn (A e) (dep e)) {x : ℝ} (hx : 0 ≤ x) (D : ℕ) (hD : D * x ≤ 1 / 2)
    (hx' : x ≤ 1 / 2)
    (hcard : ∀ e, (univ.filter fun f => ¬ Disjoint (dep e) (dep f)).card ≤ D) (hp : ∀ e, P.prob (A e) ≤ x / 2) :
    Real.exp (-(2 * x * Fintype.card E)) ≤ P.prob fun ω => ∀ e, ¬ A e ω := by
  have h1 : ∀ e, P.prob (A e) ≤ x * ∏ f ∈ LocalLemma.neighbors P dep e, (1 - x) := by
    intro e
    refine (hp e).trans ?_
    rw [prod_const, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hx
    have h2 : (LocalLemma.neighbors P dep e).card ≤ D :=
      (card_le_card fun f hf => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.2⟩).trans (hcard e)
    have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) (LocalLemma.neighbors P dep e).card
    have h4 : ((LocalLemma.neighbors P dep e).card : ℝ) * x ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hx).trans hD
    rw [← sub_eq_add_neg] at h3
    linarith
  have h2 := LocalLemma.asymmetric P A dep ha (fun _ => x) (fun _ => ⟨hx, by linarith⟩) h1 univ
  rw [prod_const, card_univ] at h2
  simp only [mem_univ, forall_const] at h2
  refine le_trans ?_ h2
  have h3 : Real.exp (-(2 * x)) ≤ 1 - x := by
    have h4 : Real.exp (-(2 * x)) = (Real.exp (2 * x))⁻¹ := Real.exp_neg _
    rw [h4]
    have h5 := Real.add_one_le_exp (2 * x)
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith
  calc Real.exp (-(2 * x * Fintype.card E)) = Real.exp (-(2 * x)) ^ Fintype.card E := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h3 _

end GrayFine.Contact
