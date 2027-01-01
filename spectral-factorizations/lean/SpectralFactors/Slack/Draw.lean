module

public import SpectralFactors.Tiles.Quotas

@[expose] public section

/-! Independent ternary draws with slack for exact quotas. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Slack

variable {V : Type} [Fintype V] {A S T : Finset V} {B k : ℕ} {p : V → ℝ} {η : ℝ} {x y : V}

/-- Probability of the prescribed binary answer. -/
def side (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

@[simp] lemma yes (a : ℝ) : side a true = a := rfl
@[simp] lemma no (a : ℝ) : side a false = 1-a := rfl

lemma side_flip (a : ℝ) (b : Bool) : side a (!b) = 1-side a b := by
  cases b <;> simp

lemma side_sum (p : V → ℝ) (b : Bool) (S : Finset V) :
    ∑ x ∈ S, side (p x) b = if b then ∑ x ∈ S, p x else S.card - ∑ x ∈ S, p x := by
  cases b <;> simp [sum_sub_distrib]

structure Margin (p : V → ℝ) (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1
  bound : ∀ x, η ≤ p x ∧ p x ≤ 1-η

namespace Margin

variable (h : Margin p η)
include h

lemma both (x : V) (b : Bool) : η ≤ side (p x) b ∧ side (p x) b ≤ 1-η := by
  cases b <;> simp only [yes,no] <;> constructor <;> linarith [(h.bound x).1,(h.bound x).2]

omit h in
abbrev law (h : Margin p η) : FinProd where
  ι := V
  Ω _ := Option Bool
  p x b := match b with
    | none => 2*η
    | some a => side (p x) a - η
  p_nonneg x b := by
    cases b with
    | none => exact mul_nonneg (by norm_num) h.pos.le
    | some b => exact sub_nonneg.mpr (h.both x b).1
  p_sum x := by
    simp [Fintype.sum_option,Fintype.sum_bool]

lemma forced_prob (x : V) (b : Bool) :
    h.law.prob (fun ω => ω x = some b) = side (p x) b - η := by
  rw [FinProd.prob_eq_expect]
  apply (ExpectTools.expect_coord h.law x (fun a => if a = some b then 1 else 0)).trans
  change (∑ a : Option Bool, (match a with
    | none => 2*η
    | some c => side (p x) c - η) * (if a = some b then (1:ℝ) else 0)) = _
  simp

lemma forced_dep (x : V) (b : Bool) :
    h.law.DependsOn (fun ω => ω x = some b) ↑({x} : Finset V) := by
  intro ω ω' he
  dsimp only
  rw [he x (by simp)]

omit h in
def forced (S : Finset V) (b : Bool) (ω : V → Option Bool) :=
  @Finset.filter V (fun x => ω x = some b) (fun _ => Classical.propDecidable _) S

lemma forced_mean (S : Finset V) (b : Bool) :
    h.law.expect (fun ω => ((forced S b ω).card : ℝ)) =
      (∑ x ∈ S, side (p x) b) - η*S.card := by
  unfold forced
  rw [Blocks.mean h.law S (fun x ω => ω x = some b)]
  simp_rw [h.forced_prob]
  simp [sum_sub_distrib,mul_comm]

lemma forced_diff (S : Finset V) (b : Bool) :
    h.law.BoundedDiff (fun ω => ((forced S b ω).card : ℝ)) (fun _ => 1) := by
  have hd := Blocks.count (P:=h.law) S (fun x => {x}) (fun x ω => ω x = some b)
    (fun x _ => h.forced_dep x b)
  intro x ω ω' he
  refine (hd x ω ω' he).trans ?_
  have hi : S.filter (fun y => x ∈ ({y} : Finset V)) ⊆ {x} := by
    intro y hy
    exact mem_singleton.mpr (mem_singleton.mp (mem_filter.mp hy).2).symm
  have ht := card_le_card hi
  rw [card_singleton] at ht
  change ((S.filter (fun y => x ∈ ({y} : Finset V))).card : ℝ) ≤ 1
  exact_mod_cast ht

lemma forced_dep_sum (S : Finset V) (b : Bool) :
    h.law.DependsOn (fun ω => ((forced S b ω).card : ℝ)) S := by
  intro ω ω' he
  have ht : forced S b ω = forced S b ω' := by
    ext x
    simp only [forced,mem_filter]
    exact and_congr_right fun hx => by rw [he x hx]
  exact congrArg (fun z : Finset V => (z.card : ℝ)) ht

lemma forced_over (b : Bool) (hS : 8 ≤ η^3*S.card)
    (hk : (∑ x ∈ S, side (p x) b) ≤ k+1) :
    h.law.prob (fun ω => k < (forced S b ω).card) ≤ η := by
  have hη := h.pos
  have h₁ : 2 ≤ η*S.card := by
    have hh := pow_le_of_le_one h.pos.le h.small (show 3 ≠ (0:ℕ) by decide)
    linarith only [hS,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  have ht : 1 ≤ 1/η := (le_div_iff₀ hη).2 (by simpa using h.small)
  have hv : 2*(1/η)*(∑ _x ∈ S, (1:ℝ)^2) ≤ (η*S.card/2)^2 := by
    simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
    rw [div_pow]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  have he : exp (-(2*(1/η))) ≤ η := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    have hi := mul_le_mul_of_nonneg_left (add_one_le_exp (2*(1/η))) hη.le
    rw [mul_add,mul_one,show η*(2*(1/η)) = 2 by field_simp] at hi
    linarith
  refine (h.law.prob_mono ?_).trans ((Cert.two_sided (h.forced_dep_sum S b)
    (h.forced_diff S b) (by linarith : 0 < η*S.card/2) ht hv).trans he)
  intro ω hw
  rw [h.forced_mean]
  exact le_trans (by linarith only [hk,h₁,(Nat.cast_le.mpr hw.le :
    (k:ℝ) ≤ (forced S b ω).card)]) (le_abs_self _)

end Margin

end Slack

end

end SpectralFactors
