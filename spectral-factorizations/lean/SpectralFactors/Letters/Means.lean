module

public import SpectralFactors.Letters.Pair

@[expose] public section

/-! Single and joint expectations of bounded functions of random letters. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows

namespace Letters

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U : ℝ} {x y : V} {P : FinProd}

lemma mean_formula (P : FinProd) (f : P.Outcome → X) (w : X → ℝ) :
    P.expect (fun ω => w (f ω)) = ∑ a, P.prob (fun ω => f ω = a) * w a := by
  simp only [FinProd.expect,FinProd.prob,sum_mul]
  rw [sum_comm (s:=univ) (t:=(univ : Finset P.Outcome))]
  refine sum_congr rfl ?_
  intro ω _
  simp [ite_mul]

lemma estimate {Y : Type} [Fintype Y] (p q w : Y → ℝ)
    (hu : 0 ≤ U) (hw : ∀ a, |w a| ≤ U)
    (he : ∀ a, |p a - q a| ≤ 12*η) :
    |(∑ a, p a * w a) - ∑ a, q a * w a| ≤ Fintype.card Y * (12*η*U) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (a : Y) (_ : a ∈ univ) : |p a*w a - q a*w a| ≤ 12*η*U := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul (he a) (hw a) (abs_nonneg _) ((abs_nonneg _).trans (he a))
  simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum hh

def first (μ : V → X → ℝ) (x : V) (w : X → ℝ) := ∑ b, μ x b * w b

def second (μ : V → X → ℝ) (x y : V) (w : X → X → ℝ) :=
  ∑ a, μ x a * first μ y (w a)

namespace Code

variable (R : Code P B μ η)

lemma mean (x : V) (w : X → ℝ) (hu : 0 ≤ U) (hw : ∀ a, |w a| ≤ U) :
    |P.expect (fun ω => w (R.word x ω)) - first μ x w| ≤ 48*η*U := by
  rw [mean_formula]
  have hη := R.pos
  have hc : (Fintype.card X : ℝ) ≤ 4 := by exact_mod_cast R.small
  refine (estimate _ _ w hu hw (R.single x)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 12*η*U)]

lemma joint (hne : x ≠ y) (w : X → X → ℝ) (hu : 0 ≤ U) (hw : ∀ a b, |w a b| ≤ U) :
    |P.expect (fun ω => w (R.word x ω) (R.word y ω)) - second μ x y w| ≤ 192*η*U := by
  let f (ω) := (R.word x ω,R.word y ω)
  let W (a : X × X) := w a.1 a.2
  let q (a : X × X) := μ x a.1 * μ y a.2
  have hh (a : X × X) : |P.prob (fun ω => f ω = a) - q a| ≤ 12*η := by
    simpa only [f,q,Prod.ext_iff] using R.pair x y a.1 a.2 hne
  have hq : (∑ a, q a * W a) = second μ x y w := by
    simp only [Fintype.sum_prod_type,q,W,second,first,mul_sum,mul_assoc]
  have hη := R.pos
  have hc : (Fintype.card (X × X) : ℝ) ≤ 16 := by
    rw [Fintype.card_prod]
    exact_mod_cast Nat.mul_le_mul R.small R.small
  change |P.expect (fun ω => W (f ω)) - _| ≤ _
  rw [mean_formula,← hq]
  refine (estimate _ _ W hu (fun a => hw _ _) hh).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 12*η*U)]

end Code

end Letters

end

end SpectralFactors
