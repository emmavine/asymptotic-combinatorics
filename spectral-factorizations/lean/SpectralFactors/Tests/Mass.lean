module

public import ArcMarginals.Common.LocalLemma

@[expose] public section

/-! Quantitative local tests with bounds on the sum of weights per coordinate. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

variable {P : FinProd} {r : ℝ}

/-- A bad event and the coordinates on which it is tested.
The parameter r bounds the sum of local lemma weights at any coordinate. -/
structure Test (P : FinProd) (r : ℝ) where
  bad : P.Outcome → Prop
  loc : Finset P.ι
  active : loc.Nonempty
  dep : P.DependsOn bad loc
  cost : ℝ
  large : 1 ≤ cost
  paid : 2 * r * loc.card ≤ cost
  tail : P.prob bad ≤ exp (-(2 * cost))

namespace Test

def w (e : Test P r) : ℝ := exp (-e.cost)

def charge (e : Test P r) (i : P.ι) : ℝ := if i ∈ e.loc then e.w else 0

lemma w_pos (e : Test P r) : 0 < e.w := exp_pos _

lemma w_le (e : Test P r) : e.w ≤ 1 / 2 := by
  rw [w, exp_neg, inv_eq_one_div, one_div_le_one_div (exp_pos _) (by norm_num)]
  linarith [e.large, add_one_le_exp e.cost]

lemma charge_nonneg (e : Test P r) (i : P.ι) : 0 ≤ e.charge i :=
  ite_nonneg e.w_pos.le le_rfl

lemma charge_le (e : Test P r) (i : P.ι) : e.charge i ≤ e.w :=
  by unfold charge; split <;> first | exact le_rfl | exact e.w_pos.le

lemma exp_le_sub {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1 / 2) :
    exp (-(2*x)) ≤ 1 - x := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
  nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]

variable {E : Type}

lemma prod_lower (f : E → Test P r) (s : Finset E) :
    exp (-(2 * ∑ e ∈ s, (f e).w)) ≤ ∏ e ∈ s, (1 - (f e).w) := by
  rw [mul_sum, ← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun e _ =>
    exp_le_sub (f e).w_pos.le (f e).w_le

lemma weight_sum (f : E → Test P r) (s : Finset E) (U : Finset P.ι)
    (hu : ∀ e ∈ s, ∃ i ∈ U, i ∈ (f e).loc) :
    (∑ e ∈ s, (f e).w) ≤ ∑ i ∈ U, ∑ e ∈ s, (f e).charge i := by
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  obtain ⟨i,hi,hl⟩ := hu e he
  exact le_trans (show (f e).w ≤ (f e).charge i by simp [charge,hl])
    (single_le_sum (f := (f e).charge) (fun j _ => (f e).charge_nonneg j) hi)

variable [Fintype E] [DecidableEq E]

lemma weight_le (f : E → Test P r) (s : Finset E) (U : Finset P.ι)
    (h : ∀ i, ∑ e, (f e).charge i ≤ r)
    (hu : ∀ e ∈ s, ∃ i ∈ U, i ∈ (f e).loc) :
    (∑ e ∈ s, (f e).w) ≤ r * U.card := by
  refine (weight_sum f s U hu).trans ?_
  calc
    _ ≤ ∑ _ ∈ U, r := sum_le_sum fun i _ =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ s)
        (fun e _ _ => (f e).charge_nonneg i)).trans (h i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

lemma event_bound (f : E → Test P r) (h : ∀ i, ∑ e, (f e).charge i ≤ r)
    (e : E) :
    P.prob (f e).bad ≤ (f e).w *
      ∏ a ∈ LocalLemma.neighbors P (fun z => (f z).loc) e, (1 - (f a).w) := by
  let N := LocalLemma.neighbors P (fun z => (f z).loc) e
  have hn : (∑ a ∈ N, (f a).w) ≤ r * (f e).loc.card := by
    refine weight_le f N (f e).loc h fun a ha => ?_
    exact not_disjoint_iff.mp (mem_filter.mp ha).2.2
  refine (f e).tail.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (prod_lower f N) (f e).w_pos.le))
  rw [w, ← exp_add, exp_le_exp]
  linarith [(f e).paid]

lemma avoid (f : E → Test P r) (h : ∀ i, ∑ e, (f e).charge i ≤ r) :
    exp (-(2 * r * Fintype.card P.ι)) ≤ P.prob (fun ω => ∀ e, ¬ (f e).bad ω) := by
  have hs := LocalLemma.asymmetric P (fun e => (f e).bad) (fun e => (f e).loc)
    (fun e => (f e).dep) (fun e => (f e).w)
    (fun e => ⟨(f e).w_pos.le,lt_of_le_of_lt (f e).w_le (by norm_num)⟩)
    (event_bound f h) univ
  simp only [LocalLemma.q,LocalLemma.avoid,mem_univ,forall_const] at hs
  have ht := weight_le f univ univ h (fun e _ => by
    obtain ⟨i,hi⟩ := (f e).active
    exact ⟨i,mem_univ _,hi⟩)
  rw [card_univ] at ht
  exact le_trans (exp_le_exp.mpr (by linarith only [ht])) ((prod_lower f univ).trans hs)

end Test

/-- Sufficient local tests to obtain a property, with coordinate-wise budgets. -/
def Cert (P : FinProd) (r : ℝ) (b : P.ι → ℝ) (g : P.Outcome → Prop) : Prop :=
  ∃ A : Finset (Test P r), (∀ i, ∑ e ∈ A, e.charge i ≤ b i) ∧
    ∀ ω, (∀ e ∈ A, ¬e.bad ω) → g ω

theorem Cert.prob {b : P.ι → ℝ} {g : P.Outcome → Prop} (hc : Cert P r b g)
    (hb : ∀ i, b i ≤ r) : exp (-(2 * r * Fintype.card P.ι)) ≤ P.prob g := by
  obtain ⟨A,hc,hg⟩ := hc
  have hs (i : P.ι) : (∑ e : A, e.1.charge i) ≤ r := by
    have hu := (hc i).trans (hb i)
    rwa [← sum_attach A (fun e => e.charge i)] at hu
  apply le_trans (Test.avoid (fun e : A => e.val) hs)
  exact P.prob_mono fun ω h => hg ω fun e he => h ⟨e,he⟩

theorem Cert.exists_pos {b : P.ι → ℝ} {g : P.Outcome → Prop} (hc : Cert P r b g)
    (hb : ∀ i, b i ≤ r) : ∃ ω, 0 < P.weight ω ∧ g ω := by
  have hp := (exp_pos _).trans_le (hc.prob hb)
  by_contra! h
  apply hp.not_ge
  rw [P.prob_eq]
  refine sum_nonpos fun ω _ => ?_
  split
  · exact le_of_not_gt fun hw => h ω hw ‹_›
  · exact le_rfl

end

end SpectralFactors
