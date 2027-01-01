module

public import SpectralFactors.Tests.Blocks
public import SpectralFactors.Seed.Criterion

@[expose] public section

/-! Independent indicators and a one-sided covering test. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

variable {P : FinProd} {r : ℝ}

/-- An independent binary draw with specified marginals. -/
structure Rates (I : Type) where
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  le : ∀ i, p i ≤ 1

namespace Rates

variable {I : Type} [Fintype I] (R : Rates I)

abbrev law : FinProd where
  ι := I
  Ω _ := Bool
  p i b := if b then R.p i else 1 - R.p i
  p_nonneg i b := by
    cases b
    · exact sub_nonneg.mpr (R.le i)
    · exact R.pos i
  p_sum i := by simp [Fintype.sum_bool]

lemma prob_hit (i : I) : R.law.prob (fun ω => ω i = true) = R.p i := by
  rw [FinProd.prob_eq_expect]
  apply (ExpectTools.expect_coord R.law i (fun b => if b = true then 1 else 0)).trans
  change (∑ b : Bool, (if b then R.p i else 1 - R.p i) *
    (if b = true then (1:ℝ) else 0)) = R.p i
  simp [Fintype.sum_bool]

lemma hit_dep (i : I) : R.law.DependsOn (fun ω => ω i = true) ↑({i} : Finset I) := by
  intro ω η h
  dsimp only
  rw [h i (by simp)]

end Rates

namespace Toss

variable {V : Type} [Fintype V] {k : ℝ}

def bias (k : ℝ) : ℝ := 3 / (4*k)

lemma bias_pos (hk : 1 ≤ k) : 0 < bias k := by
  have : 0 < k := by linarith
  unfold bias; positivity

def coins (V : Type) {k : ℝ} (hk : 1 ≤ k) : Rates V where
  p _ := bias k
  pos _ := (bias_pos hk).le
  le _ := by
    unfold bias
    rw [div_le_iff₀ (by linarith : 0 < 4*k)]
    linarith

def draw (S : Finset V) (ω : V → Bool) : Finset V := @Finset.filter V (fun x => ω x = true) (fun _ => Classical.propDecidable _) S

lemma initial {s : Finset V} (hk : 1 ≤ k) :
    (coins V hk).law.expect (fun ω => ((draw s ω).card : ℝ)) = bias k * s.card := by
  unfold draw
  rw [Blocks.mean (coins V hk).law s (fun i ω => ω i = true)]
  simp_rw [Rates.prob_hit]
  simp [coins,mul_comm]

lemma draw_diff (s : Finset V) (hk : 1 ≤ k) :
    (coins V hk).law.BoundedDiff (fun ω => ((draw s ω).card : ℝ)) (fun _ => 1) := by
  have hd := Blocks.count (P:=(coins V hk).law) s (fun x => {x}) (fun x ω => ω x = true)
    (fun x _ => (coins V hk).hit_dep x)
  intro i ω η he
  refine (hd i ω η he).trans ?_
  have hi : s.filter (fun x => i ∈ ({x} : Finset V)) ⊆ {i} := by
    intro x hx
    exact mem_singleton.mpr (mem_singleton.mp (mem_filter.mp hx).2).symm
  have ht := card_le_card hi
  rw [card_singleton] at ht
  change ((s.filter (fun x => i ∈ ({x} : Finset V))).card : ℝ) ≤ 1
  exact_mod_cast ht

lemma draw_dep (s : Finset V) (hk : 1 ≤ k) :
    (coins V hk).law.DependsOn (fun ω => ((draw s ω).card : ℝ)) s := by
  intro ω η he
  have ht : draw s ω = draw s η := by
    ext x
    simp only [draw,mem_filter]
    exact and_congr_right fun hx => by rw [he x hx]
  exact congrArg (fun z : Finset V => (z.card : ℝ)) ht

lemma sparse (s : Finset V) (hk : 1 ≤ k) {m t : ℝ} (hm : 0 < m)
    (ht : 1 ≤ t) (hvar : 2*t*s.card ≤ (m/(12*k))^2) (hs : m ≤ 3 * s.card) :
    (coins V hk).law.prob (fun ω => 6*k*(draw s ω).card < m) ≤ exp (-(2*t)) := by
  have hk' : 0 < k := by linarith
  have hv : 2*t*(∑ _i ∈ s, (1:ℝ)^2) ≤ (m/(12*k))^2 := by simpa using hvar
  have hb := Cert.two_sided (draw_dep s hk) (draw_diff s hk)
    (by positivity : 0 < m/(12*k)) ht hv
  refine le_trans ((coins V hk).law.prob_mono ?_) hb
  intro ω hw
  rw [initial hk]
  apply le_trans _ (neg_le_abs _)
  unfold bias
  field_simp
  linarith

end Toss

end

end SpectralFactors
