module

public import SpectralFactors.Cover.Patch

@[expose] public section

/-! Selecting a dominating set of low cost by averaging. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Toss

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}
variable [Fintype V] {m : V → ℝ} {k : ℝ}

open ArcMarginals Real

lemma expected_cost (P : ArcMarginals.FinProd) (S : Finset V) (Q : P.Outcome → Finset V)
    (w : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) (hsub : ∀ ω, Q ω ⊆ S)
    (hp : ∀ x ∈ S, k * P.prob (fun ω => x ∈ Q ω) ≤ 1) :
    ∃ ω, k * (∑ x ∈ Q ω, w x) ≤ ∑ x ∈ S, w x := by
  let f (ω : P.Outcome) := k * ∑ x ∈ Q ω, w x
  obtain ⟨ω,hω⟩ := Average.exists_le P f
  refine ⟨ω,hω.trans ?_⟩
  have he (η : P.Outcome) : (∑ x ∈ Q η, w x) =
      ∑ x ∈ S, if x ∈ Q η then w x else 0 := by
    have hu : S.filter (· ∈ Q η) = Q η := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun hx => hsub η hx)
    rw [← sum_filter,hu]
  unfold f
  simp_rw [he]
  rw [Average.smul, Average.sum P S (fun x η => if x ∈ Q η then w x else 0), mul_sum]
  apply sum_le_sum
  intro x hx
  have hhit : P.expect (fun η => if x ∈ Q η then w x else 0) =
      w x * P.prob (fun η => x ∈ Q η) := by
    rw [P.prob_eq_expect,← Average.smul]
    simp
  rw [hhit,mul_left_comm]
  exact mul_le_of_le_one_right (hw x hx) (hp x hx)

theorem cover {D t : ℝ} (hg : Simple G) (hd : ∀ x, (deg G x : ℝ) ≤ D)
    (hk : 1 ≤ k) (hm : ∀ x ∈ U, 0 < m x) (ht : 1 ≤ t)
    (hvar : ∀ x ∈ U, 2*t*D ≤ (m x/(12*k))^2) (hcomp : 4*k*D*exp (-(2*t)) ≤ 1) :
    Seed.Cover G U m k := by
  intro S hs hi w hw
  have hp := patch_prob hg hd hk (fun x hx => hm x (hs hx)) ht
    (fun x hx => hvar x (hs hx)) hcomp hi
  obtain ⟨ω,hω⟩ := expected_cost (k:=k) (coins V hk).law S (patch G S m k) w hw
    patch_sub (fun x _ => hp x)
  exact ⟨patch G S m k ω,patch_sub ω,patch_covers hs hk hi ω,hω⟩

end Toss

end

end SpectralFactors
