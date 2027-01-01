module

public import SpectralFactors.Cover.Coins

@[expose] public section

/-! Adding the neighbors of all deficient vertices. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Toss

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}
variable [Fintype V] {m : V → ℝ} {k : ℝ}

open ArcMarginals Real

def patch (G : Edges V) (S : Finset V) (m : V → ℝ) (k : ℝ) (ω : V → Bool) : Finset V :=
  S.filter fun x => ω x = true ∨
    ∃ v ∈ nbr G x ∩ S, 6*k*(draw (nbr G v ∩ S) ω).card < m v

lemma patch_sub (ω : V → Bool) : patch G S m k ω ⊆ S := filter_subset _ _

lemma patch_covers (hs : S ⊆ U) (hk : 1 ≤ k)
    (hi : ∀ x ∈ S, m x ≤ 3 * (nbr G x ∩ S).card) (ω : V → Bool) :
    S ⊆ Seed.region G U m k (patch G S m k ω) := by
  intro x hx
  refine Seed.mem_region.mpr ⟨hs hx,?_⟩
  let T := nbr G x ∩ S
  by_cases hf : 6*k*(draw T ω).card < m x
  · have hh : T ⊆ nbr G x ∩ patch G S m k ω := by
      intro y hy
      obtain ⟨hy,hs'⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨hy, mem_filter.mpr ⟨hs',Or.inr
        ⟨x,mem_inter.mpr ⟨nbr_symm.mp hy,hx⟩,hf⟩⟩⟩
    exact (hi x hx).trans (mul_le_mul (by linarith)
      (Nat.cast_le.mpr (card_le_card hh)) (by positivity) (by linarith))
  · have hh : draw T ω ⊆ nbr G x ∩ patch G S m k ω := by
      intro y hy
      obtain ⟨hy,hb⟩ : y ∈ T ∧ ω y = true := by simpa only [draw,mem_filter] using hy
      exact mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_filter.mpr
        ⟨(mem_inter.mp hy).2,Or.inl hb⟩⟩
    exact (le_of_not_gt hf).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hh)) (by linarith))

lemma patch_prob {D t : ℝ} (hg : Simple G) (hd : ∀ x, (deg G x : ℝ) ≤ D)
    (hk : 1 ≤ k) (hm : ∀ x ∈ S, 0 < m x) (ht : 1 ≤ t)
    (hvar : ∀ x ∈ S, 2*t*D ≤ (m x/(12*k))^2) (hcomp : 4*k*D*exp (-(2*t)) ≤ 1)
    (hi : ∀ x ∈ S, m x ≤ 3 * (nbr G x ∩ S).card) (x : V) :
    k * (coins V hk).law.prob (fun ω => x ∈ patch G S m k ω) ≤ 1 := by
  let P := (coins V hk).law
  let bad (v : V) (ω : P.Outcome) := 6*k*(draw (nbr G v ∩ S) ω).card < m v
  have hn (v) : ((nbr G v ∩ S).card : ℝ) ≤ D :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (by rw [card_nbr hg]; exact hd v)
  have he (v) (hv : v ∈ nbr G x ∩ S) : P.prob (bad v) ≤ exp (-(2*t)) := by
    have hs := (mem_inter.mp hv).2
    exact sparse _ hk (hm v hs) ht
      ((mul_le_mul_of_nonneg_left (hn v) (by linarith : 0 ≤ 2*t)).trans (hvar v hs)) (hi v hs)
  have hu : P.prob (fun ω => ∃ v ∈ nbr G x ∩ S, bad v ω) ≤ D * exp (-(2*t)) := by
    apply (ProbTools.prob_exists_le P _ bad).trans
    apply (sum_le_sum he).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hn x) (exp_pos _).le
  have hp : P.prob (fun ω => x ∈ patch G S m k ω) ≤ bias k + D * exp (-(2*t)) := by
    apply (P.prob_mono (A := fun ω => x ∈ patch G S m k ω)
      (B := fun ω => ω x = true ∨ ∃ v ∈ nbr G x ∩ S, bad v ω)
      (fun ω hw => (mem_filter.mp hw).2)).trans
    refine (ProbTools.prob_or_le P _ _).trans (add_le_add ?_ hu)
    exact (coins V hk).prob_hit x |>.le
  have hk' : 0 < k := by linarith
  have hkq : k * bias k = 3/4 := by unfold bias; field_simp
  exact (mul_le_mul_of_nonneg_left hp hk'.le).trans (by linarith)

end Toss

end

end SpectralFactors
