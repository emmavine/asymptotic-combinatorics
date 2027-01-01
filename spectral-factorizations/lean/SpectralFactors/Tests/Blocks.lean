module

public import SpectralFactors.Tests.Tails

@[expose] public section

/-! Counting functions of blocks of coordinates. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

variable {P : FinProd} {r : ℝ}

namespace Blocks

variable {I J : Type} [DecidableEq J]

/-- Number of summands tested at a coordinate. -/
def freq (s : Finset I) (L : I → Finset J) (j : J) : ℝ :=
  (s.filter (fun a => j ∈ L a)).card

lemma freq_nonneg (s : Finset I) (L : I → Finset J) (j : J) : 0 ≤ freq s L j :=
  Nat.cast_nonneg _

lemma total [Fintype J] (s : Finset I) (L : I → Finset J) :
    (∑ j, freq s L j) = ∑ a ∈ s, ((L a).card : ℝ) := by
  have hh (T : Finset I) : (T.card : ℝ) = ∑ _ ∈ T, (1:ℝ) := by simp
  unfold freq
  simp_rw [hh, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter]
  simp

lemma total_le [Fintype J] (s : Finset I) (L : I → Finset J) {m : ℝ}
    (hm : ∀ a ∈ s, ((L a).card : ℝ) ≤ m) :
    (∑ j, freq s L j) ≤ m * s.card := by
  rw [total]
  exact (sum_le_sum hm).trans_eq (by simp [mul_comm])

lemma total_one [Fintype J] (s : Finset I) (c : I → J) :
    (∑ j, freq s (fun a => {c a}) j) = s.card := by
  rw [total]
  simp

lemma sub {s t : Finset I} (hst : s ⊆ t) (L : I → Finset J) (j : J) :
    freq s L j ≤ freq t L j :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hst))

lemma cover {s : Finset I} {L : I → Finset J} {j : J} (T : Finset I)
    (ht : ∀ x ∈ s, j ∈ L x → x ∈ T) : freq s L j ≤ T.card :=
  Nat.cast_le.mpr (card_le_card fun _ h => ht _ (mem_filter.mp h).1 (mem_filter.mp h).2)

lemma depends {R : Type} [AddCommMonoid R] (s : Finset I) (L : I → Finset P.ι)
    (f : I → P.Outcome → R) (hd : ∀ a ∈ s, P.DependsOn (f a) (L a)) :
    P.DependsOn (fun ω => ∑ a ∈ s, f a ω) (s.biUnion L) := by
  intro ω η h
  exact sum_congr rfl fun a ha => hd a ha ω η fun j hj => h j (mem_biUnion.mpr ⟨a,ha,hj⟩)

lemma diff (s : Finset I) (L : I → Finset P.ι) (f : I → P.Outcome → ℝ)
    (hd : ∀ a ∈ s, P.DependsOn (f a) (L a))
    {M : ℝ} (hb : ∀ a ∈ s, ∀ ω η, |f a ω - f a η| ≤ M) :
    P.BoundedDiff (fun ω => ∑ a ∈ s, f a ω) (fun i => M * freq s L i) := by
  intro i ω η h
  dsimp only
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ s, if i ∈ L a then M else 0 := by
      refine sum_le_sum fun a ha => ?_
      split
      · exact hb a ha ω η
      · rename_i hn
        rw [hd a ha ω η (fun j hj => h j (fun he => hn (he ▸ hj))),sub_self,abs_zero]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

lemma count (s : Finset I) (L : I → Finset P.ι) (f : I → P.Outcome → Prop)
    (hd : ∀ a ∈ s, P.DependsOn (f a) (L a)) :
    P.BoundedDiff (fun ω => ((s.filter (fun a => f a ω)).card : ℝ)) (freq s L) := by
  let F (a : I) (ω : P.Outcome) : ℝ := if f a ω then 1 else 0
  have ht (a) (ha : a ∈ s) : P.DependsOn (F a) (L a) := by
    intro ω η h
    simp only [F,hd a ha ω η h]
  have hb (a) (_ha : a ∈ s) (ω η) : |F a ω - F a η| ≤ 1 := by
    unfold F
    split <;> split <;> norm_num
  have h := diff s L F ht hb
  have he (ω) : (∑ a ∈ s, F a ω) = ((s.filter (fun a => f a ω)).card : ℝ) := by
    unfold F
    rw [← sum_filter]; simp
  simp_rw [he, one_mul] at h
  exact h

lemma mean (P : FinProd) (s : Finset I) (f : I → P.Outcome → Prop) :
    P.expect (fun ω => ((s.filter (fun a => f a ω)).card : ℝ)) =
    ∑ a ∈ s, P.prob (f a) := by
  have he (ω) : ((s.filter (fun a => f a ω)).card : ℝ) =
      ∑ a ∈ s, if f a ω then (1:ℝ) else 0 := by rw [← sum_filter]; simp
  simp_rw [he, P.prob_eq_expect]
  exact Average.sum P s (fun a ω => if f a ω then 1 else 0)

lemma mono {R : Sort*} {f : P.Outcome → R} {s t : Finset P.ι} (h : P.DependsOn f s)
    (hst : s ⊆ t) : P.DependsOn f t := fun ω η he => h ω η fun i hi => he i (hst hi)

lemma count_dep (s : Finset I) (L : I → Finset P.ι) (f : I → P.Outcome → Prop)
    (hd : ∀ a ∈ s, P.DependsOn (f a) (L a)) :
    P.DependsOn (fun ω => ((s.filter (fun a => f a ω)).card : ℝ)) (s.biUnion L) := by
  intro ω η h
  exact congrArg (fun v : Finset I => (v.card : ℝ)) (filter_congr fun a ha =>
    iff_of_eq (hd a ha ω η fun j hj => h j (mem_biUnion.mpr ⟨a,ha,hj⟩)))

end Blocks

end

end SpectralFactors
