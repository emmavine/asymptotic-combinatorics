module

public import PerfectCovers.Half.Skeleton

@[expose] public section

/-! A lower bound for the real part after discarding any subset of the low values. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Rigidity

namespace Half

variable {n : ℕ} {L : Square n} {u : Point n}
  {G : Type} [AddCommGroup G] [Fintype G]

open Real

variable {A : Finset (Point n)} {d K ε : ℝ}

theorem mass_re (hn : 0 < n)
    (hb : (1/2+16*d)*latinTop n ≤ (count L n:ℝ))
    (hf : ‖((count L n:ℝ) / latinFactor n n : ℝ) - (exp (-(1:ℝ)/2):ℂ) *
      stationarySum (graph L) A‖ ≤ exp (-(1:ℝ)/2)*d*n) :
    (1/2+15*d)*n ≤ (∑ u ∈ A, weight L u).re := by
  let E := exp (-(1:ℝ)/2)
  have he : 0 < E := exp_pos _
  have ht := (Complex.re_le_norm _).trans hf
  rw [Complex.sub_re,Complex.ofReal_re, Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,sub_zero] at ht
  have ha : (1/2+16*d)*n*E ≤ (count L n:ℝ) / latinFactor n n := by
    rw [le_div_iff₀ (Stability.factor_pos hn)]
    unfold latinTop at hb
    unfold E
    linarith
  apply le_of_mul_le_mul_left _ he
  change E*((1/2+15*d)*n) ≤ E*(stationarySum (graph L) A).re
  unfold E at *
  linarith only [ha,ht]

theorem discarded (ha : Representatives (graph L) ε AllBlocks A)
    (hd : exp (-K) ≤ d) {u : Point n}
    (hu : u ∈ A) (hx : u ∉ Stability.keep L A K) : (weight L u).re ≤ d := by
  have hh : K ≤ (1-‖form (graph L) u‖)*n := by
    by_contra! h
    exact hx (mem_filter.mpr ⟨hu,h.le⟩)
  exact (Complex.re_le_norm _).trans ((Stability.single_le (ha.good _ hu).1).trans
    ((Stability.power_small (norm_nonneg _) hh).trans hd))

structure Heavy (L : Square n) (d K ε : ℝ) (A : Finset (Point n)) : Prop where
  reps : Representatives (graph L) ε AllBlocks A
  small : (A.card:ℝ) ≤ (1+d)*n
  kept : ∀ S : Finset (Point n), S ⊆ A → Stability.keep L A K ⊆ S →
    (1/2+13*d)*n ≤ (∑ u ∈ S, weight L u).re

theorem heavy (ha : Representatives (graph L) ε AllBlocks A)
    (hd : exp (-K) ≤ d) (hs : d ≤ 1/100)
    (hc : (A.card:ℝ) ≤ (1+d)*n) (hm : (1/2+15*d)*n ≤ (∑ u ∈ A, weight L u).re) :
    Heavy L d K ε A := by
  refine ⟨ha,hc,?_⟩
  intro S hS hk
  have hp := (exp_pos _).le.trans hd
  have ht : (A.card:ℝ) ≤ 2*n := by
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) n)]
  have he : (∑ u ∈ A \ S, weight L u).re ≤ 2*n*d := by
    rw [Complex.re_sum]
    refine (sum_le_sum (fun u hu => discarded ha hd (mem_sdiff.mp hu).1
      (fun h => (mem_sdiff.mp hu).2 (hk h)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans ht) hp
  rw [← sum_sdiff hS, Complex.add_re] at hm
  linarith

theorem Heavy.dense (h : Heavy L d K ε A) (hd : 0 < d) : Dense L d K ε A := by
  let S := Stability.keep L A K
  have hs : S ⊆ A := filter_subset _ _
  have hh : (∑ u ∈ S, weight L u).re ≤ (S.card:ℝ) := by
    rw [Complex.re_sum]
    calc
      _ ≤ ∑ _ ∈ S, (1:ℝ) := by
        refine sum_le_sum fun u hu => ?_
        have hp := (h.reps.good u (hs hu)).1
        exact (Complex.re_le_norm _).trans ((Stability.single_le hp).trans
          (pow_le_one₀ (norm_nonneg _) hp.2.2.2.1))
      _ = _ := by simp
  refine ⟨h.reps,?_⟩
  exact le_trans (by linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)])
    ((h.kept S hs (Subset.refl _)).trans hh)

end Half

end

end PerfectCovers
