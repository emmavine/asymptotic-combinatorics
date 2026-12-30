module

public import ArrayPermanents.Extrema.Rays
public import ArrayPermanents.Law.Basic
public import PerfectCovers.Rounding.Spins

@[expose] public section

/-! Low-cost flat points, their products and their rounded representatives. Adapted from PerfectCovers.Rounding.Faithful and Nearby. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {L w : Weights d n} {u v : Point d n} {A : Finset (Point d n)} {C M N K : ℝ}

def spin (u : Point d n) : Point d n := fun p => PerfectCovers.Stability.unit (u p)

theorem spin_flat (u : Point d n) : flat (spin u) := fun _ => PerfectCovers.Stability.norm_unit _

def monomial (u : Point d n) (x : Cell d n) : ℂ := ∏ i, u (i,x i)

def slack (L : Weights d n) (u : Point d n) : ℝ :=
  ∑ x, |L x| * ‖monomial u x - 1‖^2

def faithful (L : Weights d n) (M : ℝ) (u : Point d n) : Prop :=
  flat u ∧ slack L u ≤ M

def tilt (w : Weights d n) (C : ℝ) : Weights d n := fun x => C*n*prob w x

theorem monomial_flat (hu : flat u) (x : Cell d n) :
    ‖monomial u x‖ = 1 := by
  rw [monomial,norm_prod]
  exact prod_eq_one fun _ _ => hu _

theorem faithful.mono (h : faithful L M u) (he : M ≤ N) : faithful L N u :=
  ⟨h.1,h.2.trans he⟩

theorem faithful.conj (h : faithful L M u) : faithful L M (conjugate u) := by
  refine ⟨h.1.conj,le_trans (le_of_eq ?_) h.2⟩
  apply sum_congr rfl
  intro p _
  have hx : monomial (conjugate u) p = conj (monomial u p) := by
    simp only [monomial,conjugate,map_prod]
  rw [hx,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,map_one]

theorem faithful.mul (hu : faithful L M u) (hv : faithful L N v) :
    faithful L (2*(M+N)) (u*v) := by
  have he (p : Cell d n) : ‖monomial (u*v) p - 1‖^2 ≤
      2*(‖monomial u p - 1‖^2+‖monomial v p - 1‖^2) := by
    rw [show monomial (u*v) p = monomial u p * monomial v p by
      simp only [monomial,Pi.mul_apply,prod_mul_distrib]]
    refine le_trans (square_split _ (monomial v p) 1) ?_
    have ht (x y : ℂ) : x*y-y = (x-1)*y := by ring
    rw [ht,norm_mul,monomial_flat hv.1,mul_one]
  refine ⟨hu.1.mul hv.1,le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hu.2 hv.2)
    (by norm_num : (0:ℝ) ≤ 2))⟩
  rw [slack,slack,slack,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun p _ =>
    (mul_le_mul_of_nonneg_left (he p) (abs_nonneg _)).trans_eq (by ring)

theorem faithful.one (L : Weights d n) (h : 0 ≤ M) : faithful L M 1 := by
  refine ⟨fun _ => norm_one,?_⟩
  simpa [slack,monomial] using h

theorem slack_eq (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (hc : 0 ≤ C)
    (hu : flat u) : slack (tilt w C) u = C*n*(2-2*(eval w u).re) := by
  have he (x : Cell d n) :
      |tilt w C x| * ‖monomial u x - 1‖^2 =
        C*n*(2*prob w x - 2*((prob w x:ℂ)*monomial u x).re) := by
    rw [tilt,abs_of_nonneg (mul_nonneg (by positivity) (hw.prob_nonneg x)),
      PerfectCovers.Full.sq_diff,monomial_flat hu,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [slack,he]
  simp only [← mul_sum,sum_sub_distrib,hw.total hd hn,mul_one,eval,Complex.re_sum,monomial]

theorem nearby (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (hA : Family w C A)
    (hM : 0 ≤ M) (hN : M ≤ n) (hu : faithful (tilt w C) M u) :
    ∃ v ∈ keep w A M, Rays M v u := by
  have hc : 0 < C := by linarith [hA.bound]
  have hs := hu.2
  rw [slack_eq hd hn hw hc.le hu.1] at hs
  have h : (n:ℝ)*(1-‖eval w u‖) ≤ M/C := by
    apply (le_div_iff₀ hc).mpr
    have hh := mul_le_mul_of_nonneg_left (Complex.re_le_norm (eval w u))
      (show 0 ≤ C*n by positivity)
    linarith
  have he : C * (M/C) = M := mul_div_cancel₀ _ hc.ne'
  obtain ⟨v,hv,hr⟩ := hA.round (M/C) (by positivity) (by rwa [he]) _ hu.1 h
  have hk : M/C ≤ M := div_le_self hM hA.bound
  exact ⟨v,mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans hk⟩,hr.mono he.le⟩

end

end ArrayPermanents.Extrema
