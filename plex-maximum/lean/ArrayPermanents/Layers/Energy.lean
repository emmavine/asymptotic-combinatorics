module

public import ArrayPermanents.Tagged.Histogram
public import ArrayPermanents.Multi.Linear
public import ArrayPermanents.Capacity.Family

@[expose] public section

/-! Removing a conjugate product from a proper layer. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi

namespace Layers

variable {d n : ℕ} {w : Weights d n} {u : Bundle d n} {s : Finset (Fin d)}

def portion (u : Bundle d n) (s : Finset (Fin d)) (x : Cell d n) : ℂ :=
  ∏ i ∈ s, lift u (i,x i)

def change (u : Bundle d n) (s : Finset (Fin d)) (x : Cell d n) : ℂ :=
  portion u (univ \ s) x - conj (portion u s x)

theorem product_sq (hw : Polystochastic w) (hf : Frame w (lift u)) (hs : s ≠ univ) :
    ∑ x, prob w x * ‖portion u s x‖^2 = 1 := by
  simp only [portion,norm_prod,← prod_pow]
  rw [hw.prod_real hf.size hs (fun i t => ‖lift u (i,t)‖^2)]
  exact prod_eq_one fun i _ => by rw [hf.square,div_self (by have := hf.size; positivity)]

theorem norm_identity (a b : ℂ) :
    ‖a - conj b‖^2 = ‖a‖^2 + ‖b‖^2 - 2*(a*b).re := by
  have he (z : ℂ) : ‖z‖^2 = z.re*z.re + z.im*z.im := by
    have hh := congrArg Complex.re (Complex.conj_mul' z)
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_mul] at hh
    simpa [sq] using hh.symm
  simp only [he,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.mul_re]
  ring

theorem product_re (hf : Frame w (lift u)) (s : Finset (Fin d)) :
    ∑ x, prob w x * (portion u (univ \ s) x * portion u s x).re =
      level w (lift u) := by
  have hh := congrArg Complex.re hf.real
  simp only [eval,Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re] at hh
  refine Eq.trans (sum_congr rfl fun x _ => ?_) hh
  rw [portion,portion,prod_sdiff (subset_univ s)]

theorem energy (hw : Polystochastic w) (hf : Frame w (lift u))
    (hs : s ≠ univ) (hne : s.Nonempty) :
    ∑ x, prob w x * ‖change u s x‖^2 = 2*(1-level w (lift u)) := by
  have hc : univ \ s ≠ univ := by
    obtain ⟨i,hi⟩ := hne
    intro he
    have h : i ∈ univ \ s := by rw [he]; exact mem_univ _
    exact (mem_sdiff.mp h).2 hi
  simp only [change,norm_identity,mul_sub,mul_add,mul_left_comm (prob w _) (2:ℝ),
    sum_sub_distrib,sum_add_distrib,← mul_sum,product_sq hw hf hc,product_sq hw hf hs,
    product_re hf]
  ring

end Layers

end

end ArrayPermanents
