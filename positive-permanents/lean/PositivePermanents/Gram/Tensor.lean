module

public import PositivePermanents.Skeleton
public import ArrayPermanents.Capacity.Count

@[expose] public section

/-! The tensor estimate on a nonnegative subarray. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Bundles

namespace Gram

variable {d n : ℕ} {w v : Weights d n} {u : Point d n} {A : Finset (Point d n)}
  {F D α t : ℝ} {Q : ℕ}

open NearTransversals NearTransversals.Contour Real SteinerMatchings

theorem tensor_energy (hd : 0 < d) (hn : 0 < n) (v : Weights d n) :
    energy (tensor v) = second v := by
  have he (x : Cell d n) : ‖tensor v x‖^2 = (n:ℝ)*((v x)^2/(n:ℝ)^(d-1)) := by
    rw [tensor,Laws.coefficient,norm_div,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,div_pow,sq_abs,sq_abs,relative,← pow_mul,
      Nat.mul_comm d 2,pow_mul,sq_sqrt (Nat.cast_nonneg _),
      show (n:ℝ)^d = (n:ℝ)^(d-1)*n by rw [← pow_succ,Nat.sub_add_cancel hd]]
    field_simp
  simp only [energy,he,← mul_sum,← sum_div,second,ArrayPermanents.density]

theorem lower_on (hu : Frame w u) : unit (lower u) := by
  have hn := hu.size
  intro i
  simp only [energy,lower,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),div_pow,sq_sqrt (Nat.cast_nonneg _),
    ← sum_div,hu.square]
  field_simp

theorem rank_estimate (hd : 0 < d) (hn : 0 < n) (hA : Family w F A)
    (ht : 0 ≤ t) (v : Weights d n) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ u ∈ keep w A (n*t), b ≤ (ArrayPermanents.eval v u).re) :
    let k : ℝ := (keep w A (n*t)).card
    (k*b)^2 ≤ second v * (k+k^2*(F*t)^d) := by
  let S := keep w A (n*t)
  let U := fun a : S => lower (d:=d) a.val
  have hU (a : S) : unit (U a) :=
    lower_on (hA.frame _ (mem_filter.mp a.property).1)
  have hc (a c : S) (hne : a ≠ c) (i : Fin d) : corr (U a) (U c) i ≤ F*t := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    rw [← norm_lift_sum hn]
    simp only [U,right_inv hn]
    exact (hA.close _ (by positivity) _ a.property _ c.property
      (fun he => hne (Subtype.ext he)) i).trans_eq (by ring)
  have hf : 0 ≤ F := by linarith [hA.bound]
  have ha : (Fintype.card S:ℝ)*b ≤ ‖herm (tensor v) (total U)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [total_herm,Complex.re_sum]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun a _ => show b ≤ (herm (tensor v)
        (Laws.lift (U a))).re by
          rw [tensor_eval,form_eq hd hn,show lift (U a) = a.val from right_inv hn _]
          exact hs _ a.property)
  have hl := total_limit hU (by positivity : 0 ≤ F*t) hc
  have hh := (pow_le_pow_left₀ (by positivity) ha 2).trans (herm_bound _ _)
  simpa only [tensor_energy hd hn, Fintype.card_coe] using
    hh.trans (mul_le_mul_of_nonneg_left hl (energy_nonneg _))

end Gram

end

end PositivePermanents
