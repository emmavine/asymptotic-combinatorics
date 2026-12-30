module

public import SteinerMatchings.Sectors.Estimates
public import SteinerMatchings.Saturation.Basic

@[expose] public section

/-! Transferring coordinate estimates to a family of phases. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {u v x y z : Vec (Fin n)} {D : Finset (Fin n)} {α : ℝ}
open Directions (Peak charge axes Accuracy scaled)
open Saturation (phase_unit sum_scaled_zero)

variable {η a : ℝ}

theorem phase_mean (hv : Laws.linear v = 0)
    (hp : ∀ i, ‖Directions.phase v i - scaled v i‖ ≤ a) (ha : a ≤ η) :
    ‖∑ i, Directions.phase v i‖ ≤ η * n := by
  have he := (norm_sum_le _ _).trans (sum_le_sum (s := univ) (fun i _ => (hp i).trans ha))
  rwa [sum_sub_distrib,sum_scaled_zero hv,sub_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_comm (n:ℝ)] at he

theorem phase_pair (ha : a ≤ 1) (ha' : 4*a ≤ η) (hua : ‖herm u v‖ ≤ a)
    (hu : ∀ i, ‖Directions.phase u i - scaled u i‖ ≤ a)
    (hv : ∀ i, ‖Directions.phase v i - scaled v i‖ ≤ a) :
    ‖∑ i, conj (Directions.phase u i) * Directions.phase v i‖ ≤ η * n := by
  have hh (i : Fin n) :
      ‖conj (Directions.phase u i) * Directions.phase v i - conj (scaled u i)*scaled v i‖ ≤ 3*a := by
    have h₀ : ‖scaled u i‖ ≤ 2 := by
      have h := norm_sub_norm_le (scaled u i) (Directions.phase u i)
      rw [norm_sub_rev,phase_unit] at h
      linarith [hu i]
    rw [show ∀ x y b c : ℂ, x*y-b*c = (x-b)*y + b*(y-c) by intros; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,← map_sub,Complex.norm_conj,phase_unit,mul_one,norm_mul,Complex.norm_conj]
    linarith [hu i,mul_le_mul h₀ (hv i) (norm_nonneg _) (by norm_num)]
  have he : (∑ i, conj (scaled u i)*scaled v i) = (n:ℂ)*herm u v := by
    rw [herm,mul_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [Directions.scaled,Directions.scaled,map_mul,Complex.conj_ofReal,← Laws.root_sq n]
    ring
  have hl := (norm_sum_le _ _).trans (sum_le_sum (s := univ) (fun i _ => hh i))
  rw [sum_sub_distrib,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hb := (norm_sub_norm_le _ _).trans hl
  rw [norm_mul,Complex.norm_natCast] at hb
  nlinarith only [hb,mul_le_mul_of_nonneg_left hua (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) n)]

theorem error_sum {ι : Type*} (S : Finset ι) {x : ℝ} {e : ℝ} (he : 0 < e)
    {c r : ℂ} {f t : ι → ℂ} (hS : S.card ≤ 2*n)
    (hx : (x:ℂ) = r + (c + ∑ i ∈ S, f i))
    (hr : ‖r‖ ≤ e) (hc : ‖c-1‖ ≤ e)
    (hf : ∀ i ∈ S, ‖(n:ℂ) * f i + t i‖ ≤ e) :
    |(n:ℝ)*(1-x) - ∑ i ∈ S, (t i).re| ≤ 4*e*n := by
  have hh := (norm_sum_le _ _).trans (sum_le_sum hf)
  rw [sum_const,nsmul_eq_mul] at hh
  have hs : (S.card:ℝ) ≤ 2*n := by exact_mod_cast hS
  have hz : ‖r+(c-1)‖ ≤ 2*e := (norm_add_le _ _).trans (by linarith)
  have heq : (n:ℂ)*(1-(x:ℂ)) - ∑ i ∈ S, t i =
      -((n:ℂ)*(r+(c-1)) + ∑ i ∈ S, ((n:ℂ)*f i+t i)) := by
    rw [hx,sum_add_distrib,← mul_sum]
    ring
  have hu := Complex.abs_re_le_norm ((n:ℂ)*(1-(x:ℂ)) - ∑ i ∈ S, t i)
  simp only [Complex.sub_re,Complex.re_sum,Complex.natCast_re,Complex.one_re,Complex.ofReal_re,
    Complex.mul_re,Complex.natCast_im,zero_mul,sub_zero] at hu
  refine hu.trans ?_
  rw [heq,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hs he.le]

end Sectors

end

end SteinerMatchings
