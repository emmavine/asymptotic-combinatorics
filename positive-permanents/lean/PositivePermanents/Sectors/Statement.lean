module

public import PositivePermanents.Envelope.Decay
public import PositivePermanents.Skeleton

@[expose] public section

/-! Uniform sector estimates at the full size. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Envelope

namespace Sectors

variable {d n Q : ℕ} {w : Weights d n} {A : Finset (Point d n)} {F C t δ : ℝ}
  {z : Point d n → ℂ}

structure Expansion (w : Weights d n) (A : Finset (Point d n))
    (z : Point d n → ℂ) (F C δ : ℝ) : Prop where
  family : Family w F A
  total : ‖(normalized w n:ℂ) - ∑ u ∈ A, z u‖ ≤ C/n
  center : ‖z 1 - (multiplier w:ℂ)‖ ≤ C/n
  local_bound : ∀ u ∈ A, ‖z u - (multiplier w:ℂ)*weight w u‖ ≤ δ
  decay : ∀ u ∈ A, u ≠ 1 → ‖z u‖ ≤ C*rate n (1-level w u)

def Uniform (d : ℕ) : Prop :=
  ∃ F C : ℝ, 1 ≤ F ∧ 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → ∃ A z, Expansion w A z F C δ

theorem error_sum (A : Finset (Point d n)) (f g : Point d n → ℂ)
    (h : ∀ u ∈ A, ‖f u - g u‖ ≤ δ) :
    ‖(∑ u ∈ A, f u) - ∑ u ∈ A, g u‖ ≤ A.card*δ := by
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by simp))

theorem Expansion.outside (h : Expansion w A z F C δ) (hc : 0 ≤ C)
    (S : Finset (Point d n)) (hs : S ⊆ A) (ho : (1 : Point d n) ∉ S)
    (ht : ∀ u ∈ S, t ≤ 1-level w u) :
    ‖∑ u ∈ S, z u‖ ≤ 2*n*(C*rate n t) := by
  have he (u) (hu : u ∈ S) : ‖z u‖ ≤ C*rate n t :=
    (h.decay u (hs hu) (fun he => ho (he ▸ hu))).trans
      (mul_le_mul_of_nonneg_left (rate_mono n (ht _ hu)) hc)
  refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_card hs).trans h.family.card) (mul_nonneg hc (rate_pos _ _).le)

theorem spectral (h : Uniform d) : Spectral d := by
  obtain ⟨F,C,_,hc,h⟩ := h
  have hc' : 0 < C := by linarith
  obtain ⟨N,hN,h⟩ := h 1 zero_lt_one
  refine ⟨4*C,by positivity,N,hN,?_⟩
  intro n hn w hw σ hσ
  obtain ⟨A,z,ha⟩ := h n hn w hw
  have hn' : 0 < n := by omega
  have hh := ha.outside hc'.le (A.erase 1) (erase_subset _ _) (notMem_erase _ _) (t:=1-σ)
    (fun u hu => sub_le_sub_left (hσ u
      (ha.family.centered _ (mem_erase.mp hu).2 (mem_erase.mp hu).1)
      (ha.family.frame _ (mem_erase.mp hu).2).square) 1)
  have he : ‖(normalized w n:ℂ) - (multiplier w:ℂ)‖ ≤
      C/n + (2*n*(C*rate n (1-σ)) + C/n) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ u ∈ A, z u) _).trans
      (add_le_add ha.total ?_)
    rw [← sum_erase_add _ _ ha.family.center,add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add hh ha.center)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  refine he.trans ?_
  unfold rate
  have hh' : 0 ≤ (n:ℝ)^2*Real.exp (-(n*(1-σ))) := by positivity
  field_simp
  nlinarith only [hh']

end Sectors

end

end PositivePermanents
