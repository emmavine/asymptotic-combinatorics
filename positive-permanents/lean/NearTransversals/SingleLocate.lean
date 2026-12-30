module

public import NearTransversals.SingleScale
public import NearTransversals.SingleResidual

@[expose] public section

/-! The common localization theorem with zero or one extra linear factor. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {w : Array3 n} {p : Parameters} {A : Finset (Point n)} {ρ η : ℝ}

theorem marked_contractive (hw : Polystochastic w) (hc : Cyclic w) (hn : 0 < n) (ζ : ℂ) :
    Contractive (coeff w ζ) where
  cyclic i j k := by
    have ht : w j k i = w i j k := congrFun (congrFun (congrFun (hc 2) i) j) k
    rw [coeff,coeff,ht]
  small x := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),pack_sq,EuclideanSpace.norm_sq_eq x]
    exact hw.flatten hn ζ (readVec x)

theorem marked_tensor (hn : 0 < n) (w : Array3 n) (ζ : ℂ) (z : Space (Fin n)) :
    tri (coeff w ζ) z z z = markedPower w ζ (readVec z) := by
  have hh := triform_marked hn w ζ (repeatPoint (readVec z))
  rw [triform_eq_tri] at hh
  exact hh

def extra (n : ℕ) := n - 3*(n/3)

theorem extra_order (n : ℕ) : 3*(n/3) + extra n = n := by unfold extra; omega

theorem Axes.located (h : Axes w p A) (hc : Cyclic w) (ζ : ℂ) :
    Located (coeff w ζ) p.ε 1 (capCost n) (n/3) (extra n) (markedPower w ζ) (rest p.α A) where
  ctrl := marked_contractive h.poly hc h.pos ζ
  scale := by norm_num
  nonneg := (capCost_pos _).le
  difference x y := by rw [marked_tensor h.pos,marked_tensor h.pos]
  cap y := by
    obtain ⟨z,hz,he⟩ := normalize_vector h.pos y
    obtain ⟨b,hb,hb',hy,ht⟩ := h.damping ζ hz
    refine ⟨b,hb,hb',?_,?_⟩
    · rw [he,scale_marked,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),mul_one,mul_left_comm,mul_comm (1-p.ε)]
      exact mul_le_mul_of_nonneg_left hy (by positivity)
    · rw [he,scale_rest,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
      rw [mul_one,mul_pow,← pow_mul]
      have heq : ‖y‖^n = ‖y‖^(3*(n/3)) * ‖y‖^(extra n) := by rw [← pow_add,extra_order]
      rw [heq]
      ring

theorem Axes.marked_bound (h : Axes w p A) (hc : Cyclic w) (he : extra n ≤ 1) (hm : 0 < n/3)
    (g : Gaps p.ε ρ η) (hr : ready ρ η (n/3)) (ζ : ℂ) :
    ‖pair (fun z => markedPower w ζ z ^ (n/3) * linear z ^ extra n) (rest p.α A)‖ ≤
      capCost n * extraCost ρ η * (1-p.ε/4)^(n/3) := by
  have hd : Fintype.card (Fin n) ≤ 4*(n/3) := by rw [Fintype.card_fin]; unfold extra at he; omega
  have hb : lowerMass 1 (n/3) ≤ (n.factorial:ℝ) :=
    (lowerMass_single _).trans (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
  have ht := (h.located hc ζ).normalized g hm hr he hd (marked_poly w ζ)
    (linear_poly.pow (extra n)) (rest_poly _ _)
    (fun z => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (linear_bound h.pos _) _)
    (by positivity : 0 < (n.factorial:ℝ)) hb
  simpa only [pair,Fintype.card_fin,Complex.ofReal_natCast] using ht

end

end NearTransversals.OneBlock
