module

public import PerfectCovers.Binary.Skeleton

@[expose] public section

/-! Choosing a fixed number of shifts before the order grows. -/

namespace PerfectCovers.Binary

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n d : ℕ} {δ : ℝ}

theorem small_tail (hδ : 0 < δ) : ∃ d : ℕ, Real.exp (-(4 * (d:ℝ))) ≤ δ := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/δ)
  refine ⟨d,?_⟩
  have hp := Real.exp_pos (4*(d:ℝ))
  have hl : 1/δ ≤ Real.exp (4*(d:ℝ)) :=
    (hd.le.trans (by linarith [Nat.cast_nonneg (α := ℝ) d] : (d:ℝ) ≤ 4*d+1)).trans
      (Real.add_one_le_exp _)
  rw [Real.exp_neg,← one_div]
  exact (div_le_iff₀ hp).mpr ((div_le_iff₀' hδ).mp hl)

theorem power_bound (hn : 0 < n) (hd : 4 * (d:ℝ) / n ≤ 1) :
    level n d ^ n ≤ Real.exp (-(4 * (d:ℝ))) := by
  have he : level n d ≤ Real.exp (-(4 * (d:ℝ) / n)) := by
    rw [level,sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp _
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hd) he n
  rw [← Real.exp_nat_mul,mul_neg,mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)] at hh
  exact hh

theorem lower_estimate {x P : ℝ} (hp : 0 ≤ P) (hpow : level n d ^ n ≤ δ)
    (hx : |x - prediction n d * P| ≤ δ/2 * P) :
    (1/2-δ)*P ≤ x := by
  have he : 1/2-δ/2 ≤ prediction n d := by unfold prediction; linarith
  linarith only [(neg_le_abs _).trans hx,mul_le_mul_of_nonneg_right he hp]

theorem lower_of_approximation (hl : LatinLaw) (ha : Approximation) : HalfLower := by
  intro δ hδ
  obtain ⟨ε,hε,N,hN,h⟩ := ha (δ/2) (by positivity)
  obtain ⟨d,hd⟩ := small_tail hδ
  obtain ⟨K,hK⟩ := exists_nat_gt (4*(d:ℝ)/ε)
  refine ⟨max N (max K (8*d)),by omega,?_⟩
  intro n hn hmod
  let q := n/2
  have hn' : 0 < n := by omega
  have hq : Odd q := ⟨n/4,by unfold q; omega⟩
  have hq' : 0 < q := by unfold q; omega
  let _ : NeZero q := ⟨hq'.ne'⟩
  have hc : Fintype.card (Fin n) = Fintype.card (Layer q) := by
    rw [Fintype.card_fin,Fintype.card_prod,ZMod.card,ZMod.card]
    unfold q
    omega
  let a := Fintype.equivOfCardEq hc
  have hs : d ≤ (univ : Finset (ZMod q)).card := by
    rw [card_univ,ZMod.card]
    unfold q
    omega
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq hs
  refine ⟨square a S,hl n q a S,?_⟩
  have hr : 4 * (d:ℝ) / n ≤ ε := by
    refine (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' hε).mp ?_)
    exact hK.le.trans (by exact_mod_cast (show K ≤ n by omega))
  have hu : 4 * (d:ℝ) / n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show 4*d ≤ n by omega)
  have he := h n (by omega) q hq a S (by rwa [hS])
  rw [hS] at he
  exact lower_estimate (by unfold latinTop latinFactor NearTransversals.falling; positivity)
    ((power_bound hn' hu).trans hd) he

end

end PerfectCovers.Binary
