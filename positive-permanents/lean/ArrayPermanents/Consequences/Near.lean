module

public import ArrayPermanents.Law.Basic

@[expose] public section

/-! Strict positivity at the last partial size. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n k : ℕ} {w : Weights d n}

theorem top_normalized (w : Weights d n) (hd : 0 < d) (hn : 0 < n) :
    normalized w n = n * value w := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hf := Nat.factorial_pos n
  rw [normalized, value, scale,Nat.descFactorial_self,Nat.succ_sub_one,pow_succ]
  field_simp

theorem positive_diagonal (hw : Polystochastic w) (h : 0 < normalized w k) :
    ∃ S ∈ diagonals d n k, ∀ x ∈ S, 0 < w x := by
  by_contra! h'
  have he : permanent w k = 0 := by
    refine sum_eq_zero fun S hS => ?_
    obtain ⟨x,hx,hx'⟩ := h' S hS
    exact prod_eq_zero hx (le_antisymm hx' (hw.nonneg x))
  simp [normalized,he] at h

theorem root_cut {C r : ℝ} (hc : 0 < C) (hr : 0 < r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → C / Real.sqrt ((n:ℝ)^m) < r := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((C/r)^2)
  have hn : 0 < N := by exact_mod_cast (lt_of_le_of_lt (sq_nonneg _) hN)
  refine ⟨N,hn,?_⟩
  intro n hn' m hm
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn.trans_le hn'
  have hq : (C/r)^2 < (n:ℝ)^m :=
    hN.trans_le ((Nat.cast_le.mpr hn').trans (le_self_pow₀ ha (by omega)))
  have hs : C/r < Real.sqrt ((n:ℝ)^m) := (Real.lt_sqrt (by positivity)).mpr hq
  have hnn : 0 < n := hn.trans_le hn'
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hr).mp hs

theorem near_three (h : PartialThree) : NearDiagonal 3 := by
  obtain ⟨C,hC,N,hN,h⟩ := h
  obtain ⟨M,_,hm⟩ := root_cut hC (Real.exp_pos (-(1:ℝ)/2))
  refine ⟨max N M,le_max_of_le_left hN,?_⟩
  intro n hn w hw
  have hn' : 0 < n := hN.trans (le_of_max_le_left hn)
  have ht := hm n (le_of_max_le_right hn) 1 le_rfl
  rw [pow_one] at ht
  have h₁ : ((n-1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hl := mul_le_of_le_one_left (sq_nonneg ((n-1:ℕ):ℝ))
    (hw.density_le_one (by decide) hn')
  have h₂ : -(1:ℝ)/2 ≤ -(density w * ((n-1:ℕ):ℝ)^2) / (2 * (n:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hl.trans (pow_le_pow_left₀ (by positivity) h₁ 2)]
  apply positive_diagonal hw
  linarith [(abs_le.mp (h n (le_of_max_le_left hn) w hw (n-1) (by omega))).1,
    Real.exp_le_exp.mpr h₂]

theorem near_higher (hd : 4 ≤ d) (h : PartialHigher d) : NearDiagonal d := by
  obtain ⟨C,hC,N,hN,h⟩ := h
  obtain ⟨M,_,hm⟩ := root_cut hC (by norm_num : (0:ℝ)<1)
  refine ⟨max N M,le_max_of_le_left hN,?_⟩
  intro n hn w hw
  have hn' : 0 < n := hN.trans (le_of_max_le_left hn)
  apply positive_diagonal hw
  linarith [(abs_le.mp (h n (le_of_max_le_left hn) w hw (n-1) (by omega))).1,
    hm n (le_of_max_le_right hn) (d-2) (by omega)]

end

end ArrayPermanents
