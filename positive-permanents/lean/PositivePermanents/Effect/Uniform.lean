module

public import PositivePermanents.Effect.Input
public import PositivePermanents.Layers.Small
public import ArrayPermanents.Main

@[expose] public section

/-! Choosing the two witnesses before the noise parameter. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Noise Filter Real
open scoped Topology

namespace Effect

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

theorem scale (hd : 3 ≤ d) (hn : 0 < n) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (_hr : ρ ≤ 1) :
    C*(1-ρ^n)/√((n:ℝ)^(d-2)) ≤ C/√(n:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : (n:ℝ) ≤ (n:ℝ)^(d-2) := le_self_pow₀ hn' (by omega)
  exact (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hC (sub_le_self _ (pow_nonneg hρ _))) (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hC (by positivity) (sqrt_le_sqrt hs))

theorem uniform (hd : 3 ≤ d) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Ready d n ε := by
  obtain ⟨C,hC,N,hN,h⟩ := profiles hd
  obtain ⟨M,_,hm⟩ := maximum_limit hd (min ε 1) (by positivity)
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := Real.tendsto_sqrt_atTop.comp ht
  have small (K : ℝ) : ∀ᶠ n : ℕ in atTop, K/√(n:ℝ) ≤ ε :=
    ((tendsto_const_nhds (x:=K)).div_atTop hs).eventually (ge_mem_nhds he)
  have hv : ∀ᶠ n : ℕ in atTop, 1024/(n:ℝ) ≤ ε :=
    ((tendsto_const_nhds (x:=(1024:ℝ))).div_atTop ht).eventually (ge_mem_nhds he)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop 4,
    small C,small 1,hv] with n hn hm' hn4 hC' hs' hv'
  have hn' : 0 < n := by omega
  have hd' : 0 < d := by omega
  obtain ⟨w,hw,hw'⟩ := hm n hm'
  have hu (W : Weights d n) (hW : Polystochastic W) : normalized W n ≤ 2*n := by
    refine (upper hd' hn' hw hW).trans ?_
    have hl := (abs_le.mp (hw'.trans (min_le_right _ _))).2
    rw [top_normalized _ hd' hn',mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [(target_range d n).2]) (Nat.cast_nonneg _)
  obtain ⟨v,hv,hv₁,hv₂⟩ := Layers.small hd' hn4 hu
  refine ⟨hd,hn4,he,(div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 1024)
    (Nat.cast_nonneg _)).trans hv',⟨w,hw,hw'.trans (min_le_left _ _)⟩,
      ⟨v,hv,?_,hv₂.trans hv'⟩,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 2)
    rw [mul_one_div] at hh
    linarith
  · intro v hv ρ hρ hr
    exact (h n hn v hv ρ hρ hr).1.trans ((scale hd hn' hC.le hρ hr).trans hC')

end Effect

end

end PositivePermanents
