module

public import NearTransversals.SingleSectors
public import NearTransversals.RefinedAssembly
public import NearTransversals.Separation

@[expose] public section

/-! Reduction to five one-block estimates with explicit quantifiers. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

variable {n k : ℕ}

theorem factor_pos (hk : k < n/3) : 0 < steinerFactor n k := by
  have hn : 0 < n := by omega
  have hd := Nat.descFactorial_pos.mpr (show 3*k ≤ n by omega)
  have hf := Nat.factorial_pos k
  unfold steinerFactor falling
  positivity

theorem main_one (hk : k < n/3) : 1 ≤ main n k := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hh : 3*(k:ℝ) ≤ n := by exact_mod_cast (show 3*k ≤ n by omega)
  rw [main,Real.one_le_exp_iff]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k)]

def Refined : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ E : System n, IsSteiner E →
    ∀ k < n/3, |(matchingCount E k:ℝ) - steinerMain n k| ≤
      C * refinedRate n (n-3*k) * steinerFactor n k

theorem of_sectors (p : Parameters) (hs : Separation p) (he : Extraction p)
    (hl : Localization p) (hc : Constant p) (hm : Mixed p) : Refined := by
  refine ⟨4*p.C,mul_pos (by norm_num) p.pos,p.start,p.first,?_⟩
  intro n hn E hE k hk
  obtain ⟨hD,A,ha⟩ := hs n hn E hE
  have hn' := p.first.trans hn
  have ht := p.tiny.trans (by norm_num : (1:ℝ)/10000 ≤ 1/100)
  have hb : |normalizedCount E k - main n k| ≤ 4*p.C*refinedRate n (n-3*k) := by
    refine sum_refined hn' p.pos A (ha.toNet.size hD.1 hn' ht) _ _ _ _
      (contribution (incidence E) k p.α) (he n hn E hE k hk A ha)
      (hl n hn E hE hD k hk A ha) (hc n hn E hE hD k hk) ?_
    intro u hu
    obtain ⟨hp,hu',hd⟩ := ha.good _ hu
    exact hm n hn E hE hD k hk u hu' (hp.zero_means hD.1 hn' ht hd) hp
  have hf := factor_pos hk
  have hx : (matchingCount E k:ℝ) = normalizedCount E k * steinerFactor n k := by
    rw [normalizedCount,div_mul_cancel₀ _ hf.ne']
  change |(matchingCount E k:ℝ) - steinerFactor n k * main n k| ≤ _
  rw [hx,mul_comm (steinerFactor n k),← sub_mul,abs_mul,abs_of_pos hf]
  exact mul_le_mul_of_nonneg_right hb hf.le

theorem Refined.relative (H : Refined) : SteinerEstimate := by
  obtain ⟨C,hC,N,hN,h⟩ := H
  refine ⟨C,hC,N,hN,fun n hn E hE k hk => ?_⟩
  have hf := factor_pos hk
  refine (h n hn E hE k hk).trans ?_
  have hb := mul_le_mul_of_nonneg_left (refined_le (hN.trans hn) (n-3*k)) hC.le
  rw [mul_one_div] at hb
  exact mul_le_mul hb (le_mul_of_one_le_right hf.le (main_one hk)) hf.le (by positivity)

end

end NearTransversals.OneBlock
