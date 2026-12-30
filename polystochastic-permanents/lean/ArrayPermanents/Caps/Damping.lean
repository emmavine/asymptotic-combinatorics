module

public import ArrayPermanents.Caps.Residual

@[expose] public section

/-! One attenuation factor for both multihomogeneous forms. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi
open NearTransversals.OneBlock (repeatPoint unit_repeat)

namespace Caps

variable {d n : ℕ} {u v z : Bundle d n} {w : Weights d n} {A : Finset (Bundle d n)}
  {α ε δ : ℝ}

structure Loss (d : ℕ) (α ε δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  form : 1-ε ≤ (1-δ)^d
  near : exp (-(α/2)) ≤ (1-δ)^d

theorem choose_loss (hd : 0 < d) (g : Width α ε) : ∃ δ, Loss d α ε δ := by
  let δ := ε/d
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he := g.pos
  have ha := g.positive
  have hδ : 0 < δ := by unfold δ; positivity
  have hl : δ ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [g.unit])
  have hf : 1-ε ≤ (1-δ)^d := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -δ by linarith) d
    rw [sub_eq_add_neg 1 δ]
    have hq : δ*d = ε := div_mul_cancel₀ _ hp.ne'
    linarith
  refine ⟨δ,hδ,hl,hf,le_trans ?_ hf⟩
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [g.thin,g.small,mul_le_mul_of_nonneg_right (add_one_le_exp (α/2))
    (sub_nonneg.mpr g.unit),mul_le_mul_of_nonneg_right g.thin he.le]

theorem Loss.exp_le (g : Loss d α ε δ) (n : ℕ) :
    exp (-(α*n/2)) ≤ (1-δ)^(d*n) := by
  rw [pow_mul]
  have hh : exp (-(α*n/2)) = (exp (-(α/2)))^n := by
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [hh]
  exact pow_le_pow_left₀ (exp_pos _).le g.near n

theorem free_le (hz : unit z) (hn : 0 < n) :
    ‖free (join z)‖ ≤ 1 := by
  rw [free,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => (Direct.linear_bound hn _).trans_eq (hz.norm i))

theorem main_aligned (ha : Cover w ε A) (hw : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (g : Width α ε) (hz : unit z) (hm : 1-ε ≤ ‖form w z‖) :
    ∃ u ∈ A, Aligned ε u z := by
  have hz' : High w ε z := ⟨hz,hm⟩
  obtain ⟨u,hu,_,hb⟩ := ha.refine hw hn hd g.pos.le le_rfl hz'
  refine ⟨u,hu,fun i => ?_⟩
  have ht := pow_le_pow_left₀ (NearTransversals.Geometry.gap_nonneg _) (hb i) 2
  rw [NearTransversals.Geometry.gap_sq
      (show corr u z i ≤ 1 from (ha.good _ hu).good.1.inner hz i),
      mul_pow,sq_sqrt g.pos.le] at ht
  linarith only [ht,sq_nonneg (1-corr u z i)]

theorem free_aligned (hn : 0 < n) (g : Width α ε) (hz : unit z)
    (hf : 1-ε ≤ ‖free (join z)‖) : Aligned ε (origin d n) z := by
  intro i
  have hh : 1-ε ≤ ‖Laws.linear (z i)‖ := by
    rw [free,norm_prod,← mul_prod_erase _ _ (mem_univ i)] at hf
    exact hf.trans (mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun j _ => (Direct.linear_bound hn _).trans_eq (hz.norm j))))
  rw [corr,origin,origin_herm]
  linarith only [hh,sq_nonneg (1-‖Laws.linear (z i)‖),g.pos]

theorem damping (ha : Cover w ε A) (hw : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (g : Width α ε) (hl : Loss d α ε δ) (hz : unit z) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b^d*‖main w (join z)‖ ≤ (1-δ)^d ∧
      b^d*‖free (join z)‖ ≤ (1-δ)^d ∧
      ‖Multi.residual ⌊α*n⌋₊ A (join z)‖ ≤ cost d n * b^(d*n) := by
  by_cases h : ∃ u ∈ A, Aligned ε u z
  · obtain ⟨u,hu,hc⟩ := h
    have hh := sub_nonneg.mpr hl.le
    refine ⟨1-δ,hh,by linarith [hl.pos],?_,?_,?_⟩
    · exact mul_le_of_le_one_right (by positivity) (hz.le hw hd hn)
    · exact mul_le_of_le_one_right (by positivity) (free_le hz hn)
    · exact (near ha.toNet hw hn hd g hz hu hc).trans
        (mul_le_mul_of_nonneg_left (hl.exp_le n) (cost_pos (by omega) _).le)
  refine ⟨1,zero_le_one,le_rfl,?_,?_,?_⟩
  · rw [one_pow,one_mul]
    exact (le_of_not_ge (fun hx => h (main_aligned ha hw hn hd g hz hx))).trans hl.form
  · rw [one_pow,one_mul]
    exact (le_of_not_ge (fun hx => h ⟨_,ha.center,free_aligned hn g hz hx⟩)).trans hl.form
  · rw [one_pow,mul_one]
    exact basic ha.toNet hw hn hd g hz _

end Caps

end

end ArrayPermanents
