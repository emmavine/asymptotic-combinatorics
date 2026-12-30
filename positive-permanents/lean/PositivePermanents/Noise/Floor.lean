module

public import PositivePermanents.Noise.Statement
public import ArrayPermanents.Law.Basic

@[expose] public section

/-! Recovering an unmixed array, including the uniform endpoint. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Filter Real
open scoped Topology

namespace Noise

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

theorem unique (hd : 0 < d) (hn : 0 < n) (hw : Admissible 1 W) (x : Cell d n) :
    W x = 1/n := by
  let i : Fin d := ⟨0,hd⟩
  have he : ∑ t, (W (Function.update x i t) - 1/n) = 0 := by
    rw [sum_sub_distrib,hw.1.line]
    simp [hn.ne']
  have ht := (sum_eq_zero_iff_of_nonneg
    (fun t _ => sub_nonneg.mpr (hw.2 (Function.update x i t)))).mp he (x i) (mem_univ _)
  simpa using sub_eq_zero.mp ht

theorem recover (hd : 0 < d) (hn : 0 < n) (hδ : δ ≤ 1) (hw : Admissible δ W) :
    ∃ w : Weights d n, Polystochastic w ∧ W = mix w (1-δ) := by
  rcases hδ.eq_or_lt with rfl | hδ
  · exact ⟨W,hw.1,by funext x; simpa [mix] using unique hd hn hw x⟩
  have hp := sub_pos.mpr hδ
  let w : Weights d n := fun x => (W x - δ/n)/(1-δ)
  refine ⟨w,⟨fun x => div_nonneg (sub_nonneg.mpr (hw.2 x)) hp.le,?_⟩,?_⟩
  · intro i x
    simp only [w,← sum_div,sum_sub_distrib,hw.1.line,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [mul_div_assoc,mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity),div_self hp.ne']
  · funext x
    rw [mix,sub_sub_cancel]
    unfold w
    rw [mul_div_cancel₀ _ hp.ne',sub_add_cancel]

theorem admissible {ρ : ℝ} (hρ : 0 ≤ ρ) (hw : Polystochastic w)
    (hv : Polystochastic (mix w ρ)) : Admissible (1-ρ) (mix w ρ) :=
  ⟨hv,fun x => le_add_of_nonneg_left (mul_nonneg hρ (hw.nonneg x))⟩

theorem uniform (d : ℕ) (hn : 0 < n) (hδ : δ ≤ 1) :
    Admissible δ (fun _ : Cell d n => 1/(n:ℝ)) :=
  ⟨⟨fun _ => by positivity, fun _ _ => by simp [hn.ne']⟩,
    fun _ => div_le_div_of_nonneg_right hδ (by positivity)⟩

end Noise

end

end PositivePermanents
