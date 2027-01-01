module

public import ArrayPermanents.Angles.Close

@[expose] public section

/-! Maximizers on compact caps control every meeting point. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

open NearTransversals.Geometry (gap gap_sq gap_nonneg triangle align)

def cap (z : Bundle d n) := {u | ∀ i, energy (u i) = 1 ∧ 1/2 ≤ corr z u i}

def Meets (u v : Bundle d n) := ∃ i, 1/4 ≤ corr u v i

structure Winner (w : Weights d n) (ε : ℝ) (u : Bundle d n) : Prop where
  good : High w ε u
  real : form w u = (‖form w u‖:ℂ)
  best : ∀ v, unit v → Meets u v → ‖form w v‖ ≤ ‖form w u‖

theorem cap_compact (z : Bundle d n) : IsCompact (cap z) := by
  apply (isCompact_closedBall (0 : Bundle d n) 1).of_isClosed_subset
  · rw [cap,Set.setOf_forall]
    refine isClosed_iInter fun i => ?_
    have hc : Continuous (fun v => corr z v i) := by unfold corr herm; fun_prop
    have hu : Continuous (fun v : Bundle d n => energy (v i)) := by unfold energy; fun_prop
    exact (isClosed_eq hu continuous_const).inter (isClosed_le continuous_const hc)
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hh : ‖v i j‖^2 ≤ energy (v i) := single_le_sum (f := fun t => ‖v i t‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow]
  exact hh.trans_eq (hv i).1

theorem cap_self (hu : unit u) : u ∈ cap u := by
  intro i
  exact ⟨hu i,by simp [corr,herm_self,hu i]; norm_num⟩

theorem shift (w : Weights d n) (u : Bundle d n) (a : Fin d → ℂ) :
    form w (fun i => a i • u i) = (∏ i, a i) * form w u := by
  simp only [form,Laws.evaluate,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem attained (hd : 0 < d) (w : Weights d n) (hz : unit z) :
    ∃ u ∈ cap z, form w u = (‖form w u‖:ℂ) ∧
      ∀ v ∈ cap z, ‖form w v‖ ≤ ‖form w u‖ := by
  have hc : Continuous (fun u => ‖form w u‖) := by unfold form Laws.evaluate; fun_prop
  obtain ⟨x,hx,hm⟩ := (cap_compact z).exists_isMaxOn ⟨z,cap_self hz⟩ hc.continuousOn
  obtain ⟨c,hc',he⟩ := align (form w x)
  let t : Fin d := ⟨0,hd⟩
  let a := fun i => if i = t then c else (1:ℂ)
  have hp : ∏ i, a i = c := by simp [a]
  have ha (i : Fin d) : ‖a i‖ = 1 := by unfold a; split <;> simp [hc']
  let u := fun i => a i • x i
  have he' : form w u = (‖form w x‖:ℂ) := (shift w x a).trans (hp.symm ▸ he)
  have eq : ‖form w u‖ = ‖form w x‖ := by
    rw [he',Complex.norm_real,Real.norm_eq_abs,abs_norm]
  refine ⟨u,?_,by rw [eq,he'],fun y hy => (hm hy).trans_eq eq.symm⟩
  intro i
  simp only [u,corr,energy_smul,herm_right,norm_mul,ha,one_pow,one_mul]
  exact hx i

theorem capture (hz : High w ε z) (hw : Polystochastic w) (hd : 3 ≤ d) (hn : 0 < n)
    (he : small ε) :
    ∃ u, Winner w ε u ∧ Meets u z ∧ ‖form w z‖ ≤ ‖form w u‖ := by
  obtain ⟨u,hu,hr,hm⟩ := attained (by omega) w hz.1
  have hzu := hm _ (cap_self hz.1)
  have hh : High w ε u := ⟨fun i => (hu i).1,hz.2.trans hzu⟩
  let i : Fin d := ⟨0,by omega⟩
  have hf : Meets z u := ⟨i,(by norm_num : (1:ℝ)/4 ≤ 1/2).trans (hu i).2⟩
  refine ⟨u,⟨hh,hr,?_⟩,⟨i,by rw [flip]; exact (by norm_num : (1:ℝ)/4 ≤ 1/2).trans (hu i).2⟩,hzu⟩
  intro v hv hmeet
  by_contra! hgt
  have hv' : High w ε v := ⟨hv,hh.2.trans hgt.le⟩
  apply hgt.not_ge (hm _ ?_)
  intro j
  have hc : gap (corr z v j) ≤ 66*√ε := by
    refine (triangle (hz.1 j) (hh.1 j) (hv j)).trans ?_
    change gap (corr z u j) + gap (corr u v j) ≤ _
    linarith only [hz.close hh hw hn hd he.1 hf j,hh.close hv' hw hn hd he.1 hmeet j]
  have hb := pow_le_pow_left₀ (gap_nonneg _) hc 2
  rw [gap_sq (show corr z v j ≤ 1 from hz.1.inner hv j),mul_pow,sq_sqrt he.1] at hb
  exact ⟨hv j,by linarith [he.2]⟩

end Bundles

end

end ArrayPermanents
