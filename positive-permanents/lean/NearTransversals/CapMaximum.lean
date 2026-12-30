module

public import NearTransversals.PeakNet
public import NearTransversals.Rescale
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! Maximizing the real part on a cap in the full or symmetric domain. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter Topology

variable {n : ℕ} {u z : Point n} {w : Array3 n} {ε : ℝ} {P : Point n → Prop}

def normalizedPoint (v : Point n) := rescale (fun i => (lengths v i : ℂ)⁻¹) v

structure DomainLaw (P : Point n → Prop) : Prop where
  closed : IsClosed {v | P v}
  rotate : ∀ z, P z → ∀ c : ℂ, P (rescale (fun _ => c) z)
  normalize : ∀ z, P z → P (normalizedPoint z)

def cap (P : Point n → Prop) (z : Point n) :=
  {u | P u ∧ UnitBlocks u ∧ 24/25 ≤ ‖overlap z u 0‖}

theorem continuous_lengths (i : Fin 3) : Continuous (fun u : Point n => lengths u i) := by
  unfold lengths block
  fun_prop

theorem closed_unit : IsClosed {u : Point n | UnitBlocks u} := by
  simp only [UnitBlocks,Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
  fun_prop

theorem compact_cap (hp : DomainLaw P) (z : Point n) : IsCompact (cap P z) := by
  apply (isCompact_closedBall (0 : Point n) 1).of_isClosed_subset
  · have hh : Continuous (fun u => ‖overlap z u 0‖) := by unfold overlap; fun_prop
    exact hp.closed.inter (closed_unit.inter (isClosed_le continuous_const hh))
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  rintro ⟨i,x⟩
  have he : energy (block u i) = 1 := hu.2.1 i
  have hh := coord_sq_le (block u i) x
  rw [he] at hh
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])

theorem align_cubic (b : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c^3*b = (‖b‖:ℂ) := by
  obtain ⟨d,hd,he⟩ := align b
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq d (show 0 < 3 by decide)
  refine ⟨c,?_,by rw [hc,he]⟩
  have hu : ‖c‖^3 = 1 := by rw [← norm_pow,hc,hd]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
    (by rw [hu,one_pow])

theorem aligned_point (hp : DomainLaw P) (hz : UnitBlocks z) (hpz : P z) (w : Array3 n) :
    ∃ v ∈ cap P z, (form w v).re = ‖form w z‖ := by
  obtain ⟨c,hc,he⟩ := align_cubic (form w z)
  refine ⟨rescale (fun _ => c) z,⟨hp.rotate z hpz c,?_,?_⟩,?_⟩
  · intro i
    simp only [rescale,norm_mul,hc,one_mul,hz i]
  · rw [rescale_overlap,overlap_self hz,mul_one,hc]
    norm_num
  · rw [rescale_form,prod_const,card_univ,Fintype.card_fin,he,Complex.ofReal_re]

def maximal (w : Array3 n) (P : Point n → Prop) (z u : Point n) :=
  u ∈ cap P z ∧ ∀ v ∈ cap P z, (form w v).re ≤ (form w u).re

theorem cap_maximum (hp : DomainLaw P) (hz : UnitBlocks z) (hpz : P z) (w : Array3 n) :
    ∃ u, maximal w P z u ∧ ‖form w z‖ ≤ (form w u).re := by
  obtain ⟨v,hv,he⟩ := aligned_point hp hz hpz w
  have hc : Continuous (fun u => (form w u).re) := by unfold form; fun_prop
  obtain ⟨u,hu,hh⟩ := (compact_cap hp z).exists_isMaxOn ⟨v,hv⟩ hc.continuousOn
  exact ⟨u,⟨hu,fun _ h => hh h⟩,he.symm.trans_le (hh hv)⟩

theorem cap_interior (hp : DomainLaw P) (hz : High w ε z) (hpz : P z)
    (hw : Polystochastic w) (hn : 0 < n) (he : 0 ≤ ε) (hs : ε ≤ 1/10000) :
    ∃ u, maximal w P z u ∧ 1-ε ≤ (form w u).re ∧ 24/25 < ‖overlap z u 0‖ ∧
      ∀ i, distance u z i ≤ 10*√ε := by
  obtain ⟨u,hu,hh⟩ := cap_maximum hp hz.1 hpz w
  have ht := hz.2.trans hh
  have hf : High w ε u := ⟨hu.1.2.1,ht.trans (Complex.re_le_norm _)⟩
  have hd := hz.close hf hw hn he ⟨0,hu.1.2.2⟩
  refine ⟨u,hu,ht,?_,fun i => by rw [distance_flip]; exact hd i⟩
  have hb := pow_le_pow_left₀ (distance_nonneg _ _ _) (hd 0) 2
  rw [distance_sq hz.1 hf.1,mul_pow,sq_sqrt he] at hb
  linarith

end

end NearTransversals.Geometry
