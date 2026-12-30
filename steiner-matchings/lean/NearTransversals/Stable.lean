module

public import NearTransversals.CapMaximum

@[expose] public section

/-! An interior maximum gives a local inequality on unnormalized vectors. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter Topology

variable {n : ℕ} {u z v : Point n} {w : Array3 n} {ε : ℝ} {P : Point n → Prop}

def volumeFactor (v : Point n) := ∏ i, lengths v i

theorem lengths_one (hu : UnitBlocks u) (i : Fin 3) : lengths u i = 1 := hu.block_norm i

theorem volume_one (hu : UnitBlocks u) : volumeFactor u = 1 :=
  prod_eq_one fun i _ => lengths_one hu i

theorem normalized_unit (hv : ∀ i, 0 < lengths v i) : UnitBlocks (normalizedPoint v) := by
  intro i
  have he : energy (block v i) = lengths v i ^ 2 := (norm_write_sq _).symm
  have hx : block (normalizedPoint v) i = (lengths v i:ℂ)⁻¹ • block v i := rfl
  change energy (block (normalizedPoint v) i) = 1
  rw [hx,energy_smul,he,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hv i),
    inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (hv i).ne')]

theorem normalized_inverse (hv : ∀ i, 0 < lengths v i) :
    rescale (fun i => (lengths v i : ℂ)) (normalizedPoint v) = v := by
  funext p
  have hn : (lengths v p.1 : ℂ) ≠ 0 := by exact_mod_cast (hv p.1).ne'
  simp [normalizedPoint,rescale,hn]

theorem normalized_cap (hp : DomainLaw P) (hpv : P v) (hv : ∀ i, 0 < lengths v i)
    (ht : 24/25 * lengths v 0 < ‖overlap z v 0‖) : normalizedPoint v ∈ cap P z := by
  refine ⟨hp.normalize _ hpv,normalized_unit hv,?_⟩
  rw [normalizedPoint,rescale_overlap,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hv 0),inv_mul_eq_div,le_div_iff₀ (hv 0)]
  exact ht.le

theorem real_normalization (w : Array3 n) (hv : ∀ i, 0 < lengths v i) :
    (form w v).re = volumeFactor v * (form w (normalizedPoint v)).re := by
  have hh := rescale_form (fun i => (lengths v i:ℂ)) w (normalizedPoint v)
  rw [normalized_inverse hv,← Complex.ofReal_prod] at hh
  rw [hh,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,volumeFactor]

def Stable (w : Array3 n) (P : Point n → Prop) (u : Point n) :=
  ∀ᶠ v in 𝓝 u, P v → (form w v).re ≤ volumeFactor v * (form w u).re

theorem maximal.stable (hu : maximal w P z u) (hp : DomainLaw P)
    (ht : 24/25 < ‖overlap z u 0‖) : Stable w P u := by
  have hv : ∀ᶠ v in 𝓝 u, ∀ i, 0 < lengths v i := by
    refine eventually_all.mpr fun i => (continuous_lengths i).continuousAt.eventually
      (eventually_gt_nhds ?_)
    exact zero_lt_one.trans_eq (lengths_one hu.1.2.1 i).symm
  have hc : Continuous (fun v => (24:ℝ)/25 * lengths (n := n) v 0) :=
    continuous_const.mul (continuous_lengths _)
  have hd : Continuous (fun v => ‖overlap z v 0‖) := by unfold overlap; fun_prop
  have hh : ∀ᶠ v in 𝓝 u, 24/25 * lengths v 0 < ‖overlap z v 0‖ :=
    hc.continuousAt.eventually_lt hd.continuousAt (by simpa [lengths_one hu.1.2.1] using ht)
  filter_upwards [hv,hh] with v hv hh
  intro hpv
  rw [real_normalization w hv]
  exact mul_le_mul_of_nonneg_left (hu.2 _ (normalized_cap hp hpv hv hh))
    (prod_nonneg fun i _ => (hv i).le)

end

end NearTransversals.Geometry
