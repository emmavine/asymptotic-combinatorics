module

public import NearTransversals.Variation

@[expose] public section

/-! Critical equations obtained by varying the same letter in selected blocks. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter Topology

variable {n : ℕ} {u : Point n} {w : Array3 n} {P : Point n → Prop}

theorem Stable.first_variation (h : Stable w P u) (hu : UnitBlocks u)
    (d : Point n) (hp : ∀ t : ℝ, P (u+t • d)) :
    ∑ i, (form w (replaceBlock u i (block d i))).re =
      (∑ i, (overlap u d i).re) * (form w u).re := by
  let f (t : ℝ) := (form w (u+t • d)).re - volumeFactor (u+t • d) * (form w u).re
  have hc : Tendsto (fun t : ℝ => u + t • d) (𝓝 0) (𝓝 u) := by
    simpa using (show Continuous (fun t : ℝ => u + t • d) by fun_prop).tendsto 0
  have hm : IsLocalMax f 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ f 0
    filter_upwards [hc.eventually h] with t ht
    simpa [f,volume_one hu] using sub_nonpos.mpr (ht (hp t))
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    ((real_deriv w u d).sub ((volume_deriv hu d).mul_const (form w u).re)))

def perturb (x : Fin n) (c : Fin 3 → ℂ) : Point n :=
  fun p => if p.2 = x then c p.1 else 0

def gradient (w : Array3 n) (u : Point n) (i : Fin 3) (x : Fin n) :=
  form w (replaceBlock u i (Pi.single x 1))

theorem perturbed_form (w : Array3 n) (u : Point n) (x : Fin n) (c : Fin 3 → ℂ) (i : Fin 3) :
    form w (replaceBlock u i (block (perturb x c) i)) = c i * gradient w u i x := by
  rw [changed_block]
  simp [perturb,block,ite_mul,gradient]

theorem perturbed_overlap (u : Point n) (x : Fin n) (c : Fin 3 → ℂ) (i : Fin 3) :
    overlap u (perturb x c) i = conj (u (i,x)) * c i := by
  simp [overlap,perturb,mul_ite]

theorem Stable.test (h : Stable w P u) (hu : UnitBlocks u) (x : Fin n) (c : Fin 3 → ℂ)
    (hp : ∀ t : ℝ, P (u + t • perturb x c)) :
    ∑ i, (c i * gradient w u i x).re =
      (∑ i, (conj (u (i,x)) * c i).re) * (form w u).re := by
  simpa only [perturbed_form,perturbed_overlap] using h.first_variation hu (perturb x c) hp

theorem scalar_gradient {g a : ℂ} {r : ℝ} (h : ∀ c : ℂ, (c*g).re = (conj a*c).re*r) :
    g = (r:ℂ)*conj a := by
  have hr := h 1
  have hi := h Complex.I
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] at hr hi ⊢ <;> linarith

theorem Stable.gradient (h : Stable w (fun _ => True) u) (hu : UnitBlocks u)
    (i : Fin 3) (x : Fin n) : gradient w u i x = ((form w u).re:ℂ) * conj (u (i,x)) := by
  refine scalar_gradient fun c => ?_
  simpa [Pi.single_apply,ite_mul,mul_ite,apply_ite Complex.re] using h.test hu x (Pi.single i c) (fun _ => trivial)

end

end NearTransversals.Geometry
