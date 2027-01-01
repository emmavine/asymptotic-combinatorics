module

public import NearTransversals.SingleSectors
public import NearTransversals.Separation

@[expose] public section

/-! The diagonal subspace of a cyclic form has a cover by diagonal stationary triples. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

variable {n : ℕ} {u : Point n} {w : Array3 n} {ε : ℝ} {p : Parameters}

theorem uniform_repeat (z : Plane n) : Uniform (repeatPoint z) := fun _ _ _ => rfl

theorem uniform_center (n : ℕ) : Uniform (center n) := fun _ _ _ => rfl

theorem Uniform.block_eq (hu : Uniform u) (i j : Fin 3) : block u i = block u j :=
  funext (fun x => hu i j x)

theorem Uniform.rep (hu : Uniform u) (i : Fin 3) : repeatPoint (block u i) = u :=
  funext fun p => hu i p.1 p.2

theorem Uniform.lengths (hu : Uniform u) (i j : Fin 3) :
    NearTransversals.lengths u i = NearTransversals.lengths u j := by
  rw [NearTransversals.lengths,NearTransversals.lengths,hu.block_eq i j]

theorem Uniform.overlap_eq (hu : Uniform u) {v : Point n} (hv : Uniform v) (i j : Fin 3) :
    overlap u v i = overlap u v j := by
  change herm (block u i) (block v i) = herm (block u j) (block v j)
  rw [hu.block_eq i j,hv.block_eq i j]

theorem uniform_law : DomainLaw (Uniform (n := n)) where
  closed := by
    simp only [Uniform,Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) (continuous_apply _)
  rotate v hv _ i j x := by simp only [rescale,hv i j x]
  normalize v hv i j x := by simp only [normalizedPoint,rescale,hv i j x,hv.lengths i j]

theorem uniform_gradient (hw : Cyclic w) (hu : Uniform u) (x : Fin n) (i j : Fin 3) :
    gradient w u i x = gradient w u j x := by
  simp only [NearTransversals.Geometry.gradient,form_coord,contract,hw i,hw j,hu (i+1) (j+1),hu (i+2) (j+2)]

theorem stable_uniform (hw : Cyclic w) (hu : Uniform u) (hb : UnitBlocks u)
    (h : Stable w Uniform u) (i : Fin 3) (x : Fin n) :
    gradient w u i x = ((form w u).re:ℂ)*star (u (i,x)) := by
  refine scalar_gradient fun c => ?_
  have hp (t : ℝ) : Uniform (u+t • perturb x (fun _ => c)) := by
    intro j k y
    simp only [Pi.add_apply,Pi.smul_apply,hu j k y,perturb]
  have ht := h.test hb x (fun _ => c) hp
  have he (j : Fin 3) := uniform_gradient hw hu x j i
  have hh (j : Fin 3) := hu j i x
  simp only [he,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  norm_num at ht ⊢
  linarith

theorem uniform_approximation (hw : Polystochastic w) (hc : Cyclic w) (hn : 0 < n)
    (he : 0 ≤ ε) (hs : ε ≤ 1/10000) : Approximation w ε Uniform :=
  uniform_law.approximation hw hn he hs (fun _ hu hb h => stable_uniform hc hu hb h)

theorem uniform_cover (hw : Polystochastic w) (hc : Cyclic w) (hn : 0 < n) (p : Parameters) :
    ∃ A, RestrictedCover w p.ε Uniform A :=
  cover_of_approximation (uniform_approximation hw hc hn p.epsilon_pos.le p.tiny)
    hw hn p.epsilon_pos.le (p.tiny.trans (by norm_num))

end

end NearTransversals.OneBlock
