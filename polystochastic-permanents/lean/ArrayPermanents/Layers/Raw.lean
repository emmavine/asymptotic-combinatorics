module

public import ArrayPermanents.Layers.Transverse

@[expose] public section

/-! Expansion by the subset of active parts. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi
open NearTransversals (herm)

namespace Layers

variable {d n : ℕ} {w : Weights d n} {u : Bundle d n} {s : Finset (Fin d)}

def raw (w : Weights d n) (u : Bundle d n) (z : Point d n) (s : Finset (Fin d)) : ℂ :=
  ∑ x, (prob w x:ℂ) * (portion u (univ \ s) x * factors u z s x)

def axis (u : Bundle d n) (z : Point d n) (s : Finset (Fin d)) :=
  ∏ i ∈ univ \ s, parallel u z i

theorem Data.reduced (h : Data w u) (z : Point d n) (hne : s.Nonempty) :
    raw w u z s = term s (coeff w u s) u z := by
  by_cases hs : s = univ
  · simp [hs,term,coeff,raw,portion]
  · simp only [term,coeff,if_neg hs,change,mul_assoc,sub_mul,mul_sub,sum_sub_distrib,
      h.null_product z hs hne,sub_zero]
    rfl

theorem Data.empty (h : Data w u) (z : Point d n) :
    raw w u z ∅ = (level w (lift u):ℂ) := by
  simpa [raw,portion,factors,ArrayPermanents.eval] using h.frame.real

theorem Data.singleton (h : Data w u) (z : Point d n) (i : Fin d) :
    raw w u z {i} = 0 := by
  let b := Sectors.across (u i) (blocks z i)
  have he := h.peak.stationary i b
  rw [slot,form_eq (by have := h.dim; omega) h.frame.size,
    show herm (u i) b = 0 from Matrices.across_orth (h.peak.on i) _,mul_zero] at he
  rw [← he,raw,ArrayPermanents.eval]
  refine sum_congr rfl fun x _ => congrArg ((prob w x:ℂ) * ·) ?_
  rw [portion,factors,prod_singleton,sdiff_singleton_eq_erase,
    ← prod_erase_mul _ _ (mem_univ i)]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun j hj => ?_
    simp [lift,Function.update_of_ne (mem_erase.mp hj).1]
  · simp [lift,cross,Sectors.cross,b]

theorem split_letter (u : Bundle d n) (z : Point d n) (i : Fin d) (t : Fin n) :
    lift (blocks z) (i,t) = cross u z i t + lift u (i,t)*parallel u z i := by
  simp only [lift,cross,Sectors.cross,Sectors.across_apply,parallel]
  ring

theorem Data.layers (h : Data w u) (z : Point d n) :
    main w z = ∑ s, raw w u z s * axis u z s := by
  rw [main,form_eq (by have := h.dim; omega) h.frame.size,ArrayPermanents.eval]
  simp only [split_letter u,prod_add,mul_sum]
  rw [sum_comm,show (univ : Finset (Fin d)).powerset = univ by ext; simp]
  refine sum_congr rfl fun s _ => ?_
  rw [raw,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [portion,factors,axis,prod_mul_distrib]
  ring

end Layers

end

end ArrayPermanents
