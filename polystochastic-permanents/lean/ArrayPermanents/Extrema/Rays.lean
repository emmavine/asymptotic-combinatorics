module

public import ArrayPermanents.Analytic

@[expose] public section

/-! Squared distances and approximate operations. Adapted from PerfectCovers.Rounding.Rays and Operations. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {u v w z : Point d n} {K M N P R δ ε : ℝ}

def conjugate (u : Point d n) : Point d n := fun p => conj (u p)

theorem flat.conj (hu : flat u) : flat (conjugate u) :=
  fun p => (Complex.norm_conj _).trans (hu p)

theorem flat.mul (hu : flat u) (hv : flat v) : flat (u*v) := by
  intro p
  rw [Pi.mul_apply,norm_mul,hu p,hv p,one_mul]

theorem flat.conj_mul (hu : flat u) : conjugate u * u = 1 := by
  funext p
  change conj (u p)*u p = 1
  rw [Complex.conj_mul',hu p]
  norm_num

theorem flat.mul_conj (hu : flat u) : u * conjugate u = 1 := by
  rw [mul_comm,hu.conj_mul]

theorem Rays.mono (h : Rays M u v) (hm : M ≤ N) : Rays N u v := by
  intro i
  obtain ⟨c,hc,he⟩ := h i
  exact ⟨c,hc,he.trans hm⟩

theorem Rays.symm (h : Rays M u v) : Rays M v u := by
  intro i
  obtain ⟨c,hc,he⟩ := h i
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  refine ⟨c⁻¹,by rw [norm_inv,hc,inv_one],?_⟩
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) he
  rw [← one_mul ‖_ - _‖,← hc,← norm_mul,mul_sub,mul_inv_cancel_left₀ hn,norm_sub_rev]

theorem Rays.conj (h : Rays M u v) : Rays M (conjugate u) (conjugate v) := by
  intro i
  obtain ⟨c,hc,he⟩ := h i
  refine ⟨conj c,(Complex.norm_conj _).trans hc,?_⟩
  simpa only [conjugate,← map_mul,← map_sub,Complex.norm_conj] using he

theorem Rays.mul_left (h : Rays M u v) (hw : flat w) : Rays M (w*u) (w*v) := by
  intro i
  obtain ⟨c,hc,he⟩ := h i
  refine ⟨c,hc,?_⟩
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) he
  rw [Pi.mul_apply,Pi.mul_apply,mul_left_comm c,← mul_sub,norm_mul,hw _,one_mul]

theorem Rays.mul_right (h : Rays M u v) (hw : flat w) : Rays M (u*w) (v*w) := by
  rw [mul_comm u,mul_comm v]
  exact h.mul_left hw

theorem Rays.cancel_left (h : Rays M (w*u) (w*v)) (hw : flat w) : Rays M u v := by
  simpa only [← mul_assoc,hw.conj_mul,one_mul] using h.mul_left hw.conj

theorem Rays.cancel_right (h : Rays M (u*w) (v*w)) (hw : flat w) : Rays M u v := by
  simpa only [mul_assoc,hw.mul_conj,mul_one] using h.mul_right hw.conj

theorem square_split (x y z : ℂ) : ‖x - z‖^2 ≤ 2*(‖x-y‖^2+‖y-z‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) 2
  linarith only [h,sq_nonneg (‖x-y‖-‖y-z‖)]

theorem Rays.trans (h : Rays M u v) (k : Rays N v w) : Rays (2*(M+N)) u w := by
  intro i
  obtain ⟨c,hc,he⟩ := h i
  obtain ⟨d,hd,hf⟩ := k i
  refine ⟨c*d,by rw [norm_mul,hc,hd,one_mul],?_⟩
  have hh (x : Fin n) : ‖u (i,x) - c*d*w (i,x)‖^2 ≤
      2*(‖u (i,x)-c*v (i,x)‖^2 + ‖v (i,x)-d*w (i,x)‖^2) := by
    refine le_trans (square_split _ (c*v (i,x)) _) ?_
    rw [mul_assoc c d,← mul_sub,norm_mul,hc,one_mul]
  refine (sum_le_sum (s := univ) (fun x _ => hh x)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add he hf) (by norm_num)

theorem Rays.mul (h : Rays M u v) (k : Rays N w z) (hv : flat v) (hw : flat w) :
    Rays (2*(M+N)) (u*w) (v*z) :=
  (h.mul_right hw).trans (k.mul_left hv)

namespace Extrema

variable {H : Type} {s : H → Point d n}

/-- Approximate multiplication and inversion on the family, without assuming any
associativity, commutativity, or cancellation laws on its index type. -/
structure Operations (s : H → Point d n) (M : ℝ) (zero : H)
    (inv : H → H) (op : H → H → H) : Prop where
  flat : ∀ g, ArrayPermanents.flat (s g)
  bound : 0 ≤ M
  unique : ∀ g h, Rays (16*M) (s g) (s h) → g = h
  unit : Rays M (s zero) 1
  inverse : ∀ g, Rays M (s (inv g)) (conjugate (s g))
  mul : ∀ g h, Rays M (s (op g h)) (s g * s h)

namespace Operations

variable {e : H} {neg : H → H} {op : H → H → H}
  (a : Operations s M e neg op)

include a

theorem comm (g h : H) : op g h = op h g := by
  have hh := a.mul h g
  rw [mul_comm] at hh
  exact a.unique _ _ (((a.mul g h).trans hh.symm).mono (by linarith [a.bound]))

theorem left_unit (g : H) : op e g = g := by
  have hh := a.unit.mul_right (a.flat g)
  rw [one_mul] at hh
  exact a.unique _ _ (((a.mul e g).trans hh).mono (by linarith [a.bound]))

theorem left_inverse (g : H) : op (neg g) g = e := by
  have hh := (a.inverse g).mul_right (a.flat g)
  rw [(a.flat g).conj_mul] at hh
  have h := ((a.mul (neg g) g).trans hh).trans a.unit.symm
  exact a.unique _ _ (h.mono (by linarith [a.bound]))

theorem assoc (g h k : H) : op (op g h) k = op g (op h k) := by
  have h1 := (a.mul (op g h) k).trans ((a.mul g h).mul_right (a.flat k))
  have h2 := (a.mul g (op h k)).trans ((a.mul h k).mul_left (a.flat g))
  rw [mul_assoc] at h1
  exact a.unique _ _ ((h1.trans h2.symm).mono (by linarith))

theorem group : ∃ _ : AddCommGroup H, ∀ g h : H, Rays M (s (g+h)) (s g * s h) := by
  let _ : Add H := ⟨op⟩
  let _ : Zero H := ⟨e⟩
  let _ : Neg H := ⟨neg⟩
  let _ : AddCommGroup H :=
    { AddGroup.ofLeftAxioms a.assoc a.left_unit a.left_inverse with add_comm := a.comm }
  exact ⟨inferInstance,a.mul⟩

end Operations

end Extrema

end

end ArrayPermanents
