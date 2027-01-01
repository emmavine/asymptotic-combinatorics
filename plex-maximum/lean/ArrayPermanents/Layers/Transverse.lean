module

public import ArrayPermanents.Layers.Measure
public import SteinerMatchings.Matrices.Split

@[expose] public section

/-! Orthogonality and the linear factor at a noncentral stationary frame. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi

open NearTransversals (herm)

namespace Layers

variable {d n : ℕ} {w : Weights d n} {u : Bundle d n} {s : Finset (Fin d)}

structure Data (w : Weights d n) (u : Bundle d n) : Prop where
  dim : 4 ≤ d
  law : Polystochastic w
  peak : Peak w (1/4) u
  frame : Frame w (lift u)
  zero : ∀ i, ∑ t, lift u (i,t) = 0

def cross (u : Bundle d n) (z : Point d n) (i : Fin d) (t : Fin n) : ℂ :=
  Sectors.cross (u i) (blocks z i) t

def factors (u : Bundle d n) (z : Point d n) (s : Finset (Fin d)) (x : Cell d n) :=
  ∏ i ∈ s, cross u z i (x i)

def parallel (u : Bundle d n) (z : Point d n) (i : Fin d) :=
  herm (u i) (blocks z i)

def term (s : Finset (Fin d)) (b : Cell d n → ℂ) (u : Bundle d n) (z : Point d n) :=
  ∑ x, b x * factors u z s x

theorem Data.orth (h : Data w u) (z : Point d n) (i : Fin d) :
    ∑ t, conj (lift u (i,t)) * cross u z i t = 0 := by
  have he := Matrices.across_orth (h.peak.on i) (blocks z i)
  unfold herm at he
  simp only [lift,cross,Sectors.cross,map_mul,Complex.conj_ofReal]
  convert congrArg (fun c => (√(n:ℝ):ℂ)^2*c) he using 1
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · ring

theorem Data.null_product (h : Data w u) (z : Point d n)
    (hs : s ≠ univ) (hne : s.Nonempty) :
    ∑ x, (prob w x:ℂ) * (conj (portion u s x) * factors u z s x) = 0 := by
  simp only [portion,factors,map_prod,← prod_mul_distrib]
  rw [h.law.prod_complex h.frame.size hs
    (fun i t => conj (lift u (i,t)) * cross u z i t)]
  obtain ⟨i,hi⟩ := hne
  exact prod_eq_zero hi (by rw [h.orth,zero_div])

theorem Data.linear (h : Data w u) (z : Point d n) (i : Fin d) :
    term {i} (fun x => (prob w x:ℂ)) u z = Laws.linear (blocks z i) := by
  have hn := h.frame.size
  have hi : ({i} : Finset (Fin d)) ≠ univ := by
    intro he
    have hh := congrArg Finset.card he
    simp only [card_singleton,card_univ,Fintype.card_fin] at hh
    have := h.dim
    omega
  rw [term]
  unfold factors
  rw [h.law.prod_complex hn hi (cross u z),prod_singleton]
  have hz : ∑ t, u i t = 0 := by
    have he := h.zero i
    rw [show (∑ t, lift u (i,t)) = (√(n:ℝ):ℂ)*(∑ t, u i t) by simp [lift,mul_sum]] at he
    exact (mul_eq_zero.mp he).resolve_left (Laws.root_ne hn)
  simp only [cross,Sectors.cross,Sectors.across_apply,← mul_sum,sum_sub_distrib,
    ← sum_mul,hz,zero_mul,sub_zero,Laws.linear,← sum_div]
  rw [← Laws.root_sq n]
  have := Laws.root_ne hn
  field_simp

end Layers

end

end ArrayPermanents
