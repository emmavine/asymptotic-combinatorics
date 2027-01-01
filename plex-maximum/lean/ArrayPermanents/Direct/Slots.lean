module

public import ArrayPermanents.Direct.Stack
public import ArrayPermanents.Multi.Basic

@[expose] public section

/-! A single positive square controls displacement in every part. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings

namespace Direct

variable {d n r : ℕ}

def changeOrder (w : Laws.Table d n) (σ : Equiv.Perm (Fin d)) : Laws.Table d n :=
  fun x => w (x ∘ σ.symm)

theorem change_valid {w : Laws.Table d n} (hw : Laws.Balanced w) (σ : Equiv.Perm (Fin d)) :
    Laws.Balanced (changeOrder w σ) where
  nonneg x := hw.nonneg _
  line i x := by
    have he (t : Fin n) : Function.update x i t ∘ σ.symm =
        Function.update (x ∘ σ.symm) (σ i) t := by
      funext j
      by_cases hj : j = σ i
      · simp [hj]
      · have hk : σ.symm j ≠ i := fun hx => hj (σ.symm_apply_eq.mp hx)
        simp [hj,hk]
    simp only [changeOrder,he,hw.line]

theorem change_eval (w : Laws.Table d n) (σ : Equiv.Perm (Fin d))
    (z : Bundles.Bundle d n) :
    Laws.evaluate (changeOrder w σ) (z ∘ σ) = Laws.evaluate w z := by
  unfold Laws.evaluate
  rw [← Equiv.sum_comp (Laws.reindex n σ)]
  refine sum_congr rfl fun x _ => ?_
  change Laws.coefficient (changeOrder w σ) (x ∘ σ) * (∏ j, z (σ j) (x (σ j))) = _
  rw [Laws.coefficient,changeOrder,Function.comp_assoc,Equiv.self_comp_symm,
    Function.comp_id,Equiv.prod_comp σ (fun j => z j (x j))]
  rfl

variable {w : Weights (r+2) n}

def slices (w : Weights (r+2) n) (i : Fin (r+2)) :=
  Laws.pieces (changeOrder (relative w) (Equiv.swap 0 i))

def controller (w : Weights (r+2) n) := Slices.square (stack (slices w))

theorem slices_flat (h : Polystochastic w) (hn : 0 < n) (hr : 0 < r) :
    Slices.Flat (stack (slices w)) :=
  stack_flat fun _ => (change_valid h.balanced _).flat hn hr

theorem control (h : Polystochastic w) (hn : 0 < n) (hr : 0 < r) :
    Localization.Control (controller w) := (slices_flat h hn hr).control

theorem at_slot (h : Polystochastic w) (hn : 0 < n) (hr : 0 < r)
    (z : Bundles.Bundle (r+2) n) (i : Fin (r+2)) (x : Space (Coord (r+2) n))
    {u R : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R) (hz : ∀ j, j ≠ i → ‖writeVec (z j)‖ ≤ R)
    (hi : z i = Multi.blocks (readVec x) i)
    (hx : ‖x‖ ≤ u ∨ ‖controller w x x‖ ≤ u^2) :
    ‖Laws.evaluate (relative w) z‖ ≤ u * R^(r+1) := by
  let σ := Equiv.swap 0 i
  have he : σ 0 = i := Equiv.swap_apply_left _ _
  let v := z ∘ σ
  have hv (j : Fin (r+2)) (hj : j ≠ 0) : ‖writeVec (v j)‖ ≤ R :=
    hz (σ j) (fun h => hj (σ.injective (h.trans he.symm)))
  let y := writeVec (v (Fin.succ 0))
  let t := writeVec (Laws.lift (fun j : Fin r => v j.succ.succ))
  have hs := (slices_flat h hn hr).sharp x (pad i y) (pad i t) hu hx
  rw [triple,pad_norm,pad_norm] at hs
  have h₀ : v 0 = fun a => x (i,a) := by
    change z (σ 0) = _
    rw [he,hi]
    rfl
  rw [← change_eval _ σ,Laws.evaluate_split,show (z ∘ σ) 0 = _ from h₀]
  refine hs.trans ?_
  unfold t
  rw [Laws.lift_norm,mul_assoc,pow_succ']
  have hb : (∏ j : Fin r, ‖writeVec (v j.succ.succ)‖) ≤ R^r := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (f := fun j : Fin r => ‖writeVec (v j.succ.succ)‖)
        (g := fun _ => R) (fun _ _ => norm_nonneg _)
        (fun j _ => hv _ (Fin.succ_ne_zero _))
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hv _ (Fin.succ_ne_zero _)) hb
    (by positivity) hR) hu

end Direct

end

end ArrayPermanents
