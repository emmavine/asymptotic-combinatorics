module

public import RainbowMatchings.Model.Move

@[expose] public section

/-! Transport for the deformed product of degree four. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi

namespace Model

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

theorem product_move {a b w v : ℂ} {R u C : ℝ} (hr : 0 ≤ R) (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hb : ‖b‖ ≤ C * R^3) (hw : ‖w‖ ≤ R)
    (ha : ‖a-b‖ ≤ 3*C*u*R^2) (hv : ‖w-v‖ ≤ u) :
    ‖a*w-b*v‖ ≤ 4*C*u*R^3 := by
  rw [show a*w-b*v = (a-b)*w+b*(w-v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ 3*C*u*R^2*R + C*R^3*u := by gcongr
    _ = _ := by ring

theorem transport (hn : 2 ≤ n) (h : Factorization s χ) (z : ℂ) (hz : ‖z‖ ≤ 2) :
    Localization.Transport (quadraticMap χ) 224 4 (fourth s χ z) := by
  intro x y R u hx hy hu hv
  let a := colour χ (readVec x)
  let b := colour χ (readVec y)
  let p := fixed s (readVec x)
  let q := fixed s (readVec y)
  let l := Laws.linear (blocks (readVec x) 1)
  let k := Laws.linear (blocks (readVec y) 1)
  have hr := le_trans (norm_nonneg _) hx
  have hl : ‖l-k‖ ≤ u := by
    unfold l k
    rw [← sub_lin,sub_block]
    exact small_colour h hu hv
  have hl' : ‖l‖ ≤ R := size_linear s hx _
  have hf : ‖a*l-b*k‖ ≤ 4*1*u*R^3 :=
    product_move hr hu zero_le_one (by simpa only [one_mul] using size_colour h hy)
      hl' (by simpa only [mul_one] using move_colour h hx hy hu hv) hl
  have hp : ‖p*l-q*k‖ ≤ 4*4*u*R^3 :=
    product_move hr hu (by norm_num) (size_fixed hn h hy) hl'
      (by norm_num; exact move_fixed hn h hx hy hu hv) hl
  have hs : ‖1-z‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  change ‖4 * (p + z * (a-p)) * l - 4 * (q + z * (b-q)) * k‖ ≤ 224*u*R^3
  rw [show 4*(p+z*(a-p))*l-4*(q+z*(b-q))*k =
    4 * (z*(a*l-b*k)+(1-z)*(p*l-q*k)) by ring,norm_mul]
  have hw : ‖z*(a*l-b*k)+(1-z)*(p*l-q*k)‖ ≤ 2*(4*1*u*R^3) + 3*(4*4*u*R^3) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    gcongr
  rw [show ‖(4:ℂ)‖ = 4 by norm_num]
  exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 4)).trans (le_of_eq (by ring))

end Model

end

end RainbowMatchings
