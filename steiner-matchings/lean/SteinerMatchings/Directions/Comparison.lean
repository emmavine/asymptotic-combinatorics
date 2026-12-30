module

public import SteinerMatchings.Directions.Rotation

@[expose] public section

/-! A forbidden interval for overlaps of nearly extremal vectors. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}

theorem near {w : Table (r+1) n} (h : Laws.Balanced w) (hn : 0 < n) (hr : 0 < r)
    (hu : energy u = 1) (he : 1-ε ≤ value w u) :
    energy (view w u - partner w u) ≤ 2*ε := by
  have hh := Geometry.chord_sq (view_unit h hn hr hu) (partner_unit h hn hu)
  rw [← map_sub,norm_write_sq,herm_swap,pair_eval h,same,Complex.conj_re] at hh
  unfold value at he
  linarith

theorem two_errors {ι : Type*} [Fintype ι] {x y a b : Vec ι}
    (hy : energy y = 1) (ha : energy a = 1)
    (hx : energy (x-a) ≤ 2*ε) (hb : energy (y-b) ≤ 2*ε) :
    ‖herm x y‖ ≤ ‖herm a b‖ + 2*√(2*ε) := by
  have hu : ‖herm (x-a) y‖ ≤ √(2*ε) := by
    refine le_sqrt_of_sq_le ?_
    exact (herm_bound _ _).trans (by rw [hy,mul_one]; exact hx)
  have hv : ‖herm a (y-b)‖ ≤ √(2*ε) := by
    refine le_sqrt_of_sq_le ?_
    exact (herm_bound _ _).trans (by rw [ha,one_mul]; exact hb)
  have he : herm x y - herm a b = herm (x-a) y + herm a (y-b) := by
    rw [sub_first,herm_sub]
    abel
  have hh := (norm_sub_norm_le (herm x y) (herm a b))
  rw [he] at hh
  linarith [hh.trans ((norm_add_le _ _).trans (add_le_add hu hv))]

theorem compare {w : Table (r+1) n} (h : Laws.Balanced w) (hn : 0 < n) (hr : 0 < r)
    (hu : energy u = 1) (hv : energy v = 1)
    (he : 1-ε ≤ ‖Laws.form w u‖) (hf : 1-ε ≤ ‖Laws.form w v‖) :
    ‖herm u v‖ ≤ ‖herm u v‖^r + 2*√(2*ε) := by
  obtain ⟨a,ha,ha'⟩ := rotate w (by omega) u
  obtain ⟨b,hb,hb'⟩ := rotate w (by omega) v
  have hx : energy (a • u) = 1 := by rw [energy_smul,ha,hu]; norm_num
  have hy : energy (b • v) = 1 := by rw [energy_smul,hb,hv]; norm_num
  have h₁ := near h hn hr hx (ε := ε) (by rwa [value,ha',Complex.ofReal_re])
  have h₂ := near h hn hr hy (ε := ε) (by rwa [value,hb',Complex.ofReal_re])
  have hh := two_errors (view_unit h hn hr hy) (partner_unit h hn hx) h₁ h₂
  rw [view_herm h hn hr,partner_herm h hn,Complex.norm_conj,norm_pow,herm_scale,
    norm_mul,norm_mul,Complex.norm_conj,ha,hb,one_mul,one_mul] at hh
  exact hh

theorem split_overlap {w : Table d n} (h : Laws.Balanced w) (hn : 0 < n) (hd : 3 ≤ d)
    (hu : energy u = 1) (hv : energy v = 1)
    (he : 1-ε ≤ ‖Laws.form w u‖) (hf : 1-ε ≤ ‖Laws.form w v‖)
    (hb : 4*√(2*ε) ≤ b) :
    (‖herm u v‖ ≤ 1/2 → ‖herm u v‖ ≤ b) ∧
    (1/2 ≤ ‖herm u v‖ → 1-b ≤ ‖herm u v‖) := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+1 := ⟨d-1, by omega⟩
  have hh := compare h hn (by omega) hu hv he hf
  let t := ‖herm u v‖
  have ht : 0 ≤ t := norm_nonneg _
  have ht' : t ≤ 1 := unit_inner hu hv
  have hp : t^r ≤ t^2 := pow_le_pow_of_le_one ht ht' (by omega)
  change t ≤ t^r + _ at hh
  change (t ≤ 1/2 → t ≤ b) ∧ (1/2 ≤ t → 1-b ≤ t)
  constructor
  · intro hm
    nlinarith [mul_le_mul_of_nonneg_right hm ht]
  · intro hm
    nlinarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr ht')]

end Directions

end

end SteinerMatchings
