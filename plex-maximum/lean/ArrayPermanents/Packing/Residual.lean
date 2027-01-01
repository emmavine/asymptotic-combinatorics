module

public import ArrayPermanents.Maxima.Origin
public import NearTransversals.Gram

@[expose] public section

/-! Orthogonal projections, linear separation and exact zero means. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

def part (w : Weights d n) (i : Fin d) (u : Bundle d n) :=
  (‖form w u‖ : ℂ) • view w i (u i)

def rest (w : Weights d n) (i : Fin d) (u : Bundle d n) :=
  partner w i u - part w i u

theorem Peak.orth (hu : Peak w ε u) (h : Polystochastic w) (hn : 0 < n)
    (hd : 2 ≤ d) (i : Fin d) (v : Bundle d n) :
    herm (part w i v) (rest w i u) = 0 := by
  have hh : herm (view w i (v i)) (rest w i u) = 0 := by
    rw [rest,herm_sub,herm_swap _ (partner w i u),pair_eval h hn,hu.stationary,map_mul,
      Complex.conj_ofReal,← herm_swap,part,herm_right,view_herm h hn hd,sub_self]
  rw [part,← one_smul ℂ (rest w i u),herm_scale,hh,mul_zero]

theorem part_norm (h : Polystochastic w) (hn : 0 < n) (hd : 2 ≤ d)
    (i : Fin d) (u v : Bundle d n) :
    ‖herm (part w i u) (part w i v)‖ = ‖form w u‖ * ‖form w v‖ * corr u v i := by
  rw [part,part,herm_scale,Complex.conj_ofReal,view_herm h hn hd,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_norm,abs_norm]
  rfl

theorem Peak.cost (hu : Peak w ε u) (h : Polystochastic w) (hn : 0 < n)
    (hd : 2 ≤ d) (i : Fin d) : energy (rest w i u) = 1 - ‖form w u‖^2 := by
  have hh := energy_orth (hu.orth h hn hd i u)
  rw [show part w i u + rest w i u = partner w i u from add_sub_cancel _ _,
    partner_unit h hn _ hu.on,part,energy_smul,view_unit h hn hd _ (hu.on i),
    Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_one] at hh
  linarith

theorem split (hu : Peak w ε u) (hv : Peak w ε v) (h : Polystochastic w)
    (hn : 0 < n) (hd : 2 ≤ d) (i : Fin d) :
    herm (partner w i u) (partner w i v) =
      herm (part w i u) (part w i v) + herm (rest w i u) (rest w i v) := by
  have he := herm_swap (rest w i u) (part w i v)
  rw [hu.orth h hn hd,map_zero] at he
  have he' (a : Bundle d n) : partner w i a = part w i a + rest w i a :=
    (add_sub_cancel _ _).symm
  have ha (a b c : Vec (Cell d n)) : herm (a+b) c = herm a c + herm b c := by
    simp [herm,add_mul,sum_add_distrib]
  rw [he' u,he' v,ha,herm_add,herm_add,hv.orth h hn hd,he,add_zero,zero_add]

theorem estimate (hu : Peak w ε u) (hv : Peak w ε v) (h : Polystochastic w)
    (hn : 0 < n) (hd : 2 ≤ d) (i : Fin d) :
    ‖form w u‖ * ‖form w v‖ * corr u v i ≤
      others u v i + ‖herm (rest w i u) (rest w i v)‖ := by
  have ht := norm_sub_le (herm (partner w i u) (partner w i v)) (herm (rest w i u) (rest w i v))
  conv_lhs at ht => rw [split hu hv h hn hd,add_sub_cancel_right,part_norm h hn hd]
  rw [partner_herm h hn,Complex.norm_conj,norm_prod] at ht
  exact ht

theorem Peak.lower (hu : Peak w ε u) (he : small ε) : 3/4 ≤ ‖form w u‖ :=
  (by linarith [he.2] : 3/4 ≤ 1-ε).trans hu.high

theorem zeros {t : ℝ} (hu : Peak w ε u) (hv : Peak w ε v) (h : Polystochastic w)
    (hn : 0 < n) (hd : 3 ≤ d) (he : small ε) (hs : ∀ i, corr u v i ≤ 1/4)
    (hx : ∀ i, ‖herm (rest w i u) (rest w i v)‖ ≤ t) (j : Fin d) :
    5/16 * corr u v j ≤ t := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (corr u v) ⟨j,mem_univ _⟩
  have hc : 0 ≤ corr u v i := norm_nonneg _
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul (hu.lower he) (hv.lower he) (by norm_num) (norm_nonneg _)) hc
  have ha := others_sq hd hu.on hv.on (i:=i) fun j => hi j (mem_univ _)
  have ht := (estimate hu hv h hn (by omega) i).trans (add_le_add ha (hx i))
  nlinarith only [hb,ht,mul_le_mul_of_nonneg_right (hs i) hc,hi j (mem_univ _)]

theorem linear_est {t : ℝ} (hu : Peak w ε u) (hv : Peak w ε v) (h : Polystochastic w)
    (hn : 0 < n) (hd : 3 ≤ d) (he : small ε) (hs : ∀ i, corr u v i ≤ 1/4)
    (ht : 0 ≤ t) (hx : 1-t ≤ ‖form w u‖) (hy : 1-t ≤ ‖form w v‖) (j : Fin d) :
    corr u v j ≤ 7*t := by
  have hh (i : Fin d) : ‖herm (rest w i u) (rest w i v)‖ ≤ 2*t := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),sq (2*t)]
    refine (herm_bound (rest w i u) (rest w i v)).trans (mul_le_mul ?_ ?_ (energy_nonneg _) (by positivity))
    · rw [hu.cost h hn (by omega)]
      linarith [sq_nonneg (1-‖form w u‖)]
    · rw [hv.cost h hn (by omega)]
      linarith [sq_nonneg (1-‖form w v‖)]
  linarith only [zeros hu hv h hn hd he hs hh j,ht]

theorem centered (hv : Peak w ε v) (h : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (he : small ε) (hs : ∀ i, corr (origin d n) v i ≤ 1/4)
    (j : Fin d) : herm (origin d n j) (v j) = 0 := by
  have hu := (origin_winner h hd hn he.1).peak (by omega) hn
  have hh (i : Fin d) : ‖herm (rest w i (origin d n)) (rest w i v)‖ ≤ 0 := by
    rw [← sq_le_sq₀ (norm_nonneg _) le_rfl]
    refine (herm_bound _ _).trans ?_
    rw [hu.cost h hn (by omega),origin_value h (by omega) hn,norm_one]
    norm_num
  have ha := zeros hu hv h hn hd he hs hh j
  unfold corr at ha
  exact norm_le_zero_iff.mp (by linarith)

end Bundles

end

end ArrayPermanents
