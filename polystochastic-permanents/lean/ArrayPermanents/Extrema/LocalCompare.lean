module

public import ArrayPermanents.Extrema.LocalPackets

@[expose] public section

/-! Approximating every stationary summand by the Fourier transform of independent trials. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

namespace Local

variable {w : Weights d n} {U v : Point d n} {C : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G} {χ : AddChar G ℂ}

open PerfectCovers.Local (Packet majorant one_le_exp_norm prod_change prod_two)
open Real

variable {η : ℝ} {B : ℕ} {E : Finset (Coord d n)}

def term (w : Weights d n) (a : Labels d n G) (E : Finset (Coord d n)) (χ : AddChar G ℂ) : ℂ :=
  conj (χ (balance a)) * ((∏ p ∈ E, (1+center w (phase a χ) p)) *
    ordinaryProduct w (phase a χ) E)

theorem star_errors (s : Scale d n B C η) (h : Input w U (phase a χ) C)
    (hc : cost w a ≤ C) (hE : E.card ≤ B) :
    ∑ p ∈ E, ‖ratio U (phase a χ) p - center w (phase a χ) p‖ ≤ η/4 := by
  refine (sum_le_sum (s:=E) (fun p _ => uniform_star h hc p)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hp := local_nonneg d h.cap
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hE) (by positivity)).trans s.exceptional

theorem small_sum (s : Scale d n B C η) (h : Input w U (phase a χ) C)
    (hc : cost w a ≤ C) (hE : E.card ≤ B) :
    ‖(n:ℂ)*(main U (phase a χ) (level w U)-1) - (∑ p ∈ E, ratio U (phase a χ) p) -
      moment w (ordinary E) (drift (phase a χ))‖ ≤ η := by
  let v := phase a χ
  have he := (projected_average h hc).trans s.total
  have hs : ‖∑ p ∈ E, (ratio U v p - center w v p)‖ ≤ η/4 :=
    (norm_sum_le _ _).trans (star_errors s h hc hE)
  rw [sum_sub_distrib] at hs
  have ho := overlap_bound h.degree h.peak.size h.valid h.circle E
  have hv : 2*(E.card:ℝ)^2/n ≤ η/2 := by
    refine le_trans ?_ s.pair
    gcongr
  have hh (a b c d e : ℂ) (ha : ‖a-b‖ ≤ η/4) (hc : ‖c-d‖ ≤ η/4)
      (hb : ‖b-d-e‖ ≤ η/2) : ‖a-c-e‖ ≤ η := by
    rw [show a-c-e = ((a-b)-(c-d))+(b-d-e) by ring]
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add ha hc)) hb).trans_eq (by ring))
  exact hh _ _ _ _ _ he hs (ho.trans hv)

theorem exceptional_product (s : Scale d n B C η) (h : Input w U (phase a χ) C)
    (hc : cost w a ≤ C) (hE : E.card ≤ B) :
    ‖∏ p ∈ E, (1+ratio U (phase a χ) p)‖ ≤ exp (bound d C) ∧
    ‖(∏ p ∈ E, (1+ratio U (phase a χ) p)) - ∏ p ∈ E, (1+center w (phase a χ) p)‖ ≤
      exp (bound d C)*η := by
  let v := phase a χ
  let f := ratio U v
  let g := center w v
  let b := fun p => ‖f p‖ + ‖g p‖
  have hp := h.cap
  have hn := s.size
  have hs : ∑ p ∈ E, b p ≤ bound d C := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun p _ _ => by unfold b; positivity)).trans ?_
    have hg : ∑ p, ‖g p‖ ≤ 2*d*C := by
      refine (sum_le_sum fun p _ => center_bound h.valid a χ p).trans ?_
      rw [← mul_sum,rate_total (by have := h.degree; omega) hn,← mul_assoc]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    unfold b
    rw [sum_add_distrib]
    exact add_le_add ((ratio_total h hc).trans
      (le_add_of_nonneg_left (scalarCap_nonneg d hp))) hg
  have hf (p) (_ : p ∈ E) : ‖1+f p‖ ≤ exp (b p) :=
    (one_le_exp_norm _).trans (exp_le_exp.mpr (le_add_of_nonneg_right (norm_nonneg _)))
  have hg (p) (_ : p ∈ E) : ‖1+g p‖ ≤ exp (b p) :=
    (one_le_exp_norm _).trans (exp_le_exp.mpr (le_add_of_nonneg_left (norm_nonneg _)))
  refine ⟨(majorant hf).trans (exp_le_exp.mpr hs),?_⟩
  have hu := prod_change E (fun p => 1+f p) (fun p => 1+g p) b
    (fun p _ => by unfold b; positivity) hf hg
  simp only [add_sub_add_left_eq_sub] at hu
  exact hu.trans (mul_le_mul (exp_le_exp.mpr hs)
    ((star_errors s h hc hE).trans (by linarith [s.pos])) (by positivity) (exp_pos _).le)

theorem compare (s : Scale d n B C η) (h : Input w U (phase a χ) C)
    (hc : cost w a ≤ C) (hE : E.card ≤ B) (hl : ∀ p ∉ E, rate w a p ≤ η/4) :
    ‖weight w U - term w a E χ‖ ≤ price d C * η := by
  obtain ⟨hz,he⟩ := exceptional_product s h hc hE
  have hh := ordinary_packet s h hc E
  have ht := (small_packet s h hc hl).compare hh (small_sum s h hc hE) s.small
  have hu : weight w U = conj (χ (balance a)) *
      ((∏ p ∈ E, (1+ratio U (phase a χ) p)) * smallProduct w U (phase a χ) E) := by
    rw [smallProduct,mul_left_comm (∏ p ∈ E, _),prod_mul_prod_compl,h.full_product,
      phase_total,mul_left_comm,Complex.conj_mul',χ.norm_apply,Complex.ofReal_one,one_pow,mul_one]
  rw [hu,term,← mul_sub,norm_mul,Complex.norm_conj,χ.norm_apply,one_mul]
  refine (prod_two _ _ _ _).trans ?_
  have hp := (norm_nonneg _).trans he
  exact (add_le_add (mul_le_mul hz ht (norm_nonneg _) (exp_pos _).le)
    (mul_le_mul he hh.bound (norm_nonneg _) hp)).trans_eq (by unfold price; ring)

end Local

end

end ArrayPermanents.Extrema
