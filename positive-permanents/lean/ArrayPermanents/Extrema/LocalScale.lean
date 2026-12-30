module

public import ArrayPermanents.Extrema.LocalStars
public import PerfectCovers.LocalLaw.Packets

@[expose] public section

/-! Uniform error scales for finite products. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

namespace Local

variable {w : Weights d n} {U v : Point d n} {C : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G} {χ : AddChar G ℂ}

open Real Filter Topology

def scalarCap (d : ℕ) (C : ℝ) := globalConstant d C + 2*C

def starCap (d : ℕ) (C : ℝ) :=
  localConstant d C * ((d:ℝ)*C+d) + 2*d*C

def bound (d : ℕ) (C : ℝ) := scalarCap d C + starCap d C + 2*d*C

def price (d : ℕ) (C : ℝ) := exp (bound d C) * exp (bound d C) * (2*bound d C + 3)

theorem scalarCap_nonneg (d : ℕ) (hc : 1 ≤ C) : 0 ≤ scalarCap d C := by
  unfold scalarCap globalConstant spread
  positivity

theorem local_nonneg (d : ℕ) (hc : 1 ≤ C) : 0 ≤ localConstant d C := by
  unfold localConstant globalConstant spread
  positivity

theorem starCap_nonneg (d : ℕ) (hc : 1 ≤ C) : 0 ≤ starCap d C := by
  have hh := local_nonneg d hc
  unfold starCap
  positivity

theorem price_pos (d : ℕ) (hc : 1 ≤ C) : 0 < price d C := by
  have hs := scalarCap_nonneg d hc
  have ht := starCap_nonneg d hc
  unfold price bound
  positivity

structure Scale (d n B : ℕ) (C η : ℝ) : Prop where
  size : 0 < n
  large : 2*C < n
  cap : 1 ≤ C
  pos : 0 < η
  small : η ≤ 1
  scalar : scalarCap d C/n ≤ η
  total : globalConstant d C/√n ≤ η/4
  localSize : localConstant d C/√n ≤ η/2
  exceptional : (B:ℝ) * (localConstant d C/√n) ≤ η/4
  pair : 2*(B:ℝ)^2/n ≤ η/2
  cell : 2/(n:ℝ) ≤ η

theorem thresholds (d : ℕ) (hc : 1 ≤ C) {η : ℝ} (he : 0 < η) (he' : η ≤ 1) (B : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Scale d n B C η := by
  have small (a b : ℝ) (hb : 0 < b) :
      ∀ᶠ n : ℕ in atTop, a/(n:ℝ) ≤ b :=
    ((tendsto_const_nhds (x:=a)).div_atTop tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds hb)
  have root (a b : ℝ) (hb : 0 < b) :
      ∀ᶠ n : ℕ in atTop, a/√n ≤ b :=
    ((tendsto_const_nhds (x:=a)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually (ge_mem_nhds hb)
  have hh : ∀ᶠ n : ℕ in atTop, Scale d n B C η := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*C)),
      small (scalarCap d C) _ he,root (globalConstant d C) (η/4) (by positivity),
      root (localConstant d C) (η/2) (by positivity),root (B*localConstant d C) (η/4) (by positivity),
      small (2*(B:ℝ)^2) (η/2) (by positivity),small 2 _ he] with n hn hl hs ht hr hb hp hv
    exact ⟨hn,hl,hc,he,he',hs,ht,hr,by rw [← mul_div_assoc]; exact hb,hp,hv⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  exact ⟨max 1 N,le_max_left _ _,fun n hn => hN n (le_of_max_le_right hn)⟩

theorem center_bound (hw : Polystochastic w) (a : Labels d n G) (χ : AddChar G ℂ)
    (p : Coord d n) : ‖center w (phase a χ) p‖ ≤ 2*rate w a p :=
  (moment_bound hw _ _).trans (drift_l1 hw a χ _)

theorem ratio_total (h : Input w U (phase a χ) C) (hc : cost w a ≤ C) :
    ∑ p, ‖ratio U (phase a χ) p‖ ≤ starCap d C := by
  have hd : 2 ≤ d := by have := h.degree; omega
  have hn := h.peak.size
  have he (p : Coord d n) : ‖ratio U (phase a χ) p‖ ≤
      localConstant d C * (rate w a p + 1/n) + 2*rate w a p :=
    (norm_le_norm_sub_add _ _).trans
      (add_le_add (summable_star h hc p) (center_bound h.valid a χ p))
  refine (sum_le_sum (s:=univ) (fun p _ => he p)).trans ?_
  have hcard : ∑ _p : Coord d n, (1:ℝ)/n = d := by
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul]
    field_simp
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,hcard,rate_total hd hn,starCap]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) le_rfl) (local_nonneg d h.cap)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end Local

end

end ArrayPermanents.Extrema
