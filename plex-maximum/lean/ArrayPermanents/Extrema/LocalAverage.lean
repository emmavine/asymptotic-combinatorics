module

public import ArrayPermanents.Extrema.LocalNorms
public import ArrayPermanents.Extrema.LocalTelescope

@[expose] public section

/-! The projected scalar has first-order term equal to the averaged character defect. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

namespace Local

variable {w : Weights d n} {U v : Point d n} {C : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G} {χ : AddChar G ℂ}

open Real

variable {i j : Fin d}

def spread (d : ℕ) (C : ℝ) := (2*d*(2:ℝ)^d+3)*C^2

def globalConstant (d : ℕ) (C : ℝ) := 2*d^2*spread d C

theorem sqrt_cap {x : ℝ} (hx : 1 ≤ x) : √x ≤ x := by
  nlinarith [sq_sqrt (by linarith : 0 ≤ x)]

theorem inv_sqrt (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) : x / n ≤ x / √n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  exact div_le_div_of_nonneg_left hx (by positivity) (sqrt_cap hn')

theorem two_square (hc : 1 ≤ C) (n : ℕ) :
    √(4*C) * √(C^2/n) ≤ 2*C^2/√n := by
  have hp : 0 ≤ C := by linarith
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),sqrt_div (by positivity),sqrt_sq hp]
  norm_num
  have he : √C ≤ C := sqrt_cap hc
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right he hp]

theorem pair_decay (h : Input w U (phase a χ) C) (hc : cost w a ≤ C)
    (hij : i ≠ j) (R : Finset (Fin d)) :
    ‖moment w univ (fun x => monomial (phase a χ) x * row (error U (phase a χ)) i x *
      row (error U (phase a χ)) j x * factors (error U (phase a χ)) R x)‖ ≤
      spread d C / √n := by
  let v := phase a χ
  let e := error U v
  let f := fun x => row e i x * row e j x
  let g := fun x => monomial v x * f x
  have hp : 0 ≤ C := by linarith [h.cap]
  have hcs (b : Cell d n → ℝ) (hb : ∑ x, toss w x * (b x)^2 ≤ 4*C) :
      ∑ x, toss w x * (b x * ‖f x‖) ≤ 2*C^2/√n := by
    simp only [f,norm_mul]
    exact (cs h.valid _ _ hb (h.pair_square hij)).trans (two_square h.cap n)
  have he : ‖moment w univ g‖ ≤ C^2/√n + 2*C^2/√n := by
    have hh := drift_l2 h.valid a χ univ
    rw [← cost_sum (by have := h.degree; omega) h.peak.size] at hh
    exact (weighted_drift h.valid f v univ).trans
      (add_le_add ((h.pair_bias hij).trans (inv_sqrt h.peak.size _ (sq_nonneg _)))
        (hcs _ (hh.trans (by linarith))))
  have hu (k : Fin d) (_ : k ∈ R) :
      ∑ x, toss w x * (‖g x‖ * ‖row e k x‖) ≤ 2*C^2/√n := by
    have ht (x : Cell d n) : ‖g x‖ = ‖f x‖ := by
      rw [show g x = monomial v x * f x by rfl,norm_mul,monomial_flat (phase_flat a χ),one_mul]
    simp only [ht,mul_comm ‖f _‖ ‖row _ _ _‖]
    exact hcs _ ((h.single k).trans (by linarith))
  have hs := mixed_sum h.valid g e h.error_sup R (by positivity) hu
  have hg (x : Cell d n) : monomial (phase a χ) x * row (error U (phase a χ)) i x *
      row (error U (phase a χ)) j x = g x := mul_assoc _ _ _
  simp only [hg]
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add hs he)).trans_eq (by unfold spread; ring)

theorem projected_average (h : Input w U (phase a χ) C) (hc : cost w a ≤ C) :
    ‖(n:ℂ)*(main U (phase a χ) (level w U) - 1) - moment w univ (drift (phase a χ))‖ ≤
      globalConstant d C / √n := by
  let v := phase a χ
  let e := error U v
  let B := spread d C / √n
  have hb : 0 ≤ B := by unfold B spread; positivity
  have hlin (i : Fin d) (R : Finset (Fin d)) (hr : R ⊆ univ.erase i) :
      ‖moment w univ (fun x => monomial v x * row e i x * factors e R x)‖ ≤
        d*B + d*B := by
    let f := fun x => monomial v x * row e i x
    have hu (T : Finset (Fin d)) (ht : T ⊆ univ.erase i) :
        ‖moment w univ (fun x => f x * factors e T x) - moment w univ f‖ ≤ d*B :=
      signed_sum _ _ _ _ _ hb (fun j hj Q _ => pair_decay h hc (mem_erase.mp (ht hj)).1.symm Q)
    have hz := hu _ (Subset.refl _)
    change ‖moment w univ (fun x => monomial v x * row e i x * factors e (univ.erase i) x) -
      moment w univ f‖ ≤ d*B at hz
    rw [show moment w univ (fun x => monomial v x * row e i x * factors e (univ.erase i) x) =
      0 from cancellation h i,zero_sub,norm_neg] at hz
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (hu R hr) hz)
  have he := signed_sum w univ (monomial v) e univ (by positivity : 0 ≤ d*B+d*B)
    (fun i _ R hr => hlin i R hr)
  unfold e v at he
  rw [h.complete,moment_drift,toss_total (by have := h.degree; omega) h.peak.size h.valid,
    Complex.ofReal_natCast,← sub_sub] at he
  rw [mul_sub,mul_one]
  exact he.trans_eq (by unfold B globalConstant; ring)

theorem projected_bound (h : Input w U (phase a χ) C) (hc : cost w a ≤ C) :
    ‖main U (phase a χ) (level w U) - 1‖ ≤ (globalConstant d C + 2*C) / n := by
  have hp := h.peak.size
  have hd : 2 ≤ d := by have := h.degree; omega
  have hg := projected_average h hc
  have hf := (moment_bound h.valid univ _).trans (drift_l1 h.valid a χ univ)
  rw [← cost_sum hd hp] at hf
  have hu := (norm_le_norm_sub_add _ _).trans (add_le_add hg hf)
  rw [norm_mul,Complex.norm_natCast,mul_comm (n:ℝ)] at hu
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  have h1 : (1:ℝ) ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from hp))
  have h2 : 0 ≤ globalConstant d C := by unfold globalConstant spread; positivity
  linarith [div_le_self h2 h1]

end Local

end

end ArrayPermanents.Extrema
