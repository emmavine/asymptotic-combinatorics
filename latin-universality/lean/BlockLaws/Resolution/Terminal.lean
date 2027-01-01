module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Estimates
public import BlockLaws.Resolution.Division
public import BlockLaws.Support.Conclusion

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

def boxCost (D i j k n : ℕ) (L : ℝ) :=
  (2 * L * (n:ℝ)^2 + 1)^Fintype.card (Block D i j k)

def tailTerm (n : ℕ) (ρ : ℝ) := 2 * Real.exp (-((ρ * cut n)^2) / 2) + bad n

structure Fees (D i j k n : ℕ) (L K C T c ρ : ℝ) : Prop where
  full : debit (Coord D i j k) n K C T c + unitErr n ≤ allowance n K C T
  margin : debit (Fin k) n K C T c ≤ allowance n K C T
  restoring : bad n * (Real.exp (cut n ^ 2 / 2) * cost (Coord D i j k) (entry n K)) ≤
    unitErr n
  far : boxCost D i j k n L * (price n k * tailTerm n ρ) ≤
    3 * Real.exp (-(ρ ^ 2 / 4 * scale n ^ 14))

theorem bad_nonneg (n : ℕ) : 0 ≤ bad n := (Real.exp_pos _).le

theorem allowance_pos (h : Widths n K C T) : 0 < allowance n K C T := by
  have hh := scale_pos h.hn
  have hK := h.hk
  have hT := h.ht
  have hC := h.hc
  unfold allowance factor
  positivity

namespace Setup

variable (h : Setup A l s t u K C T)
include h

theorem restore_fee {x : Block D i j k → ℤ}
    (hx : radiusSq A l s t u x ≤ cut n ^ 2)
    (hf : Fees D i j k n L K C T c ρ) :
    bad n ≤ unitErr n * density A l s t u x := by
  have hX := h.dpos x
  rw [← div_le_iff₀ hX,div_eq_mul_inv]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (bad_nonneg n)) hf.restoring
  rw [density, mainTerm, mul_inv, ← Real.exp_neg, neg_div, neg_neg]
  refine mul_le_mul ?_ ?_ (inv_nonneg.mpr (Tilt.base_pos h.matrix.joint_pos).le)
    (Real.exp_pos _).le
  · rw [Real.exp_le_exp,both,(h.identities x).raw_q]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  · exact Tilt.base_inv_le h.matrix.joint_pos h.widths.large_entry h.matrix.joint_entry

theorem central_point (hc : c ≤ 1 / 128) (ho : Suppression A s t C c)
    (hf : Fees D i j k n L K C T c ρ)
    (x : Block D i j k → ℤ) (hx : radiusSq A l s t u x ≤ cut n ^ 2) :
    0 < point A s t u x ∧
    |point A s t u x - reference A l s t u x| ≤
      4 * allowance n K C T * reference A l s t u x := by
  rw [← h.density_ratio]
  apply relative_quotient (h.dpos x) h.mpos (allowance_pos h.widths).le h.widths.full_bound
  · have hh := restore h.widths.hn h.hs h.ht h.hu A x (cut n) C
    have hh' : |marginProb n u * point A s t u x - portion A s t u x C| ≤
        unitErr n * density A l s t u x := by
      rw [portion,abs_of_nonneg hh.1]
      exact hh.2.trans (h.loss.trans (h.restore_fee hx hf))
    refine le_trans (abs_sub_le _ (portion A s t u x C) _) ?_
    apply le_trans (add_le_add hh' (h.joint_estimate hc ho hx))
    rw [← add_mul,add_comm]
    exact mul_le_mul_of_nonneg_right hf.full (h.dpos x).le
  · exact (h.single_estimate hc).trans (mul_le_mul_of_nonneg_right hf.margin h.mpos.le)

theorem tail (hL : 1 ≤ L) (hb : Bounded A L) (hρ : 0 < ρ) (hr : ρ ≤ 1)
    (hf : Fees D i j k n L K C T c ρ) :
    draw n s t u (fun X Y Z => (ρ * cut n)^2 <
      radiusSq A l s t u (free A X Y Z)) ≤
        3 * Real.exp (-(ρ ^ 2 / 4 * scale n ^ 14)) := by
  have hn := h.widths.hn
  have hb' : 0 ≤ price n k * tailTerm n ρ :=
    mul_nonneg (price_pos _ _).le (add_nonneg (by positivity) (bad_nonneg n))
  refine le_trans (Support.tail_le hn h.hs h.ht h.hu hL hb hb' ?_) hf.far
  intro x hx
  have hu := restore hn h.hs h.ht h.hu A x (cut n) C
  have hv : marginProb n u * point A s t u x ≤ tailTerm n ρ := by
    have he := hu.2.trans h.loss
    have hd := h.remote hρ hr hx
    unfold portion at hd
    unfold tailTerm
    linarith
  have hn' : 0 ≤ marginProb n u * point A s t u x := by
    have hp : 0 ≤ combined A s t u x (cut n) C :=
      sum_nonneg fun p _ => mul_nonneg (h.full_central.nonneg p)
        (mass_unit (h.hu.law hn).samples _).1
    exact hp.trans (sub_nonneg.mp hu.1)
  have hpos : 0 ≤ point A s t u x :=
    nonneg_of_mul_nonneg_right hn' (profile_pos h.hu hn)
  calc
    _ ≤ price n k * marginProb n u * point A s t u x :=
      le_mul_of_one_le_left hpos (profile_lower h.hu hn)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hv (price_pos _ _).le

end Setup

end
end BlockLaws.Resolution
