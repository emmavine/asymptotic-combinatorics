module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

namespace Setup

variable (h : Setup A l s t u K C T)
include h

theorem joint_window (p : Pairing n i j) (hp : screened A s t C p ≠ 0) :
    Window (both A s t u) (prob n u) (reader A s t u p) (cut n) (small n K C) := by
  obtain ⟨hx,_,hg⟩ := has_held hp
  have B := h.widths
  have hr := h.hu.law B.hn
  refine ⟨obs_centred _ hr,fun x => ?_,fun x hx' z d => ?_⟩
  · have hh := h.matrix.compare B.hH B.hc p.1 p.2 hg
      (sum_slice B.hn h.lines hx _ p.2) x
    exact hh.trans (mul_le_mul_of_nonneg_right B.perturb (h.matrix.joint_pos.posSemidef.dotProduct_mulVec_nonneg x))
  · exact (Tilt.observation_bound B.hn B.hh B.hk h.matrix hr B.hH B.hc hg x hx' z d).trans
      B.score

theorem single_window (p : Unit) :
    Window (axis n u) (prob n u) (oneReader n u p) (cut n) (small n K C) := by
  have B := h.widths
  have hr := h.hu.law B.hn
  refine ⟨margin_centred _ hr,fun x => ?_,fun x hx z d => ?_⟩
  · rw [oneReader,h.matrix.single_ss,axis,sub_self,abs_zero]
    exact mul_nonneg B.error (h.matrix.scaled_margin_pos.posSemidef.dotProduct_mulVec_nonneg x)
  · exact (Tilt.margin_bound B.hh B.hk h.matrix hr B.hH x hx z d).trans B.single

theorem full_central :
    Central (both A s t u) (prob n u) (screened A s t C) (reader A s t u)
      (cut n) (small n K C) T (bad n) := by
  have B := h.widths
  exact ⟨h.matrix.joint_pos,h.hu.law B.hn,fun a => (held_le B.hn h.hs h.ht a).1,
    held_sum B.hn h.hs h.ht,h.loss,B.hH,B.error,B.tiny,B.ht,B.local_bound,
    Tilt.joint_cube h.matrix B.hH B.block B.margin,h.expand,h.joint_window⟩

theorem single_central :
    Central (axis n u) (prob n u) oneProb (oneReader n u)
      (cut n) (small n K C) T (bad n) := by
  have B := h.widths
  exact ⟨h.matrix.scaled_margin_pos,h.hu.law B.hn,fun _ => zero_le_one,
    by simp [oneProb],by simpa [oneProb,bad] using (Real.exp_pos (-(4 * cut n ^ 2))).le,
    B.hH,B.error,B.tiny,B.ht,B.local_bound,Tilt.margin_cube h.matrix B.hH B.margin,
    h.expand,fun p _ => h.single_window p⟩

end Setup

end
end BlockLaws.Resolution
