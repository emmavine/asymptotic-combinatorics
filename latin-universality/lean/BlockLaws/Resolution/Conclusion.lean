module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Large
public import BlockLaws.Resolution.Trim
public import BlockLaws.Resolution.Fees
public import BlockLaws.Expansion.Conclusion
public import BlockLaws.Covariance.Conclusion
public import BlockLaws.Outer.Main

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

/-- A threshold uniform over all sizes and arrays. -/
theorem localLaw : LocalLaw := by
  intro D hD L δ ρ hL hδ hρ hr
  obtain ⟨K,hK,hm⟩ := Covariance.bounds D hD L δ hL hδ
  obtain ⟨C,hC,hf⟩ := uniform_concentration hL
  obtain ⟨T,hT,he⟩ := expand_parameters BlockLaws.Expansion.expansion
  obtain ⟨d,hd,N,hN,hupp⟩ := Outer.decay L δ C hL hδ hC
  let c := min d (1 / 128)
  let a := min (c / 4) (ρ ^ 2 / 16)
  have hc : 0 < c := lt_min hd (by norm_num)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hc' : c ≤ 1 / 128 := min_le_right _ _
  have ha' : 4*a ≤ c := by linarith [show a ≤ c/4 from min_le_left _ _]
  have har : 16*a ≤ ρ^2 := by linarith [show a ≤ ρ^2/16 from min_le_right _ _]
  obtain ⟨N',_,hg⟩ := eventually_large D hL hK hC hT ha (by linarith)
  have hP : 3 ≤ 4 * factor K C T := by
    have : 0 ≤ T * K * C := by positivity
    unfold factor
    linarith
  refine ⟨4*factor K C T, ρ^2/4,by linarith,by positivity,max N N', hN.trans (le_max_left ..),?_⟩
  intro n hn i j k s t u hs ht hv A l hb hl hgen
  have B := hg n ((le_max_right ..).trans hn)
  have W := B.widths
  have M := hm n W.hn A (prob n s) (prob n t) (prob n u) (size n) W.hh hb hgen
    (hs.law W.hn) (ht.law W.hn) (hv.law W.hn) hs.2.2 ht.2.2 hv.2.2
  have R : Setup A l s t u K C T := ⟨W,hs,ht,hv,hl,M,B.trimmed hf hs ht hb,he⟩
  have O : Suppression A s t C c := shrink_suppression (show c ≤ d from min_le_left _ _)
    (fun v b => hupp n ((le_max_left ..).trans hn) A s t v b hb hgen hs ht)
  have F := B.fees hL ha' hρ hr har hs ht hv
  refine ⟨M.block_pos.det_pos,?_,(R.tail hL hb hρ hr F).trans
    (mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le)⟩
  intro x hx
  have H := R.central_point hc' O F x hx
  rw [allowance,← mul_div_assoc] at H
  exact H

end
end BlockLaws.Resolution
