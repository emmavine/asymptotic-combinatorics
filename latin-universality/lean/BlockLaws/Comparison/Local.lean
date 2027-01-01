module

public import BlockLaws.Comparison.Outcome

@[expose] public section

namespace BlockLaws.Comparison

noncomputable section

variable {n D i j k : ℕ} {A A' : Array3 n D} {l : Mark D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k} {ε T : ℝ}

theorem V_eq (h : gram A = gram A') (s : Sizes i) (t : Sizes j) (u : Sizes k) :
    V A s t u = V A' s t u := by
  simp only [V,covariance,pairCov,h]

theorem radius_eq (h : gram A = gram A') (l : Mark D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (x : Block D i j k → ℤ) :
    radiusSq A l s t u x = radiusSq A' l s t u x := by
  simp only [radiusSq,V_eq h]

theorem reference_eq (h : gram A = gram A') (l : Mark D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (x : Block D i j k → ℤ) :
    reference A l s t u x = reference A' l s t u x := by
  rw [reference,reference,radius_eq h,V_eq h]

theorem reference_nonneg (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (x : Block D i j k → ℤ) : 0 ≤ reference A l s t u x := by
  unfold reference
  positivity

def Estimate (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (ε T : ℝ) : Prop :=
  (∀ x, radiusSq A l s t u x ≤ (scale n ^ 7)^2 →
    |point A s t u x - reference A l s t u x| ≤ ε * reference A l s t u x) ∧
  draw n s t u (fun X Y Z => (scale n ^ 7)^2 < radiusSq A l s t u (free A X Y Z)) ≤ T

theorem finite_comparison (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (hA : Lines A l) (hA' : Lines A' l) (hg : gram A = gram A')
    (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (h : Estimate A l s t u ε T) (h' : Estimate A' l s t u ε T) :
    SameLawBound A A' s t u (4*ε + 2*T) := by
  intro E
  rw [law_eq hA,law_eq hA']
  let B := fun x => radiusSq A l s t u x ≤ (scale n ^ 7)^2
  apply event_difference (likelihood_law hn hs ht hu) B
    (fun x => E (rebuild l s t u x)) (by positivity)
  · intro x hx
    have hu' := h'.1 x ((radius_eq hg l s t u x).symm.le.trans hx)
    rw [← reference_eq hg] at hu'
    rw [← point_eq,← point_eq]
    exact central_bound (reference_nonneg A l s t u x) hε he (h.1 x hx) hu'
  · unfold B
    rw [tail_eq]
    exact h.2
  · unfold B
    simp only [radius_eq hg]
    rw [tail_eq]
    exact h'.2

end
end BlockLaws.Comparison
