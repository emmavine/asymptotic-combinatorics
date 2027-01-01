module

public import BlockLaws.Comparison.Margins
public import BlockLaws.Comparison.Fibres

@[expose] public section

namespace BlockLaws.Comparison
open Finset

noncomputable section

abbrev Outcome (n i j k : ℕ) := Paint n i × Paint n j × Paint n k

variable {n D i j k : ℕ} {A : Array3 n D} {l : Mark D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k}

def likelihood (n : ℕ) (s : Sizes i) (t : Sizes j) (u : Sizes k) (w : Outcome n i j k) : ℝ :=
  uniform n s w.1 * (uniform n t w.2.1 * uniform n u w.2.2)

def observe (A : Array3 n D) (w : Outcome n i j k) : Block D i j k → ℤ :=
  free A w.1 w.2.1 w.2.2

theorem likelihood_law (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u) :
    IsLaw (likelihood n s t u) := by
  have h₁ := Model.uniform_law hs hn
  have h₂ := Model.uniform_law ht hn
  have h₃ := Model.uniform_law hu hn
  refine ⟨fun w => mul_nonneg (h₁.1 w.1) (mul_nonneg (h₂.1 _) (h₃.1 _)),?_⟩
  simp only [Outcome,Fintype.sum_prod_type,likelihood,← mul_sum,h₁.2,h₂.2,h₃.2,mul_one]

theorem draw_eq (n : ℕ) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : Paint n i → Paint n j → Paint n k → Prop) :
    draw n s t u E = mass (likelihood n s t u) (fun w => E w.1 w.2.1 w.2.2) := by
  classical
  simp only [draw,avg,mass,Outcome,Fintype.sum_prod_type,likelihood,mul_sum,mul_ite,mul_zero]

theorem point_eq (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) :
    point A s t u x = fibre (likelihood n s t u) (observe A) x :=
  draw_eq n s t u _

theorem rebuild_support (hA : Lines A l) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (w : Outcome n i j k) (hw : likelihood n s t u w ≠ 0) :
    rebuild l s t u (observe A w) = table A w.1 w.2.1 w.2.2 := by
  have hx : Fits s w.1 := by
    by_contra h
    exact hw (by simp [likelihood,Model.mask_uniform s _ h])
  have hy : Fits t w.2.1 := by
    by_contra h
    exact hw (by simp [likelihood,Model.mask_uniform t _ h])
  have hz : Fits u w.2.2 := by
    by_contra h
    exact hw (by simp [likelihood,Model.mask_uniform u _ h])
  exact rebuild_exact hA hx hy hz

theorem law_eq (hA : Lines A l) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop) :
    law A s t u E = mass (likelihood n s t u)
      (fun w => E (rebuild l s t u (observe A w))) := by
  classical
  unfold law
  rw [draw_eq]
  unfold mass
  apply sum_congr rfl
  intro w _
  by_cases hw : likelihood n s t u w = 0
  · simp [hw]
  · simp only [rebuild_support hA s t u w hw]

theorem tail_eq (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (r : ℝ) :
    mass (likelihood n s t u) (fun w => ¬ radiusSq A l s t u (observe A w) ≤ r) =
    draw n s t u (fun X Y Z => r < radiusSq A l s t u (free A X Y Z)) := by
  rw [draw_eq]
  simp only [observe,not_le]

end
end BlockLaws.Comparison
