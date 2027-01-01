module

public import BlockLaws.Comparison.Lattice.Frame

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset

noncomputable section

variable {n D i j k : ℕ} {A B : Array3 n D} {l : Mark D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k} {S : Finset (Output D i j k)}

/-- Both finite supports together contain every output of either sampling map. -/
def pool (A B : Array3 n D) (i j k : ℕ) := support A i j k ∪ support B i j k

def weight (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (S : Finset (Output D i j k)) : ℝ := ∑ x ∈ S, point A s t u x

theorem weight_eq (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (S : Finset (Output D i j k)) :
    weight A s t u S = mass (likelihood n s t u) (fun w => observe A w ∈ S) := by
  simp only [weight,point_eq,fibre_sum]

theorem weight_nonneg (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (A : Array3 n D) (S : Finset (Output D i j k)) :
    0 ≤ weight A s t u S := by
  rw [weight_eq]
  exact mass_nonneg (likelihood_law hn hs ht hu) _

theorem weight_le_one (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (A : Array3 n D) (S : Finset (Output D i j k)) :
    weight A s t u S ≤ 1 := by
  rw [weight_eq]
  exact mass_one (likelihood_law hn hs ht hu) _

theorem weight_total (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (h : support A i j k ⊆ S) : weight A s t u S = 1 := by
  have hh (w : Outcome n i j k) : observe A w ∈ S := h (mem_image_of_mem _ (mem_univ w))
  rw [weight_eq]
  simp only [mass,hh,if_true]
  exact (likelihood_law hn hs ht hu).2

theorem weight_event (h : support A i j k ⊆ S) (hl : Lines A l)
    (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop) [DecidablePred (fun x => E (rebuild l s t u x))] :
    weight A s t u (S.filter (fun x => E (rebuild l s t u x))) = law A s t u E := by
  rw [law_eq hl]
  simp only [weight,point_eq]
  exact fibre_event _ _ S (fun w => h (mem_image_of_mem _ (mem_univ w))) _

theorem mass_compl {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) (E : Ω → Prop) :
    mass p E + mass p (fun w => ¬ E w) = 1 := by
  unfold mass
  rw [← sum_add_distrib,← hp.2]
  apply sum_congr rfl
  intro w _
  by_cases hw : E w <;> simp [hw]

theorem weight_cover (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    {r τ : ℝ} (htail : draw n s t u (fun X Y Z => r < radiusSq A l s t u (free A X Y Z)) ≤ τ)
    (hS : ∀ x ∈ support A i j k, radiusSq A l s t u x ≤ r → x ∈ S) :
    1-τ ≤ weight A s t u S := by
  have hp := likelihood_law hn hs ht hu
  rw [weight_eq,← mass_compl hp (fun w => observe A w ∈ S)]
  apply sub_le_iff_le_add.mpr
  apply add_le_add le_rfl
  rw [← tail_eq] at htail
  apply le_trans _ htail
  exact mass_mono hp fun w hw hr => hw (hS _ (mem_image_of_mem _ (mem_univ w)) hr)

theorem weight_tail (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    {r τ : ℝ} (htail : draw n s t u (fun X Y Z => r < radiusSq A l s t u (free A X Y Z)) ≤ τ)
    (hS : ∀ x ∈ S, r < radiusSq A l s t u x) : weight A s t u S ≤ τ := by
  rw [weight_eq]
  rw [← tail_eq] at htail
  apply le_trans _ htail
  exact mass_mono (likelihood_law hn hs ht hu) fun _ hw => not_le.mpr (hS _ hw)

end
end BlockLaws.Comparison.Lattice
