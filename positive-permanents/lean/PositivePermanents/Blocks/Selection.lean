module

public import PositivePermanents.Blocks.Separation
public import PositivePermanents.Blocks.Trials

@[expose] public section

/-! From independent trial blocks back to exceptional letters and ordinary cells. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]
  {d n Q L : ℕ} {a : Labels d n G} {w : Weights d n} {E F : Finset (Coord d n)}
  {α τ : ℝ} {S : Finset G}

def residualCost (w : Weights d n) (a : Labels d n G) (F : Finset (Coord d n)) : ℝ :=
  ∑ x ∈ ordinary F, toss w x * outside a x

/-- Only the retained letter choices will be needed from the independent experiment. -/
structure Selection (w : Weights d n) (a : Labels d n G) (F : Finset (Coord d n))
    (S : Finset G) (Q L : ℕ) (τ : ℝ) : Prop where
  size : F.card ≤ L
  small : residualCost w a F ≤ 3*(Q:ℝ)*(Q*τ)
  capacity : 2 + (∑ v ∈ F, flex (choices (letter w a v) τ)) ≤ 2*Fintype.card G
  realize : ∀ z : Coord d n → G, (∀ v ∈ F, z v ∈ choices (letter w a v) τ) →
    ∑ v ∈ F, z v ∈ S

theorem residual_cover (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (E F : Finset (Coord d n)) :
    residualCost w a F ≤ ∑ j ∈ indices E \ F.disjSum (∅ : Finset (Cell d n)),
      risk (trial w a j) := by
  have he : indices E \ F.disjSum (∅ : Finset (Cell d n)) =
      (E \ F).disjSum (ordinary E) := by
    ext x; cases x <;> simp [indices]
  rw [he,sum_disjSum]
  simp only [risk_letter hd hn hw,risk_cell hd hn hw]
  let f (x : Cell d n) := toss w x * outside a x
  have hf (x : Cell d n) : 0 ≤ f x := mul_nonneg (toss_nonneg hw x) (outside_nonneg _ _)
  have hc : ∀ x ∈ ordinary F \ ordinary E, ∃ v ∈ E \ F, x ∈ star v := by
    intro x hx
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    obtain ⟨v,hv',hp⟩ := outside_star hv
    exact ⟨v,mem_sdiff.mpr ⟨hv',fun ht => (mem_ordinary _ _).mp hu v ht hp⟩,hp⟩
  have hs : ordinary F ⊆ (ordinary F \ ordinary E) ∪ ordinary E := by
    intro x hx
    by_cases h : x ∈ ordinary E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  refine (sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun x _ _ => hf x)).trans ?_
  rw [sum_union sdiff_disjoint]
  exact add_le_add (union_bound f hf _ _ _ hc) le_rfl

theorem prominent_letters (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (E : Finset (Coord d n)) (ht : 1/(n:ℝ) ≤ Q*τ) :
    ∃ F : Finset (Coord d n), prominent (trial w a) (indices E) Q τ =
      F.disjSum (∅ : Finset (Cell d n)) := by
  refine ⟨E.filter (fun v => Q*τ < rate w a v),?_⟩
  ext j
  cases j with
  | inl v => simp [indices,risk_letter hd hn hw]
  | inr x =>
    have hu : risk (trial w a (.inr x)) ≤ Q*τ := by
      rw [risk_cell hd hn hw]
      refine le_trans ?_ ((toss_le hd (by omega) hw x).trans ht)
      exact mul_le_of_le_one_right (toss_nonneg hw _) (by unfold outside; split <;> norm_num)
    simp [not_lt.mpr hu]

theorem select_letters (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (hg : Fintype.card G ≤ Q) (hc : Cut Q L α τ)
    (hQ : Q ≤ L) (hm : 2*((d+1:ℝ)*cost w a) + Q ≤ (L:ℝ))
    (ht : 1/(n:ℝ) ≤ τ) (hs : Gap L α τ (totalLaw w a E) S) :
    ∃ F, Selection w a F S Q L τ := by
  have h : Experiment (trial w a) (indices E) S Q L α τ :=
    ⟨trial_sample hd hn hw _,hg,hc,hs⟩
  let K := prominent (trial w a) (indices E) Q τ
  have hk : K.card ≤ L := h.bounded (by linarith only [hm,total_risk hd hn hw a E])
  have hs' : K ⊆ indices E := prominent_subset
  have hcap := h.capacity hs' hk
  have hr := h.residual hQ
  have hz := h.realize hs' hk (hr.le.trans hc.sparse)
  obtain ⟨F,he⟩ := prominent_letters hd hn hw a E (ht.trans hc.tiny)
  refine ⟨F,?_,?_,?_,?_⟩
  · simpa only [K,he,card_disjSum,card_empty,add_zero] using hk
  · have heq : (fun a b : Trial d n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Trial d n)) := Subsingleton.elim _ _
    rw [he,heq] at hr
    exact (residual_cover hd hn hw a E F).trans hr.le
  · simpa only [K,he,sum_disjSum,sum_empty,add_zero,trial] using hcap
  intro z h'
  let u : Trial d n → G := Sum.elim z (fun _ => 0)
  have hu : ∀ j ∈ K, u j ∈ choices (trial w a j) τ := by
    unfold K
    rw [he]
    rintro (v|x) hj
    · exact h' v (inl_mem_disjSum.mp hj)
    exact False.elim (notMem_empty _ (inr_mem_disjSum.mp hj))
  simpa only [K,he,sum_disjSum,sum_empty,add_zero,u,Sum.elim_inl] using hz u hu

end

end PositivePermanents.Blocks
