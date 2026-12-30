module

public import PositivePermanents.Bounded.Average
public import ArrayPermanents.Extrema.Pool

@[expose] public section

/-! A stationary level containing all the rounded products. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema

namespace Bounded

variable {d n Q : ℕ} {w : Weights d n} {A S : Finset (Point d n)} {F K M t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}
  {p : AddChar G ℂ → Point d n}

def extent (d : ℕ) (F K : ℝ) : ℝ := 34 * budget d F K

def allowance (d : ℕ) (F K : ℝ) : ℝ :=
  1 + readingBound d (20000 * budget d F K)

theorem sizes (d : ℕ) (hF : 1 ≤ F) (hK : 0 < K) :
    K ≤ extent d F K ∧ 1 ≤ allowance d F K := by
  have hf : 0 ≤ F := by linarith
  have hb := budget_lower d hf hK.le
  have ha : 0 < budget d F K := by linarith
  exact ⟨by unfold extent; linarith,le_add_of_nonneg_right (by unfold readingBound; positivity)⟩

theorem has_origin (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (hA : Family w F A) (hK : 0 < K) : (1 : Point d n) ∈ keep w A K := by
  refine mem_filter.mpr ⟨hA.center,?_⟩
  have he : eval w 1 = 1 := by simp [eval,← Complex.ofReal_sum,hw.total hd hn]
  simp only [level,he,norm_one,sub_self,mul_zero]
  exact hK.le

theorem catalogue (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (hA : Family w F A)
    (hK : 0 < K) (hn' : 2000000 * budget d F K < n)
    (he : keep w A (extent d F K) = keep w A K) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Labels d n G)
      (p : AddChar G ℂ → Point d n),
      Reading w A (keep w A K) (allowance d F K) a p ∧ univ.image p = keep w A K := by
  have hg := card_pos.mpr ⟨_,has_origin (by omega) hn hw hA hK⟩
  have hp := pool_of_many (by omega) hn hw hA hK hn' (by rw [← extent,he]; omega)
  have hM : 0 < 20000 * budget d F K := by linarith [hp.pos]
  obtain ⟨H,_,_,p,s,hcat⟩ := hp.catalogue
  obtain ⟨G,_,_,a,q,hq⟩ := read_labels (by omega) hn hw hA.bound hM hcat
  have hl : readingBound d (20000 * budget d F K) ≤ allowance d F K :=
    le_add_of_nonneg_left zero_le_one
  have hh (χ) : q χ ∈ keep w A K := by rw [← he]; exact hq.mem χ
  refine ⟨G,inferInstance,inferInstance,a,q,
    ⟨hq.inj,fun χ => (mem_filter.mp (hh χ)).1,hq.covers,hq.bad.trans hl,
      fun χ => (hq.near χ).mono hl⟩,Subset.antisymm (image_subset_iff.mpr fun χ _ => hh χ) ?_⟩
  intro u hu
  obtain ⟨χ,hχ⟩ := hq.covers u hu
  exact mem_image.mpr ⟨χ,mem_univ _,hχ⟩

end Bounded

end

end PositivePermanents
