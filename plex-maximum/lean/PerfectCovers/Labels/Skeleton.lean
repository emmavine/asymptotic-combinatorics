module

public import PerfectCovers.Labels.Statement

@[expose] public section

/-! Reindexing the decoded phases by the dual of the label group. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Labelling

variable {n : ℕ} {L : Square n} {A : Finset (Point n)} {M K d ε : ℝ}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

def ReadLabels : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Square n), IsLatin L →
    ∀ K M : ℝ, 0 < M → ∀ (A : Finset (Point n)) (H : Type) [AddCommGroup H] [Fintype H]
      (p s : H → Point n), Catalogue L K M A p s →
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Coord n → G)
        (q : AddChar G ℂ → Point n), Function.Injective q ∧ (∀ χ, q χ ∈ A) ∧
        (∀ u ∈ Stability.keep L A K, ∃ χ, q χ = u) ∧
        ((badCells L a).card:ℝ) ≤ defectBudget M*n ∧
        ∀ χ, Rays (cost M) (scaled (q χ)) (frequency a χ)

theorem read_labels (dec : Decode) (shift : Shift) : ReadLabels := by
  intro m hm S hS k r hr T J hJ hF q s h
  have hh (i : Fin 3) : ∃ a : Fin m → AddChar J ℂ, ∀ g,
      Block (fun x => s g (i,x)) (fun x => a x g) (34*r) :=
    dec J m hm r hr (fun g x => s g (i,x))
      (fun g x => (h.good g).1 _) (fun g j => h.mul g j i)
  choose a ha using hh
  let G := AddChar J ℂ
  let e : AddChar G ℂ ≃+ J := AddChar.doubleDualEquiv.symm
  let b := fun v : Coord m => a v.1 v.2
  have ht (χ : AddChar G ℂ) : Rays (34*r) (s (e χ)) (frequency b χ) := by
    have he (v : Coord m) : frequency b χ v = b v (e χ) := by
      exact (congrArg (fun θ : AddChar G ℂ => θ (b v))
        (AddChar.doubleDualEquiv.apply_symm_apply χ)).symm
    intro i
    simp only [he]
    exact ha i (e χ)
  obtain ⟨c,hc,hc'⟩ := shift G m hm S hS r hr b (s ∘ e) (fun _ => h.good _) ht
  refine ⟨G,inferInstance,inferInstance,c,q ∘ e,h.distinct.comp e.injective,
    fun _ => h.mem _,?_,hc,?_⟩
  · intro u hu
    obtain ⟨g,hg⟩ := h.covers u hu
    exact ⟨e.symm g,by simp [hg]⟩
  · intro χ
    exact ((h.realizes (e χ)).trans (hc' χ)).mono (by unfold cost; linarith)

theorem sufficient (hd : Decode) (ht : Shift) (hc : Sizes)
    (hf : ReadLabels → Sizes → Reconstruction) : Reconstruction :=
  hf (read_labels hd ht) hc

end Labelling

end

end PerfectCovers
