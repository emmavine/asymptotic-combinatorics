module

public import PerfectCovers.Statement
public import NearTransversals.SingleGeometry
public import NearTransversals.FrameBounds

@[expose] public section

/-! From uniqueness and the refined packing inequality to a complete transversal. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox NearTransversals.Geometry

namespace Directions

variable {n : ℕ} {u z q : Point n} {ε : ℝ} {w : Array3 n}

def Unique (w : Array3 n) (ε : ℝ) : Prop :=
  ∀ u z, Peak w ε u → Peak w ε z → (¬ Apart ε u z ↔ Equivalent u z)

def Packing (w : Array3 n) (ε : ℝ) : Prop :=
  ∀ A : Finset (Point n), (∀ u ∈ A, Peak w ε u) →
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v → Apart ε u v) →
    (A.card : ℝ) ≤ (1+16*ε)*n

variable {P : Point n → Prop} {A : Finset (Point n)}

theorem reps_of_maximal (hw : Polystochastic w) (hn : 0 < n)
    (he : 0 ≤ ε) (hs : ε ≤ 1/100) (hc : P (center n))
    (h : Net w ε P A) (hm : ∀ B, Net w ε P B → B.card ≤ A.card)
    (hu : Unique w ε) : Representatives w ε P (insert (center n) A) where
  good v hv := by
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨peak_center hw hn he,hc⟩
    exact ⟨(h.good v hv).1,(h.good v hv).2.1⟩
  distinct v hv z hz hvz := by
    rcases mem_insert.mp hv with rfl | hv <;> rcases mem_insert.mp hz with rfl | hz
    · rfl
    · exact False.elim (((hu _ _ (peak_center hw hn he) (h.good z hz).1).mpr hvz)
        (h.good z hz).2.2)
    · exact False.elim (((hu _ _ (h.good v hv).1 (peak_center hw hn he)).mpr hvz)
        (h.good v hv).2.2.flip)
    by_contra hne
    exact ((hu _ _ (h.good v hv).1 (h.good z hz).1).mpr hvz) (h.apart v hv z hz hne)
  complete z hz hp := by
    obtain ⟨v,hv,hd⟩ := h.witness hm hz hp hs
    have hv' : Peak w ε v := hv.elim (fun h => h.symm ▸ peak_center hw hn he)
      (fun hh => (h.good _ hh).1)
    exact ⟨v,mem_insert.mpr hv,(hu _ _ hv' hz).mp hd⟩

theorem facts_of_estimates (hw : Polystochastic w) (hn : 0 < n) (he : 0 ≤ ε)
    (hs : ε ≤ 1/10000) (hc : P (center n))
    (ha : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ε → Approximation w ξ P)
    (hu : Unique w ε) (hb : Packing w ε) :
    SeparationFacts w ε P := by
  have ht : ε ≤ 1/100 := by linarith
  obtain ⟨A,hA,hM⟩ := maximal_net P hw hn ht
  refine ⟨⟨_,reps_of_maximal hw hn he ht hc hA hM hu⟩,?_,?_,?_,?_⟩
  · intro B hB
    refine hb B (fun v hv => (hB.good v hv).1) ?_
    intro v hv z hz hne
    by_contra h
    exact hne (hB.distinct v hv z hz ((hu _ _ (hB.good v hv).1 (hB.good z hz).1).mp h))
  · intro v hv _ z hz _ hne
    by_contra h
    exact hne ((hu _ _ hv hz).mp h)
  · intro v hv _
    have hf := hv.2.frame hn
    refine ⟨?_,?_,?_⟩
    · intro hne
      apply hv.zero_means hw hn ht
      by_contra h
      exact hne ((hu _ _ (peak_center hw hn he) hv).mp h)
    · intro c
      rw [le_div_iff₀ hv.2.2.1,mul_comm]
      exact hf.coordinate hw c
    · exact hf.defect_sum hw (by linarith [hv.1.2])
  · intro ξ hξ hξ' z hp hz
    obtain ⟨v,hv,hv',hd⟩ := ha ξ hξ hξ' z hp hz
    exact ⟨v,hv,⟨⟨hv'.1.1,by linarith [hv'.1.2]⟩,hv'.2⟩,hd⟩

theorem fine_of_estimates
    (h : ∀ n : ℕ, 0 < n → ∀ w : Array3 n, Polystochastic w →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/10000 → Unique w ε ∧ Packing w ε) :
    FineSeparation := by
  refine ⟨1/10000,by norm_num,?_⟩
  intro ε he hs n hn
  constructor
  · intro w hw
    obtain ⟨hu,hb⟩ := h n hn w hw ε he hs
    exact facts_of_estimates hw hn he.le hs (P := AllBlocks) trivial
      (fun _ hx hxe => full_approximation hw hn hx (hxe.trans hs)) hu hb
  · intro w hw hc
    obtain ⟨hu,hb⟩ := h n hn w hw ε he hs
    exact facts_of_estimates hw hn he.le hs (OneBlock.uniform_center n)
      (fun _ hx hxe => OneBlock.uniform_approximation hw hc hn hx (hxe.trans hs)) hu hb

end Directions

end

end PerfectCovers
