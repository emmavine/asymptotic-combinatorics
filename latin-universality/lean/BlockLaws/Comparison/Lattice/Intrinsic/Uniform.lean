module

public import BlockLaws.Comparison.Lattice.Intrinsic.Combination

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic

noncomputable section

variable {n D Λ : ℕ} {A : Array3 n D} {δ L K : ℝ}

theorem widen_bounded (h : Bounded A K) (hk : K ≤ L) : Bounded A L :=
  ⟨fun y z => (h.1 y z).trans hk,fun x z => (h.2.1 x z).trans hk,
    fun x y => (h.2.2 x y).trans hk⟩

theorem widen_generates (h : Generates A K δ) (hk : K ≤ L) : Generates A L δ := by
  intro d
  obtain ⟨m,v,c,hv,hl,hc⟩ := h d
  exact ⟨m,v,c,hv,hl.trans hk,hc⟩

/-- All base changes are bounded before the order and array are chosen. -/
theorem uniform_presentation (D Λ : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {n : ℕ} {δ : ℝ} (A : Array3 n D) (l : Mark D),
      0 < n → 0 < δ → Bounded A Λ → Lines A l → FullRank A δ →
      ∃ F : Family D Λ, F.group = lattice A δ ∧ Presented A l F.frame L δ := by
  obtain ⟨K,hK,hdec⟩ := decode_bound D Λ
  obtain ⟨R,hR,hcomb⟩ := combination_bound D Λ
  refine ⟨max R (K*Λ),le_max_of_le_left hR,?_⟩
  intro n δ A l hn hδ ha hl hg
  let F := familyOf hn hδ ha hg
  have hh : ∀ x y z, A x y z ∈ F.group := hg.2
  obtain ⟨he,hL⟩ := decoded_lines hn F.realizes hh hl
  have hB := decoded_bounded hK F (hdec F) ha
  have hG := decoded_generates hh (show F.val = frequent A δ from rfl) (hcomb F)
  exact ⟨F,rfl,decoded F.frame A,decode F.frame l,(F.realizes.array hh).symm,he.symm,
    widen_bounded hB (le_max_right _ _),hL,widen_generates hG (le_max_left _ _)⟩

end
end BlockLaws.Comparison.Lattice.Intrinsic
