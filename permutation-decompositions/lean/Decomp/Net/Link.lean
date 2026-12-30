module

public import Decomp.Extract.HostCycle

@[expose] public section

/-!
# Two matchings which form a single cycle

`link`: two sectors `Z₀, Z₁` between the same sets `P₁, P₂` of names contain thin perfect matchings `m₀, m₁` whose union is connected. This is
`thinCycle` with two blocks, `Z₀` and the transposed matrix of `Z₁`; the closing map exchanges the blocks, so there is no loop. The conclusion is
symmetric in `P₁, P₂`. With `Z₀ = Z₁` one gets a thin matching in one sector.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset Realization Realization.Slicing Decomp.Sector Decomp.Thin Decomp.Extract Relation

noncomputable section

variable {P₁ P₂ : Type}

/-- The names `p` and `q` are joined by one of the two matchings. -/
def Lnk (m₀ m₁ : P₁ ≃ P₂) (x y : P₁ ⊕ P₂) : Prop := ∃ p q, x = .inl p ∧ y = .inr q ∧ (m₀ p = q ∨ m₁ p = q)

/-- The matrix with the two blocks. -/
def twoBlocks (Z₀ Z₁ : P₁ → P₂ → ℝ) : P₁ ⊕ P₂ → P₂ ⊕ P₁ → ℝ
  | .inl p, .inl q => Z₀ p q
  | .inr q, .inr p => Z₁ p q
  | _, _ => 0

/-- The names of the left block. -/
def eL (A B : Type) : A ≃ {x : A ⊕ B // x.isLeft = true} where
  toFun p := ⟨.inl p, rfl⟩
  invFun x := match x with | ⟨.inl p, _⟩ => p
  left_inv _ := rfl
  right_inv := by rintro ⟨x | x, h⟩ <;> simp at h ⊢

/-- The names of the right block. -/
def eR (A B : Type) : B ≃ {x : A ⊕ B // x.isLeft = false} where
  toFun p := ⟨.inr p, rfl⟩
  invFun x := match x with | ⟨.inr p, _⟩ => p
  left_inv _ := rfl
  right_inv := by rintro ⟨x | x, h⟩ <;> simp at h ⊢

/-- **Two linked matchings.** -/
theorem link (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (P₁ P₂ : Type) [Fintype P₁] [Fintype P₂] [DecidableEq P₁] [DecidableEq P₂] (Z₀ Z₁ : P₁ → P₂ → ℝ), IsSector a B D F nn n Z₀ → IsSector a B D F nn n Z₁ →
      ∃ m₀ m₁ : P₁ ≃ P₂, (∀ p, Z₀ p (m₀ p) ≠ 0) ∧ (∀ p, Z₁ p (m₁ p) ≠ 0) ∧ (∀ f, En (ones (arcs m₀)) f ≤ C * En Z₀ f) ∧
        (∀ f, En (ones (arcs m₁)) f ≤ C * En Z₁ f) ∧ ∀ x y, EqvGen (Lnk m₀ m₁) x y := by
  obtain ⟨C, hC, h0⟩ := thinCycle a B D F 1 ha hB hD hF zero_le_one
  refine ⟨C, hC, fun nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  refine ⟨max n₁ 2, fun n hn P₁ P₂ _ _ _ _ Z₀ Z₁ h₀ h₁ => ?_⟩
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  obtain ⟨M, m1, m2, m3⟩ := h1 n ((le_max_left _ _).trans hn) (P₁ ⊕ P₂) (P₂ ⊕ P₁) Bool Sum.isLeft Sum.isLeft (twoBlocks Z₀ Z₁) (Equiv.sumComm P₂ P₁) Equiv.boolNot
    (by rw [Fintype.card_bool, Real.rpow_one]; exact r2)
    (by rintro (p | q) (q' | p') h <;> first | rfl | exact absurd rfl h)
    (fun s => by
      cases s
      · exact (sector_transpose h₁).reindex (eR P₁ P₂).symm (eR P₂ P₁).symm |> fun h => by
          convert h using 1
          funext x y
          obtain ⟨x, rfl⟩ := (eR P₁ P₂).surjective x
          obtain ⟨y, rfl⟩ := (eR P₂ P₁).surjective y
          rfl
      · exact h₀.reindex (eL P₁ P₂).symm (eL P₂ P₁).symm |> fun h => by
          convert h using 1
          funext x y
          obtain ⟨x, rfl⟩ := (eL P₁ P₂).surjective x
          obtain ⟨y, rfl⟩ := (eL P₂ P₁).surjective y
          rfl)
    (fun s t => by
      by_cases h : s = t
      · exact ⟨0, h⟩
      · refine ⟨1, ?_⟩
        revert h
        cases s <;> cases t <;> simp)
    (by rintro (q | p) <;> rfl)
    (by rintro (p | q) (q' | p') h <;> simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, ne_eq, reduceCtorEq, not_false_eq_true] <;> exact absurd rfl h)
  have l : ∀ p, ∃ q, M (.inl p) = .inl q := fun p => by
    have := m1 (.inl p)
    rcases h : M (.inl p) with q | q
    · exact ⟨q, rfl⟩
    · rw [h] at this; exact absurd rfl this
  have r : ∀ q, ∃ p, M (.inr q) = .inr p := fun q => by
    have := m1 (.inr q)
    rcases h : M (.inr q) with p | p
    · rw [h] at this; exact absurd rfl this
    · exact ⟨p, rfl⟩
  choose μ₀ hμ₀ using l
  choose μ₁ hμ₁ using r
  have b0 : Function.Bijective μ₀ := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p p' h => ?_, h₀.card_eq.symm⟩
    have : M (.inl p) = M (.inl p') := by rw [hμ₀, hμ₀, h]
    simpa using this
  have b1 : Function.Bijective μ₁ := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p p' h => ?_, h₁.card_eq⟩
    have : M (.inr p) = M (.inr p') := by rw [hμ₁, hμ₁, h]
    simpa using this
  let m₀ : P₁ ≃ P₂ := Equiv.ofBijective μ₀ b0
  let m₁ : P₁ ≃ P₂ := (Equiv.ofBijective μ₁ b1).symm
  have hm1 : ∀ p q, m₁ p = q ↔ μ₁ q = p := fun p q => by
    rw [Equiv.symm_apply_eq]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  refine ⟨m₀, m₁, fun p => ?_, fun p => ?_, fun f => ?_, fun f => ?_, fun x y => ?_⟩
  · have := m1 (.inl p)
    rwa [hμ₀] at this
  · have := m1 (.inr (m₁ p))
    rw [hμ₁, (hm1 p _).1 rfl] at this
    exact this
  · have h := m3 true (fun z => f (z.map (eL P₁ P₂).symm (eL P₂ P₁).symm))
    rw [← En_reindex _ (eL P₁ P₂) (eL P₂ P₁), ← En_reindex (blk Sum.isLeft Sum.isLeft (twoBlocks Z₀ Z₁) true) (eL P₁ P₂) (eL P₂ P₁)] at h
    simp only [Sum.map_map, Equiv.symm_comp_self, Sum.map_id_id, id] at h
    convert h using 3
    pick_goal 2
    · rfl
    rename_i p
    funext q
    change ones (arcs m₀) p q = ones (arcs M) (.inl p) (.inl q)
    have : arcs m₀ p q ↔ arcs M (.inl p) (.inl q) := by
      change μ₀ p = q ↔ M (.inl p) = .inl q
      rw [hμ₀]; simp
    by_cases c : arcs m₀ p q
    · rw [ones_of c, ones_of (this.1 c)]
    · rw [ones_not c, ones_not fun h => c (this.2 h)]
  · have h := m3 false (fun z => f ((z.map (eR P₁ P₂).symm (eR P₂ P₁).symm).swap))
    rw [← En_reindex _ (eR P₁ P₂) (eR P₂ P₁), ← En_reindex (blk Sum.isLeft Sum.isLeft (twoBlocks Z₀ Z₁) false) (eR P₁ P₂) (eR P₂ P₁)] at h
    simp only [Sum.map_map, Equiv.symm_comp_self, Sum.map_id_id, id] at h
    rw [← En_transpose, ← En_transpose] at h
    convert h using 3
    pick_goal 2
    · rfl
    rename_i p
    funext q
    change ones (arcs m₁) p q = ones (arcs M) (.inr q) (.inr p)
    have : arcs m₁ p q ↔ arcs M (.inr q) (.inr p) := by
      change m₁ p = q ↔ M (.inr q) = .inr p
      rw [hμ₁, hm1]; simp
    by_cases c : arcs m₁ p q
    · rw [ones_of c, ones_of (this.1 c)]
    · rw [ones_not c, ones_not fun h => c (this.2 h)]
  · -- the cycle
    have step : ∀ x, EqvGen (Lnk m₀ m₁) x ((M.trans (Equiv.sumComm P₂ P₁)) x) := by
      rintro (p | q)
      · refine .rel _ _ ⟨p, μ₀ p, rfl, ?_, .inl rfl⟩
        rw [Equiv.trans_apply, hμ₀]; rfl
      · refine .symm _ _ (.rel _ _ ⟨μ₁ q, q, ?_, rfl, .inr ((hm1 _ _).2 rfl)⟩)
        rw [Equiv.trans_apply, hμ₁]; rfl
    have pw : ∀ (k : ℕ) x, EqvGen (Lnk m₀ m₁) x (((M.trans (Equiv.sumComm P₂ P₁)) ^ k) x) := by
      intro k
      induction k with
      | zero => exact fun x => .refl _
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact .trans _ _ _ (ih x) (step _)
    obtain ⟨k, hk⟩ := (m2 x y).exists_nat_pow_eq
    rw [← hk]; exact pw k x

end

end Decomp.Net
