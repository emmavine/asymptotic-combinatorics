module

public import Duplex.Selection.Frame

@[expose] public section

/-!
# The sizes of a population, as functions of its rank

`Budget` bounds the removed cells, the removed stars and the lost centres by the rank `r` of the state. In one step some cells and
some stars are removed, and the centres are replaced by a subset. The letters with many removed cells are then removed, and the
centres are pruned. If the rank increases, the bounds remain true.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n}

/-- The exponent of the largest number of removed cells at a letter: `n ^ (1 - cap E i)`. -/
def cap (E : Exps) (i : ℕ) : ℝ := if i = 0 then E.Δ else E.b

theorem cap_bounds (E : Exps) (i : ℕ) : E.b ≤ cap E i ∧ cap E i ≤ E.Δ := by
  unfold cap
  split_ifs
  · exact ⟨by expo E, le_rfl⟩
  · exact ⟨le_rfl, by expo E⟩

structure Budget (K : Core L) (E : Exps) (η : ℝ) (i r j : ℕ) (X₀ : Finset (Letter n)) (P : Pop n) : Prop where
  sizes : Sizes K E P
  deg : ∀ v ∉ P.X, (deg L P.R v : ℝ) ≤ n ^ᵣ (1 - cap E i)
  card_R : (#P.R : ℝ) ≤ r * n ^ᵣ (1 + E.s i + 3 * η)
  sub : X₀ ⊆ P.X
  card_X₀ : (#X₀ : ℝ) ≤ n ^ᵣ (E.s₀ + E.Δ + E.ε)
  card_X : (#(P.X \ X₀) : ℝ) ≤ (r + 1) * n ^ᵣ (E.s i + cap E i + 12 * η)
  card_F : n ^ᵣ (2 - 4 ^ (j + 1) * E.p) ≤ #P.F + r * n ^ᵣ (2 - E.u + η)

variable {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {P : Pop n} {i i' r r' j j' : ℕ} {X₀ X₀' : Finset (Letter n)}

/-- **One step.** -/
theorem Budget.step (b : Budget K E η i r j X₀ P) (H : Setting K E η Q J h) (hi : E.s i ≤ E.s i') (hr : r < r')
    (hr' : (r' : ℝ) + 1 ≤ n ^ᵣ (7 * η)) (hj : j' ≤ E.cuts) (hX : X₀' ⊆ P.X) (hX₀ : (#X₀' : ℝ) ≤ n ^ᵣ (E.s₀ + E.Δ + E.ε))
    (hX₁ : (#(P.X \ X₀') : ℝ) ≤ (r + 1) * n ^ᵣ (E.s i' + cap E i' + 12 * η))
    {ΔR F₁ : Finset (Cell n)} {ΔX : Finset (Letter n)} (h1 : (#ΔR : ℝ) ≤ n ^ᵣ (1 + E.s i' + 3 * η)) (h2 : (#ΔX : ℝ) ≤ n ^ᵣ (E.s i'))
    (h3 : F₁ ⊆ P.F) (h4 : n ^ᵣ (2 - 4 ^ (j' + 1) * E.p) ≤ #F₁ + r * n ^ᵣ (2 - E.u + η)) :
    ∃ P' : Pop n, P'.R = P.R ∪ ΔR ∧ P.X ∪ ΔX ⊆ P'.X ∧ P'.F ⊆ F₁ ∧ Budget K E η i' r' j' X₀' P' := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hQ := H.Q_large
  have hn := hL.n_pos
  obtain ⟨hc1, hc2⟩ := cap_bounds E i'
  have hs := E.s_le i'
  have hs0 := E.le_s i'
  have hrr : (r : ℝ) + 1 ≤ r' := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpow (a : ℝ) := hL.pos a
  let R' := P.R ∪ ΔR
  -- the removed cells
  have hR' : (#R' : ℝ) ≤ r' * n ^ᵣ (1 + E.s i' + 3 * η) := by
    have h5 : (#R' : ℝ) ≤ #P.R + #ΔR := by exact_mod_cast card_union_le _ _
    have h6 : (#P.R : ℝ) ≤ r * n ^ᵣ (1 + E.s i' + 3 * η) :=
      b.card_R.trans (mul_le_mul_of_nonneg_left (hL.mono (by linarith)) hr0)
    calc (#R' : ℝ) ≤ (r + 1) * n ^ᵣ (1 + E.s i' + 3 * η) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hrr (hpow _).le
  have hR2 : (#R' : ℝ) ≤ n ^ᵣ (1 + E.s i' + 10 * η) :=
    hR'.trans (hL.le_mul (a := 7 * η) (by linarith) le_rfl (hpow _).le (by linarith))
  -- the letters with many removed cells
  let W : Finset (Letter n) := {v | n ^ᵣ (1 - cap E i') < Selection.deg L R' v}
  have hW : (#W : ℝ) ≤ n ^ᵣ (E.s i' + cap E i' + 11 * η) := by
    have h5 := card_heavy (L := L) R' (n ^ᵣ (1 - cap E i'))
    rw [← le_div_iff₀ (hpow _)] at h5
    refine h5.trans (hL.le_div (a := 1 + E.s i' + 11 * η) (hL.le_const_mul (a := 1 + E.s i' + 10 * η) (by linarith) hR2
      (Nat.cast_nonneg _) (by linarith)) le_rfl ?_)
    linarith
  let X' := P.X ∪ (ΔX ∪ W)
  have hnew : (#(ΔX ∪ W) : ℝ) ≤ n ^ᵣ (E.s i' + cap E i' + 12 * η) := by
    have h5 : (#(ΔX ∪ W) : ℝ) ≤ #ΔX + #W := by exact_mod_cast card_union_le _ _
    exact h5.trans (hL.le_add h2 hW (by expo E) (by linarith))
  have hX' : (#(X' \ X₀') : ℝ) ≤ (r' + 1) * n ^ᵣ (E.s i' + cap E i' + 12 * η) := by
    have h5 : X' \ X₀' ⊆ (P.X \ X₀') ∪ (ΔX ∪ W) := fun v hv => by
      simp only [X', mem_sdiff, mem_union] at hv ⊢
      tauto
    have h6 : (#(X' \ X₀') : ℝ) ≤ #(P.X \ X₀') + #(ΔX ∪ W) := by exact_mod_cast (card_le_card h5).trans (card_union_le _ _)
    have h7 := mul_le_mul_of_nonneg_right hrr (hpow (E.s i' + cap E i' + 12 * η)).le
    linarith
  have hX2 : (#X' : ℝ) ≤ n ^ᵣ 0.39 := by
    have h5 : (#X' : ℝ) ≤ #X₀' + #(X' \ X₀') := by
      have := card_le_card (show X' ⊆ X₀' ∪ (X' \ X₀') by simp)
      exact_mod_cast this.trans (card_union_le _ _)
    refine h5.trans (hL.le_add hX₀ (hX'.trans (hL.le_mul (c := 0.38) hr' le_rfl (hpow _).le ?_)) ?_ ?_) <;> expo E
  -- the centres
  let F₂ : Finset (Cell n) := {f ∈ F₁ | f ∉ R' ∧ Disjoint (latin L f) X'}
  obtain ⟨F', h5, h6, h7⟩ := exists_pruned L F₂ (hpow (1 - E.u)).le
  have hlost : (#F₁ : ℝ) ≤ #F' + n ^ᵣ (2 - E.u + η) := by
    have h8 : F₁ ⊆ F₂ ∪ (ΔR ∪ ({f | ¬ Disjoint (latin L f) (ΔX ∪ W)} : Finset (Cell n))) := fun f hf => by
      obtain ⟨h9, h10⟩ := b.sizes.away f (h3 hf)
      by_cases h11 : f ∈ ΔR
      · exact mem_union_right _ (mem_union_left _ h11)
      by_cases h12 : Disjoint (latin L f) (ΔX ∪ W)
      · refine mem_union_left _ (mem_filter.mpr ⟨hf, fun h => (mem_union.mp h).elim h9 h11, ?_⟩)
        exact disjoint_union_right.mpr ⟨h10, h12⟩
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h12⟩))
    have h9 := (card_le_card h8).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_touch H.square _) _)) _))
    have h10 : (#F₁ : ℝ) ≤ #F₂ + (#ΔR + #(ΔX ∪ W) * n) := by exact_mod_cast h9
    have h11 : (#ΔR : ℝ) + #(ΔX ∪ W) * n ≤ n ^ᵣ (2 - E.u) := by
      refine hL.le_add h1 (hL.le_mul (c := 1.38) hnew hL.self.le hn.le ?_) ?_ ?_ <;> expo E
    have h12 : 3 * (n : ℝ) * n ^ᵣ (1 - E.u) = 3 * n ^ᵣ (2 - E.u) := by
      nth_rw 1 [hL.self]
      rw [mul_assoc, hL.mul]
      congr 2
      ring
    have h13 := hL.absorb (C := 4) (a := 2 - E.u) (b := 2 - E.u + η) (by linarith) le_rfl
    linarith
  have hF' : n ^ᵣ (2 - 4 ^ (j' + 1) * E.p) ≤ #F' + r' * n ^ᵣ (2 - E.u + η) := by
    have h8 := mul_le_mul_of_nonneg_right hrr (hpow (2 - E.u + η)).le
    linarith
  have hdeg : ∀ v ∉ X', (Selection.deg L R' v : ℝ) ≤ n ^ᵣ (1 - cap E i') := fun v hv => by
    by_contra! h8
    exact hv (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h8⟩)))
  exact ⟨⟨F', R', X'⟩, rfl, union_subset_union_right subset_union_left, h5.trans (filter_subset _ _),
    { sizes :=
        { cen := (h5.trans (filter_subset _ _)).trans (h3.trans b.sizes.cen)
          away := fun f hf => (mem_filter.mp (h5 hf)).2
          stable := h6
          card_F := by
            have h8 := E.four_pow_le (j := j' + 1) (by omega)
            have h9 : r' * n ^ᵣ (2 - E.u + η) ≤ n ^ᵣ (2 - E.u + 8 * η) :=
              hL.le_mul (a := 7 * η) (by linarith) le_rfl (hpow _).le (by linarith)
            have h10 := hL.ge_sub (c := 2 - E.u / 2) (hL.mono (b := 2 - 4 ^ (j' + 1) * E.p) (a := 2 - E.u / 100) (by linarith)) h9
              (by expo E) (by expo E)
            change _ ≤ (#F' : ℝ)
            linarith
          card_R := hR2.trans (hL.mono (by expo E))
          card_X := hX2
          deg_R := fun v hv => (hdeg v hv).trans (hL.mono (by linarith)) }
      deg := hdeg
      card_R := hR'
      sub := hX.trans subset_union_left
      card_X₀ := hX₀
      card_X := hX'
      card_F := hF' }⟩

/-- **The first population**, from a set of centres and an imposed set of at most one letter. -/
theorem exists_start (H : Setting K E η Q J h) {F₀ : Finset (Cell n)} (h0 : F₀ ⊆ K.cen) (h1 : n ^ᵣ (2 - E.p) ≤ #F₀)
    {I : Finset (Letter n)} (h2 : #I ≤ 1) : ∃ P : Pop n, I ⊆ P.X ∧ P.F ⊆ F₀ ∧ Budget K E η 0 0 0 ∅ P := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hQ := H.Q_large
  have hn := hL.n_pos
  have hpow (a : ℝ) := hL.pos a
  have h2' : (#I : ℝ) ≤ 1 := by exact_mod_cast h2
  obtain ⟨F', h3, h4, h5⟩ := exists_pruned L {f ∈ F₀ | Disjoint (latin L f) I} (hpow (1 - E.u)).le
  have h6 : (#F₀ : ℝ) ≤ #F' + n ^ᵣ (2 - E.u + η) := by
    have h7 : F₀ ⊆ {f ∈ F₀ | Disjoint (latin L f) I} ∪ ({f | ¬ Disjoint (latin L f) I} : Finset (Cell n)) := fun f hf => by
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have h8 := (card_le_card h7).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_touch H.square _) _))
    have h9 : (#F₀ : ℝ) ≤ #{f ∈ F₀ | Disjoint (latin L f) I} + #I * n := by exact_mod_cast h8
    have h10 : (#I : ℝ) * n ≤ n ^ᵣ (2 - E.u) := by
      refine (mul_le_of_le_one_left hn.le h2').trans ?_
      nth_rw 1 [hL.self]
      exact hL.mono (by expo E)
    have h12 : 3 * (n : ℝ) * n ^ᵣ (1 - E.u) = 3 * n ^ᵣ (2 - E.u) := by
      nth_rw 1 [hL.self]
      rw [mul_assoc, hL.mul]
      congr 2
      ring
    have h13 := hL.absorb (C := 4) (a := 2 - E.u) (b := 2 - E.u + η) (by linarith) le_rfl
    linarith
  have h7 : n ^ᵣ (2 - 2 * E.p) ≤ #F' := by
    have := hL.ge_sub (c := 2 - 2 * E.p) h1 (le_refl (n ^ᵣ (2 - E.u + η))) (by expo E) (by expo E)
    linarith
  have h8 : ∀ v, deg L (∅ : Finset (Cell n)) v = 0 := fun v => by simp [deg]
  exact ⟨⟨F', ∅, I⟩, subset_rfl, h3.trans (filter_subset _ _),
    { sizes :=
        { cen := (h3.trans (filter_subset _ _)).trans h0
          away := fun f hf => ⟨notMem_empty _, (mem_filter.mp (h3 hf)).2⟩
          stable := h4
          card_F := (hL.mono (by expo E)).trans h7
          card_R := by simpa using (hpow 1.39).le
          card_X := h2'.trans (hL.one_le_pow (by norm_num))
          deg_R := fun v _ => by simpa [h8] using (hpow _).le }
      deg := fun v _ => by simpa [h8] using (hpow _).le
      card_R := by simp
      sub := empty_subset _
      card_X₀ := by simpa using (hpow _).le
      card_X := by
        have h9 := cap_bounds E 0
        have h10 := E.le_s 0
        have h11 := hL.one_le_pow (a := E.s 0 + cap E 0 + 12 * η) (by expo E)
        simp only [sdiff_empty, Nat.cast_zero, zero_add, one_mul]
        exact h2'.trans h11
      card_F := by
        simp only [Nat.cast_zero, zero_mul, add_zero]
        refine (hL.mono ?_).trans h7
        have := E.rel.1
        norm_num
        linarith }⟩

end

end Duplex.Selection
