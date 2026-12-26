module

public import Groups.Install.Paths

/-!
# The sizes of the installed sets, and the combinatorial conclusion
-/

@[expose] public section

namespace Groups.Inst

open Finset
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {d : Draw M ι} {l : Finset (Op M ι)} {c : Key M ι → M.Cell}
variable {K e₀ w bd cm lam cap₁ cap₂ : ℕ} {g : Op M ι → Finset M.Cell × Finset M.Cell}

variable (Z : Size E U d l K e₀ w bd cm) (X : Ctx U d l) (F₁ : Fam (good₁ E U d l) (conf₁ l) inc₁ cap₁ (keys d l) c)
  (F₂ : Fam (good₂ E U d l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ l g)
include Z X F₁ F₂

theorem PP_card (i : ι) : (PP d l c g own i).card ≤ 2 * w + w * cm * lam := by
  have sub : PP d l c g own i ⊆ (((keys d l).filter fun k => k.1.1 = i).image c) ∪
      (l.filter fun o => At o i).biUnion fun o => (g o).1 ∪ (g o).2 := by
    intro x hx
    obtain ⟨z, hz, hx⟩ := mem_biUnion.1 hx
    obtain ⟨hz, hi⟩ := mem_filter.1 hz
    rcases z with k | ⟨o, b⟩
    · refine mem_union_left _ (mem_image.2 ⟨k, mem_filter.2 ⟨mem_pcs_inl.1 hz, hi⟩, (mem_singleton.1 hx).symm⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨o, mem_filter.2 ⟨mem_pcs_inr.1 hz, own_at F₁ F₂ hi⟩, body_sub o b hx⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (keys_at Z i)) ?_))
  refine (card_biUnion_le_card_mul _ _ lam fun o ho => ?_).trans (Nat.mul_le_mul_right _ (ops_at Z X i))
  exact (F₂.good o (mem_filter.1 ho).1).2.1

theorem PP_name (v : M.Nam) : ∑ i, M.deg (PP d l c g own i) v ≤ 2 * w + cap₁ + 2 * (cap₂ + cap₁ * cm) := by
  have e : ∑ i, M.deg (PP d l c g own i) v = ∑ z ∈ pcs d l, M.deg (body c g z) v := by
    simp only [deg_PP F₁ F₂]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by simp
  rw [e, pcs, sum_disjSum]
  refine Nat.add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (init_card Z Subset.rfl F₁ v)
    rw [card_filter]
    refine sum_congr rfl fun k _ => ?_
    change M.deg {c k} v = _
    rw [deg_eq, sum_singleton]
  · refine le_trans (le_of_eq ?_) (path_card Z X F₁ Subset.rfl F₂ v)
    rw [sum_product]
    refine sum_congr rfl fun o ho => ?_
    rw [Fintype.sum_bool, deg_union (F₂.good o ho).1.disj]
    rfl

omit Z X F₁ F₂

/-- **The combinatorial conclusion.** -/
theorem conclusion {Ck Cp : ℝ} (HP : HasPaths M Ck Cp) [Nonempty M.α] (Z : Size E U d l K e₀ w bd cm) (X : Ctx U d l)
    {ov₁ ov₂ kk : ℕ} (hc₁ : 0 < cap₁) (hov₁ : M.n * (2 * w) * 2 ≤ ov₁ * cap₁)
    (tot₁ : K + e₀ + (2 * w + cap₁) + ((1 + cm) * (bd + (2 * w + w * cm) * 2) + ov₁) < M.n)
    (hk : ∀ o ∈ l, o.2.card ≤ kk) (hkk : (kk : ℝ) ≤ Ck * Real.log M.n) (hl : Cp * Real.log M.n ^ 2 < lam + 1) (hc₂ : 0 < cap₂)
    (hov₂ : M.n * (w * cm) * (3 * lam) ≤ ov₂ * cap₂) (Cp0 : 0 ≤ Cp)
    (tot₂ : ((2 * (bd + (2 * w + w * cm) * 2 + w * cm * (3 * lam)) + ov₂ : ℕ) : ℝ) * (Cp * Real.log M.n ^ 2 / M.n) +
      (((M.n * (K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm)) : ℕ) : ℝ) * (Cp * Real.log M.n ^ 2 / (M.n : ℝ) ^ 2) +
        ((4 * kk : ℕ) : ℝ) * (((K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm) : ℕ) : ℝ) *
          (Cp * Real.log M.n ^ 2 / M.n))) < 1) :
    ∃ P : ι → Finset M.Cell, (∀ i, P i ⊆ E \ d.E₀) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i v, v ∈ U i ∨ v ∈ d.R i → M.deg (P i) v = 0) ∧ (∀ i, ∀ v ∈ d.T i, M.deg (P i) v = 2) ∧
      (∀ i v, v ∉ d.T i → M.deg (P i) v ≤ 1) ∧ (∀ i, (P i).card ≤ 2 * w + w * cm * lam) ∧
      (∀ v, ∑ i, M.deg (P i) v ≤ 2 * w + cap₁ + 2 * (cap₂ + cap₁ * cm)) ∧
      ∀ D : ι × M.Nam → ℤ, OpGen l D → ∃ P' : ι → Finset M.Cell, (∀ i j, i ≠ j → Disjoint (P' i) (P' j)) ∧
        univ.biUnion P' = univ.biUnion P ∧ ∀ i v, (M.deg (P' i) v : ℤ) = M.deg (P i) v - D (i, v) := by
  obtain ⟨c, F₁⟩ := exists_cells Z hc₁ hov₁ tot₁
  obtain ⟨g, F₂⟩ := exists_paths HP Z X F₁ hk hkk hl hc₂ hov₂ Cp0 tot₂
  refine ⟨PP d l c g own, PP_cells F₁ F₂, fun i j h => PP_disj F₁ F₂ own h, fun i v h => deg_zero F₁ F₂ X h,
    fun i v h => deg_two F₁ F₂ h, fun i v h => deg_one F₁ F₂ X h, PP_card Z X F₁ F₂, PP_name Z X F₁ F₂, ?_⟩
  rintro D ⟨S, hS, cl, hD⟩
  refine ⟨PP d l c g (own' S), fun i j h => PP_disj F₁ F₂ _ h, ?_, fun i v => ?_⟩
  · rw [PP_union, PP_union]
  · rw [swap F₁ F₂ hS cl X.row, hD]

/-- Operations without vertices are useless. -/
theorem opGen_nonempty {D : ι × M.Nam → ℤ} (h : OpGen l D) : OpGen (l.filter fun o => o.2.Nonempty) D := by
  obtain ⟨S, h1, h2, h3⟩ := h
  refine ⟨S.filter fun o => o.2.Nonempty, filter_subset_filter _ h1, fun p => ?_, fun p => ?_⟩
  · exact ⟨(card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h2 p).1,
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h2 p).2⟩
  · rw [← h3 p, sum_filter]
    refine sum_congr rfl fun o _ => ?_
    split_ifs with q
    · rfl
    · unfold Op.ent
      rw [not_nonempty_iff_eq_empty.1 q]; simp

end Groups.Inst
