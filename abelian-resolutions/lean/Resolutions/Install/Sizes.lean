module

public import Resolutions.Install.Paths

/-!
# The sizes of the installed sets, and the combinatorial conclusion
-/

@[expose] public section

namespace Resolutions.Inst

open Finset
open Groups.Inst (Fam)
open scoped Classical

variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {E : Finset (Finset W)} {U : ι → Finset W} {d : Draw W ι} {mv : Finset (Move W ι)} {l : Finset (Op W ι)}
variable {c : Key W ι → Finset W} {K e₀ w bd cm lam cap₁ cap₂ : ℕ} {g : Op W ι → Finset (Finset W) × Finset (Finset W)}

/-- The moves which contain a point. -/
theorem mv_card (X : Ctx E U d mv l) (v : W) : (mv.filter fun x => v ∈ x.2).card ≤ deg (Rs d mv) v := by
  refine card_le_card_of_injOn Prod.snd (fun x hx => ?_) fun x hx y hy e => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mv_Rs h1, h2⟩
  · exact X.m_inj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 e

variable (Z : Size E U d mv l K e₀ w bd cm) (X : Ctx E U d mv l) (F₁ : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap₁ (keys d l) c)
  (F₂ : Fam (good₂ E U d mv l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ l g)
include Z X

/-- The moves which leave the class `i`. -/
theorem mv_at (i : ι) : (mv.filter fun x => x.1.1 = i).card ≤ w := by
  have ne : ∀ x ∈ mv, x.2.Nonempty := fun x hx => card_pos.1 (by rw [X.geo.three _ (X.m_block x hx).1]; norm_num)
  by_cases e : (mv.filter fun x => x.1.1 = i) = ∅
  · rw [e, card_empty]; exact Nat.zero_le _
  obtain ⟨x₀, h₀⟩ := nonempty_iff_ne_empty.2 e
  have w₀ : W := (ne x₀ (mem_filter.1 h₀).1).choose
  let p : Move W ι → W := fun x => if h : x.2.Nonempty then h.choose else w₀
  have hp : ∀ x ∈ mv, p x ∈ x.2 := fun x hx => by
    simp only [p, dif_pos (ne x hx)]; exact (ne x hx).choose_spec
  refine le_trans (card_le_card_of_injOn p (fun x hx => ?_) fun x hx y hy e => ?_) (Z.row i)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_WW.2 (.inr (.inr (.inr ⟨x, h1, .inl ⟨h2.symm, hp x h1⟩⟩)))
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hy
    exact X.m_one x h1 y h3 (i, p x) ⟨h2.symm, hp x h1⟩ ⟨h4.symm, by rw [e]; exact hp y h3⟩

include F₁ F₂

theorem PP_card (i : ι) : (PP d mv l c g own i).card ≤ 2 * w + w * cm * lam + w := by
  have sub : PP d mv l c g own i ⊆ (((keys d l).filter fun k => k.1.1 = i).image c) ∪
      ((l.filter fun o => At o i).biUnion fun o => (g o).1 ∪ (g o).2) ∪ (mv.filter fun x => x.1.1 = i).image Prod.snd := by
    intro x hx
    obtain ⟨z, hz, hx⟩ := mem_biUnion.1 hx
    obtain ⟨hz, hi⟩ := mem_filter.1 hz
    rcases z with k | ⟨o, b⟩ | y
    · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨k, mem_filter.2 ⟨mem_pcs_key.1 hz, hi⟩, (mem_singleton.1 hx).symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨o, mem_filter.2 ⟨mem_pcs_op.1 hz, own_at hi⟩, body_sub o b hx⟩))
    · exact mem_union_right _ (mem_image.2 ⟨y, mem_filter.2 ⟨mem_pcs_mv.1 hz, hi⟩, (mem_singleton.1 hx).symm⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (keys_at Z i)) ?_)) (card_image_le.trans (mv_at Z X i))))
  refine (card_biUnion_le_card_mul _ _ lam fun o ho => ?_).trans (Nat.mul_le_mul_right _ (ops_at Z X i))
  exact (F₂.good o (mem_filter.1 ho).1).2.1

theorem PP_name (v : W) : ∑ i, deg (PP d mv l c g own i) v ≤ 2 * w + cap₁ + (2 * (cap₂ + cap₁ * cm) + e₀) := by
  have e : ∑ i, deg (PP d mv l c g own i) v = ∑ z ∈ pcs d mv l, deg (body c g z) v := by
    simp only [deg_PP X F₁ F₂]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by simp
  rw [e, pcs, sum_disjSum, sum_disjSum]
  refine Nat.add_le_add ?_ (Nat.add_le_add ?_ ?_)
  · refine le_trans (le_of_eq ?_) (init_card Z Subset.rfl F₁ v)
    rw [card_filter]
    refine sum_congr rfl fun k _ => ?_
    change deg {c k} v = _
    rw [deg_eq, sum_singleton]
  · refine le_trans (le_of_eq ?_) (path_card Z X F₁ Subset.rfl F₂ v)
    rw [sum_product]
    refine sum_congr rfl fun o ho => ?_
    rw [Fintype.sum_bool, deg_union (F₂.good o ho).1.disj]
    rfl
  · refine le_trans (le_of_eq ?_) ((mv_card X v).trans (Z.res v))
    rw [card_filter]
    refine sum_congr rfl fun x _ => ?_
    change deg {x.2} v = _
    rw [deg_eq, sum_singleton]

omit Z X F₁ F₂

/-- `D` is the sum of a clean set of corrections (only the positive uses matter). -/
def CGen (mv : Finset (Move W ι)) (l : Finset (Op W ι)) (D : ι × W → ℤ) : Prop :=
  ∃ Q ⊆ mv, ∃ S ⊆ l, (∀ p, (S.filter fun o => o.Pos p).card ≤ 1) ∧ ∀ p, ∑ x ∈ Q, x.ent p + ∑ o ∈ S, o.ent p = D p

/-- **The combinatorial conclusion.** -/
theorem conclusion [AddCommGroup W] {Ck Cp : ℝ} (HP : HasExchanges E Ck Cp) (Z : Size E U d mv l K e₀ w bd cm)
    (X : Ctx E U d mv l) {ov₁ ov₂ kk : ℕ} (hc₁ : 0 < cap₁) (hov₁ : Fintype.card W * (2 * w) * 2 ≤ ov₁ * cap₁)
    (tot₁ : K + 2 * (e₀ + (2 * w + cap₁) + ((1 + cm) * (bd + (2 * w + w * cm) * 2) + ov₁)) < Fintype.card W)
    (lab : ∀ o ∈ l, ∑ q ∈ o.2, (q.1 - q.2) = 0) (hk : ∀ o ∈ l, 2 * o.2.card ≤ kk)
    (hkk : ∀ o ∈ l, (o.2.card : ℝ) ≤ Ck * Real.log (Fintype.card W)) (hl : Cp * Real.log (Fintype.card W) ^ 2 < lam + 1)
    (hc₂ : 0 < cap₂) (hov₂ : Fintype.card W * (w * cm) * (3 * lam) ≤ ov₂ * cap₂) (Cp0 : 0 ≤ Cp)
    (tot₂ : ((2 * (bd + (2 * w + w * cm) * 2 + w * cm * (3 * lam)) + ov₂ : ℕ) : ℝ) *
        (Cp * Real.log (Fintype.card W) ^ 2 / Fintype.card W) +
      (((Fintype.card W * (K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm)) : ℕ) : ℝ) *
          (Cp * Real.log (Fintype.card W) ^ 2 / (Fintype.card W : ℝ) ^ 2) +
        ((4 * kk : ℕ) : ℝ) * (((K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm) : ℕ) : ℝ) *
          (Cp * Real.log (Fintype.card W) ^ 2 / Fintype.card W))) < 1) :
    ∃ P : ι → Finset (Finset W), (∀ i, P i ⊆ E \ d.E₀) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i v, v ∈ U i ∨ v ∈ d.R i → deg (P i) v = 0) ∧ (∀ i, ∀ v ∈ d.T i, deg (P i) v = 2) ∧
      (∀ i v, v ∉ d.T i → deg (P i) v ≤ 1) ∧ (∀ i, (P i).card ≤ 2 * w + w * cm * lam + w) ∧
      (∀ v, ∑ i, deg (P i) v ≤ 2 * w + cap₁ + (2 * (cap₂ + cap₁ * cm) + e₀)) ∧
      ∀ D : ι × W → ℤ, CGen mv l D → ∃ P' : ι → Finset (Finset W), (∀ i j, i ≠ j → Disjoint (P' i) (P' j)) ∧
        univ.biUnion P' = univ.biUnion P ∧ ∀ i v, (deg (P' i) v : ℤ) = deg (P i) v - D (i, v) := by
  obtain ⟨c, F₁⟩ := exists_cells Z X.geo hc₁ hov₁ tot₁
  obtain ⟨g, F₂⟩ := exists_paths HP Z X F₁ lab hk hkk hl hc₂ hov₂ Cp0 tot₂
  refine ⟨PP d mv l c g own, PP_blocks X F₁ F₂, fun i j h => PP_disj X F₁ F₂ own h, fun i v h => deg_zero X F₁ F₂ h,
    fun i v h => deg_two X F₁ F₂ h, fun i v h => deg_one X F₁ F₂ h, PP_card Z X F₁ F₂, PP_name Z X F₁ F₂, ?_⟩
  rintro D ⟨Q, hQ, S, hS, cl, hD⟩
  have hT : S.disjSum Q ⊆ crs mv l := disjSum_mono hS hQ
  have cl' : Cl (S.disjSum Q) := fun p o o' h h' hp hp' =>
    card_le_one.1 (cl p) o (mem_filter.2 ⟨inl_mem_disjSum.1 h, hp⟩) o' (mem_filter.2 ⟨inl_mem_disjSum.1 h', hp'⟩)
  refine ⟨PP d mv l c g (own' (S.disjSum Q)), fun i j h => PP_disj X F₁ F₂ _ h, ?_, fun i v => ?_⟩
  · rw [PP_union, PP_union]
  · rw [swap X F₁ F₂ hT cl', ← hD, sum_disjSum, add_comm]
    rfl

/-- Operations without points are useless. -/
theorem cgen_nonempty {D : ι × W → ℤ} (h : CGen mv l D) : CGen mv (l.filter fun o => o.2.Nonempty) D := by
  obtain ⟨Q, hQ, S, h1, h2, h3⟩ := h
  refine ⟨Q, hQ, S.filter fun o => o.2.Nonempty, filter_subset_filter _ h1, fun p => ?_, fun p => ?_⟩
  · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h2 p)
  · rw [← h3 p, sum_filter]
    congr 1
    refine sum_congr rfl fun o _ => ?_
    split_ifs with q
    · rfl
    · unfold Op.ent
      rw [not_nonempty_iff_eq_empty.1 q]; simp

end Resolutions.Inst
