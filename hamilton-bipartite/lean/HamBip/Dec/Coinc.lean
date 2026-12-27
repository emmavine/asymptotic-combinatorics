module

public import HamBip.Dec.Direct

/-!
# The coincidences, and sums over the two bijections of a cell

* `coinc`: the points which `dif r₁ r₂` fixes are direct coincidences, or belong to long paths, or to paths which arrive at the target;
* `Ht_upd`, `Dr_upd`, `Ht_ins`: these three sets do not depend on the bijections of `β`;
* `sum_upd`, `sum_le_of_fibre`: comparison of two sums over the pairs of families, fibre by fibre.
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem)
open LatinSeq.SmallBlock (cells Tup mem_cells)
open HamiltonDecompositions.Crs (Reach PM longP hitP long_count)
open HamiltonDecompositions.LH (inv_of_mem)
open scoped Classical

noncomputable section

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))} {β : Ce (2 * m)} {U : Finset (Ce (2 * m))} {τ τ' : Tup (cells π) (cells ψ)}

/-- The direct coincidences. -/
def Dr (β : Ce (2 * m)) (U : Finset (Ce (2 * m))) (τ : Tup (cells π) (cells ψ)) : Finset (Fin n) :=
  univ.filter fun x => st β ∈ U ∧ x ∈ cells π β ∧ ∃ h : x ∈ cells π (st β), (τ (st β) ⟨x, h⟩).1 ∈ cells ψ β

/-- The paths which arrive at the target. -/
def Hs (β : Ce (2 * m)) (ℓ : ℕ) (U : Finset (Ce (2 * m))) (τ τ' : Tup (cells π) (cells ψ)) : Finset (HE (2 * m) n) :=
  (HD π ψ {β}).filter fun p => Ht β ℓ U τ τ' p

/-- The long paths. -/
def Lg (β : Ce (2 * m)) (ℓ : ℕ) (τ : Tup (cells π) (cells ψ)) : Finset (HE (2 * m) n) :=
  (HD π ψ {β}).filter fun p => (R π ψ β).V p ∉ HD π ψ {β} ∧ longP (R π ψ β).V ((R π ψ β).G τ β) (HD π ψ {β}) ℓ ((R π ψ β).V p)

theorem card_HD (L : Line π ψ) : (HD π ψ L.all).card ≤ 4 * n := by
  have : HD π ψ L.all ⊆ (univ : Finset (Fin 2 × Ve n)).image fun q => L.he q.1 q.2 := by
    intro p hp
    obtain ⟨ε, e⟩ := L.exists_he hp
    exact mem_image.2 ⟨(ε, p.2), mem_univ _, e.symm⟩
  refine (card_le_card this).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

theorem card_Lg (β : Ce (2 * m)) (ℓ : ℕ) (τ : Tup (cells π) (cells ψ)) : (Lg β ℓ τ).card * ℓ ≤ 4 * n := by
  have hBS : HD π ψ {β} ⊆ HD π ψ (R π ψ β).all := fun q hq => by
    obtain ⟨a, b⟩ := mem_HDs.1 hq
    exact mem_HD.2 ⟨a.symm ▸ mem_R β, a.symm ▸ b⟩
  exact (long_count (R π ψ β).V_mem ((R π ψ β).G_mem τ β) hBS ℓ).trans (card_HD _)

/-- **The coincidences.** -/
theorem coinc {ℓ : ℕ} {r₁ r₂ : Back π ψ β} (p1 : PM (R π ψ β).V ((R π ψ β).G τ β) (HD π ψ {β}) (hat r₁))
    (p2 : PM (K π ψ β).V ((K π ψ β).G (mix U τ τ') β) (HD π ψ {β}) (hat r₂)) :
    (cells π β).card ≤ mov r₁ r₂ + ((Dr β U τ).card + (Hs β ℓ U τ τ').card + (Lg β ℓ τ).card) := by
  have iV := inv_of_mem (R π ψ β).V_mem
  have iG := inv_of_mem ((R π ψ β).G_mem τ β)
  have fixed : ∀ x : {x // x ∈ cells π β}, dif r₁ r₂ x = x →
      x.1 ∈ Dr β U τ ∨ ((β, .inr (r₁.symm x).1) : HE (2 * m) n) ∈ Hs β ℓ U τ τ' ∨ ((β, .inr (r₁.symm x).1) : HE (2 * m) n) ∈ Lg β ℓ τ := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y, r₁.symm x = y := ⟨_, rfl⟩
    have e1 : r₁ y = x := by rw [← hy, r₁.apply_symm_apply]
    have e2 : r₂ y = x := by rw [← hy]; exact hx
    rw [hy]
    obtain ⟨p, hp⟩ : ∃ p : HE (2 * m) n, p = (β, .inr y.1) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : HE (2 * m) n, w = (β, .inl x.1) := ⟨_, rfl⟩
    have pB : p ∈ HD π ψ {β} := mem_HDs.2 ⟨by rw [hp], by rw [hp]; exact in_inr.2 y.2⟩
    have wB : w ∈ HD π ψ {β} := mem_HDs.2 ⟨by rw [hw], by rw [hw]; exact in_inl.2 x.2⟩
    have h1 : hat r₁ p = w := by rw [hp, hat_r, e1, hw]
    have h2 : endc β (mix U τ τ') p = w := by rw [endc_eq p2 pB, hp, hat_r, e2, hw]
    have nV := (R π ψ β).V_notMem (mem_R β) pB
    have reach : Reach (R π ψ β).V ((R π ψ β).G τ β) (HD π ψ {β}) ((R π ψ β).V p) w := by
      rcases p1 p pB with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h nV
      · rwa [h1] at h
    rw [← hp]
    by_cases hl : longP (R π ψ β).V ((R π ψ β).G τ β) (HD π ψ {β}) ℓ ((R π ψ β).V p)
    · exact .inr (.inr (mem_filter.2 ⟨pB, nV, hl⟩))
    have hit : hitP (R π ψ β).V ((R π ψ β).G τ β) (HD π ψ {β}) ((R π ψ β).V w) ℓ ((R π ψ β).V p) := reach.hit iV ℓ hl
    by_cases hc : st β ∈ U ∧ ((R π ψ β).V w).1 = st β
    · have et : tt β U τ w = (R π ψ β).V ((R π ψ β).G τ β ((R π ψ β).V w)) := if_pos hc
      rcases hit2 iV iG reach ℓ hl with h | h
      · -- a direct coincidence
        left
        have wR : w ∈ HD π ψ (R π ψ β).all := by
          obtain ⟨a, b⟩ := mem_HDs.1 wB
          exact mem_HD.2 ⟨a.symm ▸ mem_R β, a.symm ▸ b⟩
        have pR : p ∈ HD π ψ (R π ψ β).all := by
          obtain ⟨a, b⟩ := mem_HDs.1 pB
          exact mem_HD.2 ⟨a.symm ▸ mem_R β, a.symm ▸ b⟩
        have ew : (R π ψ β).V w = (st β, .inl x.1) := by
          refine Prod.ext hc.2 ?_
          rw [RL_V wR, hw]
        have ep : ((R π ψ β).V p).2 = .inr y.1 := by rw [RL_V pR, hp]
        have xs : x.1 ∈ cells π (st β) := by
          have := (mem_HD.1 (mOn_apply_mem (R π ψ β).V_mem wR)).2
          rw [ew] at this; exact in_inl.1 this
        refine mem_filter.2 ⟨mem_univ _, hc.1, x.2, xs, ?_⟩
        have stR : st β ∈ (R π ψ β).all := mem_RL'.2 (pr_sw _)
        rw [ew, G_apply _ _ stR (st_ne β), edge_l τ xs] at h
        have := congrArg Prod.snd h
        rw [ep] at this
        have := Sum.inr.inj this
        rw [← this]; exact y.2
      · refine .inr (.inl (mem_filter.2 ⟨pB, ?_⟩))
        unfold Ht; rw [h2, et]; exact ⟨wB, h⟩
    · have et : tt β U τ w = (R π ψ β).V w := if_neg hc
      refine .inr (.inl (mem_filter.2 ⟨pB, ?_⟩))
      unfold Ht; rw [h2, et]; exact ⟨wB, hit⟩
  -- the count
  set Fx : Finset {x // x ∈ cells π β} := univ.filter fun x => dif r₁ r₂ x = x with hFx
  have c1 : (cells π β).card = mov r₁ r₂ + Fx.card := by
    have h : Fx.card + mov r₁ r₂ = Fintype.card {x // x ∈ cells π β} := by
      have := card_filter_add_card_filter_not (s := (univ : Finset {x // x ∈ cells π β})) fun x => dif r₁ r₂ x = x
      rw [card_univ] at this
      rw [← this, hFx]; unfold mov; congr
    rw [Fintype.card_coe] at h; omega
  have c2 : Fx ⊆ (Fx.filter fun x => x.1 ∈ Dr β U τ) ∪ ((Fx.filter fun x => ((β, .inr (r₁.symm x).1) : HE (2 * m) n) ∈ Hs β ℓ U τ τ') ∪
      Fx.filter fun x => ((β, .inr (r₁.symm x).1) : HE (2 * m) n) ∈ Lg β ℓ τ) := by
    intro x hx
    rcases fixed x (mem_filter.1 hx).2 with h | h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hx, h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hx, h⟩))
  have inj : Function.Injective fun x : {x // x ∈ cells π β} => ((β, .inr (r₁.symm x).1) : HE (2 * m) n) := fun x x' e =>
    r₁.symm.injective (Subtype.ext (Sum.inr.inj (congrArg Prod.snd e)))
  have d1 : (Fx.filter fun x => x.1 ∈ Dr β U τ).card ≤ (Dr β U τ).card :=
    card_le_card_of_injOn Subtype.val (fun x hx => (mem_filter.1 hx).2) Subtype.val_injective.injOn
  have d2 : (Fx.filter fun x => ((β, .inr (r₁.symm x).1) : HE (2 * m) n) ∈ Hs β ℓ U τ τ').card ≤ (Hs β ℓ U τ τ').card :=
    card_le_card_of_injOn _ (fun x hx => (mem_filter.1 hx).2) inj.injOn
  have d3 : (Fx.filter fun x => ((β, .inr (r₁.symm x).1) : HE (2 * m) n) ∈ Lg β ℓ τ).card ≤ (Lg β ℓ τ).card :=
    card_le_card_of_injOn _ (fun x hx => (mem_filter.1 hx).2) inj.injOn
  have := (card_le_card c2).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  omega

/-! ## No influence of the cell `β` -/

theorem Ht_upd (σ σ' : Forth π ψ β) (ℓ : ℕ) : Hs β ℓ U (Function.update τ β σ) (Function.update τ' β σ') = Hs β ℓ U τ τ' := by
  have g1 : (R π ψ β).G (Function.update τ β σ) β = (R π ψ β).G τ β := (R π ψ β).G_congr _ fun c _ hc => Function.update_of_ne hc _ _
  have g2 : (K π ψ β).G (mix U (Function.update τ β σ) (Function.update τ' β σ')) β = (K π ψ β).G (mix U τ τ') β :=
    (K π ψ β).G_congr _ fun c _ hc => by unfold mix; rw [Function.update_of_ne hc, Function.update_of_ne hc]
  have key : ∀ p, Ht β ℓ U (Function.update τ β σ) (Function.update τ' β σ') p ↔ Ht β ℓ U τ τ' p := by
    intro p
    unfold Ht tt
    rw [endc_congr g2 p, g1]
  exact filter_congr fun p _ => key p

theorem Dr_upd (σ : Forth π ψ β) : Dr β U (Function.update τ β σ) = Dr β U τ := by
  unfold Dr
  have : Function.update τ β σ (st β) = τ (st β) := Function.update_of_ne (st_ne β) _ _
  rw [this]

theorem Ht_ins (ℓ : ℕ) : Hs β ℓ (insert β U) τ τ' = Hs β ℓ U τ τ' := by
  have g2 : (K π ψ β).G (mix (insert β U) τ τ') β = (K π ψ β).G (mix U τ τ') β :=
    (K π ψ β).G_congr _ fun c _ hc => by unfold mix; simp only [mem_insert, hc, false_or]
  have g3 : st β ∈ insert β U ↔ st β ∈ U := by rw [mem_insert, or_iff_right (st_ne β)]
  have key : ∀ p, Ht β ℓ (insert β U) τ τ' p ↔ Ht β ℓ U τ τ' p := by
    intro p
    have g4 : ∀ w, tt β (insert β U) τ w = tt β U τ w := fun w => by unfold tt; exact if_congr (and_congr_left fun _ => g3) rfl rfl
    unfold Ht
    rw [endc_congr g2 p, g4]
  exact filter_congr fun p _ => key p

/-! ## Sums over the fibres -/

theorem sum_upd (f : Tup (cells π) (cells ψ) → ℝ) (β : Ce (2 * m)) :
    ∑ τ, ∑ σ : Forth π ψ β, f (Function.update τ β σ) = Fintype.card (Forth π ψ β) * ∑ τ, f τ := by
  let E : Perm (Tup (cells π) (cells ψ) × Forth π ψ β) :=
    ⟨fun q => (Function.update q.1 β q.2, q.1 β), fun q => (Function.update q.1 β q.2, q.1 β), fun q => by simp, fun q => by simp⟩
  have h := Equiv.sum_comp E fun q => f q.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  refine h.trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [mul_sum]

/-- **Two sums compared fibre by fibre.** -/
theorem sum_le_of_fibre (f g : Tup (cells π) (cells ψ) → Tup (cells π) (cells ψ) → ℝ) (β : Ce (2 * m))
    (h : ∀ τ τ', ∑ σ : Forth π ψ β, ∑ σ' : Forth π ψ β, f (Function.update τ β σ) (Function.update τ' β σ') ≤
      ∑ σ : Forth π ψ β, ∑ σ' : Forth π ψ β, g (Function.update τ β σ) (Function.update τ' β σ')) :
    ∑ τ, ∑ τ', f τ τ' ≤ ∑ τ, ∑ τ', g τ τ' := by
  rcases isEmpty_or_nonempty (Tup (cells π) (cells ψ)) with he | ⟨⟨τ₀⟩⟩
  · simp
  have c0 : (0 : ℝ) < Fintype.card (Forth π ψ β) := by
    have : Nonempty (Forth π ψ β) := ⟨τ₀ β⟩
    exact_mod_cast Fintype.card_pos
  have key : ∀ F : Tup (cells π) (cells ψ) → Tup (cells π) (cells ψ) → ℝ,
      ∑ τ, ∑ τ', ∑ σ : Forth π ψ β, ∑ σ' : Forth π ψ β, F (Function.update τ β σ) (Function.update τ' β σ') =
        (Fintype.card (Forth π ψ β) : ℝ) * (Fintype.card (Forth π ψ β) * ∑ τ, ∑ τ', F τ τ') := by
    intro F
    have e1 : ∀ τ, ∑ τ', ∑ σ : Forth π ψ β, ∑ σ' : Forth π ψ β, F (Function.update τ β σ) (Function.update τ' β σ') =
        ∑ σ : Forth π ψ β, (Fintype.card (Forth π ψ β) * ∑ τ', F (Function.update τ β σ) τ') := by
      intro τ
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => sum_upd (fun τ' => F (Function.update τ β σ) τ') β
    rw [sum_congr rfl fun τ _ => e1 τ, sum_upd (fun τ => Fintype.card (Forth π ψ β) * ∑ τ', F τ τ') β, ← mul_sum]
  have h1 := sum_le_sum fun τ (_ : τ ∈ (univ : Finset (Tup (cells π) (cells ψ)))) => sum_le_sum fun τ' (_ : τ' ∈ (univ : Finset (Tup (cells π) (cells ψ)))) => h τ τ'
  rw [key, key] at h1
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 c0) c0

end

end HamBip.Dec
