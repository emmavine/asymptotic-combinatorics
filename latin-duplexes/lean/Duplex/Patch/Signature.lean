module

public import Duplex.Patch.Degrees

@[expose] public section

/-!
# Signature of the cells of the tasks
-/

namespace Duplex.Patch
open Finset Scales
open scoped Classical

noncomputable section

variable {V Cell G : Type*} [AddCommGroup G] [Fintype V] [Fintype Cell]
variable {T : Site V Cell G} {D : Request V Cell} {E : Exps} {n m : ℕ} {J : Request.Task V Cell → Finset Cell}

namespace Request.Valid

variable (hD : D.Valid T E n m)
include hD

/-- The value of an exception in its own collection is its signature minus the one of its partner. -/
theorem val_odd {v : V} {k : Fin 2} {q : Cell} (hp : D.place v k = some q) (ho : q ∈ D.odd) :
    D.val T q q = T.sig q - T.osig (D.place v (k + 1)) := by
  have h1 := (hD.partner v k q hp ho).1
  have h2 : D.side q v = k + 1 := by omega
  rw [Request.val, (hD.place_marks v k q hp).2.2, sum_singleton, h2]

theorem val_free {q : Cell} (hq : q ∈ D.free) : D.val T q q = T.sig q := by
  rw [Request.val, disjoint_iff_inter_eq_empty.mp (hD.free_marks q hq), sum_empty, sub_zero]

/-- The exceptions leave, and the wanted copies give the sum of the two places. -/
theorem balance (v : V) :
    ∑ k, (D.place v k).elim 0 (fun q => if q ∈ D.odd then D.val T q q else 0) +
      ∑ k, D.wanted v k • T.osig (D.place v k) = ∑ k, T.osig (D.place v k) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have e1 : (0 : Fin 2) + 1 = 1 := rfl
  have e2 : (1 : Fin 2) + 1 = 0 := rfl
  have key : ∀ k : Fin 2, ∀ q, D.place v k = some q → q ∈ D.odd → D.val T q q + (D.wanted v (k + 1)) •
      T.osig (D.place v (k + 1)) = T.sig q + T.osig (D.place v (k + 1)) := fun k q hq ho => by
    rw [hD.val_odd hq ho]
    cases hq' : D.place v (k + 1) with
    | none => simp [Site.osig]
    | some q' =>
      have ho' := hD.odd_partner hq ho hq'
      have hk : k + 1 + 1 = k := by omega
      have : D.wanted v (k + 1) = 2 := by
        unfold Request.wanted
        rw [if_pos ⟨q', hq', ho'⟩, if_pos ⟨q, by rw [hk]; exact hq, ho⟩]
      rw [this, two_nsmul]; abel
  have key' : ∀ k : Fin 2, (∀ q, D.place v k = some q → q ∉ D.odd) → (∀ q, D.place v (k + 1) = some q → q ∉ D.odd) →
      D.wanted v k • T.osig (D.place v k) = T.osig (D.place v k) := fun k h1 h2 => by
    cases hq : D.place v k with
    | none => simp [Site.osig]
    | some q =>
      have : D.wanted v k = 1 := by
        unfold Request.wanted
        rw [if_pos ⟨q, hq, h1 q hq⟩, if_neg (by rintro ⟨q', h3, h4⟩; exact h2 q' h3 h4)]
      rw [this, one_nsmul]
  have el : ∀ k : Fin 2, (∀ q, D.place v k = some q → q ∉ D.odd) →
      (D.place v k).elim 0 (fun q => if q ∈ D.odd then D.val T q q else 0) = 0 := fun k h1 => by
    cases hq : D.place v k with
    | none => rfl
    | some q => exact if_neg (h1 q hq)
  have el' : ∀ (k : Fin 2) (q : Cell), D.place v k = some q → q ∈ D.odd →
      (D.place v k).elim 0 (fun q => if q ∈ D.odd then D.val T q q else 0) = D.val T q q := fun k q h1 h2 => by
    rw [h1]; exact if_pos h2
  by_cases h0 : ∃ q, D.place v 0 = some q ∧ q ∈ D.odd
  · obtain ⟨q, hq, ho⟩ := h0
    have h1 : ∀ q', D.place v 1 = some q' → q' ∉ D.odd := fun q' hq' => hD.odd_partner hq ho hq'
    have h2 := key 0 q hq ho
    rw [e1] at h2
    rw [el' 0 q hq ho, el 1 h1, hD.wanted_odd hq ho, zero_nsmul, add_zero, zero_add, h2, hq]
    rfl
  · push Not at h0
    by_cases h1 : ∃ q, D.place v 1 = some q ∧ q ∈ D.odd
    · obtain ⟨q, hq, ho⟩ := h1
      have h2 := key 1 q hq ho
      rw [e2] at h2
      rw [el' 1 q hq ho, el 0 h0, hD.wanted_odd hq ho, zero_nsmul, add_zero, zero_add, h2, hq, add_comm]
      rfl
    · push Not at h1
      rw [el 0 h0, el 1 h1, key' 0 h0 h1, key' 1 h1 h0, add_zero, zero_add]

theorem sum_need : ∑ q ∈ D.need, D.val T q q = ∑ q ∈ D.free, T.sig q +
    ∑ v, ∑ k, (D.place v k).elim 0 (fun q => if q ∈ D.odd then D.val T q q else 0) := by
  have hdis : Disjoint D.free D.odd := disjoint_left.mpr fun q h1 h2 => by
    obtain ⟨v, k, hp⟩ := hD.odd_place q h2
    have h3 := (hD.place_marks v k q hp).2.2
    rw [disjoint_iff_inter_eq_empty.mp (hD.free_marks q h1)] at h3
    exact absurd h3.symm (singleton_ne_empty v)
  rw [Request.need, sum_union hdis, sum_congr rfl fun q hq => hD.val_free hq, hD.sum_place, ← sum_filter, filter_filter]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨hD.odd_place q h, h⟩, fun h => h.2⟩

end Request.Valid

namespace Filling

variable (F : Filling T D E n J)
include F

/-- The value which a task replaces. -/
def _root_.Duplex.Patch.Request.goal (D : Request V Cell) (T : Site V Cell G) (J : Request.Task V Cell → Finset Cell) :
    Request.Task V Cell → G
  | .inl q => D.val T q q + ∑ v, T.hit J (.inl q) v • T.osig (D.place v (D.side q v))
  | .inr p => T.osig (D.place p.1 p.2.1)

variable (hD : D.Valid T E n m)
include hD

theorem near_goal {δ : Request.Task V Cell} (hδ : δ ∈ D.tasks) :
    ∑ e ∈ J δ, T.sig e - D.goal T J δ ∈ T.gauge.ball (err E n (D.levT δ)) := by
  have h := F.real δ hδ
  cases δ with
  | inl q =>
    have h1 : ∑ e ∈ J (.inl q), T.sig e - D.goal T J (.inl q) = ∑ e ∈ J (.inl q), D.val T q e - D.val T q q := by
      have h2 : ∑ v, T.hit J (.inl q) v • T.osig (D.place v (D.side q v)) =
          ∑ e ∈ J (.inl q), ∑ v ∈ T.A e ∩ T.marks, T.osig (D.place v (D.side q v)) := by
        have h3 : ∀ e, ∑ v ∈ T.A e ∩ T.marks, T.osig (D.place v (D.side q v)) =
            ∑ v, if v ∈ T.A e then T.osig (D.place v (D.side q v)) else 0 := fun e => by
          rw [← sum_filter]
          refine sum_subset_zero_on_sdiff (fun v hv => ?_) (fun v hv => ?_) fun _ _ => rfl
          · exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hv).1⟩
          · obtain ⟨h4, h5⟩ := mem_sdiff.mp hv
            have h6 : v ∉ T.marks := fun h => h5 (mem_inter.mpr ⟨(mem_filter.mp h4).2, h⟩)
            cases hp : D.place v (D.side q v) with
            | none => rfl
            | some q' => exact absurd (hD.place_marks _ _ _ hp).1 h6
        simp only [h3]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const]
        rfl
      simp only [Request.goal, h2, Request.val, sum_sub_distrib]
      abel
    rw [h1]
    exact h.2.2
  | inr p =>
    obtain ⟨q, e, hp, -, hJ, -, -, hs⟩ := h
    simp only [Request.goal, Request.levT, Request.levAt, hJ, sum_singleton, hp, Option.elim_some]
    exact hs

theorem sum_goal : ∑ δ ∈ D.used T J, D.goal T J δ =
    ∑ q ∈ D.free, T.sig q + ∑ v, ∑ k, T.osig (D.place v k) := by
  have h1 : ∑ q ∈ D.need, ∑ v, T.hit J (.inl q) v • T.osig (D.place v (D.side q v)) =
      ∑ v, ∑ k, D.arrivals T J v k • T.osig (D.place v k) := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have h2 : ∀ k, D.arrivals T J v k • T.osig (D.place v k) =
        ∑ q ∈ D.need, if D.side q v = k then T.hit J (.inl q) v • T.osig (D.place v k) else 0 := fun k => by
      rw [Request.arrivals, sum_smul]
      exact sum_congr rfl fun q _ => by split_ifs <;> simp
    simp only [h2]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_ite_eq, if_pos (mem_univ _)]
  have h3 : ∑ p : V × Fin 2 × Fin 2 with D.NormalAt p.1 p.2.1 ∧
      (p.2.2 : ℕ) < D.wanted p.1 p.2.1 - D.arrivals T J p.1 p.2.1, T.osig (D.place p.1 p.2.1) =
      ∑ v, ∑ k, (D.wanted v k - D.arrivals T J v k) • T.osig (D.place v k) := by
    have hcopy : ∀ c : ℕ, c ≤ 2 → #{β : Fin 2 | (β : ℕ) < c} = c := fun c hc => by interval_cases c <;> decide
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    conv_rhs => rw [← hcopy (D.wanted v k - D.arrivals T J v k) ((Nat.sub_le _ _).trans (D.wanted_le v k))]
    rw [← sum_const, sum_filter]
    refine sum_congr rfl fun β _ => ?_
    by_cases hN : D.NormalAt v k
    · simp [hN]
    · simp [hN, Request.wanted]
  rw [Request.used, sum_disjSum]
  simp only [Request.goal]
  rw [sum_add_distrib, h1, h3, hD.sum_need, add_assoc, add_assoc, ← sum_add_distrib]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← hD.balance v, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  cases hp : D.place v k with
  | none => simp [Site.osig]
  | some q => rw [← add_nsmul, F.fill_place hD hp]

/-- **Signature of the cells of the tasks.** -/
theorem signature (hT : T.Valid E n) : ∑ e ∈ D.cells T J, T.sig e -
    (∑ q ∈ D.free, T.sig q + ∑ v, ∑ k, T.osig (D.place v k)) ∈
      T.gauge.ball (∑ δ ∈ D.tasks, err E n (D.levT δ)) := by
  rw [← F.sum_goal hD, Request.cells, sum_biUnion fun δ hδ δ' hδ' hne =>
    F.disjoint_cells hT (D.used_sub T J hδ) (D.used_sub T J hδ') hne, ← sum_sub_distrib]
  refine T.gauge.mono ?_ (T.gauge.sum_mem _ fun δ hδ => F.near_goal hD (D.used_sub T J hδ))
  exact sum_le_sum_of_subset_of_nonneg (D.used_sub T J) fun δ _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _

end Filling

end

end Duplex.Patch
