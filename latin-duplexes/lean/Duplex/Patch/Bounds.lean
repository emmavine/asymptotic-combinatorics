module

public import Duplex.Patch.Degrees

@[expose] public section

/-!
# Letters of degree two, and charges
-/

namespace Duplex.Patch
open Finset Scales
open scoped Classical

noncomputable section

variable {V Cell G : Type*} [AddCommGroup G] [Fintype V] [Fintype Cell]

theorem sum_biUnion_le {ι α : Type*} (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h1 := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith [sum_nonneg fun a (_ : a ∈ t i ∩ s.biUnion t) => hf a]

/-- The letters of the cells of some tasks. -/
def Site.letters (T : Site V Cell G) (J : Request.Task V Cell → Finset Cell) (S : Finset (Request.Task V Cell)) :
    Finset V := S.biUnion fun δ => (J δ).biUnion T.A

variable {T : Site V Cell G} {D : Request V Cell} {E : Exps} {n m : ℕ} {J : Request.Task V Cell → Finset Cell}

theorem mem_letters {S : Finset (Request.Task V Cell)} {v : V} :
    v ∈ T.letters J S ↔ ∃ δ ∈ S, ∃ e ∈ J δ, v ∈ T.A e := by
  simp [Site.letters]

namespace Filling

variable (F : Filling T D E n J) (hT : T.Valid E n) (hD : D.Valid T E n m)
include F

theorem letters_card (hT : T.Valid E n) {S : Finset (Request.Task V Cell)} (hS : S ⊆ D.tasks) :
    (#(T.letters J S) : ℝ) ≤ 3 * ∑ δ ∈ S, D.cost E n δ := by
  have h1 : #(T.letters J S) ≤ ∑ δ ∈ S, #(J δ) * 3 :=
    card_biUnion_le.trans (sum_le_sum fun δ _ => card_biUnion_le_card_mul _ _ _ fun e _ => (hT.three e).le)
  calc (#(T.letters J S) : ℝ) ≤ ∑ δ ∈ S, (#(J δ) : ℝ) * 3 := by exact_mod_cast h1
    _ ≤ ∑ δ ∈ S, D.cost E n δ * 3 := sum_le_sum fun δ hδ => by linarith [F.card δ (hS hδ)]
    _ = _ := by rw [← sum_mul, mul_comm]

/-- A letter which is not an own letter of the task is not forbidden for it. -/
theorem guest {δ : Request.Task V Cell} (hδ : δ ∈ D.tasks) {e : Cell} (he : e ∈ J δ) {v : V} (hv : v ∈ T.A e)
    (ho : v ∉ D.ownT δ) : v ∉ D.base T E n (D.stage E δ) := fun hb =>
  ho (F.base δ hδ e he (mem_inter.mpr ⟨hv, hb⟩))

include hD

/-- The tasks below the last layer. -/
def _root_.Duplex.Patch.Request.early (D : Request V Cell) (E : Exps) (m : ℕ) : Finset (Request.Task V Cell) :=
  {δ ∈ D.tasks | D.stage E δ ≤ E.s m - 5 * E.b}

/-- A letter which is used freely and which is a pivot, or a mark with a real place, is used by an early task. -/
theorem guest_early {v : V} (hv : v ∈ T.letters J D.tasks) (hg : 1 ≤ ∑ δ ∈ D.tasks with v ∉ D.ownT δ, T.hit J δ v)
    (hp : (∃ q ∈ D.need, v ∈ D.own q) ∨ v ∉ T.X ∧ ∃ k q, D.place v k = some q) :
    v ∈ T.letters J (D.early E m) := by
  obtain ⟨δ, hδ, h0⟩ := exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.mp hg)
  obtain ⟨hδ, ho⟩ := mem_filter.mp hδ
  obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
  obtain ⟨he, hve⟩ := mem_filter.mp he
  refine mem_letters.mpr ⟨δ, mem_filter.mpr ⟨hδ, ?_⟩, e, he, hve⟩
  have hb := F.guest hδ he hve ho
  simp only [Request.base, mem_union, mem_filter, mem_univ, true_and, not_or] at hb
  obtain ⟨⟨⟨-, h3⟩, h4⟩, -⟩ := hb
  rcases hp with ⟨q, hq, hvq⟩ | ⟨hX, k, q, hk⟩
  · have h5 : ¬ E.s (D.lev q) ≤ D.stage E δ + 5 * E.b := fun h => h3 ⟨q, hq, hvq, h⟩
    have h6 := E.s_mono (hD.lev_dem q (hD.need_sub hq))
    linarith
  · have h5 : ¬ E.s (D.lev q) ≤ D.stage E δ + 5 * E.b := fun h => h4 ⟨hX, k, q, hk, h⟩
    have h6 := E.s_mono (hD.lev_place v k q hk)
    linarith

/-- Off the marks, a letter is used once freely, and by its own demands. -/
theorem deg_off {v : V} (hT : T.Valid E n) (hv : v ∉ T.marks) : T.deg (D.cells T J) v ≤
    ∑ δ ∈ D.tasks with v ∉ D.ownT δ, T.hit J δ v + #{q ∈ D.need | v ∈ D.own q} := by
  have h1 : ∑ δ ∈ D.tasks with ¬ v ∉ D.ownT δ, T.hit J δ v ≤ #{q ∈ D.need | v ∈ D.own q} := by
    rw [sum_filter, Request.tasks, sum_disjSum, card_filter]
    have h2 : ∑ p : V × Fin 2 × Fin 2 with D.NormalAt p.1 p.2.1,
        (if ¬ v ∉ D.ownT (.inr p) then T.hit J (.inr p) v else 0) = 0 := sum_eq_zero fun p hp => by
      refine if_neg (not_not.mpr fun h => hv ?_)
      obtain ⟨q, hq, -⟩ := (mem_filter.mp hp).2
      rw [mem_singleton.mp h]
      exact (hD.place_marks _ _ q hq).1
    rw [h2, add_zero]
    refine sum_le_sum fun q hq => ?_
    by_cases h : v ∈ D.own q
    · rw [if_pos (show ¬ v ∉ D.ownT (.inl q) from not_not.mpr h), if_pos h]
      exact F.hit_le (mem_need_tasks.mpr hq) v
    · rw [if_neg (show ¬ ¬ v ∉ D.ownT (.inl q) from not_not.mpr h), if_neg h]
  rw [F.deg_cells hT]
  refine (sum_le_sum_of_subset (D.used_sub T J)).trans ?_
  rw [← sum_filter_add_sum_filter_not D.tasks (fun δ => v ∉ D.ownT δ)]
  exact Nat.add_le_add_left h1 _

theorem letter_of_deg (hT : T.Valid E n) {v : V} (hv : 0 < T.deg (D.cells T J) v) : v ∈ T.letters J D.tasks := by
  obtain ⟨e, he⟩ := card_pos.mp hv
  obtain ⟨he, hve⟩ := mem_filter.mp he
  obtain ⟨δ, hδ, he⟩ := mem_biUnion.mp he
  exact mem_letters.mpr ⟨δ, D.used_sub T J hδ, e, he, hve⟩

/-- A double pivot is never used freely. -/
theorem double_guest {v : V} (hv : 2 ≤ #{q ∈ D.need | v ∈ D.own q}) :
    ∑ δ ∈ D.tasks with v ∉ D.ownT δ, T.hit J δ v = 0 := by
  refine sum_eq_zero fun δ hδ => ?_
  obtain ⟨hδ, ho⟩ := mem_filter.mp hδ
  by_contra h0
  obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
  obtain ⟨he, hve⟩ := mem_filter.mp he
  refine F.guest hδ he hve ho ?_
  simp only [Request.base, mem_union, mem_filter, mem_univ, true_and]
  exact .inl (.inl (.inl (.inr hv)))

/-- No cell has a letter of `X₀`. -/
theorem off_X₀ (hT : T.Valid E n) {δ : Request.Task V Cell} (hδ : δ ∈ D.tasks) {e : Cell} (he : e ∈ J δ) :
    e ∉ T.C ∧ Disjoint (T.A e) T.X₀ := by
  have h := F.real δ hδ
  cases δ with
  | inl q =>
    have := hD.ent_spec q (mem_need_tasks.mp hδ) e (h.1 he)
    exact ⟨this.1, this.2.1⟩
  | inr p =>
    obtain ⟨q, e₁, hq, -, hJ, hC, hm, -⟩ := h
    rw [hJ, mem_singleton] at he
    subst he
    refine ⟨hC, disjoint_left.mpr fun w hw hX => (hD.place_marks _ _ q hq).2.1 ?_⟩
    have h1 : w ∈ T.A e ∩ T.marks := mem_inter.mpr ⟨hw, hT.X_sub (hT.X₀_sub hX)⟩
    rw [hm, mem_singleton] at h1
    exact h1 ▸ hX

theorem deg_X₀ (hT : T.Valid E n) {v : V} (hv : v ∈ T.X₀) : T.deg (D.cells T J) v = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun {e} he hve => ?_)
  obtain ⟨δ, hδ, he⟩ := mem_biUnion.mp he
  exact disjoint_left.mp (F.off_X₀ hD hT (D.used_sub T J hδ) he).2 hve hv

/-- **Degree two on the other true marks.** -/
theorem deg_X (hT : T.Valid E n) {v : V} (hv : v ∈ T.X) (h0 : v ∉ T.X₀) : T.deg (D.cells T J) v = 2 := by
  have hp := hD.place_X v hv h0
  obtain ⟨q₀, p0⟩ := Option.isSome_iff_exists.mp (hp 0)
  obtain ⟨q₁, p1⟩ := Option.isSome_iff_exists.mp (hp 1)
  rw [F.deg_mark hD hT (hT.X_sub hv), Fin.sum_univ_two, F.fill_place hD p0, F.fill_place hD p1]
  exact hD.wanted_full hp

/-- At the marks: degree at most two, and a mark of degree two has two real places or an early arrival. -/
theorem deg_marks (hT : T.Valid E n) {v : V} (hv : v ∈ T.marks) : T.deg (D.cells T J) v ≤ 2 ∧
    (v ∉ T.X → T.deg (D.cells T J) v = 2 → (∀ k, (D.place v k).isSome) ∨ v ∈ T.letters J (D.early E m)) := by
  have hdeg := F.deg_mark hD hT hv
  have harr := F.need_hits_le hD hv
  rw [← F.arrivals_add hD] at harr
  by_cases hp : ∀ k, (D.place v k).isSome
  · obtain ⟨q₀, p0⟩ := Option.isSome_iff_exists.mp (hp 0)
    obtain ⟨q₁, p1⟩ := Option.isSome_iff_exists.mp (hp 1)
    rw [Fin.sum_univ_two, F.fill_place hD p0, F.fill_place hD p1, hD.wanted_full hp] at hdeg
    exact ⟨hdeg.le, fun _ _ => .inl hp⟩
  · push Not at hp
    obtain ⟨k, hk⟩ := hp
    have hk : D.place v k = none := by simpa using hk
    have hk' : D.place v (k + 1 + 1) = none := by
      rw [← hk]; congr 1; omega
    have hsum : T.deg (D.cells T J) v = (D.arrivals T J v k + (D.wanted v k - D.arrivals T J v k)) +
        (D.arrivals T J v (k + 1) + (D.wanted v (k + 1) - D.arrivals T J v (k + 1))) := by
      rw [hdeg, Fin.sum_univ_two]
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rfl
      · rw [add_comm]; rfl
    have harr' : D.arrivals T J v k + D.arrivals T J v (k + 1) ≤ 1 := by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · exact harr
      · rw [add_comm]; exact harr
    rw [hD.wanted_none hk] at hsum
    have hhalf := hD.wanted_half hk'
    refine ⟨by omega, fun hX h2 => .inr ?_⟩
    have hreal : ∃ q, D.place v (k + 1) = some q := by
      cases hq : D.place v (k + 1) with
      | none => rw [hD.wanted_none hq] at hsum; omega
      | some q => exact ⟨q, rfl⟩
    refine F.guest_early hD (F.letter_of_deg hD hT (by omega)) ?_ (.inr ⟨hX, k + 1, hreal⟩)
    have hone : 1 ≤ D.arrivals T J v 0 + D.arrivals T J v 1 := by
      have : k = 0 ∨ k = 1 := by omega
      obtain ⟨q, hq⟩ := hreal
      have h3 := F.fill_place hD hq
      rcases this with rfl | rfl
      · have h5 : (0 : Fin 2) + 1 = 1 := rfl
        rw [h5] at h3 hsum hhalf; omega
      · have h5 : (1 : Fin 2) + 1 = 0 := rfl
        rw [h5] at h3 hsum hhalf; omega
    rw [F.arrivals_add hD] at hone
    refine hone.trans ?_
    rw [Request.tasks, sum_filter, sum_disjSum]
    refine le_add_right (sum_le_sum fun q hq => ?_)
    rw [if_pos (show v ∉ D.ownT (.inl q) from fun h => hD.pivot_marks q hq v h hv)]

theorem deg_le (hT : T.Valid E n) (v : V) : T.deg (D.cells T J) v ≤ 2 := by
  by_cases hv : v ∈ T.marks
  · exact (F.deg_marks hD hT hv).1
  · have h1 := F.deg_off hD hT hv
    have h2 := F.guests_le v
    have h3 := hD.pivot_two v
    by_cases h4 : 2 ≤ #{q ∈ D.need | v ∈ D.own q}
    · rw [F.double_guest hD h4] at h1; omega
    · omega

/-- **The letters of degree two.** -/
theorem full_sub (hT : T.Valid E n) : ({v | v ∉ T.X ∧ T.deg (D.cells T J) v = 2} : Finset V) ⊆
    (({u | 2 ≤ #{q ∈ D.need | u ∈ D.own q}} : Finset V) ∪ ({v | v ∉ T.X ∧ ∀ k, (D.place v k).isSome} : Finset V)) ∪
      T.letters J (D.early E m) := by
  intro v hv
  obtain ⟨hX, h2⟩ := (mem_filter.mp hv).2
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_cases hm : v ∈ T.marks
  · rcases (F.deg_marks hD hT hm).2 hX h2 with h | h
    · exact .inl (.inr ⟨hX, h⟩)
    · exact .inr h
  · have h1 := F.deg_off hD hT hm
    have h3 := F.guests_le v
    by_cases h4 : 2 ≤ #{q ∈ D.need | v ∈ D.own q}
    · exact .inl (.inl h4)
    · have h5 : 0 < #{q ∈ D.need | v ∈ D.own q} := by omega
      obtain ⟨q, hq⟩ := card_pos.mp h5
      obtain ⟨hq, hvq⟩ := mem_filter.mp hq
      exact .inr (F.guest_early hD (F.letter_of_deg hD hT (by omega)) (by omega) (.inl ⟨q, hq, hvq⟩))

/-- **Charge of the letters of the cells.** -/
theorem charge_cells (hT : T.Valid E n) : ∑ v with 0 < T.deg (D.cells T J) v, T.c v ≤
    n ^ᵣ (-E.b / 2) + 3 * ∑ δ ∈ D.tasks, D.cost E n δ * n ^ᵣ (-D.stage E δ - 6 * E.b) := by
  set I : Finset V := {v | (∃ q ∈ D.need, v ∈ D.own q) ∨ ∃ k, (D.place v k).isSome}
  set N : Finset V := D.tasks.biUnion fun δ => (J δ).biUnion fun e => T.A e \ D.ownT δ
  have hsub : ({v | 0 < T.deg (D.cells T J) v} : Finset V) ⊆ I ∪ N := fun v hv => by
    obtain ⟨δ, hδ, e, he, hve⟩ := mem_letters.mp (F.letter_of_deg hD hT (mem_filter.mp hv).2)
    by_cases ho : v ∈ D.ownT δ
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      cases δ with
      | inl q => exact .inl ⟨q, mem_need_tasks.mp hδ, ho⟩
      | inr p =>
        obtain ⟨q, hq, -⟩ := mem_place_tasks.mp hδ
        rw [mem_singleton.mp ho]
        exact .inr ⟨p.2.1, by rw [hq]; rfl⟩
    · exact mem_union_right _ (mem_biUnion.mpr ⟨δ, hδ, mem_biUnion.mpr ⟨e, he, mem_sdiff.mpr ⟨hve, ho⟩⟩⟩)
  have hN : ∑ v ∈ N, T.c v ≤ 3 * ∑ δ ∈ D.tasks, D.cost E n δ * n ^ᵣ (-D.stage E δ - 6 * E.b) := by
    have c0 := hT.c_nonneg
    refine (sum_biUnion_le _ _ c0).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun δ hδ => (sum_biUnion_le _ _ c0).trans ?_
    have h0 : 0 ≤ n ^ᵣ (-D.stage E δ - 6 * E.b) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have h1 : ∀ e ∈ J δ, ∑ v ∈ T.A e \ D.ownT δ, T.c v ≤ 3 * n ^ᵣ (-D.stage E δ - 6 * E.b) := fun e he => by
      refine (sum_le_card_nsmul _ _ (n ^ᵣ (-D.stage E δ - 6 * E.b)) fun v hv => ?_).trans ?_
      · obtain ⟨hv, ho⟩ := mem_sdiff.mp hv
        have := F.guest hδ he hv ho
        simp only [Request.base, mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at this
        exact this.2
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ h0
        exact_mod_cast (card_le_card sdiff_subset).trans (hT.three e).le
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    nlinarith [F.card δ hδ]
  have c0 := hT.c_nonneg
  calc ∑ v with 0 < T.deg (D.cells T J) v, T.c v ≤ ∑ v ∈ I ∪ N, T.c v :=
        sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => c0 v
    _ ≤ ∑ v ∈ I, T.c v + ∑ v ∈ N, T.c v := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun v _ => c0 v)
    _ ≤ _ := add_le_add hD.charge hN

end Filling

end

end Duplex.Patch
