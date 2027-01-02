module

public import Duplex.Patch.Counts
public import Duplex.Patch.Greedy

@[expose] public section

/-!
# All the tasks are realised
-/

namespace Duplex.Patch
open Finset Scales
open scoped Classical

noncomputable section

variable {V Cell G : Type*} [AddCommGroup G] [Fintype V] [Fintype Cell]

/-- The cells `J δ` realise the task `δ`. -/
def Request.Realises (D : Request V Cell) (T : Site V Cell G) (E : Exps) (n : ℕ) :
    Request.Task V Cell → Finset Cell → Prop
  | .inl q, J => J ⊆ D.ent q ∧ (J : Set Cell).PairwiseDisjoint T.A ∧
      ∑ e ∈ J, D.val T q e - D.val T q q ∈ T.gauge.ball (err E n (D.lev q))
  | .inr (v, k, _), J => ∃ q e, D.place v k = some q ∧ q ∉ D.odd ∧ J = {e} ∧ e ∉ T.C ∧ T.A e ∩ T.marks = {v} ∧
      T.sig e - T.sig q ∈ T.gauge.ball (err E n (D.lev q))

/-- All the tasks are realised, off the forbidden letters, and two tasks meet only in own letters. -/
structure Filling (T : Site V Cell G) (D : Request V Cell) (E : Exps) (n : ℕ)
    (J : Request.Task V Cell → Finset Cell) : Prop where
  real : ∀ δ ∈ D.tasks, D.Realises T E n δ (J δ)
  card : ∀ δ ∈ D.tasks, (#(J δ) : ℝ) ≤ D.cost E n δ
  base : ∀ δ ∈ D.tasks, ∀ e ∈ J δ, T.A e ∩ D.base T E n (D.stage E δ) ⊆ D.ownT δ
  common : ∀ δ ∈ D.tasks, ∀ δ' ∈ D.tasks, δ ≠ δ' → ∀ e ∈ J δ, ∀ e' ∈ J δ', T.A e ∩ T.A e' ⊆ D.ownT δ ∪ D.ownT δ'

variable {T : Site V Cell G} {D : Request V Cell} {E : Exps} {n m : ℕ} {η Q : ℝ}

theorem s₀_le_stage (δ : Request.Task V Cell) : E.s₀ ≤ D.stage E δ := by
  cases δ with
  | inl q =>
    simp only [Request.stage]
    split_ifs
    · expo E
    · exact E.le_s _
  | inr p => exact E.le_s _

theorem cost_nonneg (δ : Request.Task V Cell) : 0 ≤ D.cost E n δ := by
  cases δ with
  | inl q =>
    simp only [Request.cost]
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · exact zero_le_one
  | inr p => exact zero_le_one

variable (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 100 ≤ Q) (hT : T.Valid E n) (hD : D.Valid T E n m)
include h hη hQ hT hD

/-- Each task can be realised off any list of letters of the allowed size. -/
theorem realise_off {δ : Request.Task V Cell} (hδ : δ ∈ D.tasks) {W : Finset V}
    (hW : (#W : ℝ) ≤ n ^ᵣ (D.stage E δ + 10 * E.b)) :
    ∃ J, D.Realises T E n δ J ∧ (#J : ℝ) ≤ D.cost E n δ ∧ ∀ e ∈ J, T.A e ∩ W ⊆ D.ownT δ := by
  have room_lt : ∀ i, n ^ᵣ (E.s i + 10 * E.b) < room E n i := fun i => by
    have h1 := h.absorb (C := 2) (a := E.s i + 10 * E.b) (b := E.s i + 20 * E.b)
      (by have : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _; linarith) (by expo E)
    have := h.pos (E.s i + 10 * E.b)
    unfold room; linarith
  cases δ with
  | inl q =>
    have hq : q ∈ D.need := by simpa [Request.tasks] using hδ
    by_cases hr : q ∈ D.rare
    · obtain ⟨h0, hp, hs⟩ := hD.scarce q hq hr
      simp only [Request.stage, if_pos hr] at hW
      obtain ⟨J, h1, h2, h3, h4, h5⟩ := hs W (hW.trans (h.mono (by expo E)))
      refine ⟨J, ⟨h1, h4, by rw [h0]; exact h5⟩, by simpa [Request.cost, hr] using h2, fun e he => ?_⟩
      rw [disjoint_iff_inter_eq_empty.mp (h3 e he)]
      exact empty_subset _
    · obtain ⟨F, h1, h2, h3, h4⟩ := hD.plenty q hq hr
      simp only [Request.stage, if_neg hr] at hW
      have hlt : #W < #F := by exact_mod_cast hW.trans_lt ((room_lt _).trans_le h2)
      obtain ⟨e, he, hav⟩ := exists_avoid h3 hlt
      exact ⟨{e}, ⟨by simpa using h1 he, by simp, by simpa using h4 e he⟩, by simp [Request.cost, hr], by simpa [Request.ownT] using hav⟩
  | inr p =>
    obtain ⟨v, k, β⟩ := p
    obtain ⟨q, hp, ho⟩ : D.NormalAt v k := by simpa [Request.tasks] using hδ
    obtain ⟨F, h1, h2⟩ := hD.normal v k q hp ho
    have hlt : #W < #F := by
      simp only [Request.stage, Request.levAt, hp, Option.elim_some] at hW
      exact_mod_cast hW.trans_lt ((room_lt _).trans_le h1)
    have hv : ∀ e ∈ F, v ∈ T.A e := fun e he =>
      (mem_inter.mp ((h2 e he).2.1.symm ▸ mem_singleton_self v : v ∈ T.A e ∩ T.marks)).1
    obtain ⟨e, he, hav⟩ := exists_avoid (A := T.A) (own := {v}) (fun e he e' he' hne w hw => by
      by_contra hwv
      have hvw : v ≠ w := fun h => hwv (by simp [h])
      exact hne (hT.linear e e' v w hvw (hv e he) (mem_inter.mp hw).1 (hv e' he') (mem_inter.mp hw).2)) hlt
    exact ⟨{e}, ⟨q, e, hp, ho, rfl, (h2 e he).1, (h2 e he).2.1, (h2 e he).2.2⟩, by simp [Request.cost],
      by simpa [Request.ownT] using hav⟩

/-- **All the tasks together.** -/
theorem exists_filling (hk : #D.kept ≤ 3) : ∃ J, Filling T D E n J := by
  have ht : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  obtain ⟨J, h1, h2⟩ := greedy (A := T.A) D.tasks (D.stage E) D.ownT (fun δ => D.base T E n (D.stage E δ))
    (D.cost E n) (fun δ => n ^ᵣ (D.stage E δ + 10 * E.b)) (D.Realises T E n) (fun e => (hT.three e).le)
    (fun δ hδ W hW => realise_off h hη hQ hT hD hδ hW)
    (fun δ _ => cost_nonneg δ)
    (fun δ _ => by
      have h3 := base_card h hη hQ hD hT hk (s₀_le_stage (D := D) (E := E) δ)
      have h4 := cells_le h hη hQ hD (D.stage E δ)
      exact h.le_add h3 (h.le_const_mul (by linarith) h4 (sum_nonneg fun δ' _ => cost_nonneg δ') le_rfl) (by expo E) (by expo E))
  exact ⟨J, fun δ hδ => (h1 δ hδ).1, fun δ hδ => (h1 δ hδ).2.1, fun δ hδ => (h1 δ hδ).2.2, h2⟩

end

end Duplex.Patch
