module

public import Mathlib
public import Decomp.Finish.Levels
public import Decomp.Finish.Konig

@[expose] public section

/-!
# Closing the groups of colours at the successive decisive transitions

`σ c` is the factor of the colour `c`, a permutation of the vertices; the factors are disjoint and follow the rules of
`LevelData.Allowed`. At the transition `j`, the free arcs are shared by the colours of group `≥ j`. The extraction hypothesis
`Extraction` (proved in `Decomp/Extract/Levels.lean`) says that these free arcs contain disjoint matchings closing the colours of group `j`,
whatever the return bijections are, provided that they make one turn on the later digits. The remaining free arcs are
redistributed by König's theorem. After all the transitions, every colour of group `< T` is a Hamilton circuit.
-/

namespace Decomp

open Equiv Equiv.Perm Relation

variable {V C : Type*} {K T : ℕ}

/-- The factors `σ c` are disjoint and each one follows the rules of its group. -/
structure Family (L : LevelData V K T) (g : C → ℕ) (σ : C → Perm V) : Prop where
  inj : ∀ x, Function.Injective fun c => σ c x
  allowed : ∀ c x, L.Allowed (g c) x (σ c x)

namespace LevelData

/-- The vertices before and after the transition `j`. -/
abbrev Out (L : LevelData V K T) (j : Fin T) : Type _ := {x // L.stage x = L.pos j}

abbrev In (L : LevelData V K T) (j : Fin T) : Type _ := {y // L.stage y = L.pos j + 1}

/-- The free arcs of the transition `j`: those of the colours of group `≥ j`. -/
def FreeArc (L : LevelData V K T) (g : C → ℕ) (σ : C → Perm V) (j : Fin T) (x y : V) : Prop :=
  L.stage x = L.pos j ∧ ∃ c, (j : ℕ) ≤ g c ∧ σ c x = y

/-- **The extraction hypothesis** at the transition `j`, for the free arcs `E`. The colours of group `j` come back to the
transition by arbitrary bijections `ψ c`, which make one turn on the digits after `j` and keep the digit `j` (so that no free
arc is a loop after identification). Then `E` contains disjoint perfect matchings, one for each of these colours, which
close them into single cycles. -/
def Extraction (L : LevelData V K T) (g : C → ℕ) (j : Fin T) (E : V → V → Prop) : Prop :=
  ∀ ψ : {c // g c = j} → (L.In j ≃ L.Out j),
    (∀ c y, (∀ i, j < i → L.word (ψ c y) i = L.word y i + sgn (L.word y) i) ∧ L.word (ψ c y) j = L.word y j) →
    ∃ M : {c // g c = j} → (L.Out j ≃ L.In j), (∀ c (x : L.Out j), E x (M c x)) ∧
      (∀ x : L.Out j, Function.Injective fun c => M c x) ∧ ∀ c, IsCircuit ((M c).trans (ψ c))

end LevelData

variable {L : LevelData V K T} {g : C → ℕ}

/-- At a decisive transition, the rules only depend on the way the group compares with this transition. -/
lemma LevelData.Allowed.change {g₁ g₂ : ℕ} {x y : V} (h : L.Allowed g₁ x y) {j : Fin T} (hx : L.stage x = L.pos j)
    (hg : ∀ i : Fin T, L.stage x = L.pos i → (g₁ < i ↔ g₂ < i)) : L.Allowed g₂ x y where
  advance := h.advance
  next := h.next
  det i hi hlt := h.det i hi ((hg i hi).2 hlt)
  free i hi hle := h.free i hi (by have := hg i hi; omega)
  ordinary h := absurd hx (h j)

/-- **One group of colours.** The free arcs of the transition `j` are redistributed; the colours of group `j` become
circuits, the colours of group `< j` do not change, and the other arcs do not move. -/
theorem close_group [Finite V] [Finite C] {σ : C → Perm V} (hσ : Family L g σ) (j : Fin T)
    (hE : L.Extraction g j (L.FreeArc g σ j)) :
    ∃ σ' : C → Perm V, Family L g σ' ∧ (∀ c, g c = j → IsCircuit (σ' c)) ∧
      (∀ c x, ¬ (L.stage x = L.pos j ∧ (j : ℕ) ≤ g c) → σ' c x = σ c x) ∧
      ∀ x y, L.stage x = L.pos j → ((∃ c, (j : ℕ) ≤ g c ∧ σ' c x = y) ↔ ∃ c, (j : ℕ) ≤ g c ∧ σ c x = y) := by
  classical
  have hst : ∀ c x, L.stage x = L.pos j ↔ L.stage (σ c x) = L.pos j + 1 := fun c x => (hσ.allowed c x).stage_iff j
  -- the matching of a colour at the transition, and its return
  let P : C → (L.Out j ≃ L.In j) := fun c => (σ c).subtypeEquiv (hst c)
  have hPv : ∀ c x, ((P c x : L.In j) : V) = σ c x := fun c x => rfl
  let O : Set V := {x | L.stage x = L.pos j}
  let ψ : C → (L.In j ≃ L.Out j) := fun c => (P c).symm.trans (ret (σ c) O)
  have hψ : ∀ c x, ψ c (P c x) = ret (σ c) O x := by
    intro c x
    change ret (σ c) O ((P c).symm (P c x)) = _
    rw [Equiv.symm_apply_apply]
  have hψw : ∀ c (y : L.In j), Walk Oᶜ (σ c) y (ψ c y) := by
    intro c y
    obtain ⟨x, rfl⟩ := (P c).surjective y
    rw [hψ]
    exact ret_walk (σ := σ c) (E := O) x
  obtain ⟨M, hME, hMinj, hMc⟩ := hE (fun c => ψ c) (by
    rintro ⟨c, hc⟩ y
    exact L.word_return (fun x => hc ▸ hσ.allowed c x) y.2 (hψw c y) (ψ c y).2)
  -- exchange inside the free arcs
  let Q := {c // (j : ℕ) ≤ g c}
  obtain ⟨N, hNM, hNinj, hNr⟩ := exists_exchange (Q := Q) (fun q => P q)
    (fun x q q' h => Subtype.ext (hσ.inj x (congrArg Subtype.val h))) (fun q => g q = j)
    (fun q => M ⟨q, q.2⟩) (fun x q q' h => by
      have := congrArg Subtype.val (hMinj x h)
      exact Subtype.ext (Subtype.ext this)) (fun q x => by
      obtain ⟨_, c, hc, h⟩ := hME ⟨q, q.2⟩ x
      exact ⟨⟨c, hc⟩, Subtype.ext h⟩)
  let σ' : C → Perm V := fun c => if h : (j : ℕ) ≤ g c then splice (σ c) (hst c) (N ⟨c, h⟩) else σ c
  have hlt : ∀ c, ¬ (j : ℕ) ≤ g c → σ' c = σ c := fun c h => dif_neg h
  have hoff : ∀ c x, L.stage x ≠ L.pos j → σ' c x = σ c x := by
    intro c x hx
    by_cases h : (j : ℕ) ≤ g c
    · simp only [σ', dif_pos h]
      exact splice_of_notMem _ _ _ hx
    · rw [hlt c h]
  have hon : ∀ c (h : (j : ℕ) ≤ g c) (x : L.Out j), σ' c x = N ⟨c, h⟩ x := by
    intro c h x
    simp only [σ', dif_pos h]
    exact splice_of_mem (p := fun x => L.stage x = L.pos j) _ _ _ x.2
  have hoff' : ∀ c x, ¬ (L.stage x = L.pos j ∧ (j : ℕ) ≤ g c) → σ' c x = σ c x := by
    intro c x h
    by_cases hx : L.stage x = L.pos j
    · rw [hlt c fun h' => h ⟨hx, h'⟩]
    · exact hoff c x hx
  have harcs : ∀ x y, L.stage x = L.pos j →
      ((∃ c, (j : ℕ) ≤ g c ∧ σ' c x = y) ↔ ∃ c, (j : ℕ) ≤ g c ∧ σ c x = y) := by
    intro x y hx
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨q, hq⟩ := (hNr ⟨x, hx⟩ (N ⟨c, hc⟩ ⟨x, hx⟩)).1 ⟨_, rfl⟩
      exact ⟨q, q.2, (congrArg Subtype.val hq).trans (hon c hc ⟨x, hx⟩).symm⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨q, hq⟩ := (hNr ⟨x, hx⟩ (P c ⟨x, hx⟩)).2 ⟨⟨c, hc⟩, rfl⟩
      exact ⟨q, q.2, (hon q q.2 ⟨x, hx⟩).trans (congrArg Subtype.val hq)⟩
  have hfam : Family L g σ' := by
    constructor
    · intro x c c' h
      simp only at h
      by_cases hx : L.stage x = L.pos j
      · by_cases hc : (j : ℕ) ≤ g c <;> by_cases hc' : (j : ℕ) ≤ g c'
        · rw [hon c hc ⟨x, hx⟩, hon c' hc' ⟨x, hx⟩] at h
          exact congrArg Subtype.val (hNinj ⟨x, hx⟩ (Subtype.ext h))
        · obtain ⟨d, hd, hd'⟩ := (harcs x _ hx).1 ⟨c, hc, rfl⟩
          rw [hlt c' hc', ← hd'] at h
          exact absurd (hσ.inj x h ▸ hd) hc'
        · obtain ⟨d, hd, hd'⟩ := (harcs x _ hx).1 ⟨c', hc', rfl⟩
          rw [hlt c hc, ← hd'] at h
          exact absurd (hσ.inj x h ▸ hd) hc
        · rw [hlt c hc, hlt c' hc'] at h
          exact hσ.inj x h
      · rw [hoff c x hx, hoff c' x hx] at h
        exact hσ.inj x h
    · intro c x
      by_cases hx : L.stage x = L.pos j ∧ (j : ℕ) ≤ g c
      · obtain ⟨d, hd, hd'⟩ := (harcs x _ hx.1).1 ⟨c, hx.2, rfl⟩
        rw [← hd']
        refine (hσ.allowed d x).change hx.1 fun i hi => ?_
        obtain rfl : i = j := L.pos_mono.injective (hi.symm.trans hx.1)
        omega
      · rw [hoff' c x hx]
        exact hσ.allowed c x
  refine ⟨σ', hfam, fun c hc => ?_, hoff', harcs⟩
  -- the colours of group `j` are closed
  refine isCircuit_of_ret (E := O) ?_ fun v => L.exists_visit (fun x => (hfam.allowed c x).advance) (L.pos_mem j) v
  have hret : ret (σ' c) O = (M ⟨c, hc⟩).trans (ψ c) := by
    ext1 x
    refine ret_eq ?_
    rw [hon c hc.ge x, hNM ⟨c, hc.ge⟩ hc]
    exact (hψw c _).congr fun a ha => (hoff c a ha).symm
  rw [hret]
  exact hMc ⟨c, hc⟩

/-- **All the groups of colours.** If the extraction hypothesis holds at every decisive transition for the free arcs of the
initial family `σ₀`, all the colours of group `< T` can be made circuits, without changing the set of all the arcs, nor any
factor outside the decisive transitions. -/
theorem close_groups [Finite V] [Finite C] {σ₀ : C → Perm V} (hσ₀ : Family L g σ₀)
    (hE : ∀ j, L.Extraction g j (L.FreeArc g σ₀ j)) :
    ∃ σ : C → Perm V, Family L g σ ∧ (∀ c, g c < T → IsCircuit (σ c)) ∧
      (∀ c x, (∀ i, L.stage x ≠ L.pos i) → σ c x = σ₀ c x) ∧ ∀ x y, (∃ c, σ c x = y) ↔ ∃ c, σ₀ c x = y := by
  have key : ∀ n ≤ T, ∃ σ : C → Perm V, Family L g σ ∧ (∀ c, g c < n → IsCircuit (σ c)) ∧
      (∀ c x, (∀ i, L.stage x ≠ L.pos i) → σ c x = σ₀ c x) ∧ (∀ x y, (∃ c, σ c x = y) ↔ ∃ c, σ₀ c x = y) ∧
      ∀ j x y, L.FreeArc g σ j x y ↔ L.FreeArc g σ₀ j x y := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨σ₀, hσ₀, fun c hc => absurd hc (Nat.not_lt_zero _), fun _ _ _ => rfl,
        fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨σ, h1, h2, h3, h4, h5⟩ := ih (by omega)
      let j : Fin T := ⟨n, by omega⟩
      have hEj : L.Extraction g j (L.FreeArc g σ j) := by
        have : L.FreeArc g σ j = L.FreeArc g σ₀ j := by
          ext x y
          exact h5 j x y
        rw [this]
        exact hE j
      obtain ⟨σ', f1, f2, f3, f4⟩ := close_group h1 j hEj
      refine ⟨σ', f1, fun c hc => ?_, fun c x hx => ?_, fun x y => ?_, fun i x y => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
        · have : σ' c = σ c := Equiv.ext fun x => f3 c x fun h => by
            have : n ≤ g c := h.2
            omega
          rw [this]
          exact h2 c hc
        · exact f2 c hc
      · rw [f3 c x fun h => hx j h.1]
        exact h3 c x hx
      · rw [← h4]
        by_cases hx : L.stage x = L.pos j
        · have h6 := f4 x y hx
          constructor
          · rintro ⟨c, hc⟩
            by_cases hj : (j : ℕ) ≤ g c
            · obtain ⟨d, -, hd⟩ := h6.1 ⟨c, hj, hc⟩
              exact ⟨d, hd⟩
            · exact ⟨c, by rw [← f3 c x fun h => hj h.2, hc]⟩
          · rintro ⟨c, hc⟩
            by_cases hj : (j : ℕ) ≤ g c
            · obtain ⟨d, -, hd⟩ := h6.2 ⟨c, hj, hc⟩
              exact ⟨d, hd⟩
            · exact ⟨c, by rw [f3 c x fun h => hj h.2, hc]⟩
        · exact exists_congr fun c => by rw [f3 c x fun h => hx h.1]
      · rw [← h5]
        refine and_congr_right fun hx => ?_
        by_cases hij : i = j
        · subst hij
          exact f4 x y hx
        · exact exists_congr fun c => by
            rw [f3 c x fun h => hij (L.pos_mono.injective (hx.symm.trans h.1))]
  obtain ⟨σ, h1, h2, h3, h4, -⟩ := key T le_rfl
  exact ⟨σ, h1, h2, h3, h4⟩

end Decomp
