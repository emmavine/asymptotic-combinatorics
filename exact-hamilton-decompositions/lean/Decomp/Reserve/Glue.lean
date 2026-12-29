module

public import Decomp.Finish.Konig

@[expose] public section

/-!
# Gluing matchings, and groups of colours

* `glue`: the arcs are divided into pieces; the piece `π` is a regular bipartite graph between the rows `rp π` and the columns `cp π`, whose degree is the
  number of the colours `CS π`. If for every colour the rows (and the columns) of its pieces form a partition of the vertices, there is one permutation for
  each colour, and at each vertex the colours use different arcs.
* `exists_groups`: colours with prescribed numbers of colours in the last groups.
-/

namespace Decomp.Reserve

open Equiv

theorem glue {V C Pc : Type} [Finite V] [Finite C] (R : Pc → V → V → Prop) (CS : Pc → Set C) (rp cp : Pc → Set V)
    (hs : ∀ π x y, R π x y → x ∈ rp π ∧ y ∈ cp π) (hr : ∀ π, ∀ x ∈ rp π, {y | R π x y}.ncard = Nat.card (CS π))
    (hc : ∀ π, ∀ y ∈ cp π, {x | R π x y}.ncard = Nat.card (CS π)) (pr : ∀ c x, ∃! π, c ∈ CS π ∧ x ∈ rp π) (pc : ∀ c y, ∃! π, c ∈ CS π ∧ y ∈ cp π) :
    ∃ σ : C → Perm V, ∀ π, ∀ x ∈ rp π, (∀ c ∈ CS π, R π x (σ c x)) ∧ Set.InjOn (fun c => σ c x) (CS π) := by
  classical
  have key : ∀ π, ∃ M : CS π → (rp π ≃ cp π), (∀ d (a : rp π), R π a (M d a)) ∧ ∀ a : rp π, Function.Injective fun d => M d a := by
    intro π
    refine konig (D := CS π) (fun (a : rp π) (b : cp π) => R π a b) (fun a => ?_) fun b => ?_
    · rw [← hr π a a.2, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext y
      simp only [Set.mem_image, Set.mem_setOf_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(hs _ _ _ h).2, h⟩⟩
    · rw [← hc π b b.2, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext y
      simp only [Set.mem_image, Set.mem_setOf_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(hs _ _ _ h).1, h⟩⟩
  choose M hM hinj using key
  choose π hπ hπu using pr
  have inj : ∀ c, Function.Injective fun x => ((M (π c x) ⟨c, (hπ c x).1⟩ ⟨x, (hπ c x).2⟩ : cp (π c x)) : V) := by
    intro c x x' h
    simp only at h
    have e : π c x = π c x' := (pc c _).unique ⟨(hπ c x).1, (M (π c x) ⟨c, (hπ c x).1⟩ ⟨x, (hπ c x).2⟩).2⟩
      ⟨(hπ c x').1, by rw [h]; exact (M (π c x') ⟨c, (hπ c x').1⟩ ⟨x', (hπ c x').2⟩).2⟩
    have gen : ∀ (π₁ π₂ : Pc) (h1 : c ∈ CS π₁) (h2 : c ∈ CS π₂) (k1 : x ∈ rp π₁) (k2 : x' ∈ rp π₂), π₁ = π₂ →
        ((M π₁ ⟨c, h1⟩ ⟨x, k1⟩ : cp π₁) : V) = (M π₂ ⟨c, h2⟩ ⟨x', k2⟩ : cp π₂) → x = x' := by
      rintro π₁ _ h1 h2 k1 k2 rfl h
      exact congrArg Subtype.val ((M π₁ ⟨c, h1⟩).injective (Subtype.ext h))
    exact gen _ _ _ _ _ _ e h
  refine ⟨fun c => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj c)), fun ρ x hx => ?_⟩
  have val : ∀ c (hc : c ∈ CS ρ), ((M (π c x) ⟨c, (hπ c x).1⟩ ⟨x, (hπ c x).2⟩ : cp (π c x)) : V) = (M ρ ⟨c, hc⟩ ⟨x, hx⟩ : cp ρ) := by
    intro c hc
    have e : ρ = π c x := hπu c x ρ ⟨hc, hx⟩
    subst e; rfl
  refine ⟨fun c hc => ?_, fun c hc c' hc' h => ?_⟩
  · rw [Equiv.ofBijective_apply, val c hc]; exact hM ρ ⟨c, hc⟩ ⟨x, hx⟩
  · simp only [Equiv.ofBijective_apply] at h
    rw [val c hc, val c' hc'] at h
    exact congrArg Subtype.val (hinj ρ ⟨x, hx⟩ (Subtype.ext h))

/-- **Groups of colours.** `hh 0 ≥ hh 1 ≥ …`; exactly `hh j` colours have a group `≥ j`, for `j ≤ T`. -/
theorem exists_groups (T : ℕ) (hh : ℕ → ℕ) (hm : ∀ j < T, hh (j + 1) ≤ hh j) : ∃ g : Fin (hh 0) → ℕ, (∀ c, g c ≤ T) ∧
    ∀ j ≤ T, ∀ c, j ≤ g c ↔ (c : ℕ) < hh j := by
  classical
  have anti : ∀ i j, i ≤ j → j ≤ T → hh j ≤ hh i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (hm j (by omega)).trans (ih (by omega))
  refine ⟨fun c => Nat.findGreatest (fun j => (c : ℕ) < hh j) T, fun c => Nat.findGreatest_le T, fun j hj c => ⟨fun h => ?_, fun h => Nat.le_findGreatest hj h⟩⟩
  have h1 : (c : ℕ) < hh (Nat.findGreatest (fun j => (c : ℕ) < hh j) T) :=
    Nat.findGreatest_spec (P := fun j => (c : ℕ) < hh j) (Nat.zero_le T) c.2
  exact h1.trans_le (anti _ _ h (Nat.findGreatest_le T))

lemma card_ge {N : ℕ} {k : ℕ} (hk : k ≤ N) {P : Fin N → Prop} (h : ∀ c, P c ↔ (c : ℕ) < k) : Nat.card {c // P c} = k := by
  classical
  let e : {c // P c} ≃ Fin k :=
    { toFun := fun c => ⟨c.1, (h _).1 c.2⟩
      invFun := fun i => ⟨⟨i, i.2.trans_le hk⟩, (h _).2 i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

end Decomp.Reserve
