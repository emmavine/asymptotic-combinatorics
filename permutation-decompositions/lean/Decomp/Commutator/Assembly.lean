module

public import Mathlib
public import Decomp.Commutator.Construct

@[expose] public section

/-!
# The commutator satisfies the axioms of a gadget, and is connected
-/

namespace Decomp.Commutator

open Equiv Equiv.Perm Relation

/-- The common stages are those of the copies of `H(5,2)`. -/
def commonOf (t : ℕ) : Prop := t % 12 = 0 ∨ t % 12 = 1

lemma stageOf_place (c : Fin 3) {t : ℕ} (ht : t ≤ 313) (w : Fin 10) : stageOf (placeOf c t w) = t := by
  rcases stage_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, r, rfl⟩
  · rw [placeOf_left]; rfl
  · rw [placeOf_right]; rfl
  · rw [placeOf_path]; rfl

lemma placeOf_injective (c : Fin 3) {t : ℕ} (ht : t ≤ 313) : Function.Injective (placeOf c t) := by
  intro w w' h
  rcases stage_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, r, rfl⟩
  · rw [placeOf_left, placeOf_left] at h
    simpa using h
  · rw [placeOf_right, placeOf_right] at h
    simpa using h
  · rw [placeOf_path, placeOf_path] at h
    simpa using h

/-- The colour of a place of a separate stage is determined; so is its wire. -/
lemma placeOf_path_inj {c c' : Fin 3} {i : Fin 26} {r : Fin 10} {w w' : Fin 10}
    (h : placeOf c (12 * i + 2 + r) w = placeOf c' (12 * i + 2 + r) w') : c = c' ∧ w = w' := by
  rw [placeOf_path, placeOf_path] at h
  simpa using h

/-- Transitions out of a stage which is not the entrance of a copy, or into a separate stage. -/
lemma transition_cases {t : ℕ} (ht : t < 313) : (∃ i : Fin 27, t = 12 * i) ∨
    (t % 12 ≠ 0 ∧ ((∃ (i : Fin 26) (r : Fin 10), t = 12 * i + 2 + r) ∨
      ∃ (i : Fin 26) (r : Fin 10), t + 1 = 12 * i + 2 + r)) := by
  rcases stage_cases ht.le with h | ⟨i, rfl⟩ | ⟨i, r, rfl⟩
  · exact .inl h
  · exact .inr ⟨by omega, .inr ⟨⟨i, by omega⟩, 0, by simp⟩⟩
  · exact .inr ⟨by omega, .inl ⟨i, r, rfl⟩⟩

/-- **The commutator** (Lemma 3.1 of the article, parts (ii) and (iii)). -/
def commutator : Gadget Vertex 313 9 where
  stage := stageOf
  common := commonOf
  place := placeOf
  act := actOf
  stage_le b := by
    rcases b with ⟨i, _ | _, a⟩ | ⟨i, c, w, r⟩ <;> simp only [stageOf] <;> omega
  stage_place c t ht w := stageOf_place c ht w
  place_injective c t ht := placeOf_injective c ht
  place_common t ht hc b hb c := by
    rcases b with ⟨i, _ | _, a⟩ | ⟨i, c', w, r⟩
    · subst hb
      exact ⟨(num c i).symm a, by simp only [stageOf]; rw [placeOf_left]; simp⟩
    · subst hb
      exact ⟨(num c i).symm ((F c).symm a), by simp only [stageOf]; rw [placeOf_right]; simp⟩
    · subst hb
      simp only [commonOf, stageOf] at hc
      omega
  place_separate t ht hc b hb := by
    rcases b with ⟨i, _ | _, a⟩ | ⟨i, c', w, r⟩
    · subst hb
      simp only [commonOf, stageOf] at hc
      omega
    · subst hb
      simp only [commonOf, stageOf] at hc
      omega
    · subst hb
      simp only [stageOf]
      refine ⟨c', ⟨w, placeOf_path _ _ _ _⟩, ?_⟩
      rintro c ⟨w', h⟩
      rw [placeOf_path] at h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.1
  common_zero := .inl rfl
  common_last := .inr rfl
  act_ref c t _ := by simp [actOf]
  arcs_same ε t ht x y := by
    rcases transition_cases ht with ⟨i, rfl⟩ | ⟨h0, -⟩
    · have key : ∀ ε : Fin 9 → Bool,
          (∃ c w, placeOf c (12 * i) w = x ∧ placeOf c (12 * i + 1) (actOf ε c (12 * i) w) = y) ↔
          ∃ a b, x = .inl (i, false, a) ∧ y = .inl (i, true, b) ∧ Disjoint (pair a) (pair b) := by
        intro ε
        constructor
        · rintro ⟨c, w, rfl, rfl⟩
          exact ⟨_, _, placeOf_left _ _ _, place_right_act _ _ _ _, (copy_arcs ε i _ _).1 ⟨c, w, rfl, rfl⟩⟩
        · rintro ⟨a, b, rfl, rfl, h⟩
          obtain ⟨c, w, h1, h2⟩ := (copy_arcs ε i a b).2 h
          exact ⟨c, w, by rw [placeOf_left, h1], by rw [place_right_act, h2]⟩
      rw [key ε, ← key fun _ => false]
      simp [actOf]
    · simp [actOf_other _ _ h0]
  arcs_disjoint ε t ht c c' w w' h1 h2 := by
    rcases transition_cases ht with ⟨i, rfl⟩ | ⟨h0, ⟨i, r, rfl⟩ | ⟨i, r, h⟩⟩
    · rw [placeOf_left, placeOf_left] at h1
      rw [place_right_act, place_right_act] at h2
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h1 h2
      rw [h1] at h2
      split_ifs at h2
      · exact G_injective _ _ _ h2
      · exact F_injective _ _ _ h2
    · exact (placeOf_path_inj h1).1
    · rw [actOf_other _ _ h0, actOf_other _ _ h0, h] at h2
      exact (placeOf_path_inj h2).1
  run_aux := run_all_aux
  run_main := run_all_main

/-! ## Connectedness -/

lemma arc_copy (i : Fin 27) (c : Fin 3) (a : Fin 10) :
    commutator.Arc (.inl (i, false, a)) (.inl (i, true, F c a)) := by
  refine ⟨12 * i, by omega, c, (num c i).symm a, ?_, ?_⟩
  · exact (placeOf_left _ _ _).trans (by simp)
  · exact (placeOf_right _ _ _).trans (by simp)

lemma left_connected (i : Fin 27) (a b : Fin 10) :
    EqvGen commutator.Arc (.inl (i, false, a)) (.inl (i, false, b)) := by
  have hstep : ∀ a, EqvGen commutator.Arc (.inl (i, false, a)) (.inl (i, false, ((F 0)⁻¹ * F 1) a)) := by
    intro a
    refine .trans _ _ _ (.rel _ _ (arc_copy i 1 a)) (.symm _ _ ?_)
    have := arc_copy i 0 (((F 0)⁻¹ * F 1) a)
    rw [show F 0 (((F 0)⁻¹ * F 1) a) = F 1 a by simp] at this
    exact .rel _ _ this
  have hpow : ∀ (n : ℕ) a, EqvGen commutator.Arc (.inl (i, false, a)) (.inl (i, false, (((F 0)⁻¹ * F 1) ^ n) a)) := by
    intro n
    induction n with
    | zero => exact fun a => .refl _
    | succ n ih =>
      intro a
      rw [pow_succ', Perm.mul_apply]
      exact .trans _ _ _ (ih a) (hstep _)
  have hcyc : ∀ a b : Fin 10, ∃ n : Fin 10, (((F 0)⁻¹ * F 1) ^ (n : ℕ)) a = b := by
    decide +kernel
  obtain ⟨n, hn⟩ := hcyc a b
  rw [← hn]
  exact hpow n a

lemma copy_connected (i : Fin 27) (s s' : Bool) (a b : Fin 10) :
    EqvGen commutator.Arc (.inl (i, s, a)) (.inl (i, s', b)) := by
  have h : ∀ s a, ∃ a', EqvGen commutator.Arc (.inl (i, s, a)) (.inl (i, false, a')) := by
    rintro (_ | _) a
    · exact ⟨a, .refl _⟩
    · refine ⟨(F 0).symm a, .symm _ _ (.rel _ _ ?_)⟩
      simpa using arc_copy i 0 ((F 0).symm a)
  obtain ⟨a', ha⟩ := h s a
  obtain ⟨b', hb⟩ := h s' b
  exact .trans _ _ _ ha (.trans _ _ _ (left_connected i a' b') (.symm _ _ hb))

/-- A wire is connected at all the stages of a path. -/
lemma wire_connected (c : Fin 3) (w : Fin 10) {t : ℕ} (n : ℕ) (h : t + n ≤ 313) :
    EqvGen commutator.Arc (placeOf c t w) (placeOf c (t + n) w) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .trans _ _ _ (ih (by omega)) (.rel _ _ ⟨t + n, by omega, c, w, rfl, rfl⟩)

/-- The commutator is connected. -/
theorem commutator_connected : commutator.Connected := by
  have hcopy : ∀ (n : ℕ) (hn : n < 27) a, EqvGen commutator.Arc (.inl (0, false, a)) (.inl (⟨n, hn⟩, false, a)) := by
    intro n
    induction n with
    | zero => exact fun _ a => .refl _
    | succ n ih =>
      intro hn a
      refine .trans _ _ _ (ih (by omega) a) ?_
      have h := wire_connected 0 0 (t := 12 * (⟨n, by omega⟩ : Fin 27)) 12 (by simp only; omega)
      rw [placeOf_left, show 12 * ((⟨n, by omega⟩ : Fin 27) : ℕ) + 12 = 12 * ((⟨n + 1, hn⟩ : Fin 27) : ℕ) by
        simp only; ring, placeOf_left] at h
      exact .trans _ _ _ (copy_connected _ _ _ _ _) (.trans _ _ _ h (copy_connected _ _ _ _ _))
  have hall : ∀ x : Vertex, EqvGen commutator.Arc (.inl (0, false, 0)) x := by
    rintro (⟨i, s, a⟩ | ⟨i, c, w, r⟩)
    · exact .trans _ _ _ (hcopy i i.2 0) (copy_connected _ _ _ _ _)
    · have h := wire_connected c w (t := 12 * (⟨i, by omega⟩ : Fin 27)) (2 + r) (by simp only; omega)
      rw [placeOf_left, ← add_assoc, placeOf_path] at h
      exact .trans _ _ _ (hcopy i (by omega) 0) (.trans _ _ _ (copy_connected _ _ _ _ _) h)
  exact fun x y => .trans _ _ _ (.symm _ _ (hall x)) (hall y)

end Decomp.Commutator
