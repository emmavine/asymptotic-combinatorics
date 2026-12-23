module

public import RibbonTilings.Words

/-!
# Sequences of legal steps on lists of colours, and how to compose them
-/

@[expose] public section

open List

namespace RibbonTilings

variable {n : ℕ}

/-- `h` performs `T` legal steps of the schedule `δ`, starting at a time divisible by `n`. -/
def Walk (δ : ℕ → Bool) (T : ℕ) (h : ℕ → List (Fin n)) : Prop :=
  ∀ i < T, LS (δ i) (i % n) (h i) (h (i + 1))

/-- Concatenation of two sequences, the first one of length `T`. -/
def glue {α : Type*} (T : ℕ) (f g : ℕ → α) : ℕ → α := fun i => if i < T then f i else g (i - T)

lemma glue_left {α : Type*} {T : ℕ} {f g : ℕ → α} {i : ℕ} (h : i < T) : glue T f g i = f i :=
  if_pos h

lemma glue_right {α : Type*} {T : ℕ} {f g : ℕ → α} (i : ℕ) : glue T f g (T + i) = g i := by
  unfold glue
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

lemma glue_le {α : Type*} {T : ℕ} {f g : ℕ → α} (e : f T = g 0) {i : ℕ} (h : i ≤ T) :
    glue T f g i = f i := by
  rcases h.lt_or_eq with h | h
  · exact glue_left h
  · subst h
    have := glue_right (T := i) (f := f) (g := g) 0
    rw [Nat.add_zero] at this
    rw [this, e]

lemma Walk.glue {δ1 δ2 : ℕ → Bool} {T1 T2 : ℕ} {h1 h2 : ℕ → List (Fin n)} (w1 : Walk δ1 T1 h1)
    (w2 : Walk δ2 T2 h2) (e : h1 T1 = h2 0) (hn : n ∣ T1) :
    Walk (RibbonTilings.glue T1 δ1 δ2) (T1 + T2) (RibbonTilings.glue T1 h1 h2) := by
  intro i hi
  by_cases h : i < T1
  · rw [glue_left h, glue_le e h.le, glue_le e (Nat.succ_le_of_lt h)]
    exact w1 i h
  · obtain ⟨j, rfl⟩ : ∃ j, i = T1 + j := ⟨i - T1, by omega⟩
    rw [glue_right, glue_right, Nat.add_assoc, glue_right]
    obtain ⟨q, hq⟩ := hn
    rw [hq, Nat.mul_add_mod]
    exact w2 j (by omega)

lemma Walk.const (δ : ℕ → Bool) (T : ℕ) (w : List (Fin n)) : Walk δ T fun _ => w :=
  fun _ _ => LS.refl _ _ _

lemma Walk.append {δ : ℕ → Bool} {T : ℕ} {h1 h2 : ℕ → List (Fin n)} (w1 : Walk δ T h1)
    (w2 : Walk δ T h2) : Walk δ T fun i => h1 i ++ h2 i :=
  fun i hi => (w1 i hi).append (w2 i hi)

/-- `w'` can be reached from `w` with `δ = 0` in a number of steps divisible by `n`. -/
def Reach (w w' : List (Fin n)) : Prop :=
  ∃ k h, h 0 = w ∧ h (n * k) = w' ∧ Walk (fun _ => false) (n * k) h ∧ ∀ i, (h i).Perm w

lemma Reach.refl (w : List (Fin n)) : Reach w w :=
  ⟨0, fun _ => w, rfl, rfl, Walk.const _ _ _, fun _ => Perm.refl _⟩

lemma Reach.trans {a b c : List (Fin n)} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨k1, f, f0, f1, wf, pf⟩ := h1
  obtain ⟨k2, g, g0, g1, wg, pg⟩ := h2
  have ab : b.Perm a := f1 ▸ pf (n * k1)
  have e : f (n * k1) = g 0 := f1.trans g0.symm
  refine ⟨k1 + k2, RibbonTilings.glue (n * k1) f g, ?_, ?_, ?_, fun i => ?pm⟩
  case pm =>
    unfold RibbonTilings.glue
    split_ifs
    · exact pf _
    · exact (pg _).trans ab
  · rw [glue_le e (Nat.zero_le _), f0]
  · rw [Nat.mul_add, glue_right, g1]
  · have := wf.glue wg e (dvd_mul_right _ _)
    rw [Nat.mul_add]
    have c : RibbonTilings.glue (n * k1) (fun _ => false) (fun _ => false) = fun _ : ℕ => false := by
      funext i; unfold RibbonTilings.glue; split_ifs <;> rfl
    rwa [c] at this

lemma Reach.cons (c : Fin n) {a b : List (Fin n)} (h : Reach a b) : Reach (c :: a) (c :: b) := by
  obtain ⟨k, f, f0, f1, wf, pf⟩ := h
  exact ⟨k, fun i => c :: f i, by simp [f0], by simp [f1], fun i hi => (wf i hi).cons c,
    fun i => (pf i).cons c⟩

/-- Words with the same letters are connected. -/
theorem Reach.of_perm {w w' : List (Fin n)} (h : w.Perm w') : Reach w w' := by
  induction h with
  | nil => exact Reach.refl _
  | cons c _ ih => exact ih.cons c
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | swap x y l =>
    by_cases hxy : y = x
    · rw [hxy]; exact Reach.refl _
    refine ⟨1, fun i => if i ≤ x.val then y :: x :: l else x :: y :: l, by simp, ?_, ?_, ?pm⟩
    case pm =>
      intro i
      dsimp only
      split_ifs
      · exact Perm.refl _
      · exact Perm.swap _ _ _
    · simp [not_le.2 x.isLt]
    · intro i hi
      rw [Nat.mul_one] at hi
      rw [Nat.mod_eq_of_lt hi]
      dsimp only
      rcases lt_trichotomy i x.val with h1 | h1 | h1
      · rw [if_pos h1.le, if_pos (Nat.succ_le_of_lt h1)]; exact LS.refl _ _ _
      · rw [if_pos h1.le, if_neg (by omega), h1]
        exact LS.swap y x rfl (fun e => hxy (Fin.ext e)) l
      · rw [if_neg (by omega), if_neg (by omega)]; exact LS.refl _ _ _

/-- A connection of prescribed length can be lengthened. -/
lemma Reach.pad {w w' : List (Fin n)} (h : Reach w w') : ∃ k0, ∀ k, k0 ≤ k →
    ∃ f, f 0 = w ∧ f (n * k) = w' ∧ Walk (fun _ => false) (n * k) f ∧ ∀ i, (f i).Perm w := by
  obtain ⟨k0, f, f0, f1, wf, pf⟩ := h
  refine ⟨k0, fun k hk => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = k0 + d := ⟨k - k0, by omega⟩
  have e : f (n * k0) = (fun _ : ℕ => w') 0 := f1
  refine ⟨RibbonTilings.glue (n * k0) f fun _ => w', ?_, ?_, ?_, fun i => ?_⟩
  · rw [glue_le e (Nat.zero_le _), f0]
  · rw [Nat.mul_add, glue_right]
  · have := wf.glue (Walk.const (fun _ => false) (n * d) w') e (dvd_mul_right _ _)
    rw [Nat.mul_add]
    have c : RibbonTilings.glue (n * k0) (fun _ => false) (fun _ => false) = fun _ : ℕ => false := by
      funext i; unfold RibbonTilings.glue; split_ifs <;> rfl
    rwa [c] at this
  · unfold RibbonTilings.glue
    split_ifs
    · exact pf _
    · exact f1 ▸ pf _

/-- Reversing all words exchanges the two directions. -/
lemma Walk.reverse {δ : ℕ → Bool} {T : ℕ} {h : ℕ → List (Fin n)} (w : Walk δ T h) :
    Walk (fun i => !δ i) T fun i => (h i).reverse := by
  intro i hi
  have := w i hi
  show LS (!δ i) (i % n) (h i).reverse (h (i + 1)).reverse
  cases hd : δ i <;> rw [hd] at this
  · exact this.reverse
  · exact this.reverse'

end RibbonTilings
