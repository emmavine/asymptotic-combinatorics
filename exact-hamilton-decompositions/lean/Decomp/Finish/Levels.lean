module

public import Mathlib
public import Decomp.Words
public import Decomp.Finish.Return

@[expose] public section

/-!
# Levels: stages around a cycle, words of `T` digits

A vertex has a stage in `{0, …, K-1}` and a word of `T` digits modulo three. Arcs advance through the stages, the last stage
being followed by the stage `0`; an arc may skip some stages (the shortened levels), but never a *marked* stage. The
`i`-th decisive transition goes from the stage `pos i` to the stage `pos i + 1`. There, a colour uses either the
deterministic passage (`passFun i`), or a free arc, which changes the digit `i`, keeps the later digits, and does anything on
the earlier ones. A colour of group `g` uses the free arcs at the transitions `i ≤ g` and the deterministic ones at the
transitions `i > g`. All the other arcs keep the digits which matter for the group: those from `g` on, and always the last
one. (In a window, the principal and auxiliary colours may change the other digits; this is necessary to connect the
trajectories of different words having the same last digit.)
-/

namespace Decomp

open Equiv Equiv.Perm Relation

/-- Stages, words, decisive transitions and marked stages. -/
structure LevelData (V : Type*) (K T : ℕ) where
  stage : V → ℕ
  word : V → Fin T → ZMod 3
  pos : Fin T → ℕ
  /-- the stages which no arc skips -/
  marks : Set ℕ
  stage_lt : ∀ v, stage v < K
  pos_mono : StrictMono pos
  pos_lt : ∀ i, pos i + 1 < K
  pos_mem : ∀ i, pos i ∈ marks
  marks_lt : ∀ m ∈ marks, m < K

namespace LevelData

variable {V : Type*} {K T : ℕ} (L : LevelData V K T)

/-- The arc `x → y` advances through the stages without skipping a marked stage. -/
def Advance (x y : V) : Prop :=
  (L.stage x < L.stage y ∧ ∀ m ∈ L.marks, ¬ (L.stage x < m ∧ m < L.stage y)) ∨ (L.stage x + 1 = K ∧ L.stage y = 0)

/-- The digits which a colour of group `g` keeps outside the decisive transitions: from `g` on, and the last one. -/
def Kept (g : ℕ) (i : Fin T) : Prop := g ≤ i ∨ ∀ i', i' ≤ i

/-- The arc `x → y` is allowed for a colour of group `g`. -/
structure Allowed (g : ℕ) (x y : V) : Prop where
  advance : L.Advance x y
  /-- at a decisive transition the arc goes to the next stage -/
  next : ∀ i, L.stage x = L.pos i → L.stage y = L.pos i + 1
  /-- deterministic passage -/
  det : ∀ i, L.stage x = L.pos i → g < i → L.word y = passFun i (L.word x)
  /-- free passage: the digit `i` changes, the later digits are kept -/
  free : ∀ i : Fin T, L.stage x = L.pos i → (i : ℕ) ≤ g → L.word y i ≠ L.word x i ∧ ∀ i', i < i' → L.word y i' = L.word x i'
  ordinary : (∀ i, L.stage x ≠ L.pos i) → ∀ i, Kept g i → L.word y i = L.word x i

variable {L}

/-- Every cycle visits every marked stage. -/
theorem exists_visit {σ : Perm V} (h : ∀ x, L.Advance x (σ x)) {m : ℕ} (hm : m ∈ L.marks) (v : V) :
    ∃ e, L.stage e = m ∧ σ.SameCycle v e := by
  have hmK := L.marks_lt m hm
  have h1 : ∀ (n : ℕ) (v : V), L.stage v + n = m → ∃ e, L.stage e = m ∧ σ.SameCycle v e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨v, by omega, SameCycle.refl _ _⟩
      · rcases h v with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · have := h3 m hm
          obtain ⟨e, he, hc⟩ := ih (m - L.stage (σ v)) (by omega) (σ v) (by omega)
          exact ⟨e, he, (sameCycle_apply_self σ v).trans hc⟩
        · omega
  have h2 : ∀ (n : ℕ) (v : V), L.stage v + n = K → ∃ e, L.stage e ≤ m ∧ σ.SameCycle v e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      rcases h v with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have := L.stage_lt (σ v)
        obtain ⟨e, he, hc⟩ := ih (K - L.stage (σ v)) (by omega) (σ v) (by omega)
        exact ⟨e, he, (sameCycle_apply_self σ v).trans hc⟩
      · exact ⟨σ v, by omega, sameCycle_apply_self σ v⟩
  have := L.stage_lt v
  obtain ⟨e, he, hc⟩ := h2 (K - L.stage v) v (by omega)
  obtain ⟨e', he', hc'⟩ := h1 (m - L.stage e) e (by omega)
  exact ⟨e', he', hc.trans hc'⟩

/-- An arc arrives at the stage following a decisive transition only from this transition. -/
lemma Allowed.stage_iff {g : ℕ} {x y : V} (h : L.Allowed g x y) (j : Fin T) :
    L.stage x = L.pos j ↔ L.stage y = L.pos j + 1 := by
  refine ⟨h.next j, fun hy => ?_⟩
  rcases h.advance with ⟨h1, h2⟩ | ⟨_, h2⟩
  · have := h2 _ (L.pos_mem j)
    omega
  · omega

/-- **The return after the transition `j`** for a colour of group `j`: one turn on the digits after `j`, and the digit
`j` is unchanged. -/
theorem word_return {σ : Perm V} {j : Fin T} (h : ∀ x, L.Allowed j x (σ x)) {x y : V} (hx : L.stage x = L.pos j + 1)
    (hw : Walk {v | L.stage v ≠ L.pos j} σ x y) (hy : L.stage y = L.pos j) :
    (∀ i, j < i → L.word y i = L.word x i + sgn (L.word x) i) ∧ L.word y j = L.word x j := by
  have key : ∀ v, Walk {v | L.stage v ≠ L.pos j} σ x v →
      (∀ i, j < i → L.word v i =
        if L.pos i < L.stage v ∨ L.stage v ≤ L.pos j then L.word x i + sgn (L.word x) i else L.word x i) ∧
      L.word v j = L.word x j := by
    intro v hv
    induction hv with
    | refl =>
      refine ⟨fun i hi => ?_, rfl⟩
      have := L.pos_mono hi
      rw [if_neg (by omega)]
    | @tail v v' _ hstep ih =>
      obtain ⟨hvj, rfl⟩ := hstep
      replace hvj : L.stage v ≠ L.pos j := hvj
      obtain ⟨ih, ihj⟩ := ih
      by_cases hdec : ∃ i₀, L.stage v = L.pos i₀
      · obtain ⟨i₀, hi₀⟩ := hdec
        have hnext := (h v).next i₀ hi₀
        have hne : i₀ ≠ j := fun h => hvj (h ▸ hi₀)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hfree := ((h v).free i₀ hi₀ (Fin.lt_def.1 hlt).le).2
          have := L.pos_mono hlt
          refine ⟨fun i hi => ?_, by rw [hfree j hlt, ihj]⟩
          rw [hfree i (hlt.trans hi), ih i hi, if_pos (by omega), if_pos (by omega)]
        · have hdet := (h v).det i₀ hi₀ (Fin.lt_def.1 hgt)
          have hp0 := L.pos_mono hgt
          refine ⟨fun i hi => ?_, by rw [hdet, passFun_ne hgt.ne, ihj]⟩
          rw [hdet]
          by_cases hii : i = i₀
          · subst hii
            rw [passFun_same, ih i hi, if_neg (by omega), if_pos (by omega)]
            congr 1
            refine sgn_congr fun i' hi' => ?_
            have := L.pos_mono hi'
            rw [ih i' (hi.trans hi'), if_neg (by omega)]
          · rw [passFun_ne hii, ih i hi]
            have h1 : L.pos i ≠ L.pos i₀ := fun h => hii (L.pos_mono.injective h)
            have h2 : (L.pos i < L.stage v ∨ L.stage v ≤ L.pos j) ↔
                (L.pos i < L.stage (σ v) ∨ L.stage (σ v) ≤ L.pos j) := by omega
            simp only [h2]
      · push Not at hdec
        have hw := (h v).ordinary hdec
        refine ⟨fun i hi => ?_, by rw [hw j (.inl le_rfl), ihj]⟩
        rw [hw i (.inl (Fin.lt_def.1 hi).le), ih i hi]
        have h1 := hdec i
        have h2 : (L.pos i < L.stage v ∨ L.stage v ≤ L.pos j) ↔
            (L.pos i < L.stage (σ v) ∨ L.stage (σ v) ≤ L.pos j) := by
          rcases (h v).advance with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · have h5 := h4 _ (L.pos_mem i)
            have h6 := h4 _ (L.pos_mem j)
            omega
          · have h5 := L.pos_lt i
            omega
        simp only [h2]
  obtain ⟨h1, h2⟩ := key y hw
  refine ⟨fun i hi => ?_, h2⟩
  rw [h1 i hi, if_pos (.inr hy.le)]

/-- **The last digit changes between two visits of a window.** The colour uses the free arcs at all the decisive
transitions, and the window starts at a marked stage `a` after all of them. -/
theorem last_digit_ne {σ : Perm V} {g : ℕ} (hg : T ≤ g) (h : ∀ x, L.Allowed g x (σ x)) {l : Fin T} (hl : ∀ i, i ≤ l)
    {a : ℕ} (ha : a ∈ L.marks) (hal : L.pos l < a) {x y : V} (hx : L.stage x = a)
    (hw : Walk {v | L.stage v ≠ a} σ (σ x) y) (hy : L.stage y = a) : L.word y l ≠ L.word x l := by
  have hpos : ∀ i, L.pos i ≤ L.pos l := fun i => L.pos_mono.monotone (hl i)
  have haK := L.marks_lt a ha
  have key : ∀ v, Walk {v | L.stage v ≠ a} σ (σ x) v →
      ((a < L.stage v ∨ L.stage v ≤ L.pos l) ∧ L.word v l = L.word x l) ∨
      ((L.pos l < L.stage v ∧ L.stage v ≤ a) ∧ L.word v l ≠ L.word x l) := by
    intro v hv
    induction hv with
    | refl =>
      left
      have hw := (h x).ordinary fun i => by have := hpos i; omega
      refine ⟨?_, hw l (.inr hl)⟩
      rcases (h x).advance with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    | @tail v v' _ hstep ih =>
      obtain ⟨hva, rfl⟩ := hstep
      replace hva : L.stage v ≠ a := hva
      by_cases hdec : ∃ i₀, L.stage v = L.pos i₀
      · obtain ⟨i₀, hi₀⟩ := hdec
        have hnext := (h v).next i₀ hi₀
        have hfree := (h v).free i₀ hi₀ (by omega)
        have hp := hpos i₀
        have hword : L.word v l = L.word x l := by
          rcases ih with ih | ih
          · exact ih.2
          · omega
        rcases eq_or_lt_of_le (hl i₀) with rfl | hlt
        · exact .inr ⟨by omega, hword ▸ hfree.1⟩
        · have := L.pos_mono hlt
          exact .inl ⟨by omega, by rw [hfree.2 l hlt, hword]⟩
      · push Not at hdec
        have hw := (h v).ordinary hdec l (.inr hl)
        rw [hw]
        have h1 := hdec l
        rcases (h v).advance with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · have h5 := h4 _ (L.pos_mem l)
          have h6 := h4 _ ha
          rcases ih with ih | ih
          · exact .inl ⟨by omega, ih.2⟩
          · exact .inr ⟨by omega, ih.2⟩
        · rcases ih with ih | ih
          · exact .inl ⟨by omega, ih.2⟩
          · omega
  rcases key y hw with h | h
  · omega
  · exact h.2

end LevelData

end Decomp
