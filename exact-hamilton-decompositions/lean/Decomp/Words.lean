module

public import Mathlib
public import Decomp.Circuit

@[expose] public section

/-!
# The cyclic order on words and on their suffixes (Lemma 10.1 of the article)

A word is a function `z : ι → ZMod 3` on a finite linear order `ι` (the digits, `Fin T` in the application). One turn
through the deterministic passages changes every digit `z i` by `-1` if all the later digits are zero and by `+1`
otherwise. The turn is a circuit on the words, and on the suffixes: a suffix is a word on `{i // j < i}`.
-/

namespace Decomp

open Equiv Equiv.Perm

section Turn

variable {ι : Type*} [LinearOrder ι]

/-- The increment of the digit `i`: `-1` if all the digits after `i` are zero, `+1` otherwise. -/
noncomputable def sgn (z : ι → ZMod 3) (i : ι) : ZMod 3 := by
  classical exact if ∀ i', i < i' → z i' = 0 then -1 else 1

lemma sgn_eq_of_iff {ι' : Type*} [LinearOrder ι'] {z : ι → ZMod 3} {z' : ι' → ZMod 3} {i : ι} {j : ι'}
    (h : (∀ i', i < i' → z i' = 0) ↔ ∀ i', j < i' → z' i' = 0) : sgn z i = sgn z' j := by
  classical
  unfold sgn
  by_cases h1 : ∀ i', i < i' → z i' = 0
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (h.2 h2)]

lemma sgn_congr {z z' : ι → ZMod 3} {i : ι} (h : ∀ i', i < i' → z i' = z' i') : sgn z i = sgn z' i :=
  sgn_eq_of_iff (forall₂_congr fun i' hi' => by rw [h i' hi'])

/-- One deterministic turn: all the digits are updated, each one reading the *old* later digits. -/
noncomputable def turnFun (z : ι → ZMod 3) : ι → ZMod 3 := fun i => z i + sgn z i

lemma turnFun_injective [Finite ι] : Function.Injective (turnFun : (ι → ZMod 3) → ι → ZMod 3) := by
  intro z z' h
  have hwf : WellFounded ((· > ·) : ι → ι → Prop) := wellFounded_gt
  funext i
  induction i using hwf.induction with
  | h i ih =>
    have h1 := congrFun h i
    simp only [turnFun] at h1
    rw [sgn_congr (z' := z') fun i' hi' => ih i' hi'] at h1
    exact add_right_cancel h1

/-- One deterministic turn, as a permutation of the words. -/
noncomputable def turn (ι : Type*) [LinearOrder ι] [Finite ι] : Perm (ι → ZMod 3) :=
  Equiv.ofBijective turnFun (Finite.injective_iff_bijective.1 turnFun_injective)

@[simp] lemma turn_apply [Finite ι] (z : ι → ZMod 3) (i : ι) : turn ι z i = z i + sgn z i := rfl

/-- The increment of the first digit, as a function of the other digits. -/
lemma sum_signs (n : ℕ) :
    ∑ w : Fin n → ZMod 3, (if w = 0 then (-1 : ZMod 3) else 1) = if n = 0 then -1 else 1 := by
  classical
  have h1 : ∀ w : Fin n → ZMod 3, (if w = 0 then (-1 : ZMod 3) else 1) = 1 + if w = 0 then -2 else 0 := by
    intro w
    split_ifs <;> decide
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
  split_ifs with h
  · subst h
    decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    push_cast
    rw [show (3 : ZMod 3) = 0 from rfl, pow_succ, mul_zero]
    decide

lemma isCircuit_turn_fin (n : ℕ) : IsCircuit (turn (Fin n)) := by
  induction n with
  | zero =>
    intro x y
    rw [Subsingleton.elim y x]
  | succ n ih =>
    have hsk : IsCircuit (skew (turn (Fin n)) fun w => if w = 0 then (-1 : ZMod 3) else 1) := by
      refine isCircuit_skew ih _ fun d => ?_
      rw [sum_signs]
      split_ifs
      · exact ⟨(-d).val, by simp⟩
      · exact ⟨d.val, by simp⟩
    refine hsk.of_project (fun p => (Fin.cons p.2 p.1 : Fin (n + 1) → ZMod 3)) ?_ ?_
    · rintro ⟨w, d⟩
      have : turn (Fin (n + 1)) (Fin.cons d w) =
          (Fin.cons (d + if w = 0 then (-1 : ZMod 3) else 1) (turn (Fin n) w) : Fin (n + 1) → ZMod 3) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [turn_apply, Fin.cons_zero, Fin.cons_zero]
          congr 1
          unfold sgn
          have : (∀ i' : Fin (n + 1), 0 < i' → (Fin.cons d w : Fin (n + 1) → ZMod 3) i' = 0) ↔ w = 0 := by
            constructor
            · intro h
              funext i
              simpa using h i.succ (Fin.succ_pos i)
            · rintro rfl i' hi'
              obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi'.ne'
              simp
          simp only [this]
        · rw [turn_apply, Fin.cons_succ, Fin.cons_succ, turn_apply]
          congr 1
          refine sgn_eq_of_iff ?_
          have : (∀ i' : Fin (n + 1), i.succ < i' → (Fin.cons d w : Fin (n + 1) → ZMod 3) i' = 0) ↔
              ∀ i', i < i' → w i' = 0 := by
            constructor
            · intro h i' hi'
              simpa using h i'.succ (Fin.succ_lt_succ_iff.2 hi')
            · intro h i' hi'
              obtain ⟨i'', rfl⟩ := Fin.exists_succ_eq.2 ((Fin.succ_pos i).trans hi').ne'
              simpa using h i'' (Fin.succ_lt_succ_iff.1 hi')
          exact this
      have h := sameCycle_apply_self (turn (Fin (n + 1))) (Fin.cons d w)
      rwa [this] at h
    · intro v
      exact ⟨(Fin.tail v, v 0), by rw [Fin.cons_self_tail]⟩

/-- **Cyclic order of the words.** One deterministic turn is a single cycle on the words, for any finite set of digits.
With `ι = {i // j < i}` this is the statement on the suffixes after the digit `j`, the empty suffix included. -/
theorem isCircuit_turn (ι : Type*) [LinearOrder ι] [Finite ι] : IsCircuit (turn ι) := by
  classical
  have := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃o ι := (Fintype.orderIsoFinOfCardEq ι rfl).symm.symm
  refine (isCircuit_turn_fin (Fintype.card ι)).of_project (fun w i => w (e.symm i)) (fun w => ?_)
    fun v => ⟨fun i => v (e i), by simpa using SameCycle.refl _ _⟩
  have : turn ι (fun i => w (e.symm i)) = fun i => turn (Fin (Fintype.card ι)) w (e.symm i) := by
    funext i
    rw [turn_apply, turn_apply]
    congr 1
    refine sgn_eq_of_iff ⟨fun h i' hi' => ?_, fun h i' hi' => h _ (e.symm.lt_iff_lt.2 hi')⟩
    simpa using h (e i') (by rwa [← e.symm.lt_iff_lt, e.symm_apply_apply])
  have h := sameCycle_apply_self (turn ι) (fun i => w (e.symm i))
  rwa [this] at h

/-- The turn of the whole word acts on the suffix after `j` as the turn of the suffix. -/
lemma turn_suffix [Finite ι] (z : ι → ZMod 3) (j : ι) :
    (fun i : {i // j < i} => turn ι z i) = turn {i // j < i} fun i => z i := by
  funext i
  rw [turn_apply, turn_apply]
  congr 1
  exact sgn_eq_of_iff ⟨fun h i' hi' => h i' hi', fun h i' hi' => h ⟨i', i.2.trans hi'⟩ hi'⟩

/-- The deterministic passage at the decisive transition `j`: only the digit `j` changes. -/
noncomputable def passFun (j : ι) (z : ι → ZMod 3) : ι → ZMod 3 := Function.update z j (z j + sgn z j)

lemma passFun_same (j : ι) (z : ι → ZMod 3) : passFun j z j = z j + sgn z j := by simp [passFun]

lemma passFun_ne {j i : ι} (h : i ≠ j) (z : ι → ZMod 3) : passFun j z i = z i := by simp [passFun, h]

end Turn

/-! ## The walk through the stages -/

section Walk

variable {ι : Type*} [LinearOrder ι]

/-- **A turn of the stages realizes the turn of the words.** The walk `w 0, w 1, …` starts from the stage `s`; the
decisive transition of the digit `i` is between the stages `pos i` and `pos i + 1`. We follow the digits `i` with
`s ≤ pos i` (all the digits if `s = 0`, those after `j` if `s = pos j + 1`). Their transitions are deterministic passages,
all the other steps keep these digits. Once the transition `i` has been met, the digit `i` has the value given by the turn,
computed from the *initial* word. -/
theorem suffix_walk {pos : ι → ℕ} (hpos : StrictMono pos) (s : ℕ) (w : ℕ → ι → ZMod 3) (N : ℕ)
    (hdec : ∀ i, ∀ n < N, pos i = s + n → ∀ i', s ≤ pos i' → w (n + 1) i' = passFun i (w n) i')
    (hord : ∀ n < N, (∀ i, pos i ≠ s + n) → ∀ i', s ≤ pos i' → w (n + 1) i' = w n i') :
    ∀ n ≤ N, ∀ i, s ≤ pos i → w n i = if pos i < s + n then w 0 i + sgn (w 0) i else w 0 i := by
  intro n
  induction n with
  | zero =>
    intro _ i hi
    rw [if_neg (by omega)]
  | succ n ih =>
    intro hn i hi
    have ih := ih (by omega)
    by_cases h : ∃ i₀, pos i₀ = s + n
    · obtain ⟨i₀, hp⟩ := h
      rw [hdec i₀ n (by omega) hp i hi]
      by_cases hii : i = i₀
      · subst hii
        rw [passFun_same, ih i hi, if_neg (by omega), if_pos (by omega)]
        congr 1
        refine sgn_congr fun i' hi' => ?_
        have := hpos hi'
        rw [ih i' (by omega), if_neg (by omega)]
      · rw [passFun_ne hii, ih i hi]
        have : pos i ≠ pos i₀ := fun h => hii (hpos.injective h)
        have : pos i < s + n ↔ pos i < s + (n + 1) := by omega
        simp only [this]
    · push Not at h
      rw [hord n (by omega) h i hi, ih i hi]
      have := h i
      have : pos i < s + n ↔ pos i < s + (n + 1) := by omega
      simp only [this]

end Walk

/-! ## The cyclic order of the levels -/

section Levels

variable {Y : Type*} {K : ℕ}

/-- The next level: the stage advances by one and the word is transformed by the passage `π i` of the stage `i`. -/
def levelNext (π : ZMod K → Perm Y) : Perm (ZMod K × Y) where
  toFun p := (p.1 + 1, π p.1 p.2)
  invFun p := (p.1 - 1, (π (p.1 - 1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The word after `n` stages, starting from the stage `i`. -/
def walk (π : ZMod K → Perm Y) (i : ZMod K) : ℕ → Perm Y
  | 0 => 1
  | n + 1 => π (i + n) * walk π i n

lemma levelNext_pow (π : ZMod K → Perm Y) (i : ZMod K) (n : ℕ) (y : Y) :
    (levelNext π ^ n) (i, y) = (i + n, walk π i n y) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp [levelNext, walk, add_assoc]

/-- If the turn of the stages acts on the words by a circuit, from some origin, all the levels form a single cycle. -/
theorem isCircuit_levelNext [NeZero K] (π : ZMod K → Perm Y) (i₀ : ZMod K) (h : IsCircuit (walk π i₀ K)) :
    IsCircuit (levelNext π) := by
  refine h.of_project (fun y => (i₀, y)) (fun y => ⟨(K : ℕ), ?_⟩) ?_
  · rw [zpow_natCast, levelNext_pow]
    simp
  · rintro ⟨i, y⟩
    refine ⟨walk π i (i₀ - i).val y, ((i₀ - i).val : ℕ), ?_⟩
    rw [zpow_natCast, levelNext_pow]
    simp

end Levels

end Decomp
