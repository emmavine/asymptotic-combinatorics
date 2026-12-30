module

public import Mathlib
public import Decomp.Commutator.Defs
public import Decomp.Commutator.Tables

@[expose] public section

/-!
# The commutator with 314 stages

Twenty-seven copies of `H(5,2)`, three for each of the nine commands, joined by private paths of length `11`. The copy `i`
occupies the stages `12 i` and `12 i + 1`; the path from the copy `i` to the copy `i+1` has its ten inner vertices at the
stages `12 i + 2, …, 12 i + 11`.
-/

namespace Decomp.Commutator

open Equiv Equiv.Perm

/-- The vertices: `(i, side, number)` in the copies, `(i, colour, wire, rank)` on the paths. -/
abbrev Vertex : Type := (Fin 27 × Bool × Fin 10) ⊕ (Fin 26 × Fin 3 × Fin 10 × Fin 10)

theorem card_vertex : Fintype.card Vertex = 8340 := by simp [Vertex]

/-- The command and the rank of the copy `i`. -/
def cmd (i : Fin 27) : Fin 9 := ⟨i / 3, by omega⟩

def rk (i : Fin 27) : Fin 3 := ⟨i % 3, by omega⟩

/-- Numbering of the wires at the copy `i`. -/
def num (c : Fin 3) (i : Fin 27) : Perm (Fin 10) := ell c (cmd i) (rk i)

def stageOf : Vertex → ℕ
  | .inl (i, false, _) => 12 * i
  | .inl (i, true, _) => 12 * i + 1
  | .inr (i, _, _, r) => 12 * i + 2 + r

/-- The place of a wire at the stage `t`. -/
def placeOf (c : Fin 3) (t : ℕ) (w : Fin 10) : Vertex :=
  if t % 12 = 0 then .inl (Fin.ofNat 27 (t / 12), false, num c (Fin.ofNat 27 (t / 12)) w)
  else if t % 12 = 1 then .inl (Fin.ofNat 27 (t / 12), true, F c (num c (Fin.ofNat 27 (t / 12)) w))
  else .inr (Fin.ofNat 26 (t / 12), c, w, Fin.ofNat 10 (t % 12 - 2))

lemma placeOf_left (c : Fin 3) (i : Fin 27) (w : Fin 10) : placeOf c (12 * i) w = .inl (i, false, num c i w) := by
  have h1 : (12 * (i : ℕ)) % 12 = 0 := by omega
  have h2 : Fin.ofNat 27 ((12 * (i : ℕ)) / 12) = i := by
    ext; simp only [Fin.ofNat]; omega
  simp only [placeOf, h1, h2, if_true]

lemma placeOf_right (c : Fin 3) (i : Fin 27) (w : Fin 10) :
    placeOf c (12 * i + 1) w = .inl (i, true, F c (num c i w)) := by
  have h1 : (12 * (i : ℕ) + 1) % 12 = 1 := by omega
  have h2 : Fin.ofNat 27 ((12 * (i : ℕ) + 1) / 12) = i := by
    ext; simp only [Fin.ofNat]; omega
  simp only [placeOf, h1, h2, if_true]
  simp

lemma placeOf_path (c : Fin 3) (i : Fin 26) (r : Fin 10) (w : Fin 10) :
    placeOf c (12 * i + 2 + r) w = .inr (i, c, w, r) := by
  have h1 : (12 * (i : ℕ) + 2 + r) % 12 = r + 2 := by omega
  have h2 : Fin.ofNat 26 ((12 * (i : ℕ) + 2 + r) / 12) = i := by
    ext; simp only [Fin.ofNat]; omega
  have h3 : Fin.ofNat 10 ((r : ℕ) + 2 - 2) = r := by
    ext; simp only [Fin.ofNat]; omega
  simp only [placeOf, h1, h2, h3]
  simp

/-- The three kinds of stages. -/
lemma stage_cases {t : ℕ} (ht : t ≤ 313) : (∃ i : Fin 27, t = 12 * i) ∨ (∃ i : Fin 27, t = 12 * i + 1) ∨
    ∃ (i : Fin 26) (r : Fin 10), t = 12 * i + 2 + r := by
  by_cases h0 : t % 12 = 0
  · exact .inl ⟨⟨t / 12, by omega⟩, by simp only; omega⟩
  by_cases h1 : t % 12 = 1
  · exact .inr (.inl ⟨⟨t / 12, by omega⟩, by simp only; omega⟩)
  · exact .inr (.inr ⟨⟨t / 12, by omega⟩, ⟨t % 12 - 2, by omega⟩, by simp only; omega⟩)

/-- The passage from the stage `t` to the next one: the wires move only inside the copies whose command is on. -/
def actOf (ε : Fin 9 → Bool) (c : Fin 3) (t : ℕ) : Perm (Fin 10) :=
  if t % 12 = 0 then
    (if ε (cmd (Fin.ofNat 27 (t / 12))) then rel c (cmd (Fin.ofNat 27 (t / 12))) (rk (Fin.ofNat 27 (t / 12))) else 1)
  else 1

lemma actOf_copy (ε : Fin 9 → Bool) (c : Fin 3) (i : Fin 27) :
    actOf ε c (12 * i) = if ε (cmd i) then rel c (cmd i) (rk i) else 1 := by
  have h1 : (12 * (i : ℕ)) % 12 = 0 := by omega
  have h2 : Fin.ofNat 27 ((12 * (i : ℕ)) / 12) = i := by
    ext; simp only [Fin.ofNat]; omega
  simp only [actOf, h1, h2, if_true]

lemma actOf_other (ε : Fin 9 → Bool) (c : Fin 3) {t : ℕ} (h : t % 12 ≠ 0) : actOf ε c t = 1 := if_neg h

/-! ## The arcs inside a copy -/

lemma place_right_act (ε : Fin 9 → Bool) (c : Fin 3) (i : Fin 27) (w : Fin 10) :
    placeOf c (12 * i + 1) (actOf ε c (12 * i) w) =
      .inl (i, true, (if ε (cmd i) then G c else F c) (num c i w)) := by
  rw [placeOf_right, actOf_copy]
  split_ifs
  · rw [num, F_ell_rel]
  · rfl

lemma copy_arcs (ε : Fin 9 → Bool) (i : Fin 27) (a b : Fin 10) :
    (∃ c w, num c i w = a ∧ (if ε (cmd i) then G c else F c) (num c i w) = b) ↔ Disjoint (pair a) (pair b) := by
  have h : (∃ c w, num c i w = a ∧ (if ε (cmd i) then G c else F c) (num c i w) = b) ↔
      ∃ c, (if ε (cmd i) then G c else F c) a = b := by
    constructor
    · rintro ⟨c, w, rfl, h⟩
      exact ⟨c, h⟩
    · rintro ⟨c, h⟩
      exact ⟨c, (num c i).symm a, by simp, by simpa using h⟩
  rw [h]
  split_ifs
  · exact (factorization_G a b).symm
  · exact (factorization_F a b).symm

/-! ## The products along a trajectory -/

lemma run_block (ε : Fin 9 → Bool) (c : Fin 3) (i : Fin 27) (m : ℕ) (hm : m ≤ 12) (hm0 : 0 < m) :
    run (fun t => actOf ε c (12 * i + t)) m = if ε (cmd i) then rel c (cmd i) (rk i) else 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [run]
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [run, mul_one, add_zero, actOf_copy]
    · rw [ih (by omega) h, actOf_other _ _ (by omega), one_mul]

/-- The product of the three copies of a command. -/
lemma run_command (ε : Fin 9 → Bool) (c : Fin 3) (s : Fin 9) (m : ℕ) (hm : m ≤ 36) (hm0 : 24 < m) :
    run (fun t => actOf ε c (36 * s + t)) m = if ε s then rel c s 2 * rel c s 1 * rel c s 0 else 1 := by
  have hc : ∀ k : Fin 3, cmd (⟨3 * s + k, by omega⟩ : Fin 27) = s ∧ rk (⟨3 * s + k, by omega⟩ : Fin 27) = k := by
    intro k
    constructor <;> ext <;> simp only [cmd, rk] <;> omega
  have key : ∀ (k : Fin 3) (m : ℕ), m ≤ 12 → 0 < m →
      run (fun t => actOf ε c (36 * s + (12 * k + t))) m = if ε s then rel c s k else 1 := by
    intro k m hm hm0
    have := run_block ε c ⟨3 * s + k, by omega⟩ m hm hm0
    rw [(hc k).1, (hc k).2] at this
    rw [← this]
    refine run_congr fun t _ => ?_
    congr 1
    simp only
    ring
  obtain ⟨m, rfl⟩ : ∃ m', m = 12 + (12 + m') := ⟨m - 24, by omega⟩
  rw [run_add, run_add]
  have h0 := key 0 12 le_rfl (by omega)
  have h1 := key 1 12 le_rfl (by omega)
  have h2 := key 2 m (by omega) (by omega)
  have e0 : run (fun t => actOf ε c (36 * s + t)) 12 = if ε s then rel c s 0 else 1 := by
    rw [← h0]
    exact run_congr fun t _ => by simp
  have e1 : run (fun t => actOf ε c (36 * s + (12 + t))) 12 = if ε s then rel c s 1 else 1 := by
    rw [← h1]
    exact run_congr fun t _ => by simp
  have e2 : run (fun t => actOf ε c (36 * s + (12 + (12 + t)))) m = if ε s then rel c s 2 else 1 := by
    rw [← h2]
    refine run_congr fun t _ => ?_
    congr 1
    simp only [Fin.val_two]
    ring
  rw [e0, e1, e2]
  split_ifs <;> simp

/-- The commands before the stage `36 j`. -/
lemma run_prefix (ε : Fin 9 → Bool) (c : Fin 3) (T : Fin 9 → Perm (Fin 10))
    (hT : ∀ s, rel c s 2 * rel c s 1 * rel c s 0 = T s) (j : ℕ) (hj : j ≤ 9) (m : ℕ) (hm : m ≤ 36 * j)
    (hm' : 36 * j < m + 12) : run (actOf ε c) m = run (fun s => if h : s < 9 then (if ε ⟨s, h⟩ then T ⟨s, h⟩ else 1) else 1) j := by
  induction j generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = 36 * j + m' := ⟨m - 36 * j, by omega⟩
    rw [run_add, ih (by omega) (36 * j) le_rfl (by omega), run, dif_pos (show j < 9 by omega)]
    have := run_command ε c ⟨j, by omega⟩ m (by omega) (by omega)
    simp only at this
    rw [this, hT]

lemma run_all_main (ε : Fin 9 → Bool) :
    run (actOf ε 1) 313 = optSwaps (fun _ => 0) Fin.succ ε (List.finRange 9) := by
  rw [run_prefix ε 1 (fun s => swap 0 s.succ) rel_main 9 le_rfl 313 (by omega) (by omega)]
  simp only [run, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, optSwaps, one_mul, mul_one]
  simp only [mul_assoc]
  rfl

lemma run_all_aux (ε : Fin 9 → Bool) (c : Fin 3) (hc : c ≠ 1) : run (actOf ε c) 313 = 1 := by
  have h : ∀ s, rel c s 2 * rel c s 1 * rel c s 0 = 1 := by
    intro s
    have := rel_aux s
    fin_cases c
    · exact this.1
    · exact absurd rfl hc
    · exact this.2
  rw [run_prefix ε c (fun _ => 1) h 9 le_rfl 313 (by omega) (by omega)]
  simp [run]

end Decomp.Commutator
