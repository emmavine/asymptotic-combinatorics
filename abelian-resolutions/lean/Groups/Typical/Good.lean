module

public import Groups.Typical.Pairs

/-!
# All the tests at once
-/

@[expose] public section

namespace Groups.Typ

open Finset ClosingProof
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev R4 : Finset (Fin 6) := {2, 3, 4, 5}
abbrev C4 : Finset (Fin 6) := {1, 2, 3, 4}

section counts
variable (ω : Var M ι → Fin 6)

noncomputable def nCells (v : M.Nam) (B : Finset (Fin 6)) : ℝ :=
  ((univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ ω (.inl e) ∈ B).card : ℝ)
noncomputable def nNames (v : M.Nam) (B : Finset (Fin 6)) : ℝ := ((univ.filter fun i : ι => ω (.inr (i, v)) ∈ B).card : ℝ)
noncomputable def nClass (i : ι) (k : Fin 3) (B : Finset (Fin 6)) : ℝ :=
  ((univ.filter fun y : M.α => ω (.inr (i, (k, y))) ∈ B).card : ℝ)
noncomputable def nStar (i : ι) (v : M.Nam) (k k' : Fin 3) (B B' B'' : Finset (Fin 6)) : ℝ :=
  ((univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ ω (.inl e) ∈ B ∧
      ω (.inr (i, (k, M.na e k))) ∈ B' ∧ ω (.inr (i, (k', M.na e k'))) ∈ B'').card : ℝ)
noncomputable def nCell (e : M.Cell) (B B' B'' : Finset (Fin 6)) : ℝ :=
  ((univ.filter fun i : ι => ω (.inr (i, (0, M.na e 0))) ∈ B ∧
      ω (.inr (i, (1, M.na e 1))) ∈ B' ∧ ω (.inr (i, (2, M.na e 2))) ∈ B'').card : ℝ)

end counts

/-- The side of a vertex as a value. -/
def sd (k : Fin 3) : Fin 6 := if k = 0 then 1 else 2

/-- All the tests succeed, with the error `D`. -/
structure Good (t p D : ℝ) (N : ℕ) (ω : Var M ι → Fin 6) : Prop where
  cells : ∀ v, |nCells ω v C4 - M.n * cw p C4| ≤ D
  cells4 : ∀ v, |nCells ω v {4} - M.n * cw p {4}| ≤ D
  namesR : ∀ v, |nNames ω v R4 - M.n * kw t p v.1 R4| ≤ D
  namesT : ∀ v, |nNames ω v {1} - M.n * kw t p v.1 {1}| ≤ D
  names5 : ∀ v, |nNames ω v {5} - M.n * kw t p v.1 {5}| ≤ D
  classR : ∀ i k, |nClass ω i k R4 - M.n * kw t p k R4| ≤ D
  classT : ∀ i k, |nClass ω i k {1} - M.n * kw t p k {1}| ≤ D
  starb : ∀ i (v : M.Nam), v.1 ≠ 2 → |nStar ω i v (other v.1) 2 C4 {5} R4 - M.n * (cw p C4 * kw t p (other v.1) {5} * kw t p 2 R4)| ≤ D
  stard : ∀ i (v : M.Nam), v.1 ≠ 2 → |nStar ω i v (other v.1) 2 {sd v.1} {3} {3} -
    M.n * (cw p {sd v.1} * kw t p (other v.1) {3} * kw t p 2 {3})| ≤ D
  stare : ∀ i z, |nStar ω i (2, z) 0 1 {3} {4} {4} - M.n * (cw p {3} * kw t p 0 {4} * kw t p 1 {4})| ≤ D
  starf : ∀ i z, |nStar ω i (2, z) 0 1 {4} {5} {5} - M.n * (cw p {4} * kw t p 0 {5} * kw t p 1 {5})| ≤ D
  cellc : ∀ e, |nCell ω e {2} {2} {2} - M.n * (kw t p 0 {2} * kw t p 1 {2} * kw t p 2 {2})| ≤ D
  cellf : ∀ e, |nCell ω e {5} {5} {5} - M.n * (kw t p 0 {5} * kw t p 1 {5} * kw t p 2 {5})| ≤ D
  pairs : ∀ z J Q, Pair t p z N J Q ω

theorem other_ne (k : Fin 3) (h : k ≠ 2) : other k ≠ k ∧ other k ≠ 2 := by revert k; decide

/-- **A good outcome exists.** -/
theorem exists_good {E : Finset M.Cell} {U : ι → Finset M.Nam} {t p : ℝ} (t0 : 0 ≤ t) (p0 : 0 ≤ p) (h2 : 2 * t + p ≤ 1)
    {K : ℕ} (S : Setting M K E U) (hn : 0 < M.n) {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 8 * K ≤ N) (N0 : 0 < N) (hr : 0 < t + p)
    {l : ℝ} (l0 : 0 ≤ l) (hl : l ≤ (((t + p) / 4) ^ 2) ^ 2 * N)
    (small : 31 * (M.n : ℝ) ^ 2 * (2 * Real.exp (-2 * x ^ 2 / (3 * M.n))) +
      M.n * (2 * Real.exp (-l / 64) * Real.exp (2 * M.n * Real.exp (-l / 64))) < 1) :
    ∃ ω : Var M ι → Fin 6, (∀ k, 0 < law E U t p k (ω k)) ∧ Good t p (3 * K + x) N ω := by
  set ε := 2 * Real.exp (-2 * x ^ 2 / (3 * M.n)) with hε
  have ε0 : 0 ≤ ε := by positivity
  have n1 : (1 : ℝ) ≤ M.n := by exact_mod_cast hn
  have cN : (Fintype.card M.Nam : ℝ) = 3 * M.n := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rfl
  have cC : (Fintype.card M.Cell : ℝ) = M.n * M.n := by rw [Fintype.card_prod]; push_cast; rfl
  have cI : (Fintype.card ι : ℝ) = M.n := by exact_mod_cast S.card
  set P := spc t0 p0 h2 E U with hP
  have R0 : (0 : Fin 6) ∉ R4 := by decide
  have C0 : (0 : Fin 6) ∉ C4 := by decide
  have o : ∀ a : Fin 6, a ≠ 0 → (0 : Fin 6) ∉ ({a} : Finset (Fin 6)) := fun a ha h => ha (mem_singleton.1 h).symm
  have cond : ∀ (H : Prop) (C : P.Outcome → Prop), (H → fail P C ≤ ε) → fail P (fun ω => H → C ω) ≤ ε := by
    intro H C h
    by_cases hH : H
    · exact (fail_mono fun ω hω _ => hω).trans (h hH)
    · exact (fail_true fun ω a => absurd a hH).trans_le ε0
  have f1 := fail_all (P := P) (ε := ε) fun v : M.Nam => test_cells t0 p0 h2 S hn hx v C0
  have f2 := fail_all (P := P) (ε := ε) fun v : M.Nam => test_cells t0 p0 h2 S hn hx v (o 4 (by decide))
  have f3 := fail_all (P := P) (ε := ε) fun v : M.Nam => test_names t0 p0 h2 S hn hx v R0
  have f4 := fail_all (P := P) (ε := ε) fun v : M.Nam => test_names t0 p0 h2 S hn hx v (o 1 (by decide))
  have f5 := fail_all (P := P) (ε := ε) fun v : M.Nam => test_names t0 p0 h2 S hn hx v (o 5 (by decide))
  have f6 := fail_all (P := P) fun i : ι => fail_all (ε := ε) fun k : Fin 3 => test_class t0 p0 h2 S hn hx i k R0
  have f7 := fail_all (P := P) fun i : ι => fail_all (ε := ε) fun k : Fin 3 => test_class t0 p0 h2 S hn hx i k (o 1 (by decide))
  have f8 := fail_all (P := P) fun i : ι => fail_all (ε := ε) fun v : M.Nam => cond (v.1 ≠ 2) _ fun hv =>
    test_star t0 p0 h2 S hn hx i v (other_ne v.1 hv).1 (Ne.symm hv) (other_ne v.1 hv).2 C0 (o 5 (by decide)) R0
  have f9 := fail_all (P := P) fun i : ι => fail_all (ε := ε) fun v : M.Nam => cond (v.1 ≠ 2) _ fun hv =>
    test_star t0 p0 h2 S hn hx i v (other_ne v.1 hv).1 (Ne.symm hv) (other_ne v.1 hv).2
      (o (sd v.1) (by unfold sd; split_ifs <;> decide)) (o 3 (by decide)) (o 3 (by decide))
  have f10 := fail_all (P := P) fun i : ι => fail_all (ε := ε) fun z : M.α =>
    test_star t0 p0 h2 S hn hx i (2, z) (k := 0) (k' := 1) (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)
      (by decide) (o 3 (by decide)) (o 4 (by decide)) (o 4 (by decide))
  have f11 := fail_all (P := P) fun i : ι => fail_all (ε := ε) fun z : M.α =>
    test_star t0 p0 h2 S hn hx i (2, z) (k := 0) (k' := 1) (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)
      (by decide) (o 4 (by decide)) (o 5 (by decide)) (o 5 (by decide))
  have f12 := fail_all (P := P) (ε := ε) fun e : M.Cell =>
    test_cell t0 p0 h2 S hn hx e (o 2 (by decide)) (o 2 (by decide)) (o 2 (by decide))
  have f13 := fail_all (P := P) (ε := ε) fun e : M.Cell =>
    test_cell t0 p0 h2 S hn hx e (o 5 (by decide)) (o 5 (by decide)) (o 5 (by decide))
  have f14 := fail_all (P := P) fun z : M.α => test_pairs t0 p0 h2 S z hN N0 hr l0 hl
  have cA : (Fintype.card M.α : ℝ) = M.n := rfl
  rw [cN] at f1 f2 f3 f4 f5
  rw [cI, Fintype.card_fin] at f6 f7
  rw [cI, cN] at f8 f9
  rw [cI, cA] at f10 f11
  rw [cC] at f12 f13
  rw [cA] at f14
  have total := fun C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 C12 C13 C14 => (fail_and (P := P) C1 _).trans (add_le_add_right
    ((fail_and C2 _).trans (add_le_add_right ((fail_and C3 _).trans (add_le_add_right ((fail_and C4 _).trans (add_le_add_right
    ((fail_and C5 _).trans (add_le_add_right ((fail_and C6 _).trans (add_le_add_right ((fail_and C7 _).trans (add_le_add_right
    ((fail_and C8 _).trans (add_le_add_right ((fail_and C9 _).trans (add_le_add_right ((fail_and C10 _).trans (add_le_add_right
    ((fail_and C11 _).trans (add_le_add_right ((fail_and C12 _).trans (add_le_add_right (fail_and C13 C14)
    _)) _)) _)) _)) _)) _)) _)) _)) _)) _)) _)) _)
  have T := total _ _ _ _ _ _ _ _ _ _ _ _ _ _ |>.trans (add_le_add f1 (add_le_add f2 (add_le_add f3 (add_le_add f4 (add_le_add f5
    (add_le_add f6 (add_le_add f7 (add_le_add f8 (add_le_add f9 (add_le_add f10 (add_le_add f11 (add_le_add f12
    (add_le_add f13 f14)))))))))))))
  have lt1 := T.trans_lt (lt_of_le_of_lt (by
    have : (M.n : ℝ) * ε ≤ M.n ^ 2 * ε := by
      refine mul_le_mul_of_nonneg_right ?_ ε0
      rw [sq]; exact le_mul_of_one_le_left (by linarith) n1
    push_cast
    nlinarith [this]) small)
  obtain ⟨ω, wt, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := exists_of_fail lt1
  refine ⟨ω, fun k => ?_, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩⟩
  refine lt_of_le_of_ne (law_nonneg t0 p0 h2 k _) fun h => ?_
  exact absurd (prod_eq_zero (mem_univ k) h.symm) wt.ne'

end Groups.Typ
