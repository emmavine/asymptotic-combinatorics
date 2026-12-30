module

public import ArcMarginals.Realization.RoutingMain.Demands
public import ArcMarginals.Realization.Families.Rank

@[expose] public section

/-!
# One application of the routing lemma
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Families

open Finset ArcMarginals Toolbox Toolbox.Skel Toolbox.Paths Realization.Network Realization.RoutingMain
  Realization.System

open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}
  {lev : ι → ZMod k} {P : ι → ι → ℝ} {Γ : SimpleGraph ι} {h : ℕ} {S : Finset ι} {L : ℕ}
  {Δ : Type} [Fintype Δ]

/-- The visited points are close to the end they come from. -/
lemma demand_near (H : Rank a B D cd nn n h k lev P Γ) (Q : Demand (fam lev P) S L) (e : Bool) (ω : Q.Om)
    (hp : Q.p ω ≠ 0) : ∀ τ, Q.live e ω τ → Near Γ τ (Q.st e) (Q.pos e ω τ) := by
  intro τ
  induction τ with
  | zero => intro l; rw [Q.pos_zero e ω hp l]; exact Near.refl _ _ _
  | succ τ ih =>
    intro l
    exact (ih (Q.live_mono e ω τ 1 l)).trans (Near.step (H.supp _ _ _ (Q.step e ω τ hp l)))

/-- Levels along a half which follows `P`, and along one which follows `Pᵀ`. -/
lemma demand_lev (H : Rank a B D cd nn n h k lev P Γ) (Q : Demand (fam lev P) S L) (e : Bool) (ω : Q.Om)
    (hp : Q.p ω ≠ 0) : ∀ τ, Q.live e ω τ →
      (Q.mat e = 0 → lev (Q.pos e ω τ) = lev (Q.st e) + τ) ∧
      (Q.mat e = 1 → lev (Q.st e) = lev (Q.pos e ω τ) + τ) := by
  intro τ
  induction τ with
  | zero =>
    intro l
    rw [Q.pos_zero e ω hp l]
    exact ⟨fun _ => by rw [Nat.cast_zero, add_zero], fun _ => by rw [Nat.cast_zero, add_zero]⟩
  | succ τ ih =>
    intro l
    have i := ih (Q.live_mono e ω τ 1 l)
    have s := Q.step e ω τ hp l
    constructor
    · intro m
      rw [m] at s
      rw [H.walk.step _ _ s, i.1 m, Nat.cast_succ, add_assoc]
    · intro m
      rw [m] at s
      rw [i.2 m, H.walk.step _ _ s, Nat.cast_succ, add_assoc, add_comm (1 : ZMod k)]

/-- What one application gives. -/
structure Routed (H : Rank a B D cd nn n h k lev P Γ) (Q : Δ → Demand (fam lev P) S L)
    (J R ρ μ : ℕ) (c : ℝ) (ω : ∀ i, (Q i).Om) : Prop where
  ok : Success Q (S.biUnion (ball Γ R)) (Near Γ (2 * ρ)) J μ ω
  mass : Mass (fam lev P) h (allPts Q ω) (600 * ((L + 1 : ℝ) * c))

theorem stage (H : Rank a B D cd nn n h k lev P Γ) [Nonempty ι] (Q : Δ → Demand (fam lev P) S L)
    {J R ρ μ s : ℕ} {c : ℝ} (J1 : 1 ≤ J) (Jh : J ≤ h) (hμ : Mult Q μ) (μ3 : μ ≤ 3) (c0 : 0 < c)
    (count : LocalCount Γ (J + max R ρ) S s) (mass : Mass (fam lev P) h S c)
    (hsm : 48 * (16 * ((J : ℝ) * (s * bb cd a n)) + 48 * ((L + 1 : ℝ) ^ 2 *
        (((s + s * (mD D n + 1) ^ R + (mD D n + 1) ^ (2 * ρ) : ℕ) : ℝ) * bb cd a n ^ J)) +
      256 * μ * 3 * ((J : ℝ) ^ 2 * (s * bb cd a n) + (L + 1 : ℝ) ^ 2 *
        (((((mD D n + 1) ^ (2 * ρ) : ℕ) : ℝ) + 1) *
          (((s + s * (mD D n + 1) ^ R + (mD D n + 1) ^ (2 * ρ) : ℕ) : ℝ) * bb cd a n ^ J)))) ≤ 1)
    (tiny : 2 * bb cd a n ^ h * Real.log (2 * ((3 ^ h * Fintype.card ι : ℕ) : ℝ)) ≤ c)
    (bpos : 0 < bb cd a n) :
    ∃ q : (∀ i, (Q i).Om) → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
      (∀ ω, q ω ≠ 0 → Routed H Q J R ρ μ c ω) ∧
      ∀ x, Realization.prob q (fun ω => x ∈ allPts Q ω) ≤
        96 * ∑ i : Fin 3, ∑ τ ∈ range (L + 1), iterP (fam lev P i) τ (indS S) x := by
  have W := H.walk
  have hU := mats W
  set m := mD D n with hm
  set BS := S.biUnion (ball Γ R) with hBS
  set bb0 := bb cd a n with hbb
  have countJ : LocalCount Γ J S s := fun x => by
    refine le_trans (card_le_card fun z hz => ?_) (count x)
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨h1, Near.mono h2 (by omega)⟩
  have countB : LocalCount Γ J BS (s * (m + 1) ^ R) := by
    intro x
    have sub : (BS.filter fun z => ∃ w : Γ.Walk x z, w.length ≤ J) ⊆
        (S.filter fun z => ∃ w : Γ.Walk x z, w.length ≤ J + max R ρ).biUnion (ball Γ R) := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      obtain ⟨y, hy, hz⟩ := mem_biUnion.1 h1
      have n2 : Near Γ (J + R) x y := Near.trans h2 (Near.symm (mem_ball.1 hz))
      exact mem_biUnion.2 ⟨y, mem_filter.2 ⟨hy, Near.mono n2 (by omega)⟩, hz⟩
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ ((m + 1) ^ R)
      fun z _ => card_ball H.deg R z).trans (Nat.mul_le_mul_right _ (count x)))
  have small := smallness_of (U := fam lev P) (tr := ftr) hU (Γ := Γ) H.supp (m := 2 * m) (J := J) (s := s)
    (sB := s * (m + 1) ^ R) (bb := (m + 1) ^ (2 * ρ)) (b := bb0) (by have := H.m1; omega) J1 H.fam_col H.bb0
    (fun i S' T' h1 h2 => H.norm i S' T'
      (h1.trans (Nat.pow_le_pow_right (by have := H.m1; omega) Jh))
      (h2.trans (Nat.pow_le_pow_right (by have := H.m1; omega) Jh)))
    (S := S) (BS := BS) (N := Near Γ (2 * ρ)) (fun _ _ h => Near.symm h) (fun z => card_ball H.deg (2 * ρ) z)
    countJ countB
  set ρt := (Fin h → Fin 3) × ι
  set f : ρt → ι → ℝ := fun r x => op (fam lev P) (List.ofFn r.1) (indS {x}) r.2 with hf
  set m1 := bb0 ^ h with hm1
  have m10 : 0 < m1 := pow_pos bpos h
  set N := 3 ^ h * Fintype.card ι with hN
  have N0 : 0 < N := Nat.mul_pos (pow_pos (by norm_num) h) Fintype.card_pos
  have cardρ : Fintype.card ρt = N := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have N2 : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast N0
    linarith
  have L1 : (0 : ℝ) < L + 1 := by positivity
  set θ := 192 * (μ : ℝ) * ((L + 1 : ℝ) * c) + 2 * ((L + 1 : ℝ) * m1) * Real.log (2 * (N : ℝ)) with hθ
  have test : ∀ (r : ρt) (i : Fin 3), ∀ τ ≤ L,
      ∑ w, f r w * iterP (fam lev P i) τ (indS S) w ≤ c := by
    intro r i τ _
    have e : ∑ w, f r w * iterP (fam lev P i) τ (indS S) w =
        op (fam lev P) (List.ofFn r.1 ++ List.replicate τ i) (indS S) r.2 := by
      rw [op_append, ← iter_op]
      exact op_lin _ _ _
    rw [e]
    exact mass _ (by simp) _
  have thcond : Fintype.card ρt * Real.exp ((4 * (8 * μ * Fintype.card (Fin 3) * ((L + 1 : ℝ) * c) * 2) - θ) /
      (2 * ((L + 1 : ℝ) * m1))) ≤ 1 / 2 := by
    have e : (4 * (8 * μ * Fintype.card (Fin 3) * ((L + 1 : ℝ) * c) * 2) - θ) / (2 * ((L + 1 : ℝ) * m1)) =
        -Real.log (2 * (N : ℝ)) := by
      rw [hθ, Fintype.card_fin, div_eq_iff (by positivity)]
      push_cast; ring
    rw [e, cardρ, Real.exp_neg, Real.exp_log (by linarith)]
    have : (N : ℝ) ≠ 0 := by positivity
    rw [mul_inv, mul_comm (2 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ this]
    norm_num
  have sm : 48 * (16 * ((J : ℝ) * (s * bb0)) + 48 * ((L + 1 : ℝ) ^ 2 *
        (((s + s * (m + 1) ^ R + (m + 1) ^ (2 * ρ) : ℕ) : ℝ) * bb0 ^ J)) +
      256 * μ * Fintype.card (Fin 3) * ((J : ℝ) ^ 2 * (s * bb0) + (L + 1 : ℝ) ^ 2 *
        (((((m + 1) ^ (2 * ρ) : ℕ) : ℝ) + 1) *
          (((s + s * (m + 1) ^ R + (m + 1) ^ (2 * ρ) : ℕ) : ℝ) * bb0 ^ J)))) ≤ 1 := by
    rw [Fintype.card_fin]
    exact_mod_cast hsm
  obtain ⟨q, q0, q1, qs, qd⟩ := routing Q hU small hμ sm f
    (fun r w => op_nonneg hU (indS_nn _) _ _) (m₁ := m1) (κf := c) (θ := θ) m10
    (fun r w => by
      have h1 := H.word (List.ofFn r.1) (by simp) w r.2
      rwa [List.length_ofFn] at h1)
    c0.le test thcond
  have θle : θ ≤ 600 * ((L + 1 : ℝ) * c) := by
    have h1 : 2 * ((L + 1 : ℝ) * m1) * Real.log (2 * (N : ℝ)) ≤ (L + 1 : ℝ) * c := by
      have := mul_le_mul_of_nonneg_left tiny L1.le
      refine le_trans (le_of_eq ?_) this
      rw [hm1]; ring
    have h2 : (μ : ℝ) ≤ 3 := by exact_mod_cast μ3
    have h3 : 0 ≤ (L + 1 : ℝ) * c := mul_nonneg L1.le c0.le
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    rw [hθ]
    linarith
  refine ⟨q, q0, q1, fun ω hω => ?_, fun x => ?_⟩
  · obtain ⟨ok, t⟩ := qs ω hω
    refine ⟨ok, mass_of_eq hU (mul_nonneg (by norm_num) (mul_nonneg L1.le c0.le)) fun l hl v => ?_⟩
    subst hl
    have h1 := t (l.get, v)
    simp only [hf, List.ofFn_get] at h1
    rw [op_ind hU]
    exact h1.trans θle
  · refine (qd x).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => sum_nonneg fun τ _ =>
      it_nonneg (hU.nonneg i) (indS_nn _) _ _))
    have : (μ : ℝ) ≤ 3 := by exact_mod_cast μ3
    linarith

/-- Boundedly many visited points in a ball of radius `ρ`. -/
lemma Routed.count (H : Rank a B D cd nn n h k lev P Γ) {Q : Δ → Demand (fam lev P) S L} {J R ρ μ s : ℕ}
    {c : ℝ} {ω : ∀ i, (Q i).Om} (ok : Routed H Q J R ρ μ c ω) (hμ : Mult Q μ) (J1 : 1 ≤ J)
    (count : LocalCount Γ (J + max R ρ) S s) (x : ι) :
    (ball Γ ρ x ∩ allPts Q ω).card ≤ μ * s * J + 2 * J := by
  set T := S.filter fun z => ∃ w : Γ.Walk x z, w.length ≤ J + max R ρ with hT
  have h1 := ok.ok.card_le hμ J1 (ball Γ ρ x) T
    (fun w hw w' hw' => by
      rw [two_mul]
      exact Near.trans (Near.symm (mem_ball.1 hw)) (mem_ball.1 hw'))
    (fun i e τ hτ l m => by
      have n1 := demand_near H (Q i) e (ω i) (ok.ok.pos_prob i) τ l
      have n2 : Near Γ (ρ + τ) x ((Q i).st e) := Near.trans (mem_ball.1 m) (Near.symm n1)
      exact mem_filter.2 ⟨(Q i).st_mem e, Near.mono n2 (by omega)⟩)
  refine h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (count x))) _)

end Realization.Families
