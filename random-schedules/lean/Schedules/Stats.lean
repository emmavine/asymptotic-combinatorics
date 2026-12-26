module

public import Schedules.Process
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The deterministic identities of section 3: traces of the graph of the past rounds
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N t : ℕ}

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

/-- Adjacency matrix of `F`, the complement of the host. -/
noncomputable def fm (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : Mat N :=
  Matrix.of fun x y => if y ∈ fN G x then 1 else 0

/-- Matrix of a permutation. -/
noncomputable def pM (σ : Perm (Fin N)) : Mat N := Matrix.of fun x y => if σ x = y then 1 else 0

def Jm : Mat N := Matrix.of fun _ _ => 1

variable {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {σ τ : Perm (Fin N)}

theorem fm_apply (x y : Fin N) : fm G x y = if y ∈ fN G x then 1 else 0 := rfl

theorem fm_symm (x y : Fin N) : fm G x y = fm G y x := by
  rw [fm_apply, fm_apply]
  refine if_congr ?_ rfl rfl
  rw [mem_fN, mem_fN, G.adj_comm, ne_comm]

theorem fm_diag (x : Fin N) : fm G x x = 0 := by
  rw [fm_apply, if_neg]; exact fun h => (mem_fN.1 h).1 rfl

theorem fm_nonneg (x y : Fin N) : 0 ≤ fm G x y := by rw [fm_apply]; split_ifs <;> norm_num

theorem fm_le_one (x y : Fin N) : fm G x y ≤ 1 := by rw [fm_apply]; split_ifs <;> norm_num

theorem sum_fm (h : IsHost G N t) (x : Fin N) : ∑ y, fm G x y = t := by
  simp only [fm_apply]
  rw [sum_boole, filter_univ_mem, card_fN h]

theorem pM_mul (X : Mat N) (σ : Perm (Fin N)) (x y : Fin N) : (pM σ * X) x y = X (σ x) y := by
  rw [Matrix.mul_apply]
  simp only [pM, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq univ (σ x) (fun z => X z y), if_pos (mem_univ _)]

theorem mul_pM (X : Mat N) (inv : ∀ x, σ (σ x) = x) (x y : Fin N) : (X * pM σ) x y = X x (σ y) := by
  rw [Matrix.mul_apply]
  have : ∀ z, (X * 1) x z = X x z := fun z => by rw [Matrix.mul_one]
  have e : ∀ z : Fin N, X x z * pM σ z y = if σ y = z then X x z else 0 := by
    intro z
    simp only [pM, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    refine if_congr ⟨fun q => by rw [← q, inv], fun q => by rw [← q, inv]⟩ rfl rfl
  simp only [e]
  rw [sum_ite_eq univ (σ y) (fun z => X x z), if_pos (mem_univ _)]

theorem pM_sq (inv : ∀ x, σ (σ x) = x) : pM σ * pM σ = 1 := by
  ext x y
  rw [pM_mul, Matrix.one_apply]
  simp [pM, inv]

/-- `U(σ) = Σ f(x,a) f(σx,σa)`. -/
noncomputable def Ust (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (σ : Perm (Fin N)) : ℝ :=
  ∑ x, ∑ a, fm G x a * fm G (σ x) (σ a)

/-- `P(σ) = Σ_x (A^3)(x, σx)`. -/
noncomputable def Pst (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (σ : Perm (Fin N)) : ℝ :=
  ∑ x, (fm G * fm G * fm G) x (σ x)

noncomputable def tr3 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : ℝ := trace (fm G * fm G * fm G)

noncomputable def tr4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : ℝ := trace (fm G * fm G * (fm G * fm G))

/-- Ordered 4-cycles of `F`. -/
noncomputable def Kst (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (t : ℕ) : ℝ :=
  tr4 G - 2 * N * (t : ℝ) ^ 2 + N * t

theorem trace_mul_pM (X : Mat N) (inv : ∀ x, σ (σ x) = x) : trace (X * pM σ) = ∑ x, X x (σ x) := by
  unfold trace
  exact sum_congr rfl fun x _ => mul_pM X inv x x

theorem trace_AMAM (inv : ∀ x, σ (σ x) = x) : trace (fm G * pM σ * (fm G * pM σ)) = Ust G σ := by
  unfold trace Ust
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv σ _ _ fun y => ?_
  rw [mul_pM _ inv, mul_pM _ inv, inv, fm_symm y]

theorem trace_sq (h : IsHost G N t) : trace (fm G * fm G) = N * t := by
  unfold trace
  have : ∀ x, (fm G * fm G) x x = t := by
    intro x
    rw [Matrix.mul_apply, ← sum_fm h x]
    refine sum_congr rfl fun y _ => ?_
    rw [fm_symm y x, fm_apply]; split_ifs <;> norm_num
  simp only [Matrix.diag_apply, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The fourth moment after one more round. -/
theorem tr4_add (h : IsHost G N t) (inv : ∀ x, σ (σ x) = x) (nf : ∀ x, σ x ∉ fN G x) :
    trace ((fm G + pM σ) * (fm G + pM σ) * ((fm G + pM σ) * (fm G + pM σ))) =
      tr4 G + 4 * Pst G σ + 2 * Ust G σ + 4 * N * t + N := by
  set A := fm G with hA
  set M := pM σ with hM
  have M2 : M * M = 1 := pM_sq inv
  have tAM : trace (A * M) = 0 := by
    rw [hM, trace_mul_pM _ inv]
    exact sum_eq_zero fun x _ => by rw [hA, fm_apply, if_neg (nf x)]
  have tMA : trace (M * A) = 0 := by rw [trace_mul_comm, tAM]
  set S := A * A with hS
  set T := A * M + M * A with hT
  have sq : (A + M) * (A + M) = S + T + 1 := by
    rw [hS, hT, ← M2]; noncomm_ring
  have expand : (S + T + 1) * (S + T + 1) = S * S + S * T + T * S + T * T + (2 : ℝ) • S + (2 : ℝ) • T + 1 := by
    rw [two_smul, two_smul]; noncomm_ring
  have tS : trace S = N * t := trace_sq h
  have tT : trace T = 0 := by rw [hT, trace_add, tAM, tMA, add_zero]
  have P : trace (A * A * A * M) = Pst G σ := by rw [hM, trace_mul_pM _ inv]; rfl
  have tST : trace (S * T) = 2 * Pst G σ := by
    rw [hS, hT, mul_add, trace_add]
    have a : trace (A * A * (A * M)) = Pst G σ := by rw [← Matrix.mul_assoc]; exact P
    have b : trace (A * A * (M * A)) = Pst G σ := by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact P
    rw [a, b]; ring
  have tTS : trace (T * S) = 2 * Pst G σ := by rw [trace_mul_comm, tST]
  have tTT : trace (T * T) = 2 * Ust G σ + 2 * (N * t) := by
    have U : trace (A * M * (A * M)) = Ust G σ := trace_AMAM inv
    have a : trace (A * M * (M * A)) = N * t := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, M2, Matrix.one_mul]; exact trace_sq h
    have b : trace (M * A * (A * M)) = N * t := by rw [trace_mul_comm]; exact a
    have c : trace (M * A * (M * A)) = Ust G σ := by
      rw [Matrix.mul_assoc, trace_mul_comm]
      rw [show A * (M * A) * M = A * M * (A * M) by noncomm_ring]; exact U
    rw [hT, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, U, a, b, c]; ring
  rw [sq, expand]
  simp only [trace_add, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin, tS, tT, tST, tTS, tTT]
  have : trace (S * S) = tr4 G := rfl
  rw [this]; ring

/-- `C_τ(σ) = Σ_x f(τx, τσx)`. -/
noncomputable def Cst (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (τ σ : Perm (Fin N)) : ℝ :=
  ∑ x, fm G (τ x) (τ (σ x))

/-- Number of vertices where the two matchings commute. -/
def Yst (τ σ : Perm (Fin N)) : ℕ := (univ.filter fun x => σ (τ x) = τ (σ x)).card

theorem trace_U_add (X M T : Mat N) :
    trace ((X + M) * T * ((X + M) * T)) =
      trace (X * T * (X * T)) + 2 * trace (X * T * (M * T)) + trace (M * T * (M * T)) := by
  have e : (X + M) * T * ((X + M) * T) =
      X * T * (X * T) + X * T * (M * T) + M * T * (X * T) + M * T * (M * T) := by noncomm_ring
  rw [e, trace_add, trace_add, trace_add, trace_mul_comm (M * T)]; ring

theorem trace_cross (iσ : ∀ x, σ (σ x) = x) (iτ : ∀ x, τ (τ x) = x) :
    trace (fm G * pM τ * (pM σ * pM τ)) = Cst G τ σ := by
  unfold trace Cst
  have e : ∀ x : Fin N, (fm G * pM τ * (pM σ * pM τ)) x x = fm G x (τ (σ (τ x))) := by
    intro x
    have r : fm G * pM τ * (pM σ * pM τ) = fm G * pM τ * pM σ * pM τ := by noncomm_ring
    rw [r, mul_pM _ iτ, mul_pM _ iσ, mul_pM _ iτ]
  simp only [Matrix.diag_apply, e]
  refine Fintype.sum_equiv τ _ _ fun x => ?_
  rw [iτ]

theorem trace_MTMT (iσ : ∀ x, σ (σ x) = x) (iτ : ∀ x, τ (τ x) = x) :
    trace (pM σ * pM τ * (pM σ * pM τ)) = Yst τ σ := by
  unfold trace Yst
  have e : ∀ x : Fin N, (pM σ * pM τ * (pM σ * pM τ)) x x = if σ (τ x) = τ (σ x) then 1 else 0 := by
    intro x
    rw [Matrix.mul_assoc, pM_mul, pM_mul, pM_mul]
    simp only [pM, Matrix.of_apply]
    refine if_congr ⟨fun q => ?_, fun q => ?_⟩ rfl rfl
    · have a := congrArg τ q
      rw [iτ] at a
      have b := congrArg σ a
      rw [iσ] at b
      exact b.symm
    · rw [← q, iσ, iτ]
  simp only [Matrix.diag_apply, e]
  rw [sum_boole]

/-- The complement matrix. -/
theorem gm_eq (x y : Fin N) :
    (if G.Adj x y then (1 : ℝ) else 0) = (Jm - 1 - fm G : Mat N) x y := by
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, fm_apply]
  simp only [Jm, Matrix.of_apply]
  by_cases q : x = y
  · subst q
    rw [if_neg (G.irrefl), if_pos rfl, if_neg fun h => (mem_fN.1 h).1 rfl]; ring
  · rw [if_neg q]
    by_cases a : G.Adj x y
    · rw [if_pos a, if_neg fun h => (mem_fN.1 h).2 a]; ring
    · rw [if_neg a, if_pos (mem_fN.2 ⟨Ne.symm q, a⟩)]; ring

/-- `|Q| = tr (A Gbar A Gbar)`. -/
theorem trace_AGAG (h : IsHost G N t) :
    trace (fm G * (Jm - 1 - fm G) * (fm G * (Jm - 1 - fm G))) =
      (t : ℝ) ^ 2 * N ^ 2 - 2 * t ^ 2 * (t + 1) * N + N * t + 2 * tr3 G + tr4 G := by
  set A := fm G with hA
  have AJ : A * Jm = (t : ℝ) • (Jm : Mat N) := by
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [Jm, Matrix.of_apply, mul_one, smul_eq_mul]
    exact sum_fm h x
  have JA : (Jm : Mat N) * A = (t : ℝ) • (Jm : Mat N) := by
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [Jm, Matrix.of_apply, one_mul, mul_one, smul_eq_mul]
    rw [← sum_fm h y]
    exact sum_congr rfl fun z _ => fm_symm _ _
  have JJ : (Jm : Mat N) * Jm = (N : ℝ) • (Jm : Mat N) := by
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp [Jm]
  have tJ : trace (Jm : Mat N) = N := by simp [trace, Jm]
  have e : A * (Jm - 1 - A) = (t : ℝ) • Jm - A - A * A := by
    rw [mul_sub, mul_sub, AJ, Matrix.mul_one]
  have JA2 : (Jm : Mat N) * (A * A) = (t : ℝ) ^ 2 • (Jm : Mat N) := by
    rw [← Matrix.mul_assoc, JA, Matrix.smul_mul, JA, smul_smul, sq]
  have A2J : A * A * (Jm : Mat N) = (t : ℝ) ^ 2 • (Jm : Mat N) := by
    rw [Matrix.mul_assoc, AJ, Matrix.mul_smul, AJ, smul_smul, sq]
  have expand : ((t : ℝ) • Jm - A - A * A) * ((t : ℝ) • Jm - A - A * A) =
      (t : ℝ) ^ 2 • (Jm * Jm) - (t : ℝ) • (Jm * A) - (t : ℝ) • (Jm * (A * A)) - (t : ℝ) • (A * Jm) + A * A +
        A * (A * A) - (t : ℝ) • (A * A * Jm) + A * A * A + A * A * (A * A) := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    abel
  rw [e, expand, JJ, JA, JA2, AJ, A2J]
  simp only [trace_add, trace_sub, trace_smul, smul_eq_mul, tJ]
  have a : trace (A * A) = N * t := trace_sq h
  have b : trace (A * (A * A)) = tr3 G := by rw [← Matrix.mul_assoc]; rfl
  have c : trace (A * A * A) = tr3 G := rfl
  have d : trace (A * A * (A * A)) = tr4 G := rfl
  rw [a, b, c, d]; ring

/-! ## Rounds -/

theorem fm_snoc {h : List (Perm (Fin N))} {a : Perm (Fin N)} (hh : Sched h) (ha : a ∈ nextSet h)
    (nf : ∀ x, a x ∉ fN (hostGraph h) x) : fm (hostGraph (h ++ [a])) = fm (hostGraph h) + pM a := by
  ext x y
  rw [Matrix.add_apply, fm_apply, fm_apply, fN_snoc hh ha]
  simp only [pM, Matrix.of_apply, mem_insert]
  by_cases q : a x = y
  · subst q
    rw [if_pos (Or.inl rfl), if_neg (nf x), if_pos rfl, zero_add]
  · rw [if_neg q, add_zero]
    exact if_congr (or_iff_right (Ne.symm q)) rfl rfl

/-- `4 X = #{x : σ τ x = τ σ x}` for disjoint perfect matchings. -/
theorem four_mul_fourCycles (hσ : Sequential.IsMatching σ) (hτ : Sequential.IsMatching τ) (d : ∀ v, σ v ≠ τ v) :
    4 * fourCycles σ τ = Yst σ τ := by
  classical
  set orb : Fin N → Finset (Fin N) := fun x => {x, σ x, τ x, σ (τ x)} with horb
  set Q := univ.powerset.filter fun S : Finset (Fin N) => S.card = 4 ∧ (∀ x ∈ S, σ x ∈ S) ∧ ∀ x ∈ S, τ x ∈ S with hQ
  have QC : Q.card = fourCycles σ τ := by
    unfold fourCycles
    congr 1
    ext S
    simp only [hQ, mem_filter, mem_powerset, mem_powersetCard]
    refine ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun x hx => ⟨h.2.2.1 x hx, h.2.2.2 x hx⟩⟩,
      fun h => ⟨h.1.1, h.1.2, fun x hx => (h.2 x hx).1, fun x hx => (h.2 x hx).2⟩⟩
  have base : ∀ x : Fin N, σ x ≠ x ∧ τ x ≠ x := fun x => ⟨hσ.1 x, hτ.1 x⟩
  have c4 : ∀ x, τ (σ x) = σ (τ x) → (orb x).card = 4 := by
    intro x q
    have h1 : x ≠ σ x := (base x).1.symm
    have h2 : x ≠ τ x := (base x).2.symm
    have h3 : x ≠ σ (τ x) := fun e => d x (by
      have := congrArg σ e; rw [hσ.2] at this; exact this)
    have h4 : σ x ≠ τ x := d x
    have h5 : σ x ≠ σ (τ x) := fun e => h2 (σ.injective e)
    have h6 : τ x ≠ σ (τ x) := (base (τ x)).1.symm
    simp only [horb]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using h6
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h4, h5⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2, h3⟩
  have stable : ∀ x, τ (σ x) = σ (τ x) → orb x ∈ Q ∧ ∀ y ∈ orb x, τ (σ y) = σ (τ y) := by
    intro x q
    have q' : τ (σ (τ x)) = σ x := by rw [← q, hτ.2]
    refine ⟨mem_filter.2 ⟨mem_powerset.2 (subset_univ _), c4 x q, fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
    all_goals simp only [horb, mem_insert, mem_singleton] at hy ⊢
    all_goals rcases hy with rfl | rfl | rfl | rfl
    all_goals simp [hσ.2, hτ.2, q, q']
  have cover : (univ.filter fun x => τ (σ x) = σ (τ x)) = Q.biUnion id := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, id_eq]
    constructor
    · exact fun q => ⟨orb x, (stable x q).1, mem_insert_self _ _⟩
    · rintro ⟨S, hS, hx⟩
      obtain ⟨-, c, sσ, sτ⟩ := mem_filter.1 hS
      have m1 := sσ x hx
      have m2 := sτ x hx
      have m3 := sσ _ m2
      have m4 := sτ _ m1
      have h1 : x ≠ σ x := (base x).1.symm
      have h2 : x ≠ τ x := (base x).2.symm
      have h4 : σ x ≠ τ x := d x
      have three : ({x, σ x, τ x} : Finset (Fin N)) ⊆ S := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have c3 : ({x, σ x, τ x} : Finset (Fin N)).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simpa using h4
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2⟩
      have one : (S \ {x, σ x, τ x}).card = 1 := by rw [card_sdiff_of_subset three, c, c3]
      have out : ∀ y ∈ S, y ≠ x → y ≠ σ x → y ≠ τ x → y ∈ S \ {x, σ x, τ x} := fun y hy a b c' => by
        rw [mem_sdiff]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hy, a, b, c'⟩
      have w1 : σ (τ x) ∈ S \ {x, σ x, τ x} := by
        refine out _ m3 (fun e => d x ?_) (fun e => h2 (σ.injective e).symm) (base (τ x)).1
        have := congrArg σ e; rw [hσ.2] at this; exact this.symm
      have w2 : τ (σ x) ∈ S \ {x, σ x, τ x} := by
        refine out _ m4 (fun e => d x ?_) (base (σ x)).2 (fun e => h1 (τ.injective e).symm)
        have := congrArg τ e; rw [hτ.2] at this; exact this
      obtain ⟨w, hw⟩ := card_eq_one.1 one
      rw [hw, mem_singleton] at w1 w2
      rw [w1, w2]
  have dis : (Q : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro S hS S' hS' ne
    rw [Function.onFun, id_eq, id_eq, disjoint_left]
    intro x hx hx'
    have key : ∀ R ∈ Q, x ∈ R → R = orb x := by
      intro R hR hxR
      obtain ⟨-, c, sσ, sτ⟩ := mem_filter.1 hR
      have q : τ (σ x) = σ (τ x) := by
        have : x ∈ univ.filter fun x => τ (σ x) = σ (τ x) := by
          rw [cover]; exact mem_biUnion.2 ⟨R, hR, hxR⟩
        exact (mem_filter.1 this).2
      refine (eq_of_subset_of_card_le ?_ (by rw [c, c4 x q])).symm
      intro y hy
      simp only [horb, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [hxR, sσ _ hxR, sτ _ hxR, sσ _ (sτ _ hxR)]
    exact ne ((key S hS hx).trans (key S' hS' hx').symm)
  unfold Yst
  rw [cover, card_biUnion dis, ← QC, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun S hS => (mem_filter.1 hS).2.1.symm

end Schedules
