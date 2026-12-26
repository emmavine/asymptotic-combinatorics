module

public import Resolutions.Wide.Gen

/-!
# The proof of `StepWide`
-/

@[expose] public section

namespace Resolutions.WideP

open Finset
open scoped Classical
open Groups (Rect Signs Forbidden Carried ZeroMargins Gen Clean uses Lr)

/-- The number of arcs at an index. -/
theorem arcs_at {α Cc : ℝ} (α0 : 0 < α) (α1 : α < 1) (Cc1 : 1 ≤ Cc) {n : ℕ} (n1000 : 1000 ≤ n) {b0 : ℝ}
    (hb0 : b0 = (n : ℝ) ^ (1 - α)) (p1 : 1 ≤ b0) (l3 : 3 ≤ Real.log n) {B : ℕ} (hB : (B : ℝ) ≤ b0) :
    Cc * ((B + 1) * Real.log (2 * n * (B + 1))) ≤ 6 * Cc * (b0 * Real.log n) := by
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nR : (1000 : ℝ) ≤ n := by exact_mod_cast n1000
  have B2 : (B : ℝ) + 1 ≤ 2 * b0 := by linarith
  have b0n : b0 ≤ n := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by linarith) (show 1 - α ≤ 1 by linarith)
    rw [Real.rpow_one] at h
    exact hb0 ▸ h
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have lg : Real.log (2 * n * (B + 1)) ≤ 3 * Real.log n := by
    have a : 2 * (n : ℝ) * (B + 1) ≤ (n : ℝ) ^ (3 : ℕ) := by
      have c : (B : ℝ) + 1 ≤ 2 * n := by linarith
      have d := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 2 * n by linarith)
      have e := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ n by linarith) (sq_nonneg (n : ℝ))
      have f : 2 * (n : ℝ) * (2 * n) = 4 * (n : ℝ) ^ 2 := by ring
      have g : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ (3 : ℕ) := by ring
      exact d.trans (f.le.trans (e.trans g.le))
    have q : (0 : ℝ) < 2 * n * (B + 1) := mul_pos (by linarith) (by linarith)
    have h := Real.log_le_log q a
    rw [Real.log_pow] at h
    exact_mod_cast h
  have lg0 : 0 ≤ Real.log (2 * n * (B + 1)) := by
    refine Real.log_nonneg ?_
    have h := mul_le_mul (show (1 : ℝ) ≤ 2 * n by linarith) (show (1 : ℝ) ≤ B + 1 by linarith) zero_le_one
      (by linarith)
    rwa [one_mul] at h
  have m := mul_le_mul B2 lg lg0 (show (0 : ℝ) ≤ 2 * b0 by linarith)
  have m' := mul_le_mul_of_nonneg_left m (show (0 : ℝ) ≤ Cc by linarith)
  exact m'.trans (le_of_eq (by ring))

/-- The number of all arcs. -/
theorem arcs_all {J A : Type} [Fintype J] [Fintype A] [DecidableEq J] (s t : A → J) {Δ : ℝ}
    (h : ∀ i, ((univ.filter fun e => s e = i ∨ t e = i).card : ℝ) ≤ Δ) :
    (Fintype.card A : ℝ) ≤ Fintype.card J * Δ := by
  have c : (univ : Finset A) ⊆ univ.biUnion fun i => univ.filter fun e => s e = i ∨ t e = i := fun e _ =>
    mem_biUnion.2 ⟨s e, mem_univ _, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩⟩
  have h1 := (card_le_card c).trans card_biUnion_le
  rw [card_univ] at h1
  have h2 : (Fintype.card A : ℝ) ≤ ∑ i : J, ((univ.filter fun e => s e = i ∨ t e = i).card : ℝ) := by
    exact_mod_cast h1
  refine h2.trans ((sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- Four parts of almost equal size. -/
theorem four_parts {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (X4 : Fintype.card X ≤ 4 * n) :
    ∃ π : X → Fin 4, (∀ a, Fintype.card {x // π x = a} ≤ n) ∧
      ∀ a, Fintype.card X / 4 ≤ Fintype.card {x // π x = a} := by
  set eX := Fintype.equivFin X with heX
  set π : X → Fin 4 := fun x => ⟨(eX x).val % 4, Nat.mod_lt _ (by norm_num)⟩ with hπ
  have part_le : ∀ a, Fintype.card {x // π x = a} ≤ n := by
    intro a
    have h : Fintype.card {x // π x = a} ≤ Fintype.card (Fin n) := by
      refine Fintype.card_le_of_injective (fun x => ⟨(eX x.1).val / 4, ?_⟩) fun x y h => ?_
      · have := (eX x.1).isLt
        omega
      · have q := congrArg Fin.val h
        simp only at q
        have a1 := congrArg Fin.val x.2
        have a2 := congrArg Fin.val y.2
        simp only [hπ] at a1 a2
        exact Subtype.ext (eX.injective (Fin.ext (by omega)))
    simpa using h
  have part_ge : ∀ a, Fintype.card X / 4 ≤ Fintype.card {x // π x = a} := by
    intro a
    have h : Fintype.card (Fin (Fintype.card X / 4)) ≤ Fintype.card {x // π x = a} := by
      refine Fintype.card_le_of_injective (fun q => ⟨eX.symm ⟨4 * q.val + a.val, ?_⟩, ?_⟩) fun x y h => ?_
      · have := q.isLt
        have := a.isLt
        omega
      · refine Fin.ext ?_
        simp only [hπ, Equiv.apply_symm_apply]
        have := a.isLt
        omega
      · have q := congrArg (fun z => (eX z.1).val) h
        simp only [Equiv.apply_symm_apply] at q
        exact Fin.ext (by omega)
    simpa using h
  exact ⟨π, part_le, part_ge⟩

set_option maxHeartbeats 400000 in
/-- The case of more columns than rows. -/
theorem wide {α : ℝ} (α0 : 0 < α) (α1 : α < 1) {Cc C2 : ℝ} (Cc1 : 1 ≤ Cc) (C21 : 1 ≤ C2)
    {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    (sg : J × X → ℤ) (Φ : Finset (J × X)) (NX : Fintype.card J < Fintype.card X) (X4 : Fintype.card X ≤ 4 * Fintype.card J)
    (hs : Signs sg ((Fintype.card J : ℝ) ^ (1 - α))) (hf : Forbidden sg Φ ((Fintype.card J : ℝ) ^ (1 - α)))
    (n1000 : 1000 ≤ Fintype.card J) (l8 : 8 ≤ Real.log (Fintype.card J) ^ 2)
    (p1 : 1 ≤ (Fintype.card J : ℝ) ^ (1 - α)) (l3 : 3 ≤ Real.log (Fintype.card J))
    (g1 : 1000000 * Cc * ((Fintype.card J : ℝ) ^ (1 - α) * Real.log (Fintype.card J)) ≤
      (Fintype.card J : ℝ) ^ (1 - 995 / 1000 * α))
    (g2 : 1000000 * Cc * ((Fintype.card J : ℝ) ^ (1 - α) * Real.log (Fintype.card J)) ≤ Fintype.card J)
    (g3 : 1000000 * Cc * ((Fintype.card J : ℝ) ^ (1 - α) * Real.log (Fintype.card J)) ≤
      (Fintype.card J : ℝ) ^ (1 - 33 / 100 * α) / 2)
    (g5 : 4 * C2 * Lr (995 / 1000 * α) (Fintype.card J) ≤ (Fintype.card J : ℝ) ^ (1 - 33 / 100 * α) / 2)
    (carry : ∀ B : ℕ, ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (s t : A → J), (∀ e, s e ≠ t e) ∧
      (∀ i, ((univ.filter fun e => s e = i ∨ t e = i).card : ℝ) ≤
        Cc * ((B + 1) * Real.log (2 * Fintype.card J * (B + 1)))) ∧
      ∀ c : J → ℤ, (∀ i, |c i| ≤ B) → ∑ i, c i = 0 →
        ∃ Q : Finset A, ∀ i, ∑ e ∈ Q, ((if i = s e then (1 : ℤ) else 0) - if i = t e then 1 else 0) = c i)
    (rects : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (sg' : J × Y → ℤ) (Φ' : Finset (J × Y)),
      Fintype.card Y ≤ Fintype.card J →
      (Fintype.card J : ℝ) ≤ Fintype.card Y * Real.log (Fintype.card J) ^ 2 →
      Signs sg' ((Fintype.card J : ℝ) ^ (1 - 995 / 1000 * α)) →
      Forbidden sg' Φ' ((Fintype.card J : ℝ) ^ (1 - 995 / 1000 * α)) →
      ∃ l : Finset (Rect J Y), (∀ r ∈ l, r.Ok) ∧
        (∀ D, Carried sg' D → ZeroMargins D → Gen l D) ∧
        (∀ r ∈ l, ∀ p, (r.Pos p → sg' p ≠ -1 ∧ p ∉ Φ') ∧ (r.Neg p → sg' p ≠ 1 ∧ p ∉ Φ')) ∧
        (∀ p, (uses l p : ℝ) ≤ C2) ∧
        (∀ p j, (l.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1 ∧
          (l.filter fun r => r.Neg p ∧ r.Rows p.1 j).card ≤ 1) ∧
        (∀ i, ((univ.filter fun x => 0 < uses l (i, x)).card : ℝ) ≤ C2 * Lr (995 / 1000 * α) (Fintype.card J)) ∧
        ∀ x, ((univ.filter fun i => 0 < uses l (i, x)).card : ℝ) ≤ C2 * Lr (995 / 1000 * α) (Fintype.card J)) :
    ∃ l : Finset (Rect J X), (∀ r ∈ l, r.Ok) ∧
      (∀ D, Carried sg D → ZeroMargins D → Gen l D) ∧
      (∀ r ∈ l, ∀ p, (r.Pos p → sg p ≠ -1 ∧ p ∉ Φ) ∧ (r.Neg p → sg p ≠ 1 ∧ p ∉ Φ)) ∧
      (∀ p, (uses l p : ℝ) ≤ C2 + 1) ∧
      (∀ p j, (l.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1 ∧
        (l.filter fun r => r.Neg p ∧ r.Rows p.1 j).card ≤ 1) ∧
      (∀ i, ((univ.filter fun x => 0 < uses l (i, x)).card : ℝ) ≤ (Fintype.card J : ℝ) ^ (1 - 33 / 100 * α)) ∧
      ∀ x, ((univ.filter fun i => 0 < uses l (i, x)).card : ℝ) ≤ (Fintype.card J : ℝ) ^ (1 - 33 / 100 * α) := by
  set n := Fintype.card J with hn
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nR : (1000 : ℝ) ≤ n := by exact_mod_cast n1000
  set b0 : ℝ := (n : ℝ) ^ (1 - α) with hb0
  set Δ : ℝ := 6 * Cc * (b0 * Real.log n) with hΔ
  have Δ0 : 0 < Δ := by
    have : 0 < Real.log n := by linarith
    positivity
  have bΔ : b0 ≤ Δ := by
    have a : (1 : ℝ) ≤ 6 * Cc * Real.log n := by
      have := mul_le_mul Cc1 l3 (by norm_num) (by linarith)
      linarith
    have e : Δ = b0 * (6 * Cc * Real.log n) := by rw [hΔ]; ring
    rw [e]
    exact le_mul_of_one_le_right (by positivity) a
  have Δe : 1000000 * Cc * (b0 * Real.log n) = 1000000 / 6 * Δ := by rw [hΔ]; ring
  rw [Δe] at g1 g2 g3
  -- the carries
  set B : ℕ := ⌊b0⌋₊ with hB
  obtain ⟨A, _, _, s, t, st, arcs, real⟩ := carry B
  have arcs' : ∀ i, ((univ.filter fun e => s e = i ∨ t e = i).card : ℝ) ≤ Δ := fun i =>
    (arcs i).trans (arcs_at α0 α1 Cc1 n1000 hb0 p1 l3 (hB ▸ Nat.floor_le (le_trans zero_le_one p1)))
  have cA : (Fintype.card A : ℝ) ≤ n * Δ := arcs_all s t arcs'
  -- the parts
  have Xne : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨π, part_le, part_ge⟩ := four_parts X4
  have part_big : ∀ a, (n : ℝ) / 8 ≤ Fintype.card {x // π x = a} := by
    intro a
    have h := part_ge a
    have h' : n ≤ 8 * Fintype.card {x // π x = a} := by omega
    have h'' : (n : ℝ) ≤ 8 * Fintype.card {x // π x = a} := by exact_mod_cast h'
    linarith
  -- the choice of the columns
  set F : Finset (J × X) := univ.filter fun p => sg p ≠ 0 ∨ p ∈ Φ with hF
  set P : Fin 3 × A × Bool → Finset X := fun k => univ.filter fun x => π x = if k.2.2 then 0 else k.1.succ with hP
  set i1 : Fin 3 × A × Bool → J := fun k => s k.2.1 with hi1
  set i2 : Fin 3 × A × Bool → J := fun k => t k.2.1 with hi2
  have cnear : ∀ j, ((near i1 i2 j).card : ℝ) ≤ 6 * Δ := by
    intro j
    have e : near i1 i2 j = (univ : Finset (Fin 3)) ×ˢ
        ((univ.filter fun e => s e = j ∨ t e = j) ×ˢ (univ : Finset Bool)) := by
      ext ⟨a, e, c⟩
      simp [near, hi1, hi2]
    rw [e, card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_bool]
    push_cast
    linarith [arcs' j]
  have cF : ∀ i (S : Finset X), ((S.filter fun x => (i, x) ∈ F).card : ℝ) ≤ 2 * b0 := by
    intro i S
    have c : (S.filter fun x => (i, x) ∈ F) ⊆ (univ.filter fun x => sg (i, x) ≠ 0) ∪ univ.filter fun x => (i, x) ∈ Φ := by
      intro x hx
      have h := (mem_filter.1 (mem_filter.1 hx).2).2
      rw [mem_union, mem_filter, mem_filter]
      exact h.imp (fun q => ⟨mem_univ _, q⟩) fun q => ⟨mem_univ _, q⟩
    have h := (card_le_card c).trans (card_union_le _ _)
    have h' : ((S.filter fun x => (i, x) ∈ F).card : ℝ) ≤ (univ.filter fun x => sg (i, x) ≠ 0).card +
        (univ.filter fun x => (i, x) ∈ Φ).card := by exact_mod_cast h
    linarith [hs.row i, hf.row i]
  have room : ∀ k, (((P k).filter fun x => (i1 k, x) ∈ F).card : ℝ) + ((P k).filter fun x => (i2 k, x) ∈ F).card +
      (near i1 i2 (i1 k)).card + (near i1 i2 (i2 k)).card + Fintype.card (Fin 3 × A × Bool) / (100 * Δ) <
      (P k).card := by
    intro k
    have c : (Fintype.card (Fin 3 × A × Bool) : ℝ) / (100 * Δ) ≤ 6 * n / 100 := by
      rw [div_le_iff₀ (by positivity), Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      have e : 6 * (n : ℝ) / 100 * (100 * Δ) = 6 * (n * Δ) := by ring
      linarith
    have q : (n : ℝ) / 4 - 1 ≤ (P k).card := by
      have h := part_ge (if k.2.2 then 0 else k.1.succ)
      rw [Fintype.card_subtype] at h
      have h' : n ≤ 4 * (P k).card + 4 := by
        show n ≤ 4 * (univ.filter fun x => π x = if k.2.2 then 0 else k.1.succ).card + 4
        omega
      have h'' : (n : ℝ) ≤ 4 * (P k).card + 4 := by exact_mod_cast h'
      linarith
    linarith [cF (i1 k) (P k), cF (i2 k) (P k), cnear (i1 k), cnear (i2 k)]
  obtain ⟨f, good⟩ := greedy i1 i2 P F (100 * Δ) (by positivity) room univ
  -- the rectangles of the first kind
  have free0 : ∀ (i : J) x, (i, x) ∉ F → sg (i, x) = 0 ∧ (i, x) ∉ Φ := fun i x h =>
    ⟨by_contra fun z => h (mem_filter.2 ⟨mem_univ _, Or.inl z⟩), fun z => h (mem_filter.2 ⟨mem_univ _, Or.inr z⟩)⟩
  have H : First sg Φ s t π f :=
    { st := st
      col := fun q c => (mem_filter.1 (good.mem (q.1, q.2, c) (mem_univ _)).1).2
      apart := fun k k' ne e => good.apart k (mem_univ _) k' (mem_univ _) ne e
      frees := fun k => free0 _ _ (good.mem k (mem_univ _)).2.1
      freet := fun k => free0 _ _ (good.mem k (mem_univ _)).2.2 }
  set T1 : Finset (Rect J X) := univ.image (R1 s t f) with hT1
  -- used places in a row and in a column
  have urow : ∀ i x q, (R1 s t f q).Pos (i, x) ∨ (R1 s t f q).Neg (i, x) → x ∈ (near i1 i2 i).image f := by
    intro i x q h
    obtain ⟨c, e, r⟩ := First.used (s := s) (t := t) (f := f) q (i, x) h
    refine mem_image.2 ⟨(q.1, q.2, c), mem_filter.2 ⟨mem_univ _, ?_⟩, e.symm⟩
    exact r.imp Eq.symm Eq.symm
  have crow : ∀ i, (((near i1 i2 i).image f).card : ℝ) ≤ 6 * Δ := fun i =>
    (show (_ : ℝ) ≤ ((near i1 i2 i).card : ℝ) by exact_mod_cast card_image_le).trans (cnear i)
  set ucol : X → Finset J := fun x => (univ.filter fun k => f k = x).biUnion fun k => {i1 k, i2 k} with hucol
  have ucol_mem : ∀ i x q, (R1 s t f q).Pos (i, x) ∨ (R1 s t f q).Neg (i, x) → i ∈ ucol x := by
    intro i x q h
    obtain ⟨c, e, r⟩ := First.used (s := s) (t := t) (f := f) q (i, x) h
    refine mem_biUnion.2 ⟨(q.1, q.2, c), mem_filter.2 ⟨mem_univ _, e.symm⟩, ?_⟩
    rw [mem_insert, mem_singleton]; exact r
  have ccol : ∀ x, ((ucol x).card : ℝ) ≤ 200 * Δ + 2 := by
    intro x
    have h : (ucol x).card ≤ (univ.filter fun k => f k = x).card * 2 :=
      card_biUnion_le_card_mul _ _ _ fun k _ => card_le_two
    have h' : ((ucol x).card : ℝ) ≤ (univ.filter fun k => f k = x).card * 2 := by exact_mod_cast h
    linarith [good.load x]
  have small : b0 + (200 * Δ + 2) ≤ (n : ℝ) ^ (1 - 995 / 1000 * α) := by
    have : (1 : ℝ) ≤ Δ := p1.trans bΔ
    linarith
  have b0le : b0 ≤ (n : ℝ) ^ (1 - 995 / 1000 * α) := by linarith
  -- the sub-tables
  have sub : ∀ a : Fin 4, ∃ l : Finset (Rect J {x // π x = a}), (∀ r ∈ l, r.Ok) ∧
      (∀ D, Carried (fun p => sg1 sg s t f (p.1, p.2.1)) D → ZeroMargins D → Gen l D) ∧
      (∀ r ∈ l, ∀ p, (r.Pos p → sg1 sg s t f (p.1, p.2.1) ≠ -1 ∧ (p.1, p.2.1) ∉ Φ) ∧
        (r.Neg p → sg1 sg s t f (p.1, p.2.1) ≠ 1 ∧ (p.1, p.2.1) ∉ Φ)) ∧
      (∀ p, (uses l p : ℝ) ≤ C2) ∧
      (∀ p j, (l.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1 ∧
        (l.filter fun r => r.Neg p ∧ r.Rows p.1 j).card ≤ 1) ∧
      (∀ i, ((univ.filter fun x => 0 < uses l (i, x)).card : ℝ) ≤ C2 * Lr (995 / 1000 * α) n) ∧
      ∀ x, ((univ.filter fun i => 0 < uses l (i, x)).card : ℝ) ≤ C2 * Lr (995 / 1000 * α) n := by
    intro a
    set Φa : Finset (J × {x // π x = a}) := univ.filter fun p => (p.1, p.2.1) ∈ Φ with hΦa
    obtain ⟨signs, forb⟩ := sub_tables H hs.val hf.out (fun i => (near i1 i2 i).image f) ucol urow ucol_mem
      (m := (n : ℝ) ^ (1 - 995 / 1000 * α))
      (fun i => by linarith [hs.row i, crow i, Δ0.le]) (fun x => by linarith [hs.col x, ccol x])
      (fun i => (hf.row i).trans b0le) (fun x => (hf.col x).trans b0le) a
    have big : (n : ℝ) ≤ Fintype.card {x // π x = a} * Real.log n ^ 2 := by
      have h := mul_le_mul (part_big a) l8 (by norm_num) (Nat.cast_nonneg _)
      linarith
    obtain ⟨l, h1, h2, h3, h4, h5, h6, h7⟩ := rects {x // π x = a} _ Φa (part_le a) big signs forb
    refine ⟨l, h1, h2, fun r hr p => ⟨fun c => ?_, fun c => ?_⟩, h4, h5, h6, h7⟩
    · obtain ⟨d, e⟩ := (h3 r hr p).1 c
      exact ⟨d, fun m => e (mem_filter.2 ⟨mem_univ _, m⟩)⟩
    · obtain ⟨d, e⟩ := (h3 r hr p).2 c
      exact ⟨d, fun m => e (mem_filter.2 ⟨mem_univ _, m⟩)⟩
  choose L Lok Lgen Lsign Luses Lpart Lrow Lcol using sub
  have sign2 := sign_second (sg1 sg s t f) Φ L Lsign
  have first : ∀ r ∈ T1, ∃ q, R1 s t f q = r := fun r hr => by
    obtain ⟨q, -, h⟩ := mem_image.1 hr
    exact ⟨q, h⟩
  have usesL : ∀ r ∈ T2 L, ∀ p : J × X, r.Pos p ∨ r.Neg p → ∃ r' ∈ L (π p.2), emb r' = r ∧
      (r'.Pos (p.1, ⟨p.2, rfl⟩) ∨ r'.Neg (p.1, ⟨p.2, rfl⟩)) := by
    intro r hr p h
    rcases h with h | h
    · obtain ⟨r', a, b, c⟩ := (mem2 L r hr p).1 h
      exact ⟨r', a, b, Or.inl c⟩
    · obtain ⟨r', a, b, c⟩ := (mem2 L r hr p).2 h
      exact ⟨r', a, b, Or.inr c⟩
  refine ⟨T1 ∪ T2 L, fun r hr => ?_, fun D hD zm => ?hgen, fun r hr p => ?_, fun p => ?_, fun p j => ?_, fun i => ?_,
    fun x => ?_⟩
  · rcases mem_union.1 hr with h | h
    · obtain ⟨q, rfl⟩ := first r h
      exact H.ok1 q
    · obtain ⟨a, -, h⟩ := mem_biUnion.1 h
      obtain ⟨r', r'L, rfl⟩ := mem_image.1 h
      exact emb_ok (Lok a r' r'L)
  rotate_left
  · rcases mem_union.1 hr with h | h
    · obtain ⟨q, rfl⟩ := first r h
      refine ⟨fun c => ?_, fun c => ?_⟩
      · obtain ⟨a, b⟩ := H.free q p (Or.inl c)
        exact ⟨by rw [a]; decide, b⟩
      · obtain ⟨a, b⟩ := H.free q p (Or.inr c)
        exact ⟨by rw [a]; decide, b⟩
    · refine ⟨fun c => ?_, fun c => ?_⟩
      · obtain ⟨a, b⟩ := (sign2 r h p).1 c
        refine ⟨fun z => a ?_, b⟩
        rw [First.at_free p fun q u => ?_, z]
        have := (H.free q p u).1
        rw [this] at z
        exact absurd z (by decide)
      · obtain ⟨a, b⟩ := (sign2 r h p).2 c
        refine ⟨fun z => a ?_, b⟩
        rw [First.at_free p fun q u => ?_, z]
        have := (H.free q p u).1
        rw [this] at z
        exact absurd z (by decide)
  · have c1 : (T1.filter fun r => r.Pos p ∨ r.Neg p).card ≤ 1 := H.one1 p _ fun r hr => mem_filter.1 hr
    have c2 : ((T2 L).filter fun r => r.Pos p ∨ r.Neg p).card ≤ uses (L (π p.2)) (p.1, ⟨p.2, rfl⟩) := by
      refine le_trans (card_le_card (fun r hr => ?_)) (card_image_le (f := emb))
      obtain ⟨rT, u⟩ := mem_filter.1 hr
      obtain ⟨r', a, b, c⟩ := usesL r rT p u
      exact mem_image.2 ⟨r', mem_filter.2 ⟨a, c⟩, b⟩
    have h : uses (T1 ∪ T2 L) p ≤ 1 + uses (L (π p.2)) (p.1, ⟨p.2, rfl⟩) := by
      unfold Groups.uses
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add c1 c2)
    have h' : (uses (T1 ∪ T2 L) p : ℝ) ≤ 1 + uses (L (π p.2)) (p.1, ⟨p.2, rfl⟩) := by exact_mod_cast h
    linarith [Luses (π p.2) (p.1, ⟨p.2, rfl⟩)]
  · constructor
    · by_cases h : ∃ q, (R1 s t f q).Pos p
      · obtain ⟨q, h⟩ := h
        refine H.one1 p _ fun r hr => ?_
        obtain ⟨rl, rp, -⟩ := mem_filter.1 hr
        refine ⟨(mem_union.1 rl).resolve_right fun r2 => ?_, Or.inl rp⟩
        exact ((sign2 r r2 p).1 rp).1 (by rw [H.at_used q p (Or.inl h), ent_pos (H.ok1 q) h])
      · refine le_trans (card_le_card (t := ((L (π p.2)).filter fun r => r.Pos (p.1, ⟨p.2, rfl⟩) ∧ r.Rows p.1 j).image
          emb) fun r hr => ?_) (card_image_le.trans (Lpart _ _ j).1)
        obtain ⟨rl, rp, rr⟩ := mem_filter.1 hr
        rcases mem_union.1 rl with r1 | r2
        · obtain ⟨q, rfl⟩ := first r r1
          exact absurd ⟨q, rp⟩ h
        · obtain ⟨r', a, rfl, c⟩ := (mem2 L r r2 p).1 rp
          exact mem_image.2 ⟨r', mem_filter.2 ⟨a, c, (emb_rows r' _ _).1 rr⟩, rfl⟩
    · by_cases h : ∃ q, (R1 s t f q).Neg p
      · obtain ⟨q, h⟩ := h
        refine H.one1 p _ fun r hr => ?_
        obtain ⟨rl, rp, -⟩ := mem_filter.1 hr
        refine ⟨(mem_union.1 rl).resolve_right fun r2 => ?_, Or.inr rp⟩
        exact ((sign2 r r2 p).2 rp).1 (by rw [H.at_used q p (Or.inr h), ent_neg (H.ok1 q) h]; rfl)
      · refine le_trans (card_le_card (t := ((L (π p.2)).filter fun r => r.Neg (p.1, ⟨p.2, rfl⟩) ∧ r.Rows p.1 j).image
          emb) fun r hr => ?_) (card_image_le.trans (Lpart _ _ j).2)
        obtain ⟨rl, rp, rr⟩ := mem_filter.1 hr
        rcases mem_union.1 rl with r1 | r2
        · obtain ⟨q, rfl⟩ := first r r1
          exact absurd ⟨q, rp⟩ h
        · obtain ⟨r', a, rfl, c⟩ := (mem2 L r r2 p).2 rp
          exact mem_image.2 ⟨r', mem_filter.2 ⟨a, c, (emb_rows r' _ _).1 rr⟩, rfl⟩
  · have c : (univ.filter fun x => 0 < uses (T1 ∪ T2 L) (i, x)) ⊆ (near i1 i2 i).image f ∪
        univ.biUnion fun a => (univ.filter fun x => 0 < uses (L a) (i, x)).image Subtype.val := by
      intro x hx
      obtain ⟨r, hr⟩ := card_pos.1 (mem_filter.1 hx).2
      obtain ⟨rl, u⟩ := mem_filter.1 hr
      rw [mem_union]
      rcases mem_union.1 rl with r1 | r2
      · obtain ⟨q, rfl⟩ := first r r1
        exact Or.inl (urow i x q u)
      · obtain ⟨r', a, -, b⟩ := usesL r r2 (i, x) u
        refine Or.inr (mem_biUnion.2 ⟨π x, mem_univ _, mem_image.2 ⟨⟨x, rfl⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩⟩)
        exact card_pos.2 ⟨r', mem_filter.2 ⟨a, b⟩⟩
    have h := (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have h' : ((univ.filter fun x => 0 < uses (T1 ∪ T2 L) (i, x)).card : ℝ) ≤ ((near i1 i2 i).image f).card +
        ∑ a : Fin 4, (((univ.filter fun x => 0 < uses (L a) (i, x)).image Subtype.val).card : ℝ) := by
      exact_mod_cast h
    have s4 : ∑ a : Fin 4, (((univ.filter fun x => 0 < uses (L a) (i, x)).image Subtype.val).card : ℝ) ≤
        4 * (C2 * Lr (995 / 1000 * α) n) := by
      refine (sum_le_sum fun a _ => (show (_ : ℝ) ≤ ((univ.filter fun x => 0 < uses (L a) (i, x)).card : ℝ) by
        exact_mod_cast card_image_le).trans (Lrow a i)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have : (0 : ℝ) ≤ Δ := Δ0.le
    linarith [crow i]
  · have c : (univ.filter fun i => 0 < uses (T1 ∪ T2 L) (i, x)) ⊆
        ucol x ∪ univ.filter fun i => 0 < uses (L (π x)) (i, ⟨x, rfl⟩) := by
      intro i hi
      obtain ⟨r, hr⟩ := card_pos.1 (mem_filter.1 hi).2
      obtain ⟨rl, u⟩ := mem_filter.1 hr
      rw [mem_union, mem_filter]
      rcases mem_union.1 rl with r1 | r2
      · obtain ⟨q, rfl⟩ := first r r1
        exact Or.inl (ucol_mem i x q u)
      · obtain ⟨r', a, -, b⟩ := usesL r r2 (i, x) u
        exact Or.inr ⟨mem_univ _, card_pos.2 ⟨r', mem_filter.2 ⟨a, b⟩⟩⟩
    have h := (card_le_card c).trans (card_union_le _ _)
    have h' : ((univ.filter fun i => 0 < uses (T1 ∪ T2 L) (i, x)).card : ℝ) ≤ (ucol x).card +
        (univ.filter fun i => 0 < uses (L (π x)) (i, ⟨x, rfl⟩)).card := by exact_mod_cast h
    have q := Lcol (π x) ⟨x, rfl⟩
    have l0 : 0 ≤ C2 * Lr (995 / 1000 * α) n := le_trans (Nat.cast_nonneg _) q
    have : (1 : ℝ) ≤ Δ := p1.trans bΔ
    linarith [ccol x]
  case hgen =>
    exact generate H hs.val (B := B) (fun i => Nat.le_floor (hs.row i)) real L Lgen
      (fun r hr p => ⟨fun c => ((sign2 r hr p).1 c).1, fun c => ((sign2 r hr p).2 c).1⟩) D hD zm

theorem stepWide : StepWide := by
  intro rect carry α α0 α1
  obtain ⟨C1, n1, one⟩ := rect α α0 α1
  obtain ⟨C2, n2, two⟩ := rect (995 / 1000 * α) (by positivity) (by linarith)
  obtain ⟨Cc, arcs⟩ := carry
  obtain ⟨n3, big⟩ := large α α0 α1 (max Cc 1) (max (max C1 C2) 1) (le_max_right _ _) (le_max_right _ _)
  set C := max (max C1 C2) 1 with hC
  refine ⟨C + 1, max (max n1 n2) n3, fun J X _ _ _ _ sg Φ hn X4 Jl hs hf => ?_⟩
  have h1 : n1 ≤ Fintype.card J := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h2 : n2 ≤ Fintype.card J := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  obtain ⟨n1000, l8, p1, l3, g1, g2, g3, g4, g5⟩ := big _ (le_trans (le_max_right _ _) hn)
  have C1C : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have C2C : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have Lr0 : ∀ β : ℝ, 0 ≤ Lr β (Fintype.card J) := fun β => by unfold Groups.Lr; positivity
  by_cases hX : Fintype.card X ≤ Fintype.card J
  · obtain ⟨l, ok, gen, sign, us, part, row, col⟩ := one J X sg Φ h1 hX Jl hs hf
    refine ⟨l, ok, gen, sign, fun p => (us p).trans (by linarith), part, fun i => ?_, fun x => ?_⟩
    · exact (row i).trans ((mul_le_mul_of_nonneg_right C1C (Lr0 _)).trans g4)
    · exact (col x).trans ((mul_le_mul_of_nonneg_right C1C (Lr0 _)).trans g4)
  · refine wide α0 α1 (Cc := max Cc 1) (C2 := C) (le_max_right _ _) (le_max_right _ _) sg Φ (not_le.1 hX) X4 hs hf
      n1000 l8 p1 l3 g1 g2 g3 g5 (fun B => ?_) fun Y _ _ sg' Φ' hY big' hs' hf' => ?_
    · obtain ⟨A, fa, da, s, t, st, a, r⟩ := arcs J B
      refine ⟨A, fa, da, s, t, st, fun i => (a i).trans ?_, r⟩
      refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      have J1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (show 1 ≤ Fintype.card J by omega)
      have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      have := mul_le_mul J1 (show (1 : ℝ) ≤ B + 1 by linarith) zero_le_one (by positivity)
      linarith
    · obtain ⟨l, ok, gen, sign, us, part, row, col⟩ := two J Y sg' Φ' h2 hY big' hs' hf'
      refine ⟨l, ok, gen, sign, fun p => (us p).trans C2C, part, fun i => ?_, fun x => ?_⟩
      · exact (row i).trans (mul_le_mul_of_nonneg_right C2C (Lr0 _))
      · exact (col x).trans (mul_le_mul_of_nonneg_right C2C (Lr0 _))

end Resolutions.WideP
