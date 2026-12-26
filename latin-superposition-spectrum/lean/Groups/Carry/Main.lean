module

public import Groups.Steps

/-!
# The carries (`StepCarry : Networks → CarryLists`)

Each index gets `B + 1` terminals of the network and an equal share of the formal vertices; the arcs between different
indices are kept.
-/

@[expose] public section

namespace Groups.CarryProof

open Finset
open scoped Classical

theorem card_mod (m k r : ℕ) : (univ.filter fun x : Fin m => x.val % k = r).card ≤ m / k + 1 := by
  have sub : (univ.filter fun x : Fin m => x.val % k = r).image Fin.val ⊆ (range (m / k + 1)).image fun p => r + k * p := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have h := (mem_filter.1 hi).2
    refine mem_image.2 ⟨i.val / k, mem_range.2 ?_, by rw [← h]; exact Nat.mod_add_div _ _⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ Fin.val_injective, card_range] at this

theorem stepCarry : StepCarry := by
  intro nets
  obtain ⟨C, N⟩ := nets
  set C0 := max C 0 with hC0
  have C00 : 0 ≤ C0 := le_max_right _ _
  refine ⟨C0 * (C0 + 3), fun ι _ _ B => ?_⟩
  rcases isEmpty_or_nonempty ι with ie | ne
  · refine ⟨Empty, inferInstance, inferInstance, fun e => e.elim, fun e => e.elim, fun e => e.elim,
      fun i => (ie.false i).elim, fun c _ _ => ⟨∅, fun i => (ie.false i).elim⟩⟩
  set n := Fintype.card ι with hn
  have n0 : 0 < n := Fintype.card_pos
  obtain ⟨F, fF, dF, Ar, loop, cF, deg, route⟩ := N (ι × Fin (B + 1))
  have cT : Fintype.card (ι × Fin (B + 1)) = n * (B + 1) := by rw [Fintype.card_prod, Fintype.card_fin]
  set ei : Fin n ≃ ι := (Fintype.equivFin ι).symm with hei
  set eF := Fintype.equivFin F with heF
  set π : (ι × Fin (B + 1)) ⊕ F → ι := fun v =>
    Sum.elim Prod.fst (fun w => ei ⟨(eF w).val % n, Nat.mod_lt _ n0⟩) v with hπ
  set Q := Ar.filter fun p => π p.1 ≠ π p.2 with hQ
  set A := {p // p ∈ Q} with hA
  set s : A → ι := fun e => π e.1.1 with hs
  set t : A → ι := fun e => π e.1.2 with ht
  refine ⟨A, inferInstance, inferInstance, s, t, fun e => (mem_filter.1 e.2).2, fun i => ?_, fun c hc sum0 => ?_⟩
  · -- degrees
    set V := univ.filter fun v => π v = i with hV
    have le : (univ.filter fun e => s e = i ∨ t e = i).card ≤
        ∑ v ∈ V, (Ar.filter fun e => e.1 = v ∨ e.2 = v).card := by
      have inj : (univ.filter fun e => s e = i ∨ t e = i).card ≤
          (V.biUnion fun v => Ar.filter fun e => e.1 = v ∨ e.2 = v).card := by
        refine card_le_card_of_injOn (fun e => e.1) (fun e he => ?_) fun a _ b _ h => Subtype.ext h
        have h := (mem_filter.1 he).2
        have ar := (mem_filter.1 e.2).1
        refine mem_biUnion.2 ?_
        rcases h with h | h
        · exact ⟨e.1.1, mem_filter.2 ⟨mem_univ _, h⟩, mem_filter.2 ⟨ar, Or.inl rfl⟩⟩
        · exact ⟨e.1.2, mem_filter.2 ⟨mem_univ _, h⟩, mem_filter.2 ⟨ar, Or.inr rfl⟩⟩
      exact inj.trans card_biUnion_le
    have cV : V.card ≤ (B + 1) + (Fintype.card F / n + 1) := by
      have sub : V ⊆ (univ.image fun k : Fin (B + 1) => (Sum.inl (i, k) : (ι × Fin (B + 1)) ⊕ F)) ∪
          (univ.filter fun w : F => (eF w).val % n = (ei.symm i).val).image Sum.inr := by
        intro v hv
        have h := (mem_filter.1 hv).2
        rw [mem_union]
        rcases v with ⟨j, k⟩ | w
        · left
          have : j = i := h
          exact mem_image.2 ⟨k, mem_univ _, by rw [this]⟩
        · right
          have : ei ⟨(eF w).val % n, Nat.mod_lt _ n0⟩ = i := h
          refine mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
          rw [← this, Equiv.symm_apply_apply]
      refine (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
      · exact card_image_le.trans (by simp)
      · refine card_image_le.trans ?_
        have : (univ.filter fun w : F => (eF w).val % n = (ei.symm i).val).card ≤
            (univ.filter fun x : Fin (Fintype.card F) => x.val % n = (ei.symm i).val).card :=
          card_le_card_of_injOn eF (fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2⟩)
            fun a _ b _ h => eF.injective h
        exact this.trans (card_mod _ _ _)
    set L := Real.log (2 * n * (B + 1)) with hL
    have L69 : 0.69 ≤ L := by
      have : Real.log 2 ≤ L := by
        refine Real.log_le_log (by norm_num) ?_
        have : 2 * 1 ≤ 2 * n * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
        exact_mod_cast (show 2 ≤ 2 * n * (B + 1) by omega)
      linarith [Real.log_two_gt_d9]
    have n0' : (0 : ℝ) < n := by exact_mod_cast n0
    have B1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) B; linarith
    have fn : ((Fintype.card F / n : ℕ) : ℝ) ≤ C0 * ((B + 1) * L) := by
      refine Nat.cast_div_le.trans ?_
      rw [div_le_iff₀ n0']
      have e : Real.log (2 * (Fintype.card (ι × Fin (B + 1)) : ℝ)) = L := by
        rw [cT, hL]; push_cast; ring_nf
      rw [e, cT] at cF
      refine cF.trans ?_
      have : C * (((n * (B + 1) : ℕ) : ℝ) * L) ≤ C0 * (((n * (B + 1) : ℕ) : ℝ) * L) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      refine this.trans (le_of_eq ?_)
      push_cast; ring
    have Vr : (V.card : ℝ) ≤ (C0 + 3) * ((B + 1) * L) := by
      have a : (V.card : ℝ) ≤ ((B : ℝ) + 1) + (((Fintype.card F / n : ℕ) : ℝ) + 1) := by exact_mod_cast cV
      have b : 0.69 * ((B : ℝ) + 1) ≤ (B + 1) * L := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left L69 (by linarith)
      linarith
    have D : ∀ v ∈ V, ((Ar.filter fun e => e.1 = v ∨ e.2 = v).card : ℝ) ≤ C0 := fun v _ =>
      (deg v).trans (le_max_left _ _)
    calc ((univ.filter fun e => s e = i ∨ t e = i).card : ℝ)
        ≤ ∑ v ∈ V, ((Ar.filter fun e => e.1 = v ∨ e.2 = v).card : ℝ) := by exact_mod_cast le
      _ ≤ ∑ _v ∈ V, C0 := sum_le_sum D
      _ = V.card * C0 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (C0 + 3) * ((B + 1) * L) * C0 := mul_le_mul_of_nonneg_right Vr C00
      _ = C0 * (C0 + 3) * ((B + 1) * Real.log (2 * Fintype.card ι * (B + 1))) := by
        rw [hL, hn]; ring
  · -- routing
    set f : ι × Fin (B + 1) → ℤ := fun p => if (p.2.val : ℤ) < |c p.1| then Int.sign (c p.1) else 0 with hf
    have fval : ∀ p, f p = -1 ∨ f p = 0 ∨ f p = 1 := by
      intro p
      simp only [hf]
      split_ifs
      · rcases lt_trichotomy (c p.1) 0 with h | h | h
        · exact Or.inl (Int.sign_eq_neg_one_of_neg h)
        · exact Or.inr (Or.inl (by rw [h]; rfl))
        · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos h))
      · exact Or.inr (Or.inl rfl)
    have fi : ∀ i, ∑ k : Fin (B + 1), f (i, k) = c i := by
      intro i
      simp only [hf]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have cnt : (univ.filter fun k : Fin (B + 1) => (k.val : ℤ) < |c i|).card = (c i).natAbs := by
        have le : (c i).natAbs ≤ B := by
          have := hc i
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
        have img : (univ.filter fun k : Fin (B + 1) => (k.val : ℤ) < |c i|).image Fin.val = range (c i).natAbs := by
          ext x
          simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          constructor
          · rintro ⟨k, hk, rfl⟩
            rw [Int.abs_eq_natAbs] at hk
            exact_mod_cast hk
          · intro hx
            refine ⟨⟨x, by omega⟩, ?_, rfl⟩
            rw [Int.abs_eq_natAbs]
            exact_mod_cast hx
        have := congrArg card img
        rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
      rw [cnt, mul_comm, Int.sign_mul_natAbs]
    have ftot : ∑ p, f p = 0 := by
      rw [Fintype.sum_prod_type, sum_congr rfl fun i _ => fi i, sum0]
    obtain ⟨S, SA, term, formal⟩ := route f fval ftot
    refine ⟨univ.filter fun e : A => e.1 ∈ S, fun i => ?_⟩
    set w : ((ι × Fin (B + 1)) ⊕ F) × ((ι × Fin (B + 1)) ⊕ F) → ℤ := fun p =>
      (if i = π p.1 then 1 else 0) - if i = π p.2 then 1 else 0 with hw
    have a : ∑ e ∈ univ.filter (fun e : A => e.1 ∈ S), ((if i = s e then (1 : ℤ) else 0) - if i = t e then 1 else 0) =
        ∑ p ∈ S, w p := by
      have img : (univ.filter fun e : A => e.1 ∈ S).image Subtype.val = S.filter fun p => π p.1 ≠ π p.2 := by
        ext p
        simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨e, he, rfl⟩
          exact ⟨he, (mem_filter.1 e.2).2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨p, mem_filter.2 ⟨SA h1, h2⟩⟩, h1, rfl⟩
      have b : ∑ p ∈ S.filter (fun p => π p.1 ≠ π p.2), w p = ∑ p ∈ S, w p := by
        refine sum_filter_of_ne fun p _ h q => h ?_
        simp only [hw, q, sub_self]
      rw [← b, ← img, sum_image fun a _ b _ h => Subtype.ext h]
    rw [a]
    have flow : ∑ p ∈ S, w p = ∑ v ∈ univ.filter (fun v => π v = i),
        (((S.filter fun e => e.1 = v).card : ℤ) - (S.filter fun e => e.2 = v).card) := by
      have side : ∀ g : ((ι × Fin (B + 1)) ⊕ F) × ((ι × Fin (B + 1)) ⊕ F) → (ι × Fin (B + 1)) ⊕ F,
          ∑ v ∈ univ.filter (fun v => π v = i), ((S.filter fun e => g e = v).card : ℤ) =
            ∑ p ∈ S, if i = π (g p) then (1 : ℤ) else 0 := by
        intro g
        have : ∀ v, ((S.filter fun e => g e = v).card : ℤ) = ∑ p ∈ S, if g p = v then (1 : ℤ) else 0 := by
          intro v; rw [sum_boole]
        simp only [this]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_ite_eq]
        simp only [mem_filter, mem_univ, true_and, eq_comm]
      rw [sum_sub_distrib (s := univ.filter fun v => π v = i), side Prod.fst, side Prod.snd]
      simp only [hw]
      exact sum_sub_distrib _ _
    rw [flow, ← fi i]
    have split : univ.filter (fun v => π v = i) =
        (univ.image fun k : Fin (B + 1) => (Sum.inl (i, k) : (ι × Fin (B + 1)) ⊕ F)) ∪
          (univ.filter fun v => π v = i ∧ ∃ x : F, v = Sum.inr x) := by
      ext v
      simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
      rcases v with ⟨j, k⟩ | x
      · constructor
        · intro h
          have : j = i := h
          exact Or.inl ⟨k, by rw [this]⟩
        · rintro (⟨k', h⟩ | ⟨-, x, h⟩)
          · exact ((Prod.mk.inj (Sum.inl.inj h)).1).symm
          · exact absurd h (by simp)
      · constructor
        · intro h
          exact Or.inr ⟨h, x, rfl⟩
        · rintro (⟨k', h⟩ | ⟨h, -⟩)
          · exact absurd h (by simp)
          · exact h
    have disj : Disjoint (univ.image fun k : Fin (B + 1) => (Sum.inl (i, k) : (ι × Fin (B + 1)) ⊕ F))
        (univ.filter fun v => π v = i ∧ ∃ x : F, v = Sum.inr x) := by
      rw [disjoint_left]
      intro v hv h
      obtain ⟨k, -, rfl⟩ := mem_image.1 hv
      obtain ⟨-, x, q⟩ := (mem_filter.1 h).2
      exact absurd q (by simp)
    rw [split, sum_union disj, sum_image fun a _ b _ h => (Prod.mk.inj (Sum.inl.inj h)).2]
    have z : ∑ v ∈ univ.filter (fun v => π v = i ∧ ∃ x : F, v = Sum.inr x),
        (((S.filter fun e => e.1 = v).card : ℤ) - (S.filter fun e => e.2 = v).card) = 0 := by
      refine sum_eq_zero fun v hv => ?_
      obtain ⟨-, x, rfl⟩ := (mem_filter.1 hv).2
      rw [(formal x).1, sub_self]
    rw [z, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [(term (i, k)).1, (term (i, k)).2]
    rcases fval (i, k) with h | h | h <;> simp [h]

end Groups.CarryProof
