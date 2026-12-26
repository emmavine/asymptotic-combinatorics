module

public import Superposition.Conc.Op

/-!
# Hexagons

The trace of `T³`, `T p q = co (target p) (target q)`, counts pairs of closed hexagons, one in each square, whose six rows
correspond through `U`. The variables of a hexagon are `z 0, …, z 5` (symbols and columns in turn), and its row number
`k` is a function `R k` of `z k` and `z (k + 1)`; each of the three determines the third one from the second one.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The six rows of a hexagon. -/
def rows (R : Fin 6 → Fin n → Fin n → Fin n) (z : Fin 6 → Fin n) (k : Fin 6) : Fin n := R k (z k) (z (k + 1))

/-- `R` is injective in each argument. -/
def Bij (R : Fin 6 → Fin n → Fin n → Fin n) : Prop :=
  (∀ k y, Function.Injective fun x => R k x y) ∧ ∀ k x, Function.Injective fun y => R k x y

theorem six : (∀ m : Fin 6, m + 1 ≠ m) ∧ (∀ m : Fin 6, m + 1 + 1 ≠ m) ∧ (∀ m : Fin 6, m + 1 + 1 + 1 ≠ m) ∧
    (∀ m : Fin 6, m + 1 + 1 + 1 + 1 ≠ m) ∧ (∀ m : Fin 6, m + 1 + 1 + 1 + 1 + 1 ≠ m) ∧
    ∀ m k : Fin 6, k = m + 1 ∨ k = m + 1 + 1 ∨ k = m + 1 + 1 + 1 ∨ k = m + 1 + 1 + 1 + 1 ∨
      k = m + 1 + 1 + 1 + 1 + 1 ∨ k = m + 1 + 1 + 1 + 1 + 1 + 1 := by decide

/-- One value and the five following rows determine the hexagon. -/
theorem rows_determine {R : Fin 6 → Fin n → Fin n → Fin n} (hR : Bij R) (m : Fin 6) {z z' : Fin 6 → Fin n}
    (h0 : z (m + 1) = z' (m + 1)) (h : ∀ k, k ≠ m → rows R z k = rows R z' k) : z = z' := by
  have step : ∀ k, k ≠ m → z k = z' k → z (k + 1) = z' (k + 1) := by
    intro k km e
    have := h k km
    unfold rows at this
    rw [e] at this
    exact hR.2 k (z' k) this
  have a1 := step (m + 1) (six.1 m) h0
  have a2 := step (m + 1 + 1) (six.2.1 m) a1
  have a3 := step (m + 1 + 1 + 1) (six.2.2.1 m) a2
  have a4 := step (m + 1 + 1 + 1 + 1) (six.2.2.2.1 m) a3
  have a5 := step (m + 1 + 1 + 1 + 1 + 1) (six.2.2.2.2.1 m) a4
  funext k
  have cover := six.2.2.2.2.2 m k
  rcases cover with e | e | e | e | e | e <;> rw [e] <;> assumption

/-- Functions with at most `b` values: at most `b^m n^b`. -/
theorem card_few (m b : ℕ) (hm : 0 < m) :
    (univ.filter fun f : Fin m → Fin n => (univ.image f).card ≤ b).card ≤ b ^ m * n ^ b := by
  classical
  have h : (univ.filter fun f : Fin m → Fin n => (univ.image f).card ≤ b) ⊆
      (univ : Finset ((Fin m → Fin b) × (Fin b → Fin n))).image fun x => x.2 ∘ x.1 := by
    intro f hf
    have hc := (mem_filter.1 hf).2
    -- enumerate the values
    set s := univ.image f with hs
    have e0 : s.card ≤ b := hc
    let e : s ≃ Fin s.card := s.equivFin
    have mem : ∀ i, f i ∈ s := fun i => mem_image_of_mem f (mem_univ i)
    refine mem_image.2 ⟨(fun i => Fin.castLE e0 (e ⟨f i, mem i⟩),
      fun j => if h : j.val < s.card then (e.symm ⟨j, h⟩ : Fin n) else f ⟨0, hm⟩), mem_univ _, funext fun i => ?_⟩
    simp only [Function.comp_apply, Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta, symm_apply_apply]
  refine (card_le_card h).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]

/-- The number of hexagons with at most `b` different rows. -/
def few (R : Fin 6 → Fin n → Fin n → Fin n) (b : ℕ) : Finset (Fin 6 → Fin n) :=
  univ.filter fun z => (univ.image (rows R z)).card ≤ b

theorem few_two {R : Fin 6 → Fin n → Fin n → Fin n} (hR : Bij R) : (few R 2).card ≤ 64 * n ^ 3 := by
  classical
  have h : (few R 2).card ≤ ((univ.filter fun f : Fin 6 → Fin n => (univ.image f).card ≤ 2) ×ˢ
      (univ : Finset (Fin n))).card := by
    refine card_le_card_of_injOn (fun z => (rows R z, z (0 + 1))) (fun z hz => ?_) fun z _ z' _ e => ?_
    · exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hz)).2⟩, mem_univ _⟩)
    · simp only [Prod.mk.injEq] at e
      exact rows_determine hR 0 e.2 fun k _ => congrFun e.1 k
  refine h.trans ?_
  rw [card_product, card_univ, Fintype.card_fin]
  refine (Nat.mul_le_mul_right n (card_few 6 2 (by norm_num))).trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 1000000 in
theorem few_four {R : Fin 6 → Fin n → Fin n → Fin n} (hR : Bij R) : (few R 4).card ≤ 1458 * n ^ 4 := by
  classical
  -- forget a row which is alone, or any row
  set F : Fin 6 → Finset (Fin 6 → Fin n) := fun m : Fin 6 =>
    univ.filter fun z => (univ.image fun j : Fin 5 => rows R z (m.succAbove j)).card ≤ 3 with hF
  have cover : few R 4 ⊆ univ.biUnion F := by
    intro z hz
    have hz := (mem_filter.1 hz).2
    have split : ∀ m : Fin 6, univ.image (rows R z) =
        insert (rows R z m) (univ.image fun j : Fin 5 => rows R z (m.succAbove j)) := by
      intro m
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        by_cases h : k = m
        · exact Or.inl (by rw [h])
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h
          exact Or.inr ⟨j, by rw [hj]⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨m, rfl⟩
        · exact ⟨_, rfl⟩
    by_contra no
    simp only [mem_biUnion, mem_univ, true_and, not_exists] at no
    have big : ∀ m : Fin 6, 4 ≤ (univ.image fun j : Fin 5 => rows R z (m.succAbove j)).card := fun m => by
      have := no m
      simp only [hF, mem_filter, mem_univ, true_and, not_le] at this; omega
    -- then no row is alone, and there are at least eight of them
    have dup : ∀ m : Fin 6, rows R z m ∈ univ.image fun j : Fin 5 => rows R z (m.succAbove j) := by
      intro m
      by_contra h
      have := card_insert_of_notMem h
      rw [← split m] at this
      have := big m; omega
    have four : (univ.image (rows R z)).card = 4 := by
      refine le_antisymm hz ((big 0).trans (card_le_card ?_))
      rw [split 0]; exact subset_insert _ _
    have fib : ∀ x ∈ univ.image (rows R z), 2 ≤ (univ.filter fun k => rows R z k = x).card := by
      intro x hx
      obtain ⟨m, -, rfl⟩ := mem_image.1 hx
      obtain ⟨j, -, hj⟩ := mem_image.1 (dup m)
      rw [← card_pair (Fin.succAbove_ne m j).symm]
      refine card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_insert.1 hk with e | e
      · rw [e]
      · rw [mem_singleton.1 e]; exact hj
    have tot := card_eq_sum_card_fiberwise (f := rows R z) (s := univ) (t := univ.image (rows R z))
      fun k _ => mem_coe.2 (mem_image_of_mem _ (mem_univ k))
    have := card_nsmul_le_sum _ _ _ fib
    rw [← tot, four, card_univ, Fintype.card_fin] at this
    norm_num at this
  have each : ∀ m, (F m).card ≤ 243 * n ^ 4 := by
    intro m
    have h : (F m).card ≤ ((univ.filter fun f : Fin 5 → Fin n => (univ.image f).card ≤ 3) ×ˢ
        (univ : Finset (Fin n))).card := by
      refine card_le_card_of_injOn (fun z => (fun j => rows R z (m.succAbove j), z (m + 1))) (fun z hz => ?_)
        fun z _ z' _ e => ?_
      · exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hz)).2⟩, mem_univ _⟩)
      · simp only [Prod.mk.injEq] at e
        refine rows_determine hR m e.2 fun k km => ?_
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq km
        exact congrFun e.1 j
    refine h.trans ?_
    rw [card_product, card_univ, Fintype.card_fin]
    refine (Nat.mul_le_mul_right n (card_few 5 3 (by norm_num))).trans (le_of_eq ?_)
    ring
  refine (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum fun m _ => each m).trans (le_of_eq ?_)))
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

theorem few_five {R : Fin 6 → Fin n → Fin n → Fin n} (hR : Bij R) : (few R 5).card ≤ 36 * n ^ 5 := by
  classical
  set F : Fin 6 × Fin 6 → Finset (Fin 6 → Fin n) := fun p =>
    if p.1 = p.2 then ∅ else univ.filter fun z => rows R z p.1 = rows R z p.2 with hF
  have cover : few R 5 ⊆ univ.biUnion F := by
    intro z hz
    have hz := (mem_filter.1 hz).2
    have : ¬Function.Injective (rows R z) := fun inj => by
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at hz; omega
    simp only [Function.Injective, not_forall] at this
    obtain ⟨k, l, e, ne⟩ := this
    refine mem_biUnion.2 ⟨(k, l), mem_univ _, ?_⟩
    simp only [hF, if_neg ne]
    exact mem_filter.2 ⟨mem_univ _, e⟩
  have each : ∀ p, (F p).card ≤ n ^ 5 := by
    rintro ⟨k, l⟩
    simp only [hF]
    split_ifs with kl
    · simp
    -- a variable of the cell `l` which the cell `k` does not use
    obtain ⟨α, h⟩ : ∃ α : Fin 6, α ≠ k ∧ α ≠ k + 1 ∧ ((α = l ∧ l + 1 ≠ α) ∨ (α = l + 1 ∧ l ≠ α)) := by
      revert k l; decide
    have : (univ.filter fun z : Fin 6 → Fin n => rows R z k = rows R z l).card ≤
        (univ : Finset (Fin 5 → Fin n)).card := by
      refine card_le_card_of_injOn (fun z j => z (α.succAbove j)) (fun _ _ => mem_coe.2 (mem_univ _))
        fun z hz z' hz' e => ?_
      have off : ∀ i, i ≠ α → z i = z' i := fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; exact congrFun e j
      have e1 := (mem_filter.1 (mem_coe.1 hz)).2
      have e2 := (mem_filter.1 (mem_coe.1 hz')).2
      have ek : rows R z k = rows R z' k := by unfold rows; rw [off k h.1.symm, off (k + 1) h.2.1.symm]
      have el : rows R z l = rows R z' l := e1.symm.trans (ek.trans e2)
      have at_α : z α = z' α := by
        unfold rows at el
        rcases h.2.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · rw [off (l + 1) a2] at el
          rw [a1]; exact hR.1 l (z' (l + 1)) el
        · rw [off l a2] at el
          rw [a1]; exact hR.2 l (z' l) el
      funext i
      by_cases hi : i = α
      · rw [hi]; exact at_α
      · exact off i hi
    refine this.trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum fun m _ => each m).trans (le_of_eq ?_)))
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

end Superposition
