module

public import Variance.Steps
public import Discrepancy.Spread

@[expose] public section

/-!
# Entries, petals, and the finite Loomis-Whitney inequality

An entry is a triple (row, column, symbol). The petal `x = (i, c, s)` of `e = (k, c', s')` consists of the three other
cells of the intercalate: `(k, c, s)`, `(i, c', s)`, `(i, c, s')`.
-/

namespace Variance.Star

open Finset Equiv Intercalates

/-! ## Loomis-Whitney -/

theorem sum_fiber_le {α β : Type*} [DecidableEq α] (X : Finset α) (B : Finset (α × β)) :
    ∑ a ∈ X, (B.filter fun b => b.1 = a).card ≤ B.card := by
  simp only [card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_le_sum fun b _ => ?_
  rw [sum_ite_eq]
  split_ifs <;> simp

/-- A set of triples whose three projections have `a`, `b`, `c` elements has at most `√(abc)` elements. -/
theorem triangles {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] (A : Finset (α × β))
    (B : Finset (α × γ)) (C : Finset (β × γ)) (S : Finset (α × β × γ))
    (h : ∀ x ∈ S, (x.1, x.2.1) ∈ A ∧ (x.1, x.2.2) ∈ B ∧ (x.2.1, x.2.2) ∈ C) :
    S.card ^ 2 ≤ A.card * (B.card * C.card) := by
  set d : α × β → ℕ := fun p => (S.filter fun x => (x.1, x.2.1) = p).card with hd
  have e : S.card = ∑ p ∈ A, d p := card_eq_sum_card_fiberwise fun x hx => (h x hx).1
  have cs : (∑ p ∈ A, d p) ^ 2 ≤ A.card * ∑ p ∈ A, d p ^ 2 := sq_sum_le_card_mul_sum_sq
  set f : α → ℕ := fun a => (B.filter fun b => b.1 = a).card with hf
  set g : β → ℕ := fun b => (C.filter fun c => c.1 = b).card with hg
  have dle : ∀ p ∈ A, d p ^ 2 ≤ f p.1 * g p.2 := by
    intro p _
    have h1 : d p ≤ f p.1 := by
      refine card_le_card_of_injOn (fun x => (x.1, x.2.2)) (fun x hx => ?_) (fun x hx y hy q => ?_)
      · obtain ⟨m, r⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨(h x m).2.1, congrArg Prod.fst r⟩
      · have r := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
        simp only [Prod.mk.injEq] at q r
        exact Prod.ext q.1 (Prod.ext r.2 q.2)
    have h2 : d p ≤ g p.2 := by
      refine card_le_card_of_injOn (fun x => (x.2.1, x.2.2)) (fun x hx => ?_) (fun x hx y hy q => ?_)
      · obtain ⟨m, r⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨(h x m).2.2, congrArg Prod.snd r⟩
      · have r := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
        simp only [Prod.mk.injEq] at q r
        exact Prod.ext r.1 (Prod.ext r.2 q.2)
    rw [sq]; exact Nat.mul_le_mul h1 h2
  have s1 : ∑ p ∈ A, d p ^ 2 ≤ B.card * C.card := by
    refine (sum_le_sum dle).trans ?_
    have sub : A ⊆ A.image Prod.fst ×ˢ A.image Prod.snd := fun p hp =>
      mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
    refine (sum_le_sum_of_subset sub).trans ?_
    rw [sum_product, ← sum_mul_sum]
    exact Nat.mul_le_mul (sum_fiber_le _ _) (sum_fiber_le _ _)
  rw [e]
  exact cs.trans (Nat.mul_le_mul_left _ s1)

/-! ## Entries -/

abbrev Ent (n : ℕ) := ℕ × Fin n × Fin n

variable {n : ℕ}

/-- The possible entries: the first `T` rows, the columns `D`. -/
def Un (T : ℕ) (D : Finset (Fin n)) : Finset (Ent n) := range T ×ˢ (D ×ˢ univ)

theorem mem_Un {T : ℕ} {D : Finset (Fin n)} {x : Ent n} : x ∈ Un T D ↔ x.1 < T ∧ x.2.1 ∈ D := by simp [Un]

/-- A set of entries which a Latin rectangle can contain. -/
structure Lat (T : ℕ) (D : Finset (Fin n)) (H : Finset (Ent n)) : Prop where
  sub : H ⊆ Un T D
  cell : ∀ i c s s', (i, c, s) ∈ H → (i, c, s') ∈ H → s = s'
  rsym : ∀ i c c' s, (i, c, s) ∈ H → (i, c', s) ∈ H → c = c'
  csym : ∀ i i' c s, (i, c, s) ∈ H → (i', c, s) ∈ H → i = i'

variable {T : ℕ} {D : Finset (Fin n)} {H R : Finset (Ent n)}

theorem Lat.mono (L : Lat T D R) (h : H ⊆ R) : Lat T D H :=
  ⟨h.trans L.sub, fun i c s s' a b => L.cell i c s s' (h a) (h b), fun i c c' s a b => L.rsym i c c' s (h a) (h b),
    fun i i' c s a b => L.csym i i' c s (h a) (h b)⟩

theorem Lat.card_le (L : Lat T D H) (hT : T ≤ n) : H.card ≤ n ^ 2 := by
  have : H.card ≤ (range T ×ˢ (univ : Finset (Fin n))).card := by
    refine card_le_card_of_injOn (fun x => (x.1, x.2.1)) (fun x hx => ?_) (fun x hx y hy q => ?_)
    · exact mem_product.2 ⟨mem_range.2 (mem_Un.1 (L.sub hx)).1, mem_univ _⟩
    · obtain ⟨i, c, s⟩ := x
      obtain ⟨i', c', s'⟩ := y
      simp only [Prod.mk.injEq] at q
      obtain ⟨rfl, rfl⟩ := q
      rw [L.cell i c s s' hx hy]
  rw [card_product, card_range, card_univ, Fintype.card_fin] at this
  rw [sq]; exact this.trans (Nat.mul_le_mul_right _ hT)

/-- The petal `x` of `e` is not degenerate. -/
def Vld (e x : Ent n) : Prop := x.1 ≠ e.1 ∧ x.2.1 ≠ e.2.1 ∧ x.2.2 ≠ e.2.2

instance (e x : Ent n) : Decidable (Vld e x) := by unfold Vld; infer_instance

def pet (e x : Ent n) : Finset (Ent n) := {(e.1, x.2.1, x.2.2), (x.1, e.2.1, x.2.2), (x.1, x.2.1, e.2.2)}

theorem mem_pet {e x y : Ent n} :
    y ∈ pet e x ↔ y = (e.1, x.2.1, x.2.2) ∨ y = (x.1, e.2.1, x.2.2) ∨ y = (x.1, x.2.1, e.2.2) := by simp [pet]

theorem pet_subset {e x : Ent n} : pet e x ⊆ H ↔
    (e.1, x.2.1, x.2.2) ∈ H ∧ (x.1, e.2.1, x.2.2) ∈ H ∧ (x.1, x.2.1, e.2.2) ∈ H := by
  unfold pet; rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]

theorem notMem_pet {e x : Ent n} (v : Vld e x) : e ∉ pet e x := by
  rw [mem_pet]
  rintro (q | q | q)
  · exact v.2.1 (congrArg (fun y : Ent n => y.2.1) q).symm
  · exact v.1 (congrArg (fun y : Ent n => y.1) q).symm
  · exact v.1 (congrArg (fun y : Ent n => y.1) q).symm

theorem card_pet_le (e x : Ent n) : (pet e x).card ≤ 3 := card_le_three

/-- The new entries of a petal. -/
theorem card_pet_sdiff {e x : Ent n} (v : Vld e x) (H : Finset (Ent n)) : (pet e x \ H).card =
    (if (e.1, x.2.1, x.2.2) ∈ H then 0 else 1) + ((if (x.1, e.2.1, x.2.2) ∈ H then 0 else 1) +
      if (x.1, x.2.1, e.2.2) ∈ H then 0 else 1) := by
  have n1 : (e.1, x.2.1, x.2.2) ∉ ({(x.1, e.2.1, x.2.2), (x.1, x.2.1, e.2.2)} : Finset (Ent n)) := by
    rw [mem_insert, mem_singleton, not_or]
    exact ⟨fun q => v.1 (congrArg (fun y : Ent n => y.1) q).symm, fun q => v.1 (congrArg (fun y : Ent n => y.1) q).symm⟩
  have n2 : (x.1, e.2.1, x.2.2) ∉ ({(x.1, x.2.1, e.2.2)} : Finset (Ent n)) := by
    rw [mem_singleton]
    exact fun q => v.2.1 (congrArg (fun y : Ent n => y.2.1) q).symm
  rw [sdiff_eq_filter, card_filter]
  unfold pet
  rw [sum_insert n1, sum_insert n2, sum_singleton]
  simp only [ite_not]

/-- Two petals of the same entry are disjoint. -/
theorem pet_disjoint (L : Lat T D R) {e x y : Ent n} (vx : Vld e x) (vy : Vld e y) (hx : pet e x ⊆ R) (hy : pet e y ⊆ R)
    (ne : x ≠ y) : Disjoint (pet e x) (pet e y) := by
  obtain ⟨x1, x2, x3⟩ := pet_subset.1 hx
  obtain ⟨y1, y2, y3⟩ := pet_subset.1 hy
  obtain ⟨k, c', s'⟩ := e
  obtain ⟨i, c, s⟩ := x
  obtain ⟨j, d, r⟩ := y
  simp only [Vld] at vx vy
  simp only at x1 x2 x3 y1 y2 y3
  rw [disjoint_left]
  intro z zx zy
  refine ne ?_
  rw [mem_pet] at zx zy
  simp only at zx zy
  rcases zx with rfl | rfl | rfl <;> rcases zy with q | q | q <;> simp only [Prod.mk.injEq] at q
  · obtain ⟨-, rfl, rfl⟩ := q
    rw [L.csym i j c' s x2 y2]
  · exact absurd q.1.symm vy.1
  · exact absurd q.1.symm vy.1
  · exact absurd q.1 vx.1
  · obtain ⟨rfl, -, rfl⟩ := q
    rw [L.rsym k c d s x1 y1]
  · exact absurd q.2.1.symm vy.2.1
  · exact absurd q.1 vx.1
  · exact absurd q.2.1 vx.2.1
  · obtain ⟨rfl, rfl, -⟩ := q
    rw [L.cell k c s r x1 y1]

/-- **Lemma 6.** The number of pairs (entry of `R`, petal of this entry inside `H`), squared, is at most `|H|³`. -/
theorem count_petals (L : Lat T D H) (P : Finset (Ent n × Ent n)) (hP : ∀ p ∈ P, pet p.1 p.2 ⊆ H) :
    P.card ^ 2 ≤ H.card ^ 3 := by
  set S : Finset (Ent n) := P.image Prod.snd with hS
  have c1 : P.card = S.card := by
    refine (card_image_of_injOn fun p hp q hq e => ?_).symm
    obtain ⟨a1, a2, a3⟩ := pet_subset.1 (hP p hp)
    obtain ⟨b1, b2, b3⟩ := pet_subset.1 (hP q hq)
    have e : p.2 = q.2 := e
    rw [← e] at b1 b2 b3
    exact Prod.ext (Prod.ext (L.csym _ _ _ _ a1 b1) (Prod.ext (L.rsym _ _ _ _ a2 b2) (L.cell _ _ _ _ a3 b3))) e
  have t := triangles (H.image fun x => (x.1, x.2.1)) (H.image fun x => (x.1, x.2.2)) (H.image fun x => (x.2.1, x.2.2)) S
    fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      obtain ⟨a1, a2, a3⟩ := pet_subset.1 (hP p hp)
      exact ⟨mem_image.2 ⟨_, a3, rfl⟩, mem_image.2 ⟨_, a2, rfl⟩, mem_image.2 ⟨_, a1, rfl⟩⟩
  rw [c1, pow_succ' H.card 2, sq H.card]
  exact t.trans (Nat.mul_le_mul card_image_le (Nat.mul_le_mul card_image_le card_image_le))

/-! ## The entries of a history -/

def gr (T : ℕ) (D : Finset (Fin n)) (h : List (Perm (Fin n))) : Finset (Ent n) :=
  (Un T D).filter fun x => row h x.1 x.2.1 = x.2.2

theorem mem_gr {h : List (Perm (Fin n))} {x : Ent n} : x ∈ gr T D h ↔ (x.1 < T ∧ x.2.1 ∈ D) ∧ row h x.1 x.2.1 = x.2.2 := by
  unfold gr; rw [mem_filter, mem_Un]

theorem lat_gr {h : List (Perm (Fin n))} (hh : Rect h) (hl : h.length = T) : Lat T D (gr T D h) := by
  refine ⟨filter_subset _ _, fun i c s s' a b => ?_, fun i c c' s a b => ?_, fun i i' c s a b => ?_⟩
  · exact (mem_gr.1 a).2.symm.trans (mem_gr.1 b).2
  · exact (row h i).injective ((mem_gr.1 a).2.trans (mem_gr.1 b).2.symm)
  · by_contra ne
    exact row_ne hh (hl ▸ (mem_gr.1 a).1.1) (hl ▸ (mem_gr.1 b).1.1) ne c ((mem_gr.1 a).2.trans (mem_gr.1 b).2.symm)

/-- **The process is spread.** -/
theorem spread_gr (hn : 1000 ≤ n) (hT : 1000 * T ≤ n) (hD : 2 * D.card ≤ n) (L : Lat T D H) :
    (qKern n).E T (fun h => if H ⊆ gr T D h then (1 : ℝ) else 0) [] ≤ (3 / (n : ℝ)) ^ H.card := by
  set S : ℕ → Finset (Fin n × Fin n) := fun i => (H.filter fun x => x.1 = i).image Prod.snd with hS
  have cS : ∀ i, (S i).card = (H.filter fun x => x.1 = i).card := fun i => card_image_of_injOn fun x hx y hy q =>
    Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) q
  have small : ∀ i, 2 * (S i).card ≤ n := by
    intro i
    refine le_trans (Nat.mul_le_mul_left 2 ?_) hD
    refine card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      exact (mem_Un.1 (L.sub (mem_filter.1 hx).1)).2
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
      obtain ⟨xH, ex⟩ := mem_filter.1 hx
      obtain ⟨yH, ey⟩ := mem_filter.1 hy
      have e : x.2.1 = y.2.1 := e
      have yH' : (x.1, x.2.1, y.2.2) ∈ H := by rw [ex, ← ey, e]; exact yH
      exact Prod.ext e (L.cell _ _ _ _ xH yH')
  have tot : ∑ i ∈ range T, (S i).card = H.card := by
    simp only [cS]
    exact (card_eq_sum_card_fiberwise fun x hx => mem_range.2 (mem_Un.1 (L.sub hx)).1).symm
  have sp := Discrepancy.spread hn S small T hT
  rw [tot] at sp
  refine le_trans (Schedules.Kern.E_mono _ fun h _ => ?_) sp
  by_cases q : H ⊆ gr T D h
  swap
  · rw [if_neg q]; split_ifs <;> norm_num
  rw [if_pos q, if_pos]
  intro i _ p hp
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
  obtain ⟨xH, ex⟩ := mem_filter.1 hx
  rw [← ex]
  exact (mem_gr.1 (q xH)).2

end Variance.Star
