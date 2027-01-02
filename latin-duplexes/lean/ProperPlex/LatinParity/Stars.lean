module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Basic

/-! # Reindexing sums on individual stars -/

@[expose] public section

namespace ProperPlex.LatinParity

open Finset

/-- An ordering of the three letter types. -/
structure Triple (i b c : Fin 3) : Prop where
  ib : i ≠ b
  ic : i ≠ c
  bc : b ≠ c

variable {i b c : Fin 3}

theorem Triple.swap (h : Triple i b c) : Triple i c b := ⟨h.ic, h.ib, h.bc.symm⟩

theorem Triple.rotate (h : Triple i b c) : Triple b c i := ⟨h.bc, h.ib.symm, h.ic.symm⟩

theorem Triple.cover (h : Triple i b c) : ({i, b, c} : Finset (Fin 3)) = univ := by
  apply eq_univ_of_card
  simp [h.ib, h.ic, h.bc]

theorem Triple.total {A : Type} [AddCommMonoid A] (h : Triple i b c) (f : Fin 3 → A) :
    (∑ a, f a) = f i + f b + f c := by
  rw [← h.cover]
  simp [h.ib, h.ic, h.bc, add_assoc]

theorem triple_of_ne (hib : i ≠ b) : ∃ c, Triple i b c := by
  fin_cases i <;> fin_cases b <;> first
  | exact (hib rfl).elim
  | refine ⟨0, ?_⟩; constructor <;> decide
  | refine ⟨1, ?_⟩; constructor <;> decide
  | refine ⟨2, ?_⟩; constructor <;> decide

theorem triple_from (i : Fin 3) : ∃ b c, Triple i b c := by
  obtain ⟨b, hb⟩ := exists_ne i
  exact ⟨b, triple_of_ne hb.symm⟩

variable {E : Type} [Fintype E] {n K : ℕ} [NeZero n]

/-- The star of a letter. -/
def line (p : Fin 3 → E → Fin n) (i : Fin 3) (v : Fin n) : Finset E :=
  univ.filter (fun e => p i e = v)

@[simp] theorem mem_line {p : Fin 3 → E → Fin n} {v : Fin n} {e : E} :
    e ∈ line p i v ↔ p i e = v := by
  simp [line]

theorem sum_project {A : Type} [AddCommMonoid A] (p : Fin 3 → E → Fin n)
    (hp : ∀ i b, i ≠ b → Function.Bijective (fun e => (p i e, p b e)))
    (hib : i ≠ b) (v : Fin n) (f : Fin n → A) :
    (∑ e ∈ line p i v, f (p b e)) = ∑ w, f w := by
  refine sum_bij (fun e _ => p b e) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro e he g hg h
    exact (hp i b hib).1 (Prod.ext ((mem_line.mp he).trans (mem_line.mp hg).symm) h)
  · intro w _
    obtain ⟨e, he⟩ := (hp i b hib).2 (v, w)
    exact ⟨e, mem_line.mpr (congrArg Prod.fst he), congrArg Prod.snd he⟩

theorem sum_lines {A : Type} [AddCommMonoid A] (p : Fin 3 → E → Fin n)
    (i : Fin 3) (f : E → A) :
    (∑ v, ∑ e ∈ line p i v, f e) = ∑ e, f e := by
  simp only [line, sum_filter]
  rw [sum_comm]
  simp

/-- A natural-valued cost is small at some point if its average is small. -/
theorem exists_low {α : Type} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℕ) {k : ℕ} (h : (∑ a ∈ s, f a) ≤ s.card * k) :
    ∃ a ∈ s, f a ≤ k := by
  by_contra! hbad
  have ht := sum_lt_sum_of_nonempty hs hbad
  simp only [sum_const, smul_eq_mul] at ht
  exact (not_lt.mpr h) ht

end ProperPlex.LatinParity
