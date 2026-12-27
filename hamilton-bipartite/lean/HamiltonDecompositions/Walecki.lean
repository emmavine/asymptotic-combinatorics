module

public import HamiltonDecompositions.Defs

/-!
# There is always a Hamilton decomposition (Walecki)

On the vertices `ZMod (2n) ∪ {∞}` the cycle number `i` is the zigzag `∞, i, i+1, i-1, i+2, i-2, …, i+n, ∞`: two
elements of `ZMod (2n)` are neighbours when their sum is `2i` or `2i+1`, and `∞` is a neighbour of `i` and of `i+n`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset
open OneFactorizations (regs)
open scoped Classical

noncomputable section

namespace Walecki

variable {n : ℕ}

/-- The relation of the cycle number `i`. -/
def rel (n i : ℕ) : Option (ZMod (2 * n)) → Option (ZMod (2 * n)) → Prop
  | none, none => False
  | none, some a => a = i ∨ a = i + n
  | some a, none => a = i ∨ a = i + n
  | some a, some b => a ≠ b ∧ (a + b = 2 * i ∨ a + b = 2 * i + 1)

/-- The cycle number `i`. -/
def cyc (n i : ℕ) : SimpleGraph (Option (ZMod (2 * n))) where
  Adj := rel n i
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [add_comm b a]; exact h.2⟩⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact h.1 rfl⟩

theorem cast_eq {a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) (h : (a : ZMod (2 * n)) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff a b (2 * n)).1 h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem two_mul_eq_zero (hn : 0 < n) {x : ZMod (2 * n)} : 2 * x = 0 ↔ x = 0 ∨ x = n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  constructor
  · intro h
    have hx := ZMod.val_lt x
    have e : ((2 * x.val : ℕ) : ZMod (2 * n)) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact h
    rw [ZMod.natCast_eq_zero_iff] at e
    obtain ⟨c, hc⟩ := e
    have hc2 : c < 2 := by
      by_contra h2
      have : 2 * n * 2 ≤ 2 * n * c := Nat.mul_le_mul_left _ (not_lt.1 h2)
      omega
    interval_cases c
    · left; rw [← ZMod.natCast_zmod_val x, show x.val = 0 by omega]; simp
    · right; rw [← ZMod.natCast_zmod_val x, show x.val = n by omega]
  · rintro (rfl | rfl)
    · simp
    · have : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self _
      push_cast at this; exact this

theorem two_mul_ne_one (hn : 0 < n) (x : ZMod (2 * n)) : 2 * x ≠ 1 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  intro h
  have e : ((2 * x.val : ℕ) : ZMod (2 * n)) = ((1 : ℕ) : ZMod (2 * n)) := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact h
  have := (ZMod.natCast_eq_natCast_iff _ _ _).1 e
  have h2 := (Nat.ModEq.of_mul_right n this)
  rw [Nat.ModEq] at h2
  omega

theorem n_ne_zero (hn : 0 < n) : (n : ZMod (2 * n)) ≠ 0 := by
  intro h
  have := cast_eq (n := n) (a := n) (b := 0) (by omega) (by omega) (by simpa using h)
  omega

/-- The neighbours of a vertex. -/
theorem exists_pair (hn : 0 < n) (i : ℕ) (v : Option (ZMod (2 * n))) :
    ∃ a b, a ≠ b ∧ ∀ w, (cyc n i).Adj v w ↔ w = a ∨ w = b := by
  rcases v with _ | a
  · refine ⟨some i, some (i + n), ?_, ?_⟩
    · intro h
      rw [Option.some.injEq, left_eq_add] at h
      exact n_ne_zero hn h
    · rintro (_ | w)
      · simp [cyc, rel]
      · simp [cyc, rel]
  · have hodd : a ≠ 2 * i + 1 - a := by
      intro h
      apply two_mul_ne_one hn (a - i)
      linear_combination h
    by_cases h : a = i ∨ a = i + n
    · refine ⟨none, some (2 * i + 1 - a), by simp, ?_⟩
      have h0 : 2 * (a - i) = 0 := by
        rw [two_mul_eq_zero hn]
        rcases h with rfl | rfl
        · left; ring
        · right; ring
      rintro (_ | w)
      · simp only [true_or, iff_true]; exact h
      · simp only [reduceCtorEq, false_or, Option.some.injEq]
        change (a ≠ w ∧ (a + w = 2 * i ∨ a + w = 2 * i + 1)) ↔ _
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact absurd (by linear_combination h0 - h2) h1
          · linear_combination h2
        · rintro rfl
          exact ⟨hodd, Or.inr (by ring)⟩
    · refine ⟨some (2 * i - a), some (2 * i + 1 - a), ?_, ?_⟩
      · intro h2
        rw [Option.some.injEq] at h2
        have : (1 : ZMod (2 * n)) = 0 := by linear_combination -h2
        exact two_mul_ne_one hn 0 (by rw [this, mul_zero])
      have hne : a ≠ 2 * i - a := by
        intro h2
        have : 2 * (a - i) = 0 := by linear_combination h2
        rcases (two_mul_eq_zero hn).1 this with h3 | h3
        · exact h (Or.inl (by linear_combination h3))
        · exact h (Or.inr (by linear_combination h3))
      rintro (_ | w)
      · simp only [reduceCtorEq, or_self, iff_false]; exact h
      · simp only [Option.some.injEq]
        change (a ≠ w ∧ (a + w = 2 * i ∨ a + w = 2 * i + 1)) ↔ _
        constructor
        · rintro ⟨_, h2 | h2⟩
          · left; linear_combination h2
          · right; linear_combination h2
        · rintro (rfl | rfl)
          · exact ⟨hne, Or.inl (by ring)⟩
          · exact ⟨hodd, Or.inr (by ring)⟩

theorem connected (hn : 0 < n) (i : ℕ) : (cyc n i).Connected := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have key : ∀ s : ℕ, (cyc n i).Reachable none (some (i + s)) ∧ (cyc n i).Reachable none (some (i - s)) := by
    intro s
    induction s with
    | zero =>
      have : (cyc n i).Adj none (some i) := Or.inl rfl
      simpa using this.reachable
    | succ s ih =>
      have h1 : (cyc n i).Reachable none (some (i + (s + 1 : ℕ))) := by
        refine ih.2.trans (SimpleGraph.Adj.reachable ?_)
        refine ⟨fun h => two_mul_ne_one hn (-(s : ZMod (2 * n))) ?_, Or.inr (by push_cast; ring)⟩
        push_cast at h
        linear_combination h
      refine ⟨h1, ?_⟩
      by_cases h : (i : ZMod (2 * n)) + (s + 1 : ℕ) = i - (s + 1 : ℕ)
      · rw [← h]; exact h1
      · exact h1.trans (SimpleGraph.Adj.reachable ⟨h, Or.inl (by ring)⟩)
  have hall : ∀ v, (cyc n i).Reachable none v := by
    rintro (_ | a)
    · rfl
    · have := (key (a - i).val).1
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

theorem disjoint {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) : Disjoint (cyc n i) (cyc n j) := by
  rw [SimpleGraph.disjoint_left]
  have e1 : ∀ {a : ZMod (2 * n)}, (a = i ∨ a = i + n) → (a = j ∨ a = j + n) → False := by
    rintro a (h1 | h1) (h2 | h2) <;> rw [h1] at h2
    · exact hij (cast_eq (by omega) (by omega) h2)
    · have := cast_eq (n := n) (a := i) (b := j + n) (by omega) (by omega) (by push_cast; exact h2); omega
    · have := cast_eq (n := n) (a := i + n) (b := j) (by omega) (by omega) (by push_cast; exact h2); omega
    · have := cast_eq (n := n) (a := i + n) (b := j + n) (by omega) (by omega) (by push_cast; exact h2); omega
  rintro (_ | a) (_ | b) h1 h2
  · exact h1
  · exact e1 h1 h2
  · exact e1 h1 h2
  · obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2
    · have := cast_eq (n := n) (a := 2 * i) (b := 2 * j) (by omega) (by omega) (by push_cast; exact h2); omega
    · have := cast_eq (n := n) (a := 2 * i) (b := 2 * j + 1) (by omega) (by omega) (by push_cast; exact h2); omega
    · have := cast_eq (n := n) (a := 2 * i + 1) (b := 2 * j) (by omega) (by omega) (by push_cast; exact h2); omega
    · have := cast_eq (n := n) (a := 2 * i + 1) (b := 2 * j + 1) (by omega) (by omega) (by push_cast; exact h2); omega

end Walecki

/-- The numbering of the vertices. -/
def walE (n : ℕ) (hn : 0 < n) : Fin (2 * n + 1) ≃ Option (ZMod (2 * n)) :=
  haveI : NeZero (2 * n) := ⟨by omega⟩
  Fintype.equivOfCardEq (by simp [ZMod.card])

/-- Walecki's decomposition on `Fin (2n+1)`. -/
def wal (n : ℕ) (i : Fin n) : SimpleGraph (Fin (2 * n + 1)) :=
  (Walecki.cyc n i).comap (walE n i.pos)

theorem wal_mem (n : ℕ) (i : Fin n) : wal n i ∈ hams (2 * n + 1) := by
  refine mem_filter.2 ⟨TwoFactorizations.mem_regs.2 fun v => ?_, ?_⟩
  · obtain ⟨a, b, hab, h⟩ := Walecki.exists_pair i.pos i (walE n i.pos v)
    have : univ.filter ((wal n i).Adj v) = {(walE n i.pos).symm a, (walE n i.pos).symm b} := by
      ext w
      rw [mem_filter, mem_insert, mem_singleton, Equiv.eq_symm_apply, Equiv.eq_symm_apply, ← h]
      simp [wal]
    rw [this, card_pair]
    exact fun e => hab ((walE n i.pos).symm.injective e)
  · exact ((SimpleGraph.Iso.comap (walE n i.pos) (Walecki.cyc n i)).connected_iff).2 (Walecki.connected i.pos i)

theorem hams_nonempty {n : ℕ} (hn : 0 < n) : (hams (2 * n + 1)).Nonempty := ⟨_, wal_mem n ⟨0, hn⟩⟩

theorem wal_isPartial (n : ℕ) : IsPartial (wal n) := by
  refine ⟨wal_mem n, fun i j hij => SimpleGraph.disjoint_left.2 fun u v h1 h2 => ?_⟩
  exact SimpleGraph.disjoint_left.1 (Walecki.disjoint i.isLt j.isLt (Fin.val_ne_of_ne hij)) _ _ h1 h2

end

end HamiltonDecompositions
