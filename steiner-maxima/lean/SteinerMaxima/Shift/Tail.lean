module

public import SteinerMaxima.Shift.Two

@[expose] public section

/-! Two to four ordered letters with pair and collision bounds. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}

/-- The suffix after the first two positions, of length at most two. -/
abbrev Tail (n : ℕ) := Option (Fin n × Option (Fin n))

def suffix (a : Tail n) : List (Fin n) :=
  match a with
  | none => []
  | some (z,w) => z :: w.toList

def second (y : Fin n) (a : Tail n) : Fin n :=
  match a with
  | none => y
  | some (z,_) => z

def len (a : Tail n) := (suffix a).length + 2

def row (x y : Fin n) (a : Tail n) := x :: y :: suffix a

lemma suffix_le (a : Tail n) : (suffix a).length ≤ 2 := by
  rcases a with _|⟨z, _|w⟩ <;> simp [suffix]

lemma len_le (a : Tail n) : len a ≤ 4 := Nat.add_le_add_right (suffix_le a) 2

def bad (S : Site n) (y : Fin n) (a : Tail n) : ℝ :=
  if Clear S (y :: suffix a) then 0 else 1

lemma bad_nonneg (S : Site n) (y : Fin n) (a : Tail n) : 0 ≤ bad S y a := by
  unfold bad
  split <;> norm_num

lemma row_clear {x y : Fin n} {a : Tail n} :
    Clear ∅ (row x y a) ↔ Clear {x} (y :: suffix a) := by
  constructor
  · intro h
    exact h.split.2.2
  · rintro ⟨hl,hs⟩
    exact ⟨List.nodup_cons.mpr ⟨fun hm => hs x hm (mem_singleton_self _),hl⟩, by simp⟩

abbrev Table (n : ℕ) := Fin n → Fin n → Tail n → ℂ

def rho (t : Table n) (x : Fin n) := ∑ y, ‖t x y none‖

/-- A sufficient pair of bounds on two positions and the cost of a repeat. -/
structure Mass (t : Table n) : Prop where
  pair : ∀ x y, ∑ a, ‖t x y a‖ ≤ 100000/(n:ℝ)
  symm : ∀ x y z w, t x y (some (z,w)) = t x z (some (y,w))
  collision : ∀ x (S : Site n),
    ∑ y, ∑ a, ‖t x y a‖ * bad S y a ≤ 100000*(1+(S.card:ℝ))/n

end Shift

end

end SteinerMaxima
