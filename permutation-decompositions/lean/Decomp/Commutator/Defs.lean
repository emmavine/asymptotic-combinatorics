module

public import Mathlib
public import Decomp.Circuit

@[expose] public section

/-!
# Three-colour gadgets

An abstract form of Lemma 3.1 of the article: what the construction of the reserve and the termination use, and nothing else.

A gadget has stages `0, …, n`, and three colours, each with `q` wires. The wire `w` of the colour `c` is at the vertex
`place c t w` at the stage `t` (at the reference setting). For a setting `ε` of the commands, the colour `c` follows from
the stage `t` to the stage `t+1` the matching `place c t w → place c (t+1) (act ε c t w)`.
* At a *common* stage the three colours occupy the same `q` places; at a *separate* stage they occupy `3q` places.
* The three matchings are disjoint, and their union does not depend on the setting.
* From end to end, the auxiliary colours `0, 2` do not see the setting; on the main colour `1` the commands act as optional
  transpositions `(0 s+1)`, in this order.
-/

namespace Decomp.Commutator

open Equiv Equiv.Perm

/-- `run f n` applies `f 0`, then `f 1`, …, then `f (n-1)`. -/
def run {W : Type*} (f : ℕ → Perm W) : ℕ → Perm W
  | 0 => 1
  | n + 1 => f n * run f n

lemma run_add {W : Type*} (f : ℕ → Perm W) (a b : ℕ) : run f (a + b) = run (fun i => f (a + i)) b * run f a := by
  induction b with
  | zero => simp [run]
  | succ b ih => rw [← add_assoc, run, ih, run, mul_assoc]

lemma run_congr {W : Type*} {f g : ℕ → Perm W} {n : ℕ} (h : ∀ i < n, f i = g i) : run f n = run g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, run, h n (by omega), ih fun i hi => h i (by omega)]

/-- A three-colour gadget with stages `0..n`, `m` commands and `m+1` wires per colour. The main colour is `1`. -/
structure Gadget (B : Type) (n m : ℕ) where
  /-- the stage of a vertex -/
  stage : B → ℕ
  /-- the stages where the three colours share their places -/
  common : ℕ → Prop
  /-- `place c t w`: the wire `w` of the colour `c` at the stage `t` -/
  place : Fin 3 → ℕ → Fin (m + 1) → B
  /-- `act ε c t`: the passage of the colour `c` from the stage `t` to the stage `t+1` at the setting `ε` -/
  act : (Fin m → Bool) → Fin 3 → ℕ → Perm (Fin (m + 1))
  stage_le : ∀ b, stage b ≤ n
  stage_place : ∀ c, ∀ t ≤ n, ∀ w, stage (place c t w) = t
  place_injective : ∀ c, ∀ t ≤ n, Function.Injective (place c t)
  /-- at a common stage, every vertex carries each colour -/
  place_common : ∀ t ≤ n, common t → ∀ b, stage b = t → ∀ c, ∃ w, place c t w = b
  /-- at a separate stage, every vertex carries exactly one colour -/
  place_separate : ∀ t ≤ n, ¬ common t → ∀ b, stage b = t → ∃! c, ∃ w, place c t w = b
  common_zero : common 0
  common_last : common n
  /-- the reference setting transports the wires -/
  act_ref : ∀ c, ∀ t < n, act (fun _ => false) c t = 1
  /-- the three colours use the same arcs at every setting -/
  arcs_same : ∀ ε, ∀ t < n, ∀ x y,
    (∃ c w, place c t w = x ∧ place c (t + 1) (act ε c t w) = y) ↔ ∃ c w, place c t w = x ∧ place c (t + 1) w = y
  /-- the three colours use distinct arcs -/
  arcs_disjoint : ∀ ε, ∀ t < n, ∀ c c' w w', place c t w = place c' t w' →
    place c (t + 1) (act ε c t w) = place c' (t + 1) (act ε c' t w') → c = c'
  /-- the auxiliary colours do not see the setting from end to end -/
  run_aux : ∀ ε c, c ≠ 1 → run (act ε c) n = 1
  /-- the commands of the main colour are the optional transpositions `(0 s+1)`, in this order -/
  run_main : ∀ ε, run (act ε 1) n = optSwaps (fun _ => 0) Fin.succ ε (List.finRange m)

namespace Gadget

variable {B : Type} {n m : ℕ} (g : Gadget B n m)

/-- The arcs of the gadget: those of the three colours at the reference setting. -/
def Arc (x y : B) : Prop := ∃ t < n, ∃ c w, g.place c t w = x ∧ g.place c (t + 1) w = y

/-- The gadget is connected as a graph. -/
def Connected : Prop := ∀ x y, Relation.EqvGen g.Arc x y

/-- At every setting the three colours only use arcs of the gadget. -/
lemma arc_act (ε : Fin m → Bool) (c : Fin 3) {t : ℕ} (ht : t < n) (w : Fin (m + 1)) :
    g.Arc (g.place c t w) (g.place c (t + 1) (g.act ε c t w)) := by
  obtain ⟨c', w', h⟩ := (g.arcs_same ε t ht _ _).1 ⟨c, w, rfl, rfl⟩
  exact ⟨t, ht, c', w', h⟩

/-- Arcs join consecutive stages. -/
lemma Arc.stage_succ {x y : B} (h : g.Arc x y) : g.stage y = g.stage x + 1 := by
  obtain ⟨t, ht, c, w, rfl, rfl⟩ := h
  rw [g.stage_place c _ ht.le, g.stage_place c _ (by omega)]

/-- The position of the wire `w` of the colour `c` at the stage `t`, at the setting `ε`. -/
def trace (ε : Fin m → Bool) (c : Fin 3) (t : ℕ) (w : Fin (m + 1)) : B := g.place c t (run (g.act ε c) t w)

/-- The end of the main colour: the optional transpositions, seen on the reference wires. -/
lemma trace_main (ε : Fin m → Bool) (w : Fin (m + 1)) :
    g.trace ε 1 n w = g.place 1 n (optSwaps (fun _ => 0) Fin.succ ε (List.finRange m) w) := by
  rw [trace, g.run_main]

lemma trace_aux (ε : Fin m → Bool) {c : Fin 3} (hc : c ≠ 1) (w : Fin (m + 1)) :
    g.trace ε c n w = g.place c n w := by
  rw [trace, g.run_aux ε c hc, Perm.one_apply]

/-- The nine pairs `(0, s+1)` connect the wires of one copy. -/
lemma connected_wires (x y : Fin (m + 1)) :
    Relation.EqvGen (fun x y => ∃ s : Fin m, x = 0 ∧ y = s.succ) x y := by
  have h : ∀ y : Fin (m + 1), Relation.EqvGen (fun x y => ∃ s : Fin m, x = 0 ∧ y = s.succ) 0 y := by
    intro y
    refine Fin.cases (.refl _) (fun s => .rel _ _ ⟨s, rfl, rfl⟩) y
  exact .trans _ _ _ (.symm _ _ (h x)) (h y)

end Gadget

/-- An embedding of the gadget in the middle levels `k, k+1` of a `(2k+1)`-set: the even stages go to the level `k`, the
odd stages to the level `k+1`, and every arc goes to an inclusion. -/
structure LevelEmbedding {B : Type} {n m : ℕ} (g : Gadget B n m) (k : ℕ) where
  toSet : B → Finset (Fin (2 * k + 1))
  injective : Function.Injective toSet
  card_even : ∀ b, Even (g.stage b) → (toSet b).card = k
  card_odd : ∀ b, Odd (g.stage b) → (toSet b).card = k + 1
  arc : ∀ x y, g.Arc x y → toSet x ⊆ toSet y ∨ toSet y ⊆ toSet x

end Decomp.Commutator
