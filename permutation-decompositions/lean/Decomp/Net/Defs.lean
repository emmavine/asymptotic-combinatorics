module

public import Decomp.Place.Use
public import Decomp.Net.State

@[expose] public section

/-!
# Three matchings in the windows (Proposition 11.3 of the article): statements

A window `j` has the stages `wa j, …, wa j + 1883`; its transitions go from the stage `wa j + o` to the
next one, `o < 1883`. The colour `1` is the principal one, `0` and `2` are the auxiliary ones.

* `Network`: three perfect matchings `mt c` between any two consecutive stages of a window, made of physical edges, disjoint, which contain the arcs of
  all the copies of the commutator; the digit `l` is preserved; the commands connect the principal trajectories with the same digit `l`.
* `FreeSectors`: what remains between two consecutive stages of a window, for any two words.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Thin Decomp.Place Decomp.Commutator Relation
open Realization.Slicing hiding ind

noncomputable section

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {L : Layout T}

/-- The stage of a vertex, as a number. -/
def sg' (cell : V → L.Cell) (v : V) : ℕ := (cell v).1

/-- The vertices of the window `j` whose outgoing arcs belong to the window. -/
def InW (cell : V → L.Cell) (j : Fin L.r) (v : V) : Prop := L.wa j ≤ sg' cell v ∧ sg' cell v < L.wa j + 1883

/-- The entrance of the window `j`. -/
abbrev Ent (cell : V → L.Cell) (j : Fin L.r) : Type := {v : V // sg' cell v = L.wa j}

/-- **The transpositions of the commands**, seen at the entrance of the window along the principal reference trajectories `P`. -/
def Cmds (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (P : V → V) (j : Fin L.r) (e e' : Ent cell j) : Prop :=
  ∃ (f : Fin 6) (z : Word T) (φ : Vertex → V) (s : Fin 9), φ ∈ copies (j, f, z) ∧ P^[314 * f] e = φ (commutator.place 1 0 0) ∧
    P^[314 * f] e' = φ (commutator.place 1 0 s.succ)

/-- **The three designated matchings** of all the windows. -/
structure Network (G : SimpleGraph V) (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)) (l : Fin T) (mt : Fin 3 → V → V) : Prop where
  stage : ∀ j v, InW cell j v → ∀ c, sg' cell (mt c v) = sg' cell v + 1
  inj : ∀ j v v', InW cell j v → InW cell j v' → ∀ c, mt c v = mt c v' → v = v'
  adj : ∀ j v, InW cell j v → ∀ c, G.Adj v (mt c v)
  disj : ∀ j v, InW cell j v → Function.Injective fun c => mt c v
  /-- they contain the arcs of the copies, at the reference setting -/
  copy : ∀ τ : L.Ty, ∀ φ ∈ copies τ, ∀ t < 313, ∀ c w, mt c (φ (commutator.place c t w)) = φ (commutator.place c (t + 1) w)
  digit : ∀ j v, InW cell j v → ∀ c, (cell (mt c v)).2.1 l = (cell v).2.1 l
  /-- only the principal colour changes the word, at the junction of the two passes -/
  word : ∀ j v, InW cell j v → ∀ c, (c ≠ 1 ∨ sg' cell v ≠ L.wa j + 941) → (cell (mt c v)).2.1 = (cell v).2.1
  connected : ∀ (j : Fin L.r) (e e' : Ent cell j), (cell e).2.1 l = (cell e').2.1 l → EqvGen (Cmds cell copies (mt 1) j) e e'

/-- `v w` is a designated edge, in one direction or in the other. -/
def Des (cell : V → L.Cell) (mt : Fin 3 → V → V) (v w : V) : Prop := ∃ j c, (InW cell j v ∧ mt c v = w) ∨ (InW cell j w ∧ mt c w = v)

/-- Two consecutive stages of a window, in any order. -/
def Consec (L : Layout T) (s s' : ℕ) : Prop := ∃ j, ∃ o < 1883, (s = L.wa j + o ∧ s' = L.wa j + o + 1) ∨ (s' = L.wa j + o ∧ s = L.wa j + o + 1)

/-- **What remains**: for two words and two consecutive stages of a window, the first one on the rows, a sector without designated edge. Its format is
that of `LevelPlaced.level_sector`; in a window there is no virtual place. -/
def FreeSectors (cell : V → L.Cell) (mt : Fin 3 → V → V) (sd : ℕ → σ) (i₀ j₀ : σ) (a β D F : ℝ) (nn : ℕ → ℕ) (n d M : ℕ) (G : SimpleGraph V) (I J : Finset V) : Prop :=
  ∀ s s' : Fin L.K, Consec L s s' → sd s = i₀ → sd s' = j₀ → ∀ z z' : Word T, ∃ Z : I → J → ℝ,
    (∀ (v : I) (w : J), Des cell mt v w → Z v w = 0) ∧
    (∀ v w, Z v w = 0 ∨ |Z v w - cut (blk G d I J) (rc I J (lvl cell (s, z)) (lvl cell (s', z'))) v w / (30 * (L.u / M))| ≤
      (n : ℝ) ^ (-a / 20) * (cut (blk G d I J) (rc I J (lvl cell (s, z)) (lvl cell (s', z'))) v w / (30 * (L.u / M)))) ∧
    IsSector (a / 3) (β + a / 50) D (F + 2) nn n
      fun (v : Rows (rc I J (lvl cell (s, z)) (lvl cell (s', z')))) (w : Cols (rc I J (lvl cell (s, z)) (lvl cell (s', z')))) => Z v w

/-- **The network** (Proposition 11.3 of the article), for every placement as in `LevelPlaced`. The threshold depends only on the exponents, on `T`, `Cₑ` and `nn`. -/
def NetworkTheorem : Prop :=
  ∀ (T : ℕ) (a β D F Cₑ : ℝ), 0 < a → 0 ≤ β → 0 < D → 0 ≤ F → 8340 ≤ Cₑ → ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V σ : Type) [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] (sd : ℕ → σ) (i₀ j₀ : σ) (G : SimpleGraph V) (d M : ℕ) (pt : V → σ) (I J : Finset V)
      (ν : (Vertex → V) → ℝ) (L : Layout T) (cell : V → L.Cell) (copies : L.Ty → Finset (Vertex → V)), Layout.Alt sd i₀ j₀ →
      Frame a β D F nn n G d M pt i₀ j₀ I J → (∀ φ, ν φ ≠ 0 → Function.Injective φ) → (∀ φ, ν φ ≠ 0 → ∀ p q, commutator.Arc p q → G.Adj (φ p) (φ q)) →
      (n : ℝ) ^ (-a / 1000) * M ≤ L.u → LevelPlaced L sd i₀ j₀ pt ν a β D F Cₑ nn n d M G I J cell copies →
      ∀ l : Fin T, ∃ mt : Fin 3 → V → V, Network G cell copies l mt ∧ FreeSectors cell mt sd i₀ j₀ a β D F nn n d M G I J

end

end Decomp.Net
