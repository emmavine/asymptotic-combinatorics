module

public import Groups.General

/-!
# Interfaces of the sub-lots

* P1 `WalkMix`: the walk `(x, y) ↦ (z y⁻¹, x⁻¹ z)` mixes on each class of the difference of the labels (representations);
* P2 `PathLawStep : WalkMix → PathLaw`: the cut experiment, everything about one random path which closes;
* P3 `AssemblyStep : PathLaw → PathsGroup`: common colours, `k` independent paths, conditioning, `Realises`.

Sides: `0` = rows, `1` = columns. Following the colour `z` from the row `x` leads to the column `x⁻¹ z`, from the column `y`
to the row `z y⁻¹`.
-/

@[expose] public section

namespace Groups.PG

open Finset

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- One step of the walk. -/
def walk (p : G × G) (z : G) : G × G := (z * p.2⁻¹, p.1⁻¹ * z)

/-- The walk driven by `z 0, …, z (m-1)`. -/
def walks {m : ℕ} (z : Fin m → G) (p : G × G) : G × G := (List.ofFn z).foldl walk p

/-- The order of the commutator subgroup (`|[G,G]|`). -/
noncomputable def bord (G : Type) [Group G] : ℕ := Nat.card (commutator G)

/-- **P1.** For `m` even, the number of colour words leading from one pair to another of the same class is almost
`n^m / (n b)`. -/
def WalkMix : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ), Even m → 2 ≤ m → ∀ x y x' y' : G,
    Abelianization.of x / Abelianization.of y = Abelianization.of x' / Abelianization.of y' →
    |((univ.filter fun z : Fin m → G => walks z (x, y) = (x', y')).card : ℝ) -
        (Fintype.card G : ℝ) ^ m / (Fintype.card G * bord G)| ≤
      (Fintype.card G : ℝ) ^ m * 4 * (1 / 2) ^ m

/-- The number of steps of one copy of the walk: `m = 24 ⌈log₂ n⌉`. -/
def mm (n : ℕ) : ℕ := 24 * Nat.clog 2 n

/-- The data of one path: the start `u` on the side `σ`, the end `v`, and the imposed and common colours. -/
structure Data (G : Type) where
  σ : Fin 2
  u : G
  v : G
  a : G
  d : G
  lam : G
  mu : G

/-- The colours of the path, `0 ≤ t < 2 m + 8`; `c 0 = h`, `c 1 = h'`, `c (2 + ν) = f_ν`. -/
def word {m : ℕ} (D : Data G) (c : Fin (m + 2) → G) (t : ℕ) : G :=
  if t = 0 then c 0
  else if t = 1 then c 1
  else if h : t < m + 2 then c ⟨t, h⟩
  else if t = m + 2 then D.a
  else if t = m + 3 then D.d
  else if t = m + 4 then D.mu
  else if h : t - (m + 3) < m + 2 then c ⟨t - (m + 3), h⟩
  else if t = 2 * m + 5 then D.lam
  else if t = 2 * m + 6 then c 1
  else c 0

/-- The side of the vertex number `t`. -/
def side (σ : Fin 2) (t : ℕ) : Fin 2 := if t % 2 = 0 then σ else 1 - σ

/-- The vertex number `t` of the path, `0 ≤ t ≤ 2 m + 8`. -/
def vert {m : ℕ} (D : Data G) (c : Fin (m + 2) → G) : ℕ → G
  | 0 => D.u
  | t + 1 => if side D.σ t = 0 then (vert D c t)⁻¹ * word D c t else word D c t * (vert D c t)⁻¹

/-- The colour words for which the path ends in `v`. -/
def closing (D : Data G) (m : ℕ) : Finset (Fin (m + 2) → G) := univ.filter fun c => vert D c (2 * m + 8) = D.v

/-- The label condition which makes closing possible. -/
def Labelled (D : Data G) : Prop :=
  Abelianization.of D.u / Abelianization.of D.v =
    Abelianization.of D.a / Abelianization.of D.d / Abelianization.of D.lam * Abelianization.of D.mu

/-- The edges whose two vertices are jointly uniform: their colour is one of `h, h', f_ν`, and they are not the two end
edges. -/
def FreeEdge (m t : ℕ) : Prop := 1 ≤ t ∧ t ≤ 2 * m + 6 ∧ t ≠ m + 2 ∧ t ≠ m + 3 ∧ t ≠ m + 4 ∧ t ≠ 2 * m + 5

/-- **P2.** One random closing path. All bounds are of the form `#event * n^j ≤ C * #closing`. -/
def PathLaw : Prop :=
  ∃ C n₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], n₀ ≤ Fintype.card G → ∀ D : Data G,
    D.u ≠ D.v → D.a ≠ D.d → D.mu ≠ D.d → Labelled D →
    let n := Fintype.card G
    let m := mm n
    let S := closing D m
    S.Nonempty ∧
    -- an inner vertex has a given value
    (∀ t, 0 < t → t < 2 * m + 8 → ∀ g : G, (S.filter fun c => vert D c t = g).card * n ≤ C * S.card) ∧
    -- two vertices of the same side coincide
    (∀ t t', t < t' → t' ≤ 2 * m + 8 → side D.σ t = side D.σ t' →
      (S.filter fun c => vert D c t = vert D c t').card * n ≤ C * S.card) ∧
    -- a chosen colour has a given value
    (∀ (i : Fin (m + 2)) (g : G), (S.filter fun c => c i = g).card * n ≤ C * S.card) ∧
    -- two chosen colours coincide
    (∀ i j : Fin (m + 2), i ≠ j → (S.filter fun c => c i = c j).card * n ≤ C * S.card) ∧
    -- a free edge is a given edge
    (∀ t, FreeEdge m t → ∀ g g' : G,
      (S.filter fun c => vert D c t = g ∧ vert D c (t + 1) = g').card * n ^ 2 ≤ C * S.card)

def AssemblyStep : Prop := PathLaw → PathsGroup

def PathLawStep : Prop := WalkMix → PathLaw

theorem pathsGroup_of (p1 : WalkMix) (p2 : PathLawStep) (p3 : AssemblyStep) : PathsGroup := p3 (p2 p1)

end Groups.PG
