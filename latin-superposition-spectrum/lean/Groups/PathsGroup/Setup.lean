module

public import Groups.PathsGroup.Assembly

/-!
# Common data and the statements of the parts

`Inp G` is one operation with everything chosen once and for all. The parts are:
`PartCommon` (`Common`), `PartRealise` (`Realise`), `PartDefects` (`Defects`), `PartCounts` (`Counts`);
`Final` deduces `AssemblyStep` from them.
-/

@[expose] public section

namespace Groups.PG

open Finset
open scoped Classical
open Groups.PathsProof (Cyc)

variable (G : Type) [Group G] [Fintype G] [DecidableEq G]

/-- The labels. -/
abbrev Lb := Additive (Group.Abelianization G)

noncomputable instance : Fintype (Lb G) :=
  haveI : Fintype (Group.Abelianization G) := Fintype.ofFinite (Group.Abelianization G)
  inferInstanceAs (Fintype (Group.Abelianization G))

noncomputable instance : DecidableEq (Lb G) := Classical.decEq _

variable {G}

def lb (x : G) : Lb G := Additive.ofMul (Abelianization.of x)

/-- The names of a cell. -/
def nam (p : G × G) : Fin 3 → G := ![p.1, p.2, p.1 * p.2]

/-- The side of the end of a path, the other side of the names `x, y`. -/
def sig (s : Fin 3) : Fin 2 := if s = 0 then 1 else 0

variable (G) in
structure Inp where
  k : ℕ
  m : ℕ
  e : Fin k → G × G
  f : Fin k → G × G
  s : Fin k → Fin 3
  hs : ∀ l, s l ≠ 2
  inj : ∀ κ : Fin 3, Function.Injective (Sum.elim (fun l => nam (e l) κ) fun l => nam (f l) κ)
  meven : Even m
  m2 : 2 ≤ m
  Z : Cyc (fun l => lb (pj (e l) (1 - sig (s l))) - lb (pj (f l) (1 - sig (s l)))) univ
  sec : Lb G → G
  hsec : ∀ h, lb (sec h) = h

namespace Inp

variable (I : Inp G)

def σ (l : Fin I.k) : Fin 2 := sig (I.s l)
def xx (l : Fin I.k) : G := pj (I.e l) (1 - I.σ l)
def yy (l : Fin I.k) : G := pj (I.f l) (1 - I.σ l)
def uu (l : Fin I.k) : G := pj (I.e l) (I.σ l)
def vv (l : Fin I.k) : G := pj (I.f l) (I.σ l)
def aa (l : Fin I.k) : G := (I.e l).1 * (I.e l).2
def dd (l : Fin I.k) : G := (I.f l).1 * (I.f l).2

/-- The length of a path. -/
abbrev L : ℕ := 2 * I.m + 8

/-- The space of the common colours. -/
abbrev Om := (Fin I.k → Lb G) × (Fin I.k → commutator G)

/-- The common colour of the pair `l`. -/
noncomputable def lam (ω : I.Om) (l : Fin I.k) : G := I.sec (ω.1 (I.Z.rep l) - I.Z.off l) * (ω.2 l).1

noncomputable def D (ω : I.Om) (l : Fin I.k) : Data G :=
  ⟨I.σ l, I.uu l, I.vv l, I.aa l, I.dd l, I.lam ω l, I.lam ω (I.Z.nxt l)⟩

/-- The good choices of the common colours. -/
noncomputable def Wc : Finset I.Om :=
  univ.filter fun ω => Function.Injective (I.lam ω) ∧ ∀ l l', I.lam ω l ≠ I.aa l' ∧ I.lam ω l ≠ I.dd l'

/-- The closing colour words. -/
noncomputable def S (ω : I.Om) (l : Fin I.k) : Finset (Fin (I.m + 2) → G) := closing (I.D ω l) I.m

/-- The positions which carry vertex names: `x, y`, and the vertices of the paths. -/
abbrev Sl := (Fin I.k × Fin 2) ⊕ (Fin I.k × Fin (I.L + 1))

noncomputable def W (ω : I.Om) (c : Fin I.k → Fin (I.m + 2) → G) : I.Sl → Fin 2 × G :=
  Sum.elim (fun p => (1 - I.σ p.1, ![I.xx p.1, I.yy p.1] p.2))
    (fun p => (side (I.σ p.1) p.2.val, vert (I.D ω p.1) (c p.1) p.2.val))

/-- No defect. -/
def Good (ω : I.Om) (c : Fin I.k → Fin (I.m + 2) → G) : Prop :=
  Function.Injective (I.W ω c) ∧ Function.Injective (val (I.D ω) c)

noncomputable def OO (ω : I.Om) (c : Fin I.k → Fin (I.m + 2) → G) : Finset (G × G) :=
  univ.image fun p : Fin I.k × Fin (I.m + 4) => edge (I.D ω p.1) (c p.1) (2 * p.2.val)

noncomputable def II (ω : I.Om) (c : Fin I.k → Fin (I.m + 2) → G) : Finset (G × G) :=
  univ.image fun p : Fin I.k × Fin (I.m + 4) => edge (I.D ω p.1) (c p.1) (2 * p.2.val + 1)

/-- The probability of an event: the good common colours, then one closing path for each pair. -/
noncomputable def Qf (A : I.Om → (Fin I.k → Fin (I.m + 2) → G) → Prop) : ℝ :=
  (∑ ω ∈ I.Wc, pr (I.S ω) (A ω)) / I.Wc.card

/-! ## The statements exchanged between the parts -/

/-- A common colour has a given value with probability at most `1 / n`. -/
def LamVal : Prop := ∀ l (z : G), (univ.filter fun ω : I.Om => I.lam ω l = z).card * Fintype.card G ≤
  Fintype.card I.Om

def Half : Prop := (Fintype.card I.Om : ℝ) ≤ 2 * I.Wc.card

/-- The conclusion of `PathLaw` for every good choice of the common colours. -/
def PathFacts (Cp : ℕ) : Prop :=
  ∀ ω ∈ I.Wc, ∀ l,
    let n := Fintype.card G
    let m := I.m
    let S := closing (I.D ω l) m
    S.Nonempty ∧
    (∀ t, 0 < t → t < 2 * m + 8 → ∀ g : G, (S.filter fun c => vert (I.D ω l) c t = g).card * n ≤ Cp * S.card) ∧
    (∀ t t', t < t' → t' ≤ 2 * m + 8 → side (I.D ω l).σ t = side (I.D ω l).σ t' →
      (S.filter fun c => vert (I.D ω l) c t = vert (I.D ω l) c t').card * n ≤ Cp * S.card) ∧
    (∀ (i : Fin (m + 2)) (g : G), (S.filter fun c => c i = g).card * n ≤ Cp * S.card) ∧
    (∀ i j : Fin (m + 2), i ≠ j → (S.filter fun c => c i = c j).card * n ≤ Cp * S.card) ∧
    (∀ t, FreeEdge m t → ∀ g g' : G,
      (S.filter fun c => vert (I.D ω l) c t = g ∧ vert (I.D ω l) c (t + 1) = g').card * n ^ 2 ≤ Cp * S.card)

end Inp

open Inp

/-- Common colours. -/
def PartCommon : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (I : Inp G),
  I.LamVal ∧ (6 * (I.k : ℝ) ^ 2 ≤ Fintype.card G → I.Half)

/-- A choice without defect realises the operation. -/
def PartRealise : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (I : Inp G), ∀ ω ∈ I.Wc,
  ∀ c ∈ Fintype.piFinset (I.S ω), I.Good ω c → Realises (grModel G) I.e I.f I.s (I.OO ω c) (I.II ω c)

/-- Defects are rare. -/
def PartDefects : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (I : Inp G) (Cp : ℕ),
  I.Half → I.PathFacts Cp → 10 * (I.k : ℝ) ^ 2 * ((I.L : ℝ) + 1) ^ 2 * Cp ≤ (Fintype.card G : ℝ) / 2 →
    1 / 2 ≤ I.Qf I.Good

/-- The probabilities of the events of the output: a name which is not imposed, a cell, a cell without imposed name. -/
def PartCounts : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (I : Inp G) (Cp : ℕ),
  I.LamVal → I.Half → I.PathFacts Cp →
    let n : ℝ := Fintype.card G
    (∀ v : (grModel G).Nam, ¬Imposed (grModel G) I.e I.f I.s v →
      I.Qf (fun ω c => (grModel G).deg (I.OO ω c ∪ I.II ω c) v ≠ 0) ≤
        ((I.k : ℝ) * ((I.L : ℝ) + 1) * Cp + (I.k : ℝ) * ((I.m : ℝ) + 2) * Cp + 4 * I.k) / n) ∧
    (∀ q : G × G, I.Qf (fun ω c => q ∈ I.OO ω c ∪ I.II ω c) ≤ ((I.k : ℝ) * ((I.L : ℝ) + 1) * Cp) / n) ∧
    ∀ q : G × G, (∀ κ, ¬Imposed (grModel G) I.e I.f I.s (κ, (grModel G).na q κ)) →
      I.Qf (fun ω c => q ∈ I.OO ω c ∪ I.II ω c) ≤
        ((I.k : ℝ) * ((I.L : ℝ) + 1) * Cp + 4 * I.k * Cp) / n ^ 2

end Groups.PG
