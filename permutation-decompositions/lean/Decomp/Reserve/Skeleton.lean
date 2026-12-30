module

public import Decomp.Net.Main
public import Decomp.Absorb.Rest
public import Decomp.Extract.Levels
public import Decomp.Reserve.Order
public import Decomp.Reserve.Glue
public import Decomp.Reserve.Statement

@[expose] public section

/-!
# The parts of the reserve

`Sk` contains the graphs of the reserve: the deterministic arcs `det`, the free arcs `fre`, the skips from `X` to `Z`, given by `f` on the set `P`, the designated
arcs `des` of the windows, the backward graph `bck`, and the private sectors `Y`. `Skel` contains all their properties which are used by the absorption and by the
termination. The analytic part of the construction has to provide `Skel`.
-/

namespace Decomp.Reserve

open Finset Decomp.Sector Decomp.Thin Decomp.Place Decomp.Net Decomp.Extract

noncomputable section

variable {V U : Type} {T : ℕ}

/-- The level of a vertex. -/
def lv {L : Layout T} (cell : V → L.Cell) (v : V) : Fin L.K × Word T := ((cell v).1, (cell v).2.1)

/-- The positions: the decisive transitions start at the stages `0, …, T - 1`, the short levels are at the stages `T + 2, …, T + 1 + e`, with the word `z₀`, and the
windows come after the stage `2 T + 20`. -/
structure Geo (L : Layout T) (e : ℕ) (z₀ : Word T) : Prop where
  pos : 0 < T
  e12 : e = 1 ∨ e = 2
  sh : ∀ x, x ∈ L.Sh ↔ (T + 2 ≤ (x.1 : ℕ) ∧ (x.1 : ℕ) < T + 2 + e) ∧ x.2 = z₀
  win : ∀ j, 2 * T + 20 ≤ L.wa j
  big : 2 * T + 20 ≤ L.K

/-- The arcs from the stage `s` belong to a window. -/
def IsWin (L : Layout T) (s : ℕ) : Prop := ∃ j, L.wa j ≤ s ∧ s < L.wa j + 1883

open Classical in
/-- The degree of the deterministic part (with the skips) at the transition from the stage `s`. -/
def wd (L : Layout T) (h : ℕ) (fd : Fin T → ℕ) (s : ℕ) : ℕ := if hs : s < T then h - fd ⟨s, hs⟩ else if IsWin L s then h - 3 else h

/-- The graphs of the reserve and the private sectors. -/
structure Sk (V U : Type) (p : ℕ) where
  det : V → V → Prop
  fre : V → V → Prop
  des : V → V → Prop
  bck : V → V → Prop
  P : Finset V
  f : V → V
  Y : Fin p → V ⊕ U → V ⊕ U → ℝ

namespace Sk

variable {p : ℕ} (S : Sk V U p)

/-- The skips. -/
def skp (x y : V) : Prop := x ∈ S.P ∧ S.f x = y

/-- The deterministic part and the skips. -/
def ds (x y : V) : Prop := S.det x y ∨ S.skp x y

/-- The graph `D`. -/
def fwd (x y : V) : Prop := S.ds x y ∨ S.fre x y ∨ S.des x y

/-- All the arcs of the reserve. -/
def all (x y : V) : Prop := S.fwd x y ∨ S.bck x y

end Sk

/-- **The properties of the reserve.** `m` is the size of the completed levels, `t` the defect of the short ones. -/
structure Skel [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] (L : Layout T) [NeZero L.K] (cell : V → L.Cell) (levU : U → Fin L.K × Word T) (G : SimpleGraph V)
    (mt : Fin 3 → V → V) (e : ℕ) (z₀ : Word T) (h b p : ℕ) (fd : Fin T → ℕ) (a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ : ℝ) (nn : ℕ → ℕ) (n : ℕ) (S : Sk V U p) : Prop where
  geo : Geo L e z₀
  size : ∀ x, #{v | lv cell v = x} + (if x ∈ L.Sh then L.t else 0) = 30 * L.u
  adj : ∀ x y, S.all x y → G.Adj x y
  anti : ∀ x y, S.all x y → ¬ S.all y x
  fwd_bck : ∀ x y, S.fwd x y → ¬ S.bck x y
  det_des : ∀ x y, S.det x y → ¬ S.des x y
  det_fre : ∀ x y, S.det x y → ¬ S.fre x y
  des_iff : ∀ x y, S.des x y ↔ ∃ j c, InW cell j x ∧ mt c x = y
  det_lv : ∀ x y, S.det x y → lv cell y = nx (lv cell x)
  ds_out : ∀ x, {y | S.ds x y}.ncard = wd L h fd (cell x).1
  ds_in : ∀ y (s : Fin L.K), (cell y).1 = s + 1 → {x | S.ds x y}.ncard = wd L h fd s
  fre_lv : ∀ x y, S.fre x y → ∃ j : Fin T, ((cell x).1 : ℕ) = j ∧ ((cell y).1 : ℕ) = j + 1 ∧ (cell y).2.1 j ≠ (cell x).2.1 j ∧ ∀ i, j < i → (cell y).2.1 i = (cell x).2.1 i
  fre_out : ∀ x (j : Fin T), ((cell x).1 : ℕ) = j → {y | S.fre x y}.ncard = fd j
  fre_in : ∀ y (j : Fin T), ((cell y).1 : ℕ) = j + 1 → {x | S.fre x y}.ncard = fd j
  /-- the free arcs of one suffix, divided by their degree, form a sector -/
  fre_sec : ∀ (j : Fin T) (s : {i : Fin T // j < i} → ZMod 3), IsSector a₃ B₃ D₃ F₃ nn n
    (Extract.blk (fun (x : {v : V // ((cell v).1 : ℕ) = j}) (i : {i : Fin T // j < i}) => (cell x.1).2.1 i)
      (fun (y : {v : V // ((cell v).1 : ℕ) = j + 1}) (i : {i : Fin T // j < i}) => (cell y.1).2.1 i) (scaled (fun x y => S.fre x y) (fd j)) s)
  bck_out : ∀ x, {y | S.bck x y}.ncard = b
  bck_in : ∀ y, {x | S.bck x y}.ncard = b
  bck_many : ∀ x, b * (30 * L.u) ≤ 2 * {z : V × V | S.bck z.1 z.2 ∧ lv cell z.1 = nx x ∧ lv cell z.2 = x}.ncard
  P_card : #S.P = h * L.t
  P_lv : ∀ x ∈ S.P, ((cell x).1 : ℕ) = T + 1 ∧ (cell x).2.1 = z₀
  f_lv : ∀ x ∈ S.P, ((cell (S.f x)).1 : ℕ) = T + 2 + e ∧ (cell (S.f x)).2.1 = z₀
  f_inj : Set.InjOn S.f S.P
  priv_det : ∀ c x y, S.Y c (.inl x) (.inl y) ≠ 0 → S.det x y
  priv_dis : ∀ c c' x y, S.Y c (.inl x) (.inl y) ≠ 0 → S.Y c' (.inl x) (.inl y) ≠ 0 → c = c'
  priv_lv : ∀ c x y, S.Y c x y ≠ 0 → Sum.elim (lv cell) levU y = nx (Sum.elim (lv cell) levU x)
  priv_size : ∀ x, Fintype.card {w // Sum.elim (lv cell) levU w = x} = 30 * L.u
  priv_sec : ∀ c x, IsSector a₂ B₂ D₂ F₂ nn n fun (u : {w // Sum.elim (lv cell) levU w = x}) (v : {w // Sum.elim (lv cell) levU w = nx x}) => S.Y c u v
  /-- for two parts, the arcs change the parity of the stage, and the parts have the same size -/
  side : Even L.K → (∀ x y, G.Adj x y → ¬ (((cell x).1 : ℕ) % 2 = ((cell y).1 : ℕ) % 2)) ∧ #{x : V | ((cell x).1 : ℕ) % 2 = 0} = #{x : V | ((cell x).1 : ℕ) % 2 = 1}

end

end Decomp.Reserve
