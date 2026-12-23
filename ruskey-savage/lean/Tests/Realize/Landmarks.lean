module

public import RuskeySavage.Merging.LiftedWeights
public import Tests.Realize.Common

@[expose] public section

/-!
# A concrete realization of `LandmarkData`, `Access` and `SkeletonOK` (premises of the landmark theorem)

In `Q_8`, with `M` the perfect matching of direction `0`, `P = M` and one region. A piece is
`x = (j₁, j₂, j₃, w)` with `j₁, j₂, j₃ ∈ ZMod 4` and `w` a bit; its level is `j₁ + j₂ + j₃`, and the links go
from `x` to `mv a x`, which adds one to `j_a`.

There are eight chains of landmarks, one starting and one ending in each class (level, parity), and seven
squares that connect them. The free weights are `g a x / 6`. The tables were found by
a computer search; everything is checked here by the kernel.

`landmark_example` gives, for every time `t ≥ 7` and every `d`, constants `c, C'` for which all the
structures hold together. The number of levels is `4`, whereas `StepLandmarks` is about large `k`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace Combined.Realize.Torus

open Finset SimpleGraph RuskeySavage Combined Combined.Realize

/-- Pieces. -/
abbrev T := ZMod 4 × ZMod 4 × ZMod 4 × Bool

/-- Number of a piece, for the tables. -/
def enc (x : T) : ℕ := x.1.val + 4 * x.2.1.val + 16 * x.2.2.1.val + 64 * (if x.2.2.2 then 1 else 0)

/-- Digit of a table. -/
def dig (N : ℕ) (x : T) : ℕ := N / 16 ^ enc x % 16

/-- Add one to `j_a`. -/
def mv (a : Fin 3) (x : T) : T := match a with
  | 0 => (x.1 + 1, x.2)
  | 1 => (x.1, x.2.1 + 1, x.2.2)
  | 2 => (x.1, x.2.1, x.2.2.1 + 1, x.2.2.2)

/-- Subtract one from `j_a`. -/
def back (a : Fin 3) (x : T) : T := match a with
  | 0 => (x.1 - 1, x.2)
  | 1 => (x.1, x.2.1 - 1, x.2.2)
  | 2 => (x.1, x.2.1, x.2.2.1 - 1, x.2.2.2)

/-- The other piece with the same `j`. -/
def twin' (x : T) : T := (x.1, x.2.1, x.2.2.1, !x.2.2.2)

/-- Level. -/
def lev (x : T) : ZMod 4 := x.1 + x.2.1 + x.2.2.1

/-- Weights, over six. -/
def g (a : Fin 3) (x : T) : ℕ := dig (match a with
  | 0 => 0x51210420401000243440433543230001500004002030000440440100532345331234053100100215340043245135330041030334023044453004200405104430
  | 1 => 0x04232240133003310015120121120002000450001200002110215100100021112411312102100140200212021111120111024021232012202051300230101120
  | 2 => 0x11224000132003113211113002310003100212003430004110011400034300223021301404400311120411400420210514012311411010011011100031401110) x

/-- Direction of the landmark that leaves `x`, or `3` if the exit is free. -/
def rd (x : T) : ℕ :=
  dig 0x33333332333113333333333333332003312333103331103332333300333333333333333303311333331333333333330333233333333133333233310333323331 x

/-- The entry of `y` is imposed. -/
def entB (y : T) : Bool := decide (rd (back 0 y) = 0 ∨ rd (back 1 y) = 1 ∨ rd (back 2 y) = 2)

/-- Parents of the free rows inside a sector: `3 a + b`. -/
def upT (x : T) : ℕ :=
  dig 0x26667119777996662665777557779997299557992529995239337399111100003166737197799616729557735725659755935715722952223973599301190009 x

/-- Parent of a free row: a row that shares a column with it. -/
def up (x : T) : T := match upT x with
  | 0 => back 0 (mv 0 x)
  | 1 => back 1 (mv 0 x)
  | 2 => back 2 (mv 0 x)
  | 3 => back 0 (mv 1 x)
  | 4 => back 1 (mv 1 x)
  | 5 => back 2 (mv 1 x)
  | 6 => back 0 (mv 2 x)
  | 7 => back 1 (mv 2 x)
  | _ => back 2 (mv 2 x)

/-- Roots of the sectors. -/
def rt (i : ZMod 4) (w : Bool) : T :=
  if i = 0 ∧ w = false then (3, 1, 0, false) else (i, 0, 0, w)

/-- Parents in the skeleton. -/
def pr (x : T) : T :=
  match dig 0x00000002000320000000000000002230022000220003220003000022000000000000000020023000002000000000002000300000000200000200023000020000 x with
  | 1 => mv (if rd x = 0 then 0 else if rd x = 1 then 1 else 2) x
  | 2 => if rd (back 0 x) = 0 then back 0 x else if rd (back 1 x) = 1 then back 1 x else back 2 x
  | 3 => twin' x
  | _ => x

/-- Pieces from which `A` can be reached in exactly `j` free steps. -/
def Sf (j : ℕ) (x : T) : Bool := (([0x100002001040000008000020000201, 0x40812011008324108205000812003128,
  0x34005081100110837922820581289906, 0x92c3b5409081b049bf075928ca07a9aa,
  0xf865db719c40982dff639f955dabb8ce, 0xfea7fdf19ce19cdeff67dff99fcfb9ee,
  0xfee7fff19ce3bcefff67dffddfefb9ee, 0xfee7fff19ce3bcffff67dffddfefb9ee].getD j 0) / 2 ^ enc x) % 2 == 1

/-- Pieces that can be reached from `Z` in exactly `j` free steps. -/
def Sb (j : ℕ) (x : T) : Bool := (([0x802000008004000100000441000000, 0x281040820c1048801204414892040100,
  0xc0028c108800a8106449968134491204, 0x9c34d9209810d02ade075c593c872049,
  0xfa619b419023b8edfc6fddb1a86f9a87, 0xfe5797b39873f8fbfe6fdb799eefb96f,
  0xfe77df739c73f8fffe6f9ff9beefbbef, 0xfe77dff39c73f8fffe6fdff9beefbbef].getD j 0) / 2 ^ enc x) % 2 == 1

/-! ## Finite checks -/

lemma back_mv : ∀ (a : Fin 3) (x : T), back a (mv a x) = x := by decide +kernel
lemma mv_back : ∀ (a : Fin 3) (x : T), mv a (back a x) = x := by decide +kernel
lemma mv_inj : ∀ (a b : Fin 3) (x : T), mv a x = mv b x → a = b := by decide +kernel
lemma lev_mv : ∀ (a : Fin 3) (x : T), lev (mv a x) = lev x + 1 := by decide +kernel
lemma par_mv : ∀ (a : Fin 3) (x : T), (mv a x).2.2.2 = x.2.2.2 := by decide +kernel
lemma row_sum : ∀ x : T, g 0 x + g 1 x + g 2 x = if rd x < 3 then 0 else 6 := by decide +kernel
lemma col_sum : ∀ y : T, g 0 (back 0 y) + g 1 (back 1 y) + g 2 (back 2 y) =
    if entB y then 0 else 6 := by decide +kernel
lemma g_le : ∀ (a : Fin 3) (x : T), g a x ≤ 5 := by decide +kernel
lemma up_spec : ∀ x : T, ¬ rd x < 3 → ∃ a b : Fin 3, g a x ≠ 0 ∧ g b (up x) ≠ 0 ∧
    mv a x = mv b (up x) := by decide +kernel
lemma up_class : ∀ x : T, ¬ rd x < 3 → ¬ rd (up x) < 3 ∧ lev (up x) = lev x ∧
    (up x).2.2.2 = x.2.2.2 := by decide +kernel
lemma up_root : ∀ x : T, ¬ rd x < 3 → up^[10] x = rt (lev x) x.2.2.2 := by decide +kernel
lemma two_free : ∀ (i : ZMod 4) (w : Bool),
    2 ≤ (univ.filter fun x : T => lev x = i ∧ x.2.2.2 = w ∧ ¬ rd x < 3).card := by decide +kernel
lemma Sf_zero : ∀ x : T, Sf 0 x = true → rd x < 3 := by decide +kernel
lemma Sf_step : ∀ j < 7, ∀ x : T, Sf (j + 1) x = true →
    ∃ a : Fin 3, g a x ≠ 0 ∧ Sf j (mv a x) = true := by decide +kernel
lemma Sf_top : ∀ x : T, ¬ rd x < 3 → Sf 7 x = true := by decide +kernel
lemma free_step : ∀ x : T, ¬ rd x < 3 → ∃ a : Fin 3, g a x ≠ 0 ∧ ¬ rd (mv a x) < 3 := by
  decide +kernel
lemma Sb_zero : ∀ x : T, Sb 0 x = true → entB x = true := by decide +kernel
lemma Sb_step : ∀ j < 7, ∀ x : T, Sb (j + 1) x = true →
    ∃ a : Fin 3, g a (back a x) ≠ 0 ∧ Sb j (back a x) = true := by decide +kernel
lemma Sb_top : ∀ x : T, entB x = false → Sb 7 x = true := by decide +kernel
lemma free_back : ∀ x : T, entB x = false → ∃ a : Fin 3, g a (back a x) ≠ 0 ∧
    entB (back a x) = false := by decide +kernel

/-! ## The geometry in `Q_8` -/

/-- First bit of the Gray code of `ZMod 4`. -/
def g₁ (j : ZMod 4) : Bool := decide (j = 1 ∨ j = 2)

/-- Second bit of the Gray code of `ZMod 4`. -/
def g₂ (j : ZMod 4) : Bool := decide (j = 2 ∨ j = 3)

/-- Decoding of the Gray code. -/
def dg (a b : Bool) : ZMod 4 := if a then (if b then 2 else 1) else if b then 3 else 0

/-- The position with first coordinate `o` over the piece `x`. -/
def at8 (o : Bool) (x : T) : V 8 :=
  ![o, g₁ x.1, g₂ x.1, g₁ x.2.1, g₂ x.2.1, g₁ x.2.2.1, g₂ x.2.2.1, x.2.2.2]

/-- The piece of a position. -/
def dec (v : V 8) : T := (dg (v 1) (v 2), dg (v 3) (v 4), dg (v 5) (v 6), v 7)

/-- First coordinate of the exit of `x`: the parity of its level. -/
def ob (x : T) : Bool := decide (lev x = 1 ∨ lev x = 3)

lemma g_dg : ∀ a b : Bool, g₁ (dg a b) = a ∧ g₂ (dg a b) = b := by decide
lemma dg_g : ∀ j : ZMod 4, dg (g₁ j) (g₂ j) = j := by decide

lemma dec_at8 (o : Bool) (x : T) : dec (at8 o x) = x := by
  obtain ⟨a, b, c, w⟩ := x
  exact Prod.ext (dg_g a) (Prod.ext (dg_g b) (Prod.ext (dg_g c) rfl))

lemma at8_dec (v : V 8) : at8 (v 0) (dec v) = v := by
  funext i
  fin_cases i
  · rfl
  · exact (g_dg (v 1) (v 2)).1
  · exact (g_dg (v 1) (v 2)).2
  · exact (g_dg (v 3) (v 4)).1
  · exact (g_dg (v 3) (v 4)).2
  · exact (g_dg (v 5) (v 6)).1
  · exact (g_dg (v 5) (v 6)).2
  · rfl

lemma at8_zero (o : Bool) (x : T) : at8 o x 0 = o := rfl

lemma fl_at8 : ∀ (o : Bool) (x : T), fl 0 (at8 o x) = at8 (!o) x := by decide +kernel

/-- A move changes one coordinate other than the coordinate `0`. -/
lemma mv_at8 : ∀ (o : Bool) (a : Fin 3) (x : T), ∃ i : Fin 8, i ≠ 0 ∧
    at8 o (mv a x) = fl i (at8 o x) := by decide +kernel

lemma twin_at8 : ∀ (o : Bool) (x : T), at8 o (twin' x) = fl 7 (at8 o x) := by decide +kernel

lemma ob_mv : ∀ (a : Fin 3) (x : T), ob (mv a x) = !ob x := by decide +kernel

lemma even_at8 : ∀ x : T, decide (IsEvenV (at8 (ob x) x)) = !x.2.2.2 := by decide +kernel

/-- Exits. -/
def io8 (v : V 8) : Bool := v 0 == ob (dec v)

/-- The matching of direction `0`. -/
def M8 : Finset (Sym2 (V 8)) := univ.image fun v => s(v, fl 0 v)

lemma mem_M8 {v : V 8} {i : Fin 8} : s(v, fl i v) ∈ M8 ↔ i = 0 := by
  constructor
  · intro h
    obtain ⟨w, -, hw⟩ := mem_image.1 h
    exact (isDir_mk_iff (s := 0)).1 ⟨w, hw.symm⟩ |>.symm
  · rintro rfl; exact mem_image_of_mem _ (mem_univ v)

lemma perfect8 : IsPerfectMatchingOf (Q 8) M8 := by
  have hdeg : ∀ v, deg M8 v = 1 := by
    intro v
    unfold deg
    rw [card_eq_one]
    refine ⟨s(v, fl 0 v), ?_⟩
    ext e
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨w, -, rfl⟩ := mem_image.1 he
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · rfl
      · simp only [fl, RuskeySavage.flip_flip]; rw [Sym2.eq_swap]
    · rintro rfl
      exact ⟨mem_image_of_mem _ (mem_univ v), Sym2.mem_mk_left _ _⟩
  refine ⟨⟨fun e he => ?_, fun v => (hdeg v).le⟩, hdeg⟩
  obtain ⟨v, -, rfl⟩ := mem_image.1 he
  exact edge_flip_mem _ v

/-- Exit of a piece. -/
def out8 (x : T) : Place 8 := (at8 (ob x) x, false)

/-- Entry of a piece. -/
def inn8 (x : T) : Place 8 := (at8 (!ob x) x, false)

/-- Pieces and exits. -/
def eq8 : T ≃ {v : V 8 // io8 v = true} where
  toFun x := ⟨at8 (ob x) x, by simp [io8, dec_at8, at8_zero]⟩
  invFun v := dec v.1
  left_inv x := dec_at8 _ x
  right_inv v := Subtype.ext (by
    have h : v.1 0 = ob (dec v.1) := by simpa [io8] using v.2
    show at8 (ob (dec v.1)) (dec v.1) = v.1
    rw [← h, at8_dec])

theorem pieces8 : PieceSystem M8 none M8 (matchLinks M8) inn8 out8 := by
  have h := (pieces_of_perfect perfect8 (m := fl 0) (fun v => mem_M8.2 rfl)
    (fun v => RuskeySavage.flip_flip _ v) (io := io8) (fun v => by
      have h1 : dec (fl 0 v) = dec v := by
        rw [← at8_dec v, fl_at8, dec_at8, dec_at8]
      have h2 : (fl 0 v) 0 = !v 0 := flip_apply_self _ _
      unfold io8; rw [h1, h2]
      cases v 0 <;> cases ob (dec v) <;> rfl)).reindex eq8
  have e1 : inn8 = fun x => (fl 0 (eq8 x).1, false) := by
    funext x; exact Prod.ext (fl_at8 (ob x) x).symm rfl
  rw [e1]; exact h

lemma link_mv (a : Fin 3) (x : T) : s(out8 x, inn8 (mv a x)) ∈ matchLinks M8 := by
  refine mem_matchLinks.2 ⟨rfl, rfl, ?_⟩
  obtain ⟨i, hi, h⟩ := mv_at8 (ob x) a x
  have : (inn8 (mv a x)).1 = fl i (at8 (ob x) x) := by
    show at8 (!ob (mv a x)) (mv a x) = _
    rw [ob_mv, Bool.not_not, h]
  rw [this]
  exact mem_freeE.2 ⟨edge_flip_mem i _, fun hm => hi (mem_M8.1 hm)⟩

lemma link_twin (o : Bool) (x : T) :
    s(((at8 o x, false) : Place 8), ((at8 o (twin' x), false) : Place 8)) ∈ matchLinks M8 := by
  refine mem_matchLinks.2 ⟨rfl, rfl, ?_⟩
  simp only [twin_at8]
  exact mem_freeE.2 ⟨edge_flip_mem 7 _, fun hm => absurd (mem_M8.1 hm) (by decide)⟩

lemma lev_twin : ∀ x : T, ob (twin' x) = ob x := by decide +kernel

/-! ## The landmarks and the free weights -/

/-- The landmarks. -/
def R8 : Finset (T × T) := univ.filter fun p => ∃ a : Fin 3, rd p.1 = a ∧ p.2 = mv a p.1

lemma mem_R8 {x y : T} : (x, y) ∈ R8 ↔ ∃ a : Fin 3, rd x = a ∧ y = mv a x := by
  unfold R8; rw [mem_filter]; simp

lemma fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

lemma exit_iff (x : T) : ExitSet R8 x ↔ rd x < 3 := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨a, ha, -⟩ := mem_R8.1 h
    omega
  · intro h
    exact ⟨mv ⟨rd x, h⟩ x, mem_R8.2 ⟨⟨rd x, h⟩, rfl, rfl⟩⟩

lemma entry_iff (y : T) : EntrySet R8 y ↔ entB y = true := by
  unfold entB
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨a, ha, rfl⟩ := mem_R8.1 h
    rcases fin3 a with rfl | rfl | rfl
    · exact Or.inl (by rw [back_mv]; exact ha)
    · exact Or.inr (Or.inl (by rw [back_mv]; exact ha))
    · exact Or.inr (Or.inr (by rw [back_mv]; exact ha))
  · rintro (h | h | h)
    · exact ⟨back 0 y, mem_R8.2 ⟨0, h, (mv_back 0 y).symm⟩⟩
    · exact ⟨back 1 y, mem_R8.2 ⟨1, h, (mv_back 1 y).symm⟩⟩
    · exact ⟨back 2 y, mem_R8.2 ⟨2, h, (mv_back 2 y).symm⟩⟩

/-- The free weights, as a matrix on pieces. -/
noncomputable def w8 (x y : T) : ℝ := ∑ a : Fin 3, if y = mv a x then (g a x : ℝ) / 6 else 0

lemma w8_nonneg (x y : T) : 0 ≤ w8 x y :=
  sum_nonneg fun a _ => by split_ifs <;> positivity

lemma w8_mv (a : Fin 3) (x : T) : w8 x (mv a x) = (g a x : ℝ) / 6 := by
  unfold w8
  rw [sum_eq_single a]
  · rw [if_pos rfl]
  · intro b _ hb; exact if_neg fun h => hb (mv_inj a b x h).symm
  · exact fun h => absurd (mem_univ a) h

lemma w8_ne {x y : T} (h : w8 x y ≠ 0) : ∃ a : Fin 3, y = mv a x ∧ g a x ≠ 0 := by
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hy : y = mv a x
  · refine ⟨a, hy, fun h0 => ha ?_⟩
    rw [if_pos hy, h0]; simp
  · rw [if_neg hy] at ha; exact absurd rfl ha

lemma w8_pos {a : Fin 3} {x : T} (h : g a x ≠ 0) : 0 < w8 x (mv a x) := by
  rw [w8_mv]; have : 0 < g a x := Nat.pos_of_ne_zero h; positivity

lemma w8_row (x : T) : ∑ y, w8 x y = if rd x < 3 then 0 else 1 := by
  unfold w8
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [Fin.sum_univ_three]
  have h : ((g 0 x + g 1 x + g 2 x : ℕ) : ℝ) = ((if rd x < 3 then 0 else 6 : ℕ) : ℝ) := by
    rw [row_sum]
  push_cast at h
  split_ifs at h ⊢ <;> linarith

lemma w8_col (y : T) : ∑ x, w8 x y = if entB y then 0 else 1 := by
  unfold w8
  rw [sum_comm]
  have h1 : ∀ (a : Fin 3), (∑ x, if y = mv a x then (g a x : ℝ) / 6 else 0) =
      (g a (back a y) : ℝ) / 6 := by
    intro a
    rw [sum_eq_single (back a y)]
    · rw [if_pos (mv_back a y).symm]
    · intro x _ hx; refine if_neg fun h => hx ?_
      rw [h, back_mv]
    · exact fun h => absurd (mem_univ _) h
  rw [sum_congr rfl fun a _ => h1 a, Fin.sum_univ_three]
  have h : ((g 0 (back 0 y) + g 1 (back 1 y) + g 2 (back 2 y) : ℕ) : ℝ) =
      ((if entB y then 0 else 6 : ℕ) : ℝ) := by rw [col_sum]
  push_cast at h
  split_ifs at h ⊢ <;> linarith

lemma w8_le (x y : T) : w8 x y ≤ 5 / 6 := by
  by_cases h : w8 x y = 0
  · rw [h]; norm_num
  · obtain ⟨a, rfl, -⟩ := w8_ne h
    rw [w8_mv]
    have : (g a x : ℝ) ≤ 5 := by exact_mod_cast g_le a x
    linarith

/-- The free weights, on places. -/
noncomputable def W8 : Sym2 (Place 8) → ℝ := liftW inn8 out8 w8

lemma W8_mk (x y : T) : W8 s(out8 x, inn8 y) = w8 x y :=
  liftW_mk pieces8.inn_inj pieces8.out_inj pieces8.inn_ne_out x y

lemma ptype_out (x : T) : ptype none (out8 x) = (false, !x.2.2.2) := Prod.ext rfl (even_at8 x)

lemma ptype_inn (x : T) : ptype none (inn8 x) = (false, x.2.2.2) := by
  refine Prod.ext rfl ?_
  show decide (IsEvenV (at8 (!ob x) x)) = x.2.2.2
  have h1 := CubeParity.even_flip 0 (at8 (ob x) x)
  have h2 : RuskeySavage.flip 0 (at8 (ob x) x) = at8 (!ob x) x := fl_at8 _ _
  rw [h2] at h1
  rw [decide_eq_decide.2 h1, decide_not, even_at8, Bool.not_not]

lemma sector_out {i : ZMod 4} {t : Bool × Bool} {x : T} :
    InSector none inn8 out8 lev i t (out8 x) ↔ t.1 = false ∧ lev x = i ∧ t.2 = !x.2.2.2 := by
  obtain ⟨t₁, t₂⟩ := t
  constructor
  · rintro (⟨y, h1, h2, h3⟩ | ⟨y, -, h2, -⟩)
    · have := pieces8.out_inj h2
      subst this
      rw [ptype_out, Prod.mk.injEq] at h3
      exact ⟨h3.1.symm, h1, h3.2.symm⟩
    · exact absurd h2.symm (pieces8.inn_ne_out _ _)
  · rintro ⟨h1, h2, h3⟩
    exact Or.inl ⟨x, h2, rfl, by rw [ptype_out]; exact Prod.ext h1.symm h3.symm⟩

lemma sector_inn {i : ZMod 4} {t : Bool × Bool} {y : T} :
    InSector none inn8 out8 lev i t (inn8 y) ↔ t.1 = false ∧ lev y = i + 1 ∧ t.2 = !y.2.2.2 := by
  obtain ⟨t₁, t₂⟩ := t
  constructor
  · rintro (⟨x, -, h2, -⟩ | ⟨x, h1, h2, h3⟩)
    · exact absurd h2 (pieces8.inn_ne_out _ _)
    · have := pieces8.inn_inj h2
      subst this
      rw [ptype_inn, Prod.mk.injEq] at h3
      exact ⟨h3.1.symm, h1, by rw [h3.2]; simp⟩
  · rintro ⟨h1, h2, h3⟩
    simp only at h1 h3
    exact Or.inr ⟨y, h2, rfl, by rw [ptype_inn]; exact Prod.ext h1.symm (by simp [h3])⟩

/-- Every sector is connected by the free weights. -/
theorem gap8 (i : ZMod 4) (t : Bool × Bool) : ∃ c : ℝ, 0 < c ∧ HasGap (restrictTo W8
    (@Finset.filter _ (fun p => InSector none inn8 out8 lev i t p) (Classical.decPred _) univ)) c := by
  classical
  have hW0 : ∀ e, 0 ≤ W8 e := liftW_nonneg w8_nonneg
  set S := @Finset.filter _ (fun p => InSector none inn8 out8 lev i t p) (Classical.decPred _) univ
    with hS
  have hmem : ∀ p, p ∈ S ↔ InSector none inn8 out8 lev i t p := fun p => by
    rw [hS, @mem_filter _ _ (Classical.decPred _)]; simp
  let Rl : Place 8 → Place 8 → Prop := fun a b => restrictTo W8 S s(a, b) ≠ 0
  -- a free link inside the sector
  have hlink : ∀ (a : Fin 3) (x : T), g a x ≠ 0 → InSector none inn8 out8 lev i t (out8 x) →
      Relation.EqvGen Rl (out8 x) (inn8 (mv a x)) := by
    intro a x ha hx
    obtain ⟨h1, h2, h3⟩ := sector_out.1 hx
    refine Relation.EqvGen.rel _ _ ?_
    show restrictTo W8 S s(out8 x, inn8 (mv a x)) ≠ 0
    rw [restrictTo_mk, if_pos ⟨(hmem _).2 hx, (hmem _).2 (sector_inn.2 ⟨h1, by rw [lev_mv, h2],
      by rw [par_mv, h3]⟩)⟩, W8_mk]
    exact (w8_pos ha).ne'
  -- a free row is joined to the root of its sector
  have hroot : ∀ (k : ℕ) (x : T), ¬ rd x < 3 → InSector none inn8 out8 lev i t (out8 x) →
      Relation.EqvGen Rl (out8 x) (out8 (up^[k] x)) := by
    intro k
    induction k with
    | zero => intro x _ _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro x hx hs
      obtain ⟨a, b, ha, hb, hab⟩ := up_spec x hx
      obtain ⟨h1, h2, h3⟩ := up_class x hx
      obtain ⟨s1, s2, s3⟩ := sector_out.1 hs
      have hs' : InSector none inn8 out8 lev i t (out8 (up x)) :=
        sector_out.2 ⟨s1, by rw [h2, s2], by rw [h3, s3]⟩
      have p1 := hlink a x ha hs
      have p2 := hlink b (up x) hb hs'
      rw [hab] at p1
      rw [Function.iterate_succ_apply]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ p1
        (Relation.EqvGen.symm _ _ p2)) (ih (up x) h1 hs')
  -- a place of positive degree is joined to a free row
  have hrow : ∀ p, wdeg (restrictTo W8 S) p ≠ 0 → ∃ x, ¬ rd x < 3 ∧
      InSector none inn8 out8 lev i t (out8 x) ∧ Relation.EqvGen Rl p (out8 x) := by
    intro p hp
    obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hp
    have hq' := hq
    rw [restrictTo_mk] at hq
    split_ifs at hq with hin
    · obtain ⟨x, y, he, hw⟩ := exists_of_liftW_ne hq
      have hfree : ¬ rd x < 3 := fun h => by
        have h1 : ∑ y, w8 x y = 0 := by rw [w8_row, if_pos h]
        exact hw ((sum_eq_zero_iff_of_nonneg fun y _ => w8_nonneg x y).1 h1 y (mem_univ y))
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, hfree, (hmem _).1 hin.1, Relation.EqvGen.refl _⟩
      · exact ⟨x, hfree, (hmem _).1 hin.2, Relation.EqvGen.rel _ _ hq'⟩
    · exact absurd rfl hq
  refine exists_gap (fun e => ?_) fun p q hp hq => ?_
  · unfold restrictTo; split_ifs; exacts [hW0 e, le_rfl]
  · obtain ⟨x, hx, sx, px⟩ := hrow p hp
    obtain ⟨y, hy, sy, py⟩ := hrow q hq
    have rx := hroot 10 x hx sx
    have ry := hroot 10 y hy sy
    obtain ⟨-, x2, x3⟩ := sector_out.1 sx
    obtain ⟨-, y2, y3⟩ := sector_out.1 sy
    have hw : x.2.2.2 = y.2.2.2 := by
      have := x3.symm.trans y3
      revert this; cases x.2.2.2 <;> cases y.2.2.2 <;> simp
    rw [up_root x hx, x2, hw] at rx
    rw [up_root y hy, y2] at ry
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ px rx)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ py ry))

/-- **`LandmarkData` is satisfiable** with nonempty landmarks. -/
theorem landmark8 : ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧
    LandmarkData a B 4 M8 none M8 (matchLinks M8) inn8 out8 lev R8 W8 := by
  classical
  obtain ⟨a, ha, ha'⟩ := exists_exp (n := 8) (by norm_num) (c := 5 / 6) (by norm_num) (by norm_num)
  choose cg hcg hgap using gap8
  let c₀ := (univ : Finset (ZMod 4 × Bool × Bool)).inf' ⟨(0, false, false), mem_univ _⟩
    (fun p => cg p.1 p.2)
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).2 fun p _ => hcg p.1 p.2
  obtain ⟨B, hB, hB'⟩ := exists_exp' (n := 8) (by norm_num) hc₀
  have hW0 : ∀ e, 0 ≤ W8 e := liftW_nonneg w8_nonneg
  have hi := pieces8.inn_inj
  have ho := pieces8.out_inj
  have hio := pieces8.inn_ne_out
  refine ⟨a, B, ha, hB,
    { pieces := pieces8, R_fun := ?_, R_inj := ?_, R_link := ?_, nonneg := hW0, supp := ?_, row := ?_,
      col := ?_, max_le := ?_, gap := ?_, two_rows := ?_ }⟩
  · intro x y y' h h'
    obtain ⟨a, ha, rfl⟩ := mem_R8.1 h
    obtain ⟨b, hb, rfl⟩ := mem_R8.1 h'
    rw [Fin.ext (ha.symm.trans hb)]
  · -- two landmarks cannot arrive at the same entry
    have key : ∀ (a b : Fin 3) (y : T), rd (back a y) = a → rd (back b y) = b → a = b := by
      decide +kernel
    intro x x' y h h'
    obtain ⟨a, ha, h1⟩ := mem_R8.1 h
    obtain ⟨b, hb, h2⟩ := mem_R8.1 h'
    have e1 : x = back a y := by rw [h1, back_mv]
    have e2 : x' = back b y := by rw [h2, back_mv]
    have : a = b := key a b y (by rw [← e1]; exact ha) (by rw [← e2]; exact hb)
    rw [e1, e2, this]
  · intro x y h
    obtain ⟨a, -, rfl⟩ := mem_R8.1 h
    exact ⟨link_mv a x, lev_mv a x⟩
  · intro p q h
    obtain ⟨x, y, he, hw⟩ := exists_of_liftW_ne h
    obtain ⟨a, rfl, -⟩ := w8_ne hw
    exact ⟨by rw [he]; exact link_mv a x, x, _, lev_mv a x, he⟩
  · intro x
    refine (liftW_row hi ho hio x).trans ((w8_row x).trans ?_)
    exact if_congr (exit_iff x).symm rfl rfl
  · intro y
    refine (liftW_col hi ho hio y).trans ((w8_col y).trans ?_)
    exact if_congr (entry_iff y).symm rfl rfl
  · intro e
    refine le_trans ?_ ha'
    by_cases h : W8 e = 0
    · rw [h]; norm_num
    · obtain ⟨x, y, rfl, -⟩ := exists_of_liftW_ne h
      rw [W8_mk]; exact w8_le x y
  · intro i t
    refine (hgap i t).mono ?_ fun v => sum_nonneg fun q _ => ?_
    · exact hB'.trans (Finset.inf'_le (f := fun p : ZMod 4 × Bool × Bool => cg p.1 p.2)
        (mem_univ (i, t)))
    · rw [restrictTo_mk]; split_ifs; exacts [hW0 _, le_rfl]
  · intro i t ht
    refine (two_free i (!t.2)).trans (card_le_card fun x hx => ?_)
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_univ _, h1, ?_, fun h => h3 ((exit_iff x).1 h)⟩
    rw [ptype_out, h2, Bool.not_not]; exact Prod.ext (ht rfl).symm rfl

/-! ## The squares and the access -/

/-- The seven squares, given by the common step of two chains. -/
def base : Fin 7 → T := ![(0, 1, 1, false), (1, 3, 1, false), (1, 0, 2, false), (3, 0, 3, false),
  (0, 1, 3, false), (1, 2, 0, false), (2, 3, 0, false)]

/-- Direction of the common step. -/
def bdir (j : Fin 7) : Fin 3 := if rd (base j) = 0 then 0 else if rd (base j) = 1 then 1 else 2

/-- The squares: sources `base j` and its twin. -/
def Sq8 (j : Fin 7) : SkelSquare T :=
  ⟨base j, mv (bdir j) (base j), twin' (base j), mv (bdir j) (twin' (base j))⟩

lemma sq_dir : ∀ j : Fin 7, rd (base j) = bdir j ∧ rd (twin' (base j)) = bdir j := by decide +kernel
lemma twin_mv : ∀ (a : Fin 3) (x : T), mv a (twin' x) = twin' (mv a x) := by decide +kernel
lemma sq_disj : ∀ j j' : Fin 7, j ≠ j' → base j ≠ base j' ∧ base j ≠ twin' (base j') ∧
    twin' (base j) ≠ base j' ∧ twin' (base j) ≠ twin' (base j') := by decide +kernel
lemma pr_root : ∀ x : T, rd x < 3 → pr^[27] x = (0, 0, 0, false) := by decide +kernel
lemma pr_spec : ∀ x : T, rd x < 3 → rd (pr x) < 3 ∧ (pr x = x ∨
    (∃ a : Fin 3, rd x = a ∧ pr x = mv a x) ∨ (∃ a : Fin 3, rd (pr x) = a ∧ x = mv a (pr x)) ∨
    (∃ j : Fin 7, x = base j ∧ pr x = twin' (base j)) ∨
    ∃ j : Fin 7, x = twin' (base j) ∧ pr x = base j) := by decide +kernel

/-- **`SkeletonOK` is satisfiable**: the landmarks are all connected through the squares. -/
theorem skeleton8 : SkeletonOK (matchLinks M8) inn8 out8 R8 Sq8 where
  side₁ := fun j => mem_R8.2 ⟨bdir j, (sq_dir j).1, rfl⟩
  side₂ := fun j => mem_R8.2 ⟨bdir j, (sq_dir j).2, rfl⟩
  outs := fun j => by
    have h := link_twin (ob (base j)) (base j)
    show s(((at8 (ob (base j)) (base j), false) : Place 8),
      ((at8 (ob (twin' (base j))) (twin' (base j)), false) : Place 8)) ∈ _
    rw [lev_twin]; exact h
  inns := fun j => by
    have h := link_twin (!ob (mv (bdir j) (base j))) (mv (bdir j) (base j))
    show s(((at8 (!ob (mv (bdir j) (base j))) (mv (bdir j) (base j)), false) : Place 8),
      ((at8 (!ob (mv (bdir j) (twin' (base j)))) (mv (bdir j) (twin' (base j))), false) : Place 8)) ∈ _
    rw [twin_mv, lev_twin]; exact h
  disjoint := sq_disj
  connected := fun x y hx hy => by
    let r : T → T → Prop := fun u v => (u, v) ∈ R8 ∨ ∃ j, u = (Sq8 j).s₁ ∧ v = (Sq8 j).s₂
    have hstep : ∀ x : T, rd x < 3 → Relation.EqvGen r x (pr x) := by
      intro x hx
      obtain ⟨-, h | ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩ | ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩⟩ := pr_spec x hx
      · rw [h]; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl (mem_R8.2 ⟨a, h1, h2⟩))
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (mem_R8.2 ⟨a, h1, h2⟩)))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨j, h1, h2⟩)
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨j, h2, h1⟩))
    have hroot : ∀ (k : ℕ) (x : T), rd x < 3 → Relation.EqvGen r x (pr^[k] x) := by
      intro k
      induction k with
      | zero => intro x _; exact Relation.EqvGen.refl _
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply]
        exact Relation.EqvGen.trans _ _ _ (hstep x hx) (ih _ (pr_spec x hx).1)
    have h1 := hroot 27 x ((exit_iff x).1 hx)
    have h2 := hroot 27 y ((exit_iff y).1 hy)
    rw [pr_root x ((exit_iff x).1 hx)] at h1
    rw [pr_root y ((exit_iff y).1 hy)] at h2
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)

attribute [local irreducible] Sf Sb g rd entB

/-- First pieces of the chains. -/
def A8 : Finset T := univ.filter fun x => Sf 0 x = true

/-- Last pieces of the chains. -/
def Z8 : Finset T := univ.filter fun x => Sb 0 x = true

lemma mem_A8 {x : T} : x ∈ A8 ↔ Sf 0 x = true := by
  unfold A8; rw [mem_filter]; exact and_iff_right (mem_univ x)

lemma mem_Z8 {x : T} : x ∈ Z8 ↔ Sb 0 x = true := by
  unfold Z8; rw [mem_filter]; exact and_iff_right (mem_univ x)

attribute [local irreducible] A8 Z8 iterP

/-- Positivity towards `A8`, for any decidability instance. -/
lemma pos_A (inst : DecidableEq T) {t : ℕ} (ht : 7 ≤ t) (v : T) (hv : ¬ rd v < 3) :
    0 < iterP w8 t (@indS T inst A8) v :=
  iterP_pos_ge w8_nonneg (Fr := fun v => ¬ rd v < 3)
    (fun v hv => by obtain ⟨a, h1, h2⟩ := free_step v hv; exact ⟨mv a v, w8_pos h1, h2⟩)
    (fun v hv => iterP_pos w8_nonneg (S := fun j x => Sf j x = true)
      (fun x hx => mem_A8.2 hx)
      (fun j hj x hx => by
        obtain ⟨a, h1, h2⟩ := Sf_step j hj x hx; exact ⟨mv a x, w8_pos h1, h2⟩)
      7 le_rfl v (Sf_top v hv)) t ht v hv

/-- Positivity from `Z8`, for any decidability instance. -/
lemma pos_Z (inst : DecidableEq T) {t : ℕ} (ht : 7 ≤ t) (v : T) (hv : entB v = false) :
    0 < iterP (fun x y => w8 y x) t (@indS T inst Z8) v :=
  iterP_pos_ge (fun x y => w8_nonneg y x) (Fr := fun v => entB v = false)
    (fun v hv => by
      obtain ⟨a, h1, h2⟩ := free_back v hv
      refine ⟨back a v, ?_, h2⟩
      have := w8_pos h1
      rwa [mv_back] at this)
    (fun v hv => iterP_pos (fun x y => w8_nonneg y x) (S := fun j x => Sb j x = true)
      (fun x hx => mem_Z8.2 hx)
      (fun j hj x hx => by
        obtain ⟨a, h1, h2⟩ := Sb_step j hj x hx
        refine ⟨back a x, ?_, h2⟩
        have := w8_pos h1
        rwa [mv_back] at this)
      7 le_rfl v (Sb_top v hv)) t ht v hv

/-- **`Access` is satisfiable**, for every time `t ≥ 7` and every `d`. -/
theorem access8 (d : ℝ) {t : ℕ} (ht : 7 ≤ t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Access d t c C inn8 out8 R8 W8 A8 Z8 := by
  let inst : DecidableEq T := fun a b => Classical.propDecidable (a = b)
  have hP : passM inn8 out8 W8 = w8 := by funext x y; exact W8_mk x y
  have hP' : (fun x y => passM inn8 out8 W8 y x) = fun x y => w8 y x := by rw [hP]
  obtain ⟨m₁, hm₁, h₁⟩ := exists_lower (pos_A inst ht)
  obtain ⟨m₂, hm₂, h₂⟩ := exists_lower (pos_Z inst ht)
  have hd : (0 : ℝ) < ((8 : ℕ) : ℝ) ^ (-d) := Real.rpow_pos_of_pos (by norm_num) _
  have r1 : ∀ x, ∑ y, w8 x y ≤ 1 := fun x => by rw [w8_row]; split_ifs <;> norm_num
  have r2 : ∀ y, ∑ x, w8 x y ≤ 1 := fun y => by rw [w8_col]; split_ifs <;> norm_num
  refine ⟨min m₁ m₂ / ((8 : ℕ) : ℝ) ^ (-d), 2 / ((8 : ℕ) : ℝ) ^ (-d), div_pos (lt_min hm₁ hm₂) hd,
    div_pos two_pos hd, ?_⟩
  refine
    { A_exit := fun x hx => (exit_iff x).2 (Sf_zero x (mem_A8.1 hx))
      Z_entry := fun y hy => (entry_iff y).2 (Sb_zero y (mem_Z8.1 hy))
      accA := fun v hv => ?_, accZ := fun v hv => ?_, sup := fun j _ _ v w => ?_ }
  · rw [div_mul_cancel₀ _ hd.ne', hP]
    exact (min_le_left _ _).trans (h₁ v fun h => hv ((exit_iff v).2 h))
  · rw [div_mul_cancel₀ _ hd.ne', hP']
    refine (min_le_right _ _).trans (h₂ v ?_)
    have : ¬ entB v = true := fun h => hv ((entry_iff v).2 h)
    simpa using this
  · rw [div_mul_cancel₀ _ hd.ne', hP', hP]
    have e1 := iterP_le_one (T := w8) w8_nonneg r1 A8 j v
    have e2 := iterP_le_one (T := fun x y => w8 y x) (fun x y => w8_nonneg y x) r2 Z8 j w
    linarith

/-- **The premises of the landmark theorem and the output of the skeleton are satisfiable together**: landmarks, free
weights, squares connecting all the landmarks, and access, for all `t ≥ 7` and all `d`. -/
theorem landmark_example : ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧ IsPerfectMatchingOf (Q 8) M8 ∧
    LandmarkData a B 4 M8 none M8 (matchLinks M8) inn8 out8 lev R8 W8 ∧
    SkeletonOK (matchLinks M8) inn8 out8 R8 Sq8 ∧
    ∀ (d : ℝ) (t : ℕ), 7 ≤ t → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Access d t c C inn8 out8 R8 W8 A8 Z8 := by
  obtain ⟨a, B, ha, hB, h⟩ := landmark8
  exact ⟨a, B, ha, hB, perfect8, h, skeleton8, fun d t ht => access8 d ht⟩

/-- All the premises of `StepLandmarks` on `a, B, d, t` and on the system hold together, except `k ≥ k₀`:
here `k = 4`. -/
theorem premises_landmarks (d : ℝ) : ∃ (a B : ℝ) (t : ℕ) (c C : ℝ), 0 < a ∧ 1 ≤ B ∧ Even t ∧
    d + 2 < a * t / 8 ∧ 0 < c ∧ 0 < C ∧
    LandmarkData a B 4 M8 none M8 (matchLinks M8) inn8 out8 lev R8 W8 ∧
    Access d t c C inn8 out8 R8 W8 A8 Z8 := by
  obtain ⟨a, B, ha, hB, h⟩ := landmark8
  obtain ⟨m, hm⟩ := exists_nat_gt ((d + 2) * 8 / a)
  have h1 : (d + 2) * 8 < a * m := by rw [div_lt_iff₀ ha] at hm; linarith
  have h2 : (0 : ℝ) ≤ a * m := by positivity
  have h3 : 0 < a * 7 := by positivity
  obtain ⟨c, C, hc, hC, hA⟩ := access8 d (t := 2 * (m + 7)) (by omega)
  refine ⟨a, B, 2 * (m + 7), c, C, ha, hB, even_two_mul _, ?_, hc, hC, h, hA⟩
  push_cast
  linarith

end Combined.Realize.Torus
