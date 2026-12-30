module

public import Decomp.Place.Levels

@[expose] public section

/-!
# Short levels, sectors between two stages, and exclusion classes

A short level is completed by `t` virtual places, taken from another level `al x`. The completed levels have `30 u` vertices, every vertex is in at
most two of them, and a physical edge joins at most four ordered pairs of completed levels in each direction. All the restrictions keep their
sectors with the virtual places.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Commutator
open Realization.Slicing hiding ind

noncomputable section

/-! ## The transposed sector -/

/-- The transposed matrix of a sector is a sector, with the same exponents. -/
lemma isSector_transpose {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ} {Y : α → β → ℝ}
    (h : IsSector a B D F nn n Y) : IsSector a B D F nn n (fun y x => Y x y) := by
  refine ⟨⟨⟨fun y x => h.bisto.nonneg x y, h.bisto.col, h.bisto.row⟩, fun f => ?_, ?_, fun C hC S T' hS hT f g => ?_⟩, fun y x => h.floor x y⟩
  · obtain ⟨m, hm⟩ := h.gap (Sum.elim (fun x => f (.inr x)) fun y => f (.inl y))
    refine ⟨m, le_trans (le_of_eq ?_) (hm.trans (le_of_eq ?_))⟩
    · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]; rfl
    · unfold En
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [Sum.elim_inl, Sum.elim_inr]; ring
  · rw [Fintype.card_sum, add_comm, ← Fintype.card_sum]; exact h.size
  · have := h.dispersion C hC T' S hT hS g f
    rw [sum_comm] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr 1
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {L : Layout T} {sd : ℕ → σ} {i₀ j₀ : σ} {pt : V → σ}
  {ν : (Vertex → V) → ℝ} {a β D F Cₑ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {I J : Finset V} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}

/-- The vertices of a set of pairs (word, class) at a stage. -/
def vs (cell : V → L.Cell) (s : Fin L.K) (Q : Finset (Word T × Cls)) : Finset V := univ.filter fun v => cell v ∈ L.cellsAt s Q

/-- The pairs (word, class) of a word. -/
def full (z : Word T) : Finset (Word T × Cls) := univ.filter fun w => w.1 = z

lemma full_card (z : Word T) : #(full z) = 30 := by
  have : full z = (univ : Finset Cls).image fun c => (z, c) := by
    ext ⟨w, c⟩; simp [full, eq_comm]
  rw [this, card_image_of_injective _ fun c c' h => (Prod.mk.inj h).2]; simp

lemma vs_full (x : Fin L.K × Word T) : vs cell x.1 (full x.2) = lvl cell x := by
  ext v
  simp only [vs, lvl, Layout.cellsAt, full, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨w, h, e⟩; rw [← e, h]
  · intro h; exact ⟨(cell v).2, congrArg Prod.snd h, by rw [← congrArg Prod.fst h]⟩

/-- The number of vertices, if there is no short level at the stage. -/
lemma vs_card (H : Placed (L.plan sd) pt ν cell copies) {s : Fin L.K} (hs : ∀ x ∈ L.Sh, x.1 ≠ s) (Q : Finset (Word T × Cls)) : #(vs cell s Q) = #Q * L.u := by
  classical
  unfold vs
  have mt : ∀ v ∈ univ.filter (fun v => cell v ∈ L.cellsAt s Q), cell v ∈ L.cellsAt s Q := fun v hv => (mem_filter.1 hv).2
  rw [card_eq_sum_card_fiberwise mt]
  have : ∀ c ∈ L.cellsAt s Q, #((univ.filter fun v => cell v ∈ L.cellsAt s Q).filter fun v => cell v = c) = L.u := by
    intro c hc
    have e1 : (univ.filter fun v => cell v ∈ L.cellsAt s Q).filter (fun v => cell v = c) = univ.filter fun v => cell v = c := by
      ext v; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
    rw [e1]
    refine (H.count c).trans ?_
    change L.quota c = L.u
    unfold Layout.quota
    rw [if_neg, Nat.sub_zero]
    rintro ⟨h, -⟩
    obtain ⟨w, -, rfl⟩ := mem_image.1 hc
    exact hs _ h rfl
  rw [sum_congr rfl this, sum_const, Layout.cellsAt_card, smul_eq_mul]

/-- The places of `P` on the rows and of `P'` on the columns. -/
abbrev rc (I J P P' : Finset V) : Finset (I ⊕ J) := active I J (fun v => v) P P'

lemma rows_card {P P' : Finset V} (hP : P ⊆ I) : Fintype.card (Rows (rc I J P P')) = #P := by
  rw [← Fintype.card_coe P]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1, by have := x.2; rw [mem_active] at this; exact this⟩
      invFun := fun v => ⟨⟨v, hP v.2⟩, by rw [mem_active]; exact v.2⟩
      left_inv := fun x => rfl
      right_inv := fun v => rfl }

lemma cols_card {P P' : Finset V} (hP : P' ⊆ J) : Fintype.card (Cols (rc I J P P')) = #P' := by
  rw [← Fintype.card_coe P']
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1, by have := x.2; rw [mem_active] at this; exact this⟩
      invFun := fun v => ⟨⟨v, hP v.2⟩, by rw [mem_active]; exact v.2⟩
      left_inv := fun x => rfl
      right_inv := fun v => rfl }

/-- Sets which differ by few vertices are near. -/
lemma near_rc {s s' : Fin L.K} {Q Q' : Finset (Word T × Cls)} {P P' : Finset V} {r : ℝ} (j : ℕ)
    (h : (#(symmDiff P (vs cell s Q)) + #(symmDiff P' (vs cell s' Q')) : ℝ) ≤ r) :
    Mask.Near (blk G d I J) j r (rc I J P P') (active I J cell (L.cellsAt s Q) (L.cellsAt s' Q')) := by
  classical
  intro z
  refine le_trans ?_ h
  have sub : (univ.filter fun y => y ∈ ball (blk G d I J) j z ∧ ¬(y ∈ rc I J P P' ↔ y ∈ active I J cell (L.cellsAt s Q) (L.cellsAt s' Q'))) ⊆
      (univ.filter fun x : I => (x : V) ∈ symmDiff P (vs cell s Q)).image Sum.inl ∪ (univ.filter fun y : J => (y : V) ∈ symmDiff P' (vs cell s' Q')).image Sum.inr := by
    intro y hy
    have h2 := (mem_filter.1 hy).2.2
    rw [mem_active, mem_active] at h2
    rcases y with x | y
    · refine mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩))
      simp only [Sum.elim_inl] at h2
      simp only [mem_symmDiff, vs, mem_filter, mem_univ, true_and]; tauto
    · refine mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩))
      simp only [Sum.elim_inr] at h2
      simp only [mem_symmDiff, vs, mem_filter, mem_univ, true_and]; tauto
  have c1 : #((univ.filter fun x : I => (x : V) ∈ symmDiff P (vs cell s Q)).image (Sum.inl : I → I ⊕ J)) ≤ #(symmDiff P (vs cell s Q)) :=
    card_image_le.trans (card_le_card_of_injOn (fun x => (x : V)) (fun x hx => (mem_filter.1 hx).2) fun x _ y _ h => Subtype.ext h)
  have c2 : #((univ.filter fun x : J => (x : V) ∈ symmDiff P' (vs cell s' Q')).image (Sum.inr : J → I ⊕ J)) ≤ #(symmDiff P' (vs cell s' Q')) :=
    card_image_le.trans (card_le_card_of_injOn (fun x => (x : V)) (fun x hx => (mem_filter.1 hx).2) fun x _ y _ h => Subtype.ext h)
  have c3 := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add c1 c2))
  refine le_trans (le_of_eq ?_) (Nat.cast_le (α := ℝ).2 c3 |>.trans (le_of_eq (by push_cast; rfl)))
  congr!

/-- **The sector between two sets of vertices** `P, P'` of the same size, near two unions of (word, class) at the stages `s, s'`: all the conclusions of
the restriction theorem, and a sector on the active places, whose entries are close to those of the walk divided by the density. -/
theorem LevelPlaced.sector (H : LevelPlaced L sd i₀ j₀ pt ν a β D F Cₑ nn n d M G I J cell copies) {s s' : Fin L.K} (hs : sd s = i₀) (hs' : sd s' = j₀)
    {Q Q' : Finset (Word T × Cls)} (hQ : #Q = #Q') (hQ0 : Q.Nonempty) {P P' : Finset V} (hP : P ⊆ I) (hP' : P' ⊆ J) (hPP : #P = #P')
    (h : (#(symmDiff P (vs cell s Q)) + #(symmDiff P' (vs cell s' Q')) : ℝ) ≤ (n : ℝ) ^ (a / 10) / 2) :
    Restricted a β D F nn n (blk G d I J) (#Q * (L.u / M)) (L.u / M) (rc I J P P') ∧ ∃ Z : I → J → ℝ,
      (∀ x y, |Z x y - cut (blk G d I J) (rc I J P P') x y / (#Q * (L.u / M))| ≤ (n : ℝ) ^ (-a / 10) * (cut (blk G d I J) (rc I J P P') x y / (#Q * (L.u / M)))) ∧
        IsSector (a / 2) (β + a / 100) D (F + 1) nn n fun (x : Rows (rc I J P P')) (y : Cols (rc I J P P')) => Z x y := by
  have R := H.restrict s s' Q Q' hs hs' hQ hQ0 _ (near_rc (G := G) (d := d) (radius a β D) h)
  exact ⟨R, R.sector (by rw [rows_card hP, cols_card hP', hPP])⟩

/-! ## Virtual places -/

/-- **Virtual places**: the short level `x` is completed by `t` vertices of the level `al x`. -/
structure Virtual (cell : V → L.Cell) (al : Fin L.K × Word T → Fin L.K × Word T) (vt : Fin L.K × Word T → Finset V) : Prop where
  none : ∀ x ∉ L.Sh, vt x = ∅
  card : ∀ x ∈ L.Sh, #(vt x) = L.t
  sub : ∀ x ∈ L.Sh, vt x ⊆ lvl cell (al x)

/-- The levels `al x` are different from each other and from the short ones, and lie in the same part. -/
structure Choice (L : Layout T) (sd : ℕ → σ) (al : Fin L.K × Word T → Fin L.K × Word T) : Prop where
  inj : ∀ x ∈ L.Sh, ∀ y ∈ L.Sh, al x = al y → x = y
  ne : ∀ x ∈ L.Sh, al x ∉ L.Sh
  side : ∀ x ∈ L.Sh, sd (al x).1 = sd x.1

theorem exists_virtual (H : Placed (L.plan sd) pt ν cell copies) (al : Fin L.K × Word T → Fin L.K × Word T) : ∃ vt, Virtual cell al vt := by
  classical
  have key : ∀ x, ∃ W : Finset V, W ⊆ lvl cell (al x) ∧ #W = L.t := fun x => exists_subset_card_eq (by
    have h1 := lvl_card H (al x)
    have h2 := L.t_le
    split_ifs at h1 <;> omega)
  choose W h1 h2 using key
  exact ⟨fun x => if x ∈ L.Sh then W x else ∅, fun x hx => if_neg hx, fun x hx => by rw [if_pos hx]; exact h2 x, fun x hx => by rw [if_pos hx]; exact h1 x⟩

/-- The completed level. -/
def ext (cell : V → L.Cell) (vt : Fin L.K × Word T → Finset V) (x : Fin L.K × Word T) : Finset V := lvl cell x ∪ vt x

variable {al : Fin L.K × Word T → Fin L.K × Word T} {vt : Fin L.K × Word T → Finset V}

lemma mem_lvl {x : Fin L.K × Word T} {v : V} : v ∈ lvl cell x ↔ ((cell v).1, (cell v).2.1) = x := by simp [lvl]

lemma Virtual.mem_ext (hv : Virtual cell al vt) {x : Fin L.K × Word T} {v : V} (h : v ∈ ext cell vt x) : v ∈ lvl cell x ∨ (x ∈ L.Sh ∧ v ∈ lvl cell (al x)) := by
  rcases mem_union.1 h with h | h
  · exact .inl h
  · by_cases hx : x ∈ L.Sh
    · exact .inr ⟨hx, hv.sub x hx h⟩
    · rw [hv.none x hx] at h; exact absurd h (notMem_empty _)

/-- All completed levels have `30 u` vertices. -/
theorem ext_card (H : Placed (L.plan sd) pt ν cell copies) (hv : Virtual cell al vt) (hal : Choice L sd al) (x : Fin L.K × Word T) : #(ext cell vt x) = 30 * L.u := by
  classical
  rw [← lvl_card H x]
  unfold ext
  by_cases hx : x ∈ L.Sh
  · rw [if_pos hx, card_union_of_disjoint, hv.card x hx]
    refine disjoint_left.2 fun v h1 h2 => hal.ne x hx ?_
    rw [← mem_lvl.1 (hv.sub x hx h2), mem_lvl.1 h1]; exact hx
  · rw [if_neg hx, hv.none x hx, union_empty, add_zero]

/-- A completed level lies in one part. -/
lemma ext_side (H : Placed (L.plan sd) pt ν cell copies) (hv : Virtual cell al vt) (hal : Choice L sd al) {x : Fin L.K × Word T} {v : V} (h : v ∈ ext cell vt x) :
    pt v = sd x.1 := by
  rw [← H.side v]
  change sd (cell v).1 = _
  rcases hv.mem_ext h with h | ⟨hx, h⟩
  · rw [← mem_lvl.1 h]
  · rw [← hal.side x hx, ← mem_lvl.1 h]

/-- Two completed levels are disjoint, unless one of them has borrowed from the other. So the rows and the columns of a restriction are different vertices. -/
lemma ext_disjoint (hv : Virtual cell al vt) (hal : Choice L sd al) {x y : Fin L.K × Word T} (hxy : x ≠ y) (h1 : x ∈ L.Sh → al x ≠ y) (h2 : y ∈ L.Sh → al y ≠ x) :
    Disjoint (ext cell vt x) (ext cell vt y) := by
  refine disjoint_left.2 fun v hx hy => ?_
  rcases hv.mem_ext hx with a | ⟨a', a⟩ <;> rcases hv.mem_ext hy with b | ⟨b', b⟩ <;> rw [mem_lvl] at a b
  · exact hxy (a.symm.trans b)
  · exact h2 b' (b.symm.trans a)
  · exact h1 a' (a.symm.trans b)
  · exact hxy (hal.inj x a' y b' (a.symm.trans b))

open Classical in
/-- **A vertex is in at most two completed levels.** -/
theorem ext_mult (hv : Virtual cell al vt) (hal : Choice L sd al) (v : V) : #(univ.filter fun x => v ∈ ext cell vt x) ≤ 2 := by
  set x₀ : Fin L.K × Word T := ((cell v).1, (cell v).2.1) with hx₀
  have sub : (univ.filter fun x => v ∈ ext cell vt x) ⊆ insert x₀ (L.Sh.filter fun x => al x = x₀) := by
    intro x hx
    rcases hv.mem_ext (mem_filter.1 hx).2 with h | ⟨h', h⟩ <;> rw [mem_lvl] at h
    · exact mem_insert.2 (.inl h.symm)
    · exact mem_insert_of_mem (mem_filter.2 ⟨h', h.symm⟩)
  have one : #(L.Sh.filter fun x => al x = x₀) ≤ 1 := card_le_one.2 fun x hx y hy =>
    hal.inj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))

open Classical in
/-- **The exclusion classes**: a physical edge `v w` joins at most four ordered pairs of completed levels with `v` on the row and `w` on the column; so at most
eight ordered pairs if both directions are counted. -/
theorem edge_mult (hv : Virtual cell al vt) (hal : Choice L sd al) (v w : V) :
    #(univ.filter fun z : (Fin L.K × Word T) × (Fin L.K × Word T) => v ∈ ext cell vt z.1 ∧ w ∈ ext cell vt z.2) ≤ 4 ∧
      #(univ.filter fun z : (Fin L.K × Word T) × (Fin L.K × Word T) => (v ∈ ext cell vt z.1 ∧ w ∈ ext cell vt z.2) ∨ (w ∈ ext cell vt z.1 ∧ v ∈ ext cell vt z.2)) ≤ 8 := by
  have one : ∀ v w : V, #(univ.filter fun z : (Fin L.K × Word T) × (Fin L.K × Word T) => v ∈ ext cell vt z.1 ∧ w ∈ ext cell vt z.2) ≤ 4 := by
    intro v w
    have : (univ.filter fun z : (Fin L.K × Word T) × (Fin L.K × Word T) => v ∈ ext cell vt z.1 ∧ w ∈ ext cell vt z.2) =
        (univ.filter fun x => v ∈ ext cell vt x) ×ˢ (univ.filter fun x => w ∈ ext cell vt x) := by
      ext z; simp [mem_product]
    rw [this, card_product]
    exact Nat.mul_le_mul (ext_mult hv hal v) (ext_mult hv hal w)
  refine ⟨one v w, ?_⟩
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add (one v w) (one w v))

/-- **The sector between two completed levels**, at any two stages of suitable sides: consecutive stages, or the pair `X, Z`. -/
theorem LevelPlaced.level_sector (H : LevelPlaced L sd i₀ j₀ pt ν a β D F Cₑ nn n d M G I J cell copies) (hI : ∀ v, v ∈ I ↔ pt v = i₀) (hJ : ∀ v, v ∈ J ↔ pt v = j₀)
    (hv : Virtual cell al vt) (hal : Choice L sd al) (ht : (2 * L.t : ℝ) ≤ (n : ℝ) ^ (a / 10) / 2) (x y : Fin L.K × Word T) (hx : sd x.1 = i₀) (hy : sd y.1 = j₀) :
    Restricted a β D F nn n (blk G d I J) (30 * (L.u / M)) (L.u / M) (rc I J (ext cell vt x) (ext cell vt y)) ∧ ∃ Z : I → J → ℝ,
      (∀ v w, |Z v w - cut (blk G d I J) (rc I J (ext cell vt x) (ext cell vt y)) v w / (30 * (L.u / M))| ≤
        (n : ℝ) ^ (-a / 10) * (cut (blk G d I J) (rc I J (ext cell vt x) (ext cell vt y)) v w / (30 * (L.u / M)))) ∧
        IsSector (a / 2) (β + a / 100) D (F + 1) nn n fun (v : Rows (rc I J (ext cell vt x) (ext cell vt y))) (w : Cols (rc I J (ext cell vt x) (ext cell vt y))) => Z v w := by
  classical
  have diff : ∀ x : Fin L.K × Word T, #(symmDiff (ext cell vt x) (vs cell x.1 (full x.2))) ≤ L.t := by
    intro x
    rw [vs_full]
    refine (card_le_card (t := vt x) fun v hv' => ?_).trans ?_
    · rcases mem_symmDiff.1 hv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (mem_union.1 h1).resolve_left h2
      · exact absurd (mem_union_left _ h1) h2
    · by_cases hx : x ∈ L.Sh
      · rw [hv.card x hx]
      · rw [hv.none x hx]; simp
  have key := H.sector (Q := full x.2) (Q' := full y.2) hx hy (by rw [full_card, full_card]) (card_pos.1 (by rw [full_card]; norm_num))
    (P := ext cell vt x) (P' := ext cell vt y) (fun v h => (hI v).2 ((ext_side H.placed hv hal h).trans hx)) (fun v h => (hJ v).2 ((ext_side H.placed hv hal h).trans hy))
    (by rw [ext_card H.placed hv hal, ext_card H.placed hv hal]) (le_trans (by
      have h1 : (#(symmDiff (ext cell vt x) (vs cell x.1 (full x.2))) : ℝ) ≤ L.t := by exact_mod_cast diff x
      have h2 : (#(symmDiff (ext cell vt y) (vs cell y.1 (full y.2))) : ℝ) ≤ L.t := by exact_mod_cast diff y
      linarith) ht)
  have e30 : ((#(full x.2) : ℕ) : ℝ) = 30 := by rw [full_card]; norm_num
  rw [e30] at key
  exact key

/-- The sector between two unions of (word, class) at two stages without short level, e.g. in a window. -/
theorem LevelPlaced.class_sector (H : LevelPlaced L sd i₀ j₀ pt ν a β D F Cₑ nn n d M G I J cell copies) (hI : ∀ v, v ∈ I ↔ pt v = i₀) (hJ : ∀ v, v ∈ J ↔ pt v = j₀)
    {s s' : Fin L.K} (hs : sd s = i₀) (hs' : sd s' = j₀) (h1 : ∀ x ∈ L.Sh, x.1 ≠ s) (h2 : ∀ x ∈ L.Sh, x.1 ≠ s') {Q Q' : Finset (Word T × Cls)} (hQ : #Q = #Q') (hQ0 : Q.Nonempty) :
    Restricted a β D F nn n (blk G d I J) (#Q * (L.u / M)) (L.u / M) (rc I J (vs cell s Q) (vs cell s' Q')) ∧ ∃ Z : I → J → ℝ,
      (∀ x y, |Z x y - cut (blk G d I J) (rc I J (vs cell s Q) (vs cell s' Q')) x y / (#Q * (L.u / M))| ≤
        (n : ℝ) ^ (-a / 10) * (cut (blk G d I J) (rc I J (vs cell s Q) (vs cell s' Q')) x y / (#Q * (L.u / M)))) ∧
        IsSector (a / 2) (β + a / 100) D (F + 1) nn n fun (x : Rows (rc I J (vs cell s Q) (vs cell s' Q'))) (y : Cols (rc I J (vs cell s Q) (vs cell s' Q'))) => Z x y := by
  have sub : ∀ (s : Fin L.K) (Q : Finset (Word T × Cls)), ∀ v ∈ vs cell s Q, pt v = sd s := fun s Q v hv => by
    obtain ⟨w, -, h⟩ := mem_image.1 (mem_filter.1 hv).2
    rw [← H.placed.side v]
    change sd (cell v).1 = _
    rw [← h]
  refine H.sector hs hs' hQ hQ0 (fun v h => (hI v).2 ((sub s Q v h).trans hs)) (fun v h => (hJ v).2 ((sub s' Q' v h).trans hs')) (by rw [vs_card H.placed h1, vs_card H.placed h2, hQ]) ?_
  simp only [symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero, add_zero]
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_two

end

end Decomp.Place
