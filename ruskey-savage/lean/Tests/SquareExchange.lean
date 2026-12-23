module

public import RuskeySavage.Merging.OneCycle
public import RuskeySavage.Paths.OneRegion
public import RuskeySavage.Merging.ClosingTheCycle
public import RuskeySavage.Statements.CircuitsAndSquares

@[expose] public section

/-!
# Non-vacuity checks: candidate squares and exchange

* `IsCand.parity`: the exits of `s₁, s₂` have opposite parities, and so do the entries of `t₁, t₂`.
* `LevelData.exists_cand_source`, `LevelData.exists_cand_target`: the levels theorem (iii) gives, for every piece, a
  candidate square of which it is a source, and one of which it is a target.
* `Q3.exchange`: in `Q_3`, a perfect matching `M`, two cycles of pieces, a square, a single cycle after the
  exchange, and a Hamiltonian cycle that contains `M`.
* `Q3.retained`: the hypotheses of `Retained` are realized with a main square.
* `LevelData.landmark`: without landmark, the weight of the levels theorem forms a system of levels with landmarks.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

section General

variable {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
  {Lk : Finset (Sym2 (Place n))} {ι : Type} {inn out : ι → Place n} {k : ℕ} {lev : ι → ZMod k}

/-- A link joins two different places of different pieces. -/
lemma PieceSystem.link_ne (hS : PieceSystem M o P Lk inn out) {p q : Place n} (h : s(p, q) ∈ Lk) :
    p ≠ q := fun h' => by
  have := hS.sgn_of_link h
  rw [h'] at this
  have h0 : sgn q.1 ≠ 0 := by unfold sgn; split_ifs <;> norm_num
  exact h0 (by linarith)

/-- **Check**: in a candidate square, the parities required by the two-target lemma are automatic. -/
theorem IsCand.parity [DecidableEq ι] (hS : PieceSystem M o P Lk inn out) {q : SkelSquare ι}
    (hq : IsCand Lk inn out lev q) :
    (ptype o (out q.s₁)).2 ≠ (ptype o (out q.s₂)).2 ∧
      (ptype o (inn q.t₁)).2 ≠ (ptype o (inn q.t₂)).2 := by
  have key : ∀ p q : Place n, sgn p.1 = -sgn q.1 → (ptype o p).2 ≠ (ptype o q).2 := by
    intro p q h h'
    simp only [ptype, decide_eq_decide] at h'
    unfold sgn at h
    by_cases h1 : IsEvenV p.1 <;> by_cases h2 : IsEvenV q.1 <;> simp [h1, h2] at h h' <;> norm_num at h
  exact ⟨key _ _ (hS.sgn_of_link hq.outs), key _ _ (hS.sgn_of_link hq.inns)⟩

variable [Fintype ι] {a B C : ℝ} {W : Sym2 (Place n) → ℝ} {l : ℕ}

/-- **Check**: every piece is a source of a candidate square. This is the levels theorem (iii) with the roles "entry,
level `i+1`", "exit, level `i`", "entry, level `i+1`". -/
theorem LevelData.exists_cand_source [DecidableEq ι] (hk : 2 ≤ k)
    (hD : LevelData a B C k M o P Lk inn out lev W l) (u : ι) :
    ∃ q : SkelSquare ι, IsCand Lk inn out lev q ∧ q.s₁ = u := by
  have hS := hD.pieces
  obtain ⟨q₁, q₂, q₃, ⟨h1, h2, h3, h4, -, -, h5, h6⟩, ⟨t₁, hl1, rfl⟩, ⟨s₂, hl2, rfl⟩, t₂, hl3, rfl⟩ :=
    hD.squares (out u) (hS.active_out u) (false, lev u + 1) (true, lev u) (false, lev u + 1)
  simp only [Bool.false_eq_true, if_false, if_true] at *
  have : Fact (1 < k) := ⟨by omega⟩
  have hlev : lev u + 1 ≠ lev u := fun h => one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
  have e1 : u ≠ s₂ := fun h => hS.link_ne h2 (by rw [h])
  have e2 : t₁ ≠ t₂ := fun h => hS.link_ne h3 (by rw [h])
  have e3 : ∀ s t, lev s = lev u → lev t = lev u + 1 → s ≠ t := fun s t hs ht h =>
    hlev (by rw [← ht, ← h, hs])
  refine ⟨⟨u, t₁, s₂, t₂⟩, ⟨?_, hl2, hl1, hl3, h1, h4, h2, h3⟩, rfl⟩
  unfold SkelSquare.pieces
  have n1 := e3 u t₁ rfl hl1
  have n2 := e3 u t₂ rfl hl3
  have n3 := e3 s₂ t₁ hl2 hl1
  have n4 := e3 s₂ t₂ hl2 hl3
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp [n1, n2, n3.symm, n4, e1, e2]

/-- **Check**: every piece is a target of a candidate square. -/
theorem LevelData.exists_cand_target [DecidableEq ι] (hk : 2 ≤ k)
    (hD : LevelData a B C k M o P Lk inn out lev W l) (v : ι) :
    ∃ q : SkelSquare ι, IsCand Lk inn out lev q ∧ q.t₁ = v := by
  have hS := hD.pieces
  obtain ⟨q₁, q₂, q₃, ⟨h1, h2, h3, h4, -, -, h5, h6⟩, ⟨s₁, hl1, rfl⟩, ⟨t₂, hl2, rfl⟩, s₂, hl3, rfl⟩ :=
    hD.squares (inn v) (hS.active_inn v) (true, lev v - 1) (false, lev v) (true, lev v - 1)
  simp only [Bool.false_eq_true, if_false, if_true] at *
  have : Fact (1 < k) := ⟨by omega⟩
  have hlev : lev v - 1 ≠ lev v := fun h => by simp at h
  have e1 : v ≠ t₂ := fun h => hS.link_ne h2 (by rw [h])
  have e2 : s₁ ≠ s₂ := fun h => hS.link_ne h3 (by rw [h])
  have e3 : ∀ s t, lev s = lev v - 1 → lev t = lev v → s ≠ t := fun s t hs ht h =>
    hlev (hs.symm.trans ((congrArg lev h).trans ht))
  refine ⟨⟨s₁, v, s₂, t₂⟩, ⟨?_, hl3.trans hl1.symm, by simp [hl1], by simp [hl1, hl2],
    by rw [Sym2.eq_swap]; exact h1, by rw [Sym2.eq_swap]; exact h4, h3, h2⟩, rfl⟩
  unfold SkelSquare.pieces
  have n1 := e3 s₁ v hl1 rfl
  have n2 := e3 s₁ t₂ hl1 hl2
  have n3 := e3 s₂ v hl3 rfl
  have n4 := e3 s₂ t₂ hl3 hl2
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp [n1, n2, n3.symm, n4, e1, e2]

/-- **Check**: without any landmark, the levels theorem gives a system of levels, as soon
as `2 ≤ N n^{-2C}`. -/
theorem LevelData.landmark (hn : 2 ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-C) * (n : ℝ) ^ (-C))
    (hD : LevelData a B C k M o P Lk inn out lev W l) :
    LandmarkData a B k M o P Lk inn out lev (∅ : Finset (ι × ι)) W := by
  classical
  have hE : ∀ x : ι, ¬ ExitSet (∅ : Finset (ι × ι)) x := fun x ⟨y, hy⟩ => absurd hy (notMem_empty _)
  have hZ : ∀ x : ι, ¬ EntrySet (∅ : Finset (ι × ι)) x := fun x ⟨y, hy⟩ => absurd hy (notMem_empty _)
  refine
    { pieces := hD.pieces, R_fun := fun _ _ _ h => absurd h (notMem_empty _),
      R_inj := fun _ _ _ h => absurd h (notMem_empty _),
      R_link := fun _ _ h => absurd h (notMem_empty _), nonneg := hD.nonneg, supp := hD.supp,
      row := fun x => by rw [if_neg (hE x)]; exact hD.deg_one _ (hD.pieces.active_out x),
      col := fun y => by rw [if_neg (hZ y)]; exact hD.deg_one _ (hD.pieces.active_inn y),
      max_le := hD.max_le, gap := hD.gap, two_rows := fun i t ht => ?_ }
  have h1 := hD.count_type i (!t.2) false t.1 (fun h => ⟨rfl, ht h⟩)
  have h2 : (2 : ℝ) ≤ (l : ℝ) * (n : ℝ) ^ (-C) :=
    hn.trans (mul_le_mul_of_nonneg_right hD.l_low (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have h3 := h2.trans h1
  have h4 : 2 ≤ (univ.filter fun x => lev x = i ∧ ptype o (inn x) = (false, !t.2) ∧
      ptype o (out x) = (t.1, !!t.2)).card := by exact_mod_cast h3
  refine h4.trans (card_le_card fun x hx => ?_)
  obtain ⟨-, hx1, -, hx3⟩ := mem_filter.1 hx
  refine mem_filter.2 ⟨mem_univ _, hx1, ?_, hE x⟩
  rw [hx3, Bool.not_not]

end General

/-! ## The example in `Q_3` -/

namespace Q3

/-- Piece of index `c`: the prescription `{0c, 1c}` of direction `0`. -/
abbrev Pc := Bool × Bool

/-- Position `(e, c)`. -/
def at3 (e : Bool) (c : Pc) : V 3 := ![e, c.1, c.2]

/-- The perfect matching of direction `0`. -/
def M3 : Finset (Sym2 (V 3)) := univ.image fun v => s(v, fl 0 v)

/-- Exit of the piece `c`. -/
def out3 (c : Pc) : Place 3 := (at3 c.2 c, false)

/-- Entry of the piece `c`. -/
def inn3 (c : Pc) : Place 3 := (at3 (!c.2) c, false)

/-- All the links: free edges, between first copies. -/
def Lk3 : Finset (Sym2 (Place 3)) :=
  univ.image (fun v : V 3 => s((v, false), (fl 1 v, false))) ∪
    univ.image fun v : V 3 => s((v, false), (fl 2 v, false))

/-- The two initial cycles: `c ↦ (c.1, !c.2)`. -/
def h3 : Equiv.Perm Pc := ⟨fun c => (c.1, !c.2), fun c => (c.1, !c.2), fun c => by simp, fun c => by simp⟩

/-- The square: sources `00` and `10`, targets `01` and `11`. -/
def sq3 : SkelSquare Pc := ⟨(false, false), (false, true), (true, false), (true, true)⟩

/-- Levels of the four pieces, in `ZMod k`. -/
def lev3 (k : ℕ) (c : Pc) : ZMod k := if c.2 then 1 else 0

lemma mem_M3 {v : V 3} {i : Fin 3} : s(v, fl i v) ∈ M3 ↔ i = 0 := by
  constructor
  · intro h
    obtain ⟨w, -, hw⟩ := mem_image.1 h
    exact (isDir_mk_iff (s := 0)).1 ⟨w, hw.symm⟩ |>.symm
  · rintro rfl; exact mem_image_of_mem _ (mem_univ v)

lemma perfect3 : IsPerfectMatchingOf (Q 3) M3 := by
  have hdeg : ∀ v, deg M3 v = 1 := by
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

lemma active3 (p : Place 3) : Active M3 p ↔ p.2 = false := by
  obtain ⟨v, c⟩ := p
  cases c <;> simp [Active, perfect3.2 v]

lemma lk3_mk (v : V 3) {i : Fin 3} (hi : i ≠ 0) : s((v, false), (fl i v, false)) ∈ Lk3 := by
  have : i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ v))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ v))

/-- The pieces of `M3` form a system of pieces, with all the free links. -/
theorem pieces3 : PieceSystem M3 none M3 Lk3 inn3 out3 := by
  classical
  have hblock : ∀ u v, Reach M3 u v → v = u ∨ s(u, v) ∈ M3 := fun u v h =>
    block_marked (F := ∅) perfect3.1.2
      (by unfold marked; simp [deg]) (by rwa [union_empty])
  have hpos : ∀ v : V 3, v = at3 (v 0) (v 1, v 2) := fun v => by
    funext i; fin_cases i <;> rfl
  refine
    { sub := Subset.refl _, le := subset_union_left,
      forest := ⟨fun e he => not_isDiag_of_edge (perfect3.1.1 e he),
        fun v => by rw [perfect3.2 v]; norm_num, deg_le_one_isAcyc perfect3.1.2⟩,
      inn_inj := by decide, out_inj := by decide, inn_ne_out := by decide,
      active := fun p => ?_, same := fun x => ?_, link := fun p q h => ?_ }
  · rw [active3]
    constructor
    · obtain ⟨v, c⟩ := p
      rintro rfl
      by_cases hv : v 0 = v 2
      · right
        exact ⟨(v 1, v 2), Prod.ext (by rw [hpos v]; simp [out3, at3, hv]) rfl⟩
      · left
        have : (!(v 2)) = v 0 := by revert hv; cases v 0 <;> cases v 2 <;> simp
        exact ⟨(v 1, v 2), Prod.ext (by rw [hpos v]; simp [inn3, at3, this]) rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> rfl
  · refine ⟨(active3 _).2 rfl, (active3 _).2 rfl, by revert x; decide, ?_⟩
    have : (out3 x).1 = fl 0 (inn3 x).1 := by revert x; decide
    rw [this]
    exact Components.reach_of_pair_mem (mem_M3.2 rfl)
  · -- a link is `{v, v^i}`, `i ≠ 0`
    have hv : ∃ (v : V 3) (i : Fin 3), i ≠ 0 ∧ s(p, q) = s((v, false), (fl i v, false)) := by
      rcases mem_union.1 h with h | h <;> obtain ⟨v, -, hv⟩ := mem_image.1 h
      · exact ⟨v, 1, by decide, hv.symm⟩
      · exact ⟨v, 2, by decide, hv.symm⟩
    obtain ⟨v, i, hi, hv⟩ := hv
    have hfree : s(v, fl i v) ∈ freeE M3 :=
      mem_freeE.2 ⟨edge_flip_mem i v, fun h' => hi (mem_M3.1 h')⟩
    have hnr : ¬ Reach M3 v (fl i v) := fun hr => by
      rcases hblock _ _ hr with h' | h'
      · exact not_isDiag_of_edge (mem_freeE.1 hfree).1 (Sym2.mk_isDiag_iff.2 h'.symm)
      · exact (mem_freeE.1 hfree).2 h'
    have hhor : s(v, fl i v) ∈ freeHor M3 none := mem_freeHor_mk.2 ⟨hfree, by simp⟩
    rcases Sym2.eq_iff.1 hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(active3 _).2 rfl, (active3 _).2 rfl, hhor, fun h' => hnr h'.2.2.2⟩
    · exact ⟨(active3 _).2 rfl, (active3 _).2 rfl, by rw [Sym2.eq_swap]; exact hhor,
        fun h' => hnr h'.2.2.2.symm'⟩

/-- The square is a candidate square, for any number `k ≥ 2` of levels. -/
theorem cand3 (k : ℕ) : IsCand Lk3 inn3 out3 (lev3 k) sq3 where
  four := by decide
  lev_s := by simp [lev3, sq3]
  lev_t₁ := by simp [lev3, sq3]
  lev_t₂ := by simp [lev3, sq3]
  side₁ := by decide
  side₂ := by decide
  outs := by decide
  inns := by decide

/-- **Check**: `Retained` is realizable with a main square (`Mn` nonempty). -/
theorem retained (k H : ℕ) :
    Retained Lk3 inn3 out3 (lev3 k) univ H ∅ ∅ {(false, false)} (fun _ => sq3) (fun _ => sq3)
      (fun _ => sq3) where
  candA := fun u hu => absurd hu (notMem_empty u)
  candZ := fun u hu => absurd hu (notMem_empty u)
  candM := fun u hu => by
    rw [mem_singleton.1 hu]
    exact ⟨cand3 k, rfl, rfl, subset_univ _⟩
  far := by
    rintro q q' ⟨u, ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨-, rfl⟩⟩ ⟨u', ⟨hu', -⟩ | ⟨hu', -⟩ | ⟨-, rfl⟩⟩ hne
    all_goals first | exact absurd hu (notMem_empty u) | exact absurd hu' (notMem_empty u')
                    | exact absurd rfl hne
  injA := fun u hu => absurd hu (notMem_empty u)
  injM := fun u _ => ⟨fun v hv => absurd hv (notMem_empty v), fun v hv => absurd hv (notMem_empty v)⟩

/-- The links after the exchange. -/
def g3 : Pc × Bool → Pc × Bool := exch (mateOf h3) (sq3.t₁, false) (sq3.s₂, true)

/-- **Check of the exchange.** In `Q_3`, with `M` the perfect matching of direction `0`: before the exchange
there are several cycles, all of whose links are allowed; after the exchange on the square `sq3` there is only
one, all of whose links are allowed; it gives a Hamiltonian cycle of `Q_3` that contains `M`. The exchange
replaces `s₁t₁, s₂t₂` by `s₁s₂, t₁t₂`. -/
theorem exchange :
    (¬ OneCyc twin (mateOf h3) ∧ ∀ e, s(plc inn3 out3 e, plc inn3 out3 (mateOf h3 e)) ∈ Lk3) ∧
    (g3 (sq3.s₁, true) = (sq3.s₂, true) ∧ g3 (sq3.t₁, false) = (sq3.t₂, false)) ∧
    (IsMate g3 ∧ OneCyc twin g3 ∧ ∀ e, s(plc inn3 out3 e, plc inn3 out3 (g3 e)) ∈ Lk3) ∧
    ExtendsToHC (Q 3) M3 := by
  have hm := mateOf_mate h3
  -- the first coordinate is constant on the initial cycles
  have hinv : ∀ e e', SameCyc twin (mateOf h3) e e' → e.1.1 = e'.1.1 := by
    intro e e' h
    induction h with
    | rel e e' h =>
      rcases h with rfl | rfl
      · rfl
      · revert e; decide
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hne : ¬ SameCyc twin (mateOf h3) (sq3.s₁, true) (sq3.s₂, true) := fun h =>
    absurd (hinv _ _ h) (by decide)
  obtain ⟨hj, hkeep⟩ := sameCyc_exch twin_mate hm (b₁ := (sq3.t₁, false)) (b₂ := (sq3.t₂, false))
    (by decide) (by decide) hne
  -- every end is in the cycle of `s₁` or in that of `s₂`
  have hall : ∀ e : Pc × Bool, SameCyc twin (mateOf h3) e ((e.1.1, false), true) := by
    rintro ⟨⟨c, d⟩, b⟩
    refine sameCyc_of_sameCycle ?_ _ _
    cases d with
    | false => exact Equiv.Perm.SameCycle.refl _ _
    | true => exact ⟨1, by rw [zpow_one]; rfl⟩
  have hone : OneCyc twin g3 := by
    have h1 : ∀ c : Bool, SameCyc twin g3 (sq3.s₁, true) ((c, false), true) := by
      intro c
      cases c with
      | false => exact Relation.EqvGen.refl _
      | true => exact hj
    intro e e'
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.trans _ _ _ (hkeep _ _ (hall e)) (Relation.EqvGen.symm _ _ (h1 e.1.1)))
      (Relation.EqvGen.trans _ _ _ (h1 e'.1.1) (Relation.EqvGen.symm _ _ (hkeep _ _ (hall e'))))
  have hmg : IsMate g3 := hm.exch _ _
  have hlg : ∀ e, s(plc inn3 out3 e, plc inn3 out3 (g3 e)) ∈ Lk3 := by decide
  exact ⟨⟨fun h => hne (h _ _), by decide⟩, ⟨by decide, by decide⟩, ⟨hmg, hone, hlg⟩,
    pieces3.extendsToHC perfect3.1 (by norm_num) hmg hone hlg⟩

end Q3

end Combined
