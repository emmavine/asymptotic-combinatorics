module

public import RuskeySavage.Merging.Squares.SectorWeights
public import RuskeySavage.Tools.RemovalStatement

@[expose] public section

/-!
# The free weights after the removal of the landmarks

`remaining`: given a system of levels and a set `R` of landmarks (links between consecutive levels, without
conflict) whose pieces are locally few, the removal proposition, applied in each sector, gives a weight `Ws` on the free
places: bistochastic, close to `W`, with the same support on the free places and almost the same gaps.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined Combined.Realize Filter Topology

variable {n : ℕ}

lemma ptype_link.freeHor_mem {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {e : Sym2 (V n)}
    (h : e ∈ freeHor M o) : e ∈ freeE M := by
  classical
  unfold freeHor at h
  exact (mem_filter.1 h).1

/-- Along a link the region is kept and the parity changes. -/
lemma ptype_link {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
    {Lk : Finset (Sym2 (Place n))} {ι : Type} {inn out : ι → Place n}
    (hS : PieceSystem M o P Lk inn out) {p q : Place n} (h : s(p, q) ∈ Lk) :
    ptype o q = ((ptype o p).1, !(ptype o p).2) := by
  have h1 := (hS.link _ _ h).2.2.1
  have hadj : (Q n).Adj p.1 q.1 := (mem_freeE.1 (ptype_link.freeHor_mem h1)).1
  obtain ⟨j, hj⟩ := adj_iff_flip.1 hadj
  have h2 : s(p.1, fl j p.1) ∈ freeHor M o := by
    rw [show fl j p.1 = q.1 from hj.symm]; exact h1
  have hj2 := (mem_freeHor_mk.1 h2).2
  refine Prod.ext ?_ ?_
  · show regBit o q.1 = regBit o p.1
    rw [hj]; exact regBit_fl hj2 _
  · show decide (IsEvenV q.1) = !decide (IsEvenV p.1)
    have h3 := CubeParity.even_of_adj hadj
    rw [decide_eq_decide.2 h3, decide_not]

section Level

variable {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
  {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι] {inn out : ι → Place n} {lev : ι → ZMod k}
  {W : Sym2 (Place n) → ℝ} {l : ℕ}

/-- The two forms of the places of a sector. -/
lemma sec_out (hD : LevelData a B C k M o P Lk inn out lev W l) {i : ZMod k} {t : Bool × Bool} {x : ι} :
    InSector o inn out lev i t (out x) ↔ lev x = i ∧ ptype o (out x) = t := by
  constructor
  · rintro (⟨y, h1, h2, h3⟩ | ⟨y, -, h2, -⟩)
    · rw [hD.pieces.out_inj h2]; exact ⟨h1, by rw [← h2]; exact h3⟩
    · exact absurd h2.symm (hD.pieces.inn_ne_out _ _)
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨x, h1, rfl, h2⟩

lemma sec_inn (hD : LevelData a B C k M o P Lk inn out lev W l) {i : ZMod k} {t : Bool × Bool} {y : ι} :
    InSector o inn out lev i t (inn y) ↔ lev y = i + 1 ∧ ptype o (inn y) = (t.1, !t.2) := by
  constructor
  · rintro (⟨x, -, h2, -⟩ | ⟨x, h1, h2, h3⟩)
    · exact absurd h2 (hD.pieces.inn_ne_out _ _)
    · rw [hD.pieces.inn_inj h2]; exact ⟨h1, by rw [← h2]; exact h3⟩
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨y, h1, rfl, h2⟩

/-- A link between consecutive levels has both its ends in the same sector. -/
lemma sec_link (hD : LevelData a B C k M o P Lk inn out lev W l) {i : ZMod k} {t : Bool × Bool} {x y : ι}
    (hl : s(out x, inn y) ∈ Lk) (hlev : lev y = lev x + 1) :
    InSector o inn out lev i t (out x) ↔ InSector o inn out lev i t (inn y) := by
  have h1 := ptype_link hD.pieces hl
  rw [sec_out hD, sec_inn hD, h1, hlev]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨h2, h3⟩
    refine ⟨add_right_cancel h2, ?_⟩
    have h4 := congrArg Prod.fst h3
    have h5 := congrArg Prod.snd h3
    simp only at h4 h5
    exact Prod.ext h4 (by revert h5; cases (ptype o (out x)).2 <;> cases t.2 <;> simp)

/-- The support of `W` stays inside the sectors. -/
lemma sec_supp (hD : LevelData a B C k M o P Lk inn out lev W l) {i : ZMod k} {t : Bool × Bool}
    {p q : Place n} (h : W s(p, q) ≠ 0) (hp : InSector o inn out lev i t p) :
    InSector o inn out lev i t q := by
  obtain ⟨hl, x, y, hlev, he⟩ := hD.supp p q h
  rw [he] at hl
  have h1 := sec_link hD (i := i) (t := t) hl hlev
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1.1 hp
  · exact h1.2 hp

/-- Every pair of nonzero weight is a link from an exit to an entry of the next level. -/
lemma supp_form (hD : LevelData a B C k M o P Lk inn out lev W l) {x : ι} {q : Place n}
    (h : W s(out x, q) ≠ 0) : ∃ y, q = inn y ∧ lev y = lev x + 1 ∧ s(out x, inn y) ∈ Lk := by
  obtain ⟨hl, x', y, hlev, he⟩ := hD.supp _ _ h
  rcases Sym2.eq_iff.1 he with ⟨h1, rfl⟩ | ⟨h1, -⟩
  · rw [hD.pieces.out_inj h1] at hl ⊢; exact ⟨y, rfl, hlev, hl⟩
  · exact absurd h1.symm (hD.pieces.inn_ne_out _ _)

lemma supp_form' (hD : LevelData a B C k M o P Lk inn out lev W l) {y : ι} {p : Place n}
    (h : W s(p, inn y) ≠ 0) : ∃ x, p = out x ∧ lev y = lev x + 1 ∧ s(out x, inn y) ∈ Lk := by
  obtain ⟨hl, x, y', hlev, he⟩ := hD.supp _ _ h
  rcases Sym2.eq_iff.1 he with ⟨rfl, h1⟩ | ⟨-, h1⟩
  · rw [hD.pieces.inn_inj h1] at hl ⊢; exact ⟨x, rfl, hlev, hl⟩
  · exact absurd h1 (hD.pieces.inn_ne_out _ _)

/-- Two pieces joined by the walk are adjacent or equal in the graph of the pieces. -/
lemma near_of_link (hS : PieceSystem M o P Lk inn out) {x y : ι} {p q : Place n}
    (hp : p = inn x ∨ p = out x) (hq : q = inn y ∨ q = out y) (h : (Q n).Adj p.1 q.1) :
    x = y ∨ (pieceGraph inn out).Adj x y := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · right
    obtain ⟨j, hj⟩ := adj_iff_flip.1 h
    refine ⟨hxy, p, q, hp, hq, ?_⟩
    rw [hj]
    exact (hammingDist_flip_le p.1 j)
where
  hammingDist_flip_le (v : V n) (j : Fin n) : hammingDist v (RuskeySavage.flip j v) ≤ 1 := by
    unfold hammingDist
    refine (card_le_card (t := {j}) fun i hi => ?_).trans (card_singleton j).le
    rw [mem_singleton]
    by_contra hne
    exact (mem_filter.1 hi).2 (flip_apply_ne hne v).symm

/-- The free weights that remain after the removal. -/
structure RemainingOK (o : Option (Fin n)) (inn out : ι → Place n) (lev : ι → ZMod k)
    (R : Finset (ι × ι)) (W Ws : Sym2 (Place n) → ℝ) (ε : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ Ws e
  form : ∀ p q, Ws s(p, q) ≠ 0 → ∃ x y, s(p, q) = s(out x, inn y)
  supp : ∀ x y, Ws s(out x, inn y) ≠ 0 ↔ W s(out x, inn y) ≠ 0 ∧ ¬ ExitSet R x ∧ ¬ EntrySet R y
  close : ∀ x y, Ws s(out x, inn y) ≠ 0 →
    |Ws s(out x, inn y) - W s(out x, inn y)| ≤ ε * W s(out x, inn y)
  row : ∀ x, ¬ ExitSet R x → wdeg Ws (out x) = 1
  col : ∀ y, ¬ EntrySet R y → wdeg Ws (inn y) = 1
  gap : ∀ (i : ZMod k) (t : Bool × Bool) (S : Finset (Place n)),
    (∀ p, p ∈ S ↔ InSector o inn out lev i t p) → ∀ g₀ : ℝ, 0 ≤ g₀ → HasGap (restrictTo W S) g₀ →
      HasGap (restrictTo Ws S) ((1 - ε) * g₀)

end Level

/-- **Removal of the landmarks.** The radius `H₀` and then the sequence `ε` depend on the exponents only. -/
theorem remaining (a B C : ℝ) (ha : 0 < a) (hB : 1 ≤ B) : ∃ H₀ : ℕ, ∀ m₀ : ℕ, 1 ≤ m₀ →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (k : ℕ) (M : Finset (Sym2 (V n)))
      (o : Option (Fin n)) (P : Finset (Sym2 (V n))) (Lk : Finset (Sym2 (Place n))) (ι : Type)
      (_ : Fintype ι) (inn out : ι → Place n) (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l : ℕ)
      (R : Finset (ι × ι)) (D : Finset ι), LevelData a B C k M o P Lk inn out lev W l →
      (∀ x y y', (x, y) ∈ R → (x, y') ∈ R → y = y') → (∀ x x' y, (x, y) ∈ R → (x', y) ∈ R → x = x') →
      (∀ x y, (x, y) ∈ R → s(out x, inn y) ∈ Lk ∧ lev y = lev x + 1 ∧ x ∈ D ∧ y ∈ D) →
      (∀ x (T : Finset ι), T ⊆ D → (∀ y ∈ T, Near inn out H₀ x y) → T.card ≤ m₀) →
      ∃ Ws : Sym2 (Place n) → ℝ, RemainingOK o inn out lev R W Ws (ε n) := by
  classical
  obtain ⟨H₀, hR⟩ := toolRemoval a B 0 ha (by linarith) le_rfl
  refine ⟨H₀, fun m₀ hm₀ => ?_⟩
  obtain ⟨ε, hε, n₀, hR⟩ := hR (2 * m₀) (by have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
                                            linarith)
  refine ⟨ε, hε, max 1 n₀, ?_⟩
  intro n hn k M o P Lk ι _ inn out lev W l R D hD hfun hinj hlink hloc
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hS := hD.pieces
  -- places of the sector, and touched places
  let Sec : ZMod k → Bool × Bool → Finset (Place n) := fun i t =>
    univ.filter fun p => InSector o inn out lev i t p
  have hSec : ∀ i t p, p ∈ Sec i t ↔ InSector o inn out lev i t p := fun i t p => by simp [Sec]
  let Tch : Place n → Prop := fun p => (∃ x, ExitSet R x ∧ p = out x) ∨ ∃ y, EntrySet R y ∧ p = inn y
  -- the removal in one sector
  have hone : ∀ i t, ∃ Y' : Sym2 {p // p ∈ Sec i t} → ℝ, (∀ e, 0 ≤ Y' e) ∧
      (∀ p q, Y' s(p, q) ≠ 0 ↔ W s(p.1, q.1) ≠ 0 ∧ ¬ Tch p.1 ∧ ¬ Tch q.1) ∧
      (∀ p, ¬ Tch p.1 → wdeg Y' p = 1) ∧
      (∀ p q, Y' s(p, q) ≠ 0 → |Y' s(p, q) - W s(p.1, q.1)| ≤ ε n * W s(p.1, q.1)) ∧
      ∀ g₀ : ℝ, 0 ≤ g₀ → HasGap (subW W (Sec i t)) g₀ → HasGap Y' ((1 - ε n) * g₀) := by
    intro i t
    let α := {p // p ∈ Sec i t}
    let Y : Sym2 α → ℝ := subW W (Sec i t)
    let S : Finset α := univ.filter fun p => Tch p.1
    have hY1 : ∀ p : α, wdeg Y p = 1 := by
      intro p
      rw [wdeg_subW]
      have h1 : wdeg (restrictTo W (Sec i t)) p.1 = wdeg W p.1 := by
        refine sum_congr rfl fun q _ => ?_
        rw [restrictTo_mk]
        by_cases hq : q ∈ Sec i t
        · rw [if_pos ⟨p.2, hq⟩]
        · rw [if_neg fun h => hq h.2]
          by_contra h0
          exact hq ((hSec i t q).2 (sec_supp hD (Ne.symm h0) ((hSec i t _).1 p.2)))
      rw [h1]
      refine hD.deg_one _ ?_
      rcases (hSec i t _).1 p.2 with ⟨x, -, h2, -⟩ | ⟨x, -, h2, -⟩
      · rw [h2]; exact (hS.same x).2.1
      · rw [h2]; exact (hS.same x).1
    -- the touched places are paired by the landmarks
    have hpair : ∀ p ∈ S, ∃ q ∈ S, ∃ x y, (x, y) ∈ R ∧ ((p.1 = out x ∧ q.1 = inn y) ∨
        (p.1 = inn y ∧ q.1 = out x)) := by
      intro p hp
      rcases (mem_filter.1 hp).2 with ⟨x, ⟨y, hxy⟩, h1⟩ | ⟨y, ⟨x, hxy⟩, h1⟩
      · obtain ⟨h2, h3, -⟩ := hlink x y hxy
        have h4 : inn y ∈ Sec i t := (hSec _ _ _).2
          ((sec_link hD h2 h3).1 (by rw [← h1]; exact (hSec _ _ _).1 p.2))
        exact ⟨⟨inn y, h4⟩, mem_filter.2 ⟨mem_univ _, Or.inr ⟨y, ⟨x, hxy⟩, rfl⟩⟩, x, y, hxy,
          Or.inl ⟨h1, rfl⟩⟩
      · obtain ⟨h2, h3, -⟩ := hlink x y hxy
        have h4 : out x ∈ Sec i t := (hSec _ _ _).2
          ((sec_link hD h2 h3).2 (by rw [← h1]; exact (hSec _ _ _).1 p.2))
        exact ⟨⟨out x, h4⟩, mem_filter.2 ⟨mem_univ _, Or.inl ⟨x, ⟨y, hxy⟩, rfl⟩⟩, x, y, hxy,
          Or.inr ⟨h1, rfl⟩⟩
    choose! pr hpr1 hpr2 using hpair
    have huniq : ∀ p q q' : α, (∃ x y, (x, y) ∈ R ∧ ((p.1 = out x ∧ q.1 = inn y) ∨
        (p.1 = inn y ∧ q.1 = out x))) → (∃ x y, (x, y) ∈ R ∧ ((p.1 = out x ∧ q'.1 = inn y) ∨
        (p.1 = inn y ∧ q'.1 = out x))) → q = q' := by
      rintro p q q' ⟨x, y, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ ⟨x', y', h1', ⟨h2', h3'⟩ | ⟨h2', h3'⟩⟩
      · have := hS.out_inj (h2.symm.trans h2'); subst this
        exact Subtype.ext (by rw [h3, h3', hfun _ _ _ h1 h1'])
      · exact absurd (h2'.symm.trans h2) (hS.inn_ne_out _ _)
      · exact absurd (h2.symm.trans h2') (hS.inn_ne_out _ _)
      · have := hS.inn_inj (h2.symm.trans h2'); subst this
        exact Subtype.ext (by rw [h3, h3', hinj _ _ _ h1 h1'])
    have hsgn : ∑ p ∈ S, sgn p.1.1 = 0 := by
      refine sum_involution (fun p _ => pr p) (fun p hp => ?_) (fun p hp _ => ?_)
        (fun p hp => hpr1 p hp) (fun p hp => ?_)
      · obtain ⟨x, y, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hpr2 p hp
        · have := hS.sgn_of_link (hlink x y h1).1
          show sgn p.1.1 + sgn (pr p).1.1 = 0
          rw [h2, h3, this]; ring
        · have := hS.sgn_of_link (hlink x y h1).1
          show sgn p.1.1 + sgn (pr p).1.1 = 0
          rw [h2, h3, this]; ring
      · intro h
        obtain ⟨x, y, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hpr2 p hp
        · rw [h, h2] at h3; exact hS.inn_ne_out _ _ h3.symm
        · rw [h, h2] at h3; exact hS.inn_ne_out _ _ h3
      · refine huniq (pr p) (pr (pr p)) p (hpr2 _ (hpr1 p hp)) ?_
        obtain ⟨x, y, h1, h2⟩ := hpr2 p hp
        exact ⟨x, y, h1, h2.symm.imp And.symm And.symm⟩
    -- piece of a place
    have hpc : ∀ p : α, ∃ x, p.1 = inn x ∨ p.1 = out x := fun p => by
      rcases (hSec i t _).1 p.2 with ⟨x, -, h2, -⟩ | ⟨x, -, h2, -⟩
      · exact ⟨x, Or.inr h2⟩
      · exact ⟨x, Or.inl h2⟩
    choose pc hpc using hpc
    -- a walk along the support gives a walk of pieces
    have hwalk : ∀ (p q : α) (w : (edgeGraph (wsupp Y)).Walk p q),
        ∃ w' : (pieceGraph inn out).Walk (pc p) (pc q), w'.length ≤ w.length := by
      intro p q w
      induction w with
      | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
      | @cons p r q h w ih =>
        obtain ⟨w', hw'⟩ := ih
        have h0 : s(p, r) ∈ wsupp Y := mem_coe.1 ((SimpleGraph.fromEdgeSet_adj _).1 h).1
        have h1 : W s(p.1, r.1) ≠ 0 := by
          have := mem_wsupp.1 h0; exact this
        have h2 : (Q n).Adj p.1.1 r.1.1 := by
          have h3 := (hS.link _ _ (hD.supp _ _ h1).1).2.2.1
          exact (mem_freeE.1 (ptype_link.freeHor_mem h3)).1
        rcases near_of_link hS (hpc p) (hpc r) h2 with h3 | h3
        · rw [h3]; exact ⟨w', hw'.trans (by simp)⟩
        · exact ⟨SimpleGraph.Walk.cons h3 w', by simpa using hw'⟩
    have g1 : ∀ x : V n, (univ.filter fun p : α => p.1.1 = x).card ≤ 2 := by
      intro x
      -- multiplicity at most two
      calc (univ.filter fun p : α => p.1.1 = x).card ≤ (univ : Finset Bool).card := by
            refine card_le_card_of_injOn (fun p => p.1.2) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
            intro p hp q hq h
            exact Subtype.ext (Prod.ext ((mem_filter.1 (mem_coe.1 hp)).2.trans
              (mem_filter.1 (mem_coe.1 hq)).2.symm) h)
        _ = 2 := by simp
    have g2 : ∀ p q : α, s(p, q) ∈ wsupp Y → (Q n).Adj p.1.1 q.1.1 := by
      intro p q h
      have h1 : W s(p.1, q.1) ≠ 0 := by
        have := mem_wsupp.1 h; exact this
      have h3 := (hS.link _ _ (hD.supp _ _ h1).1).2.2.1
      exact (mem_freeE.1 (ptype_link.freeHor_mem h3)).1
    have g3 : HasGap Y ((n : ℝ) ^ (-B)) := by
      refine (hasGap_subW W (Sec i t) _).2 ?_
      have h6 := hD.gap i t
      convert h6 using 3
    have g4 : ∀ p : α, (Nat.card {q // (q ∈ S ∨ ∃ e ∈ (∅ : Finset (Sym2 α)), q ∈ e) ∧
        ∃ w : (edgeGraph (wsupp Y)).Walk p q, w.length ≤ H₀} : ℝ) ≤ 2 * m₀ := by
      intro p
      -- local count
      have h6 : Nat.card {q // (q ∈ S ∨ ∃ e ∈ (∅ : Finset (Sym2 α)), q ∈ e) ∧
          ∃ w : (edgeGraph (wsupp Y)).Walk p q, w.length ≤ H₀} ≤ 2 * m₀ := by
        let T : Finset α := univ.filter fun q => q ∈ S ∧
          ∃ w : (edgeGraph (wsupp Y)).Walk p q, w.length ≤ H₀
        have h7 : Nat.card {q // (q ∈ S ∨ ∃ e ∈ (∅ : Finset (Sym2 α)), q ∈ e) ∧
            ∃ w : (edgeGraph (wsupp Y)).Walk p q, w.length ≤ H₀} = T.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          congr 1; ext q; simp [T]
        rw [h7]
        have h8 : (T.image pc).card ≤ m₀ := by
          refine hloc (pc p) _ (fun x hx => ?_) fun x hx => ?_
          · obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
            have hq1 := (mem_filter.1 (mem_filter.1 hq).2.1).2
            rcases hq1 with ⟨x, ⟨y, hxy⟩, h9⟩ | ⟨y, ⟨x, hxy⟩, h9⟩
            · have h10 : pc q = x := by
                rcases hpc q with h | h
                · exact absurd (h.symm.trans h9) (hS.inn_ne_out _ _)
                · exact hS.out_inj (h.symm.trans h9)
              rw [h10]; exact (hlink x y hxy).2.2.1
            · have h10 : pc q = y := by
                rcases hpc q with h | h
                · exact hS.inn_inj (h.symm.trans h9)
                · exact absurd (h9.symm.trans h) (hS.inn_ne_out _ _)
              rw [h10]; exact (hlink x y hxy).2.2.2
          · obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
            obtain ⟨w, hw⟩ := (mem_filter.1 hq).2.2
            obtain ⟨w', hw'⟩ := hwalk p q w
            exact ⟨w', hw'.trans hw⟩
        have h9 : T.card ≤ 2 * (T.image pc).card := by
          refine card_le_mul_card_image T 2 fun x _ => ?_
          calc (T.filter fun q => pc q = x).card ≤ ({inn x, out x} : Finset (Place n)).card := by
                refine card_le_card_of_injOn (fun q => q.1) (fun q hq => ?_)
                  fun q _ q' _ h => Subtype.ext h
                have h10 := (mem_filter.1 (mem_coe.1 hq)).2
                rcases hpc q with h | h <;> rw [h10] at h <;> simp [h]
            _ ≤ 2 := card_le_two
        omega
      exact_mod_cast h6
    obtain ⟨Y', h1, h2, h3, h4, h5⟩ := hR n ((le_max_right _ _).trans hn) α inferInstance inferInstance
      (fun p => p.1.1) (wsupp Y) Y S ∅ ∅ g1 g2
      ⟨fun e => hD.nonneg _, fun e he => by by_contra h0; exact he (mem_wsupp.2 h0)⟩ hY1
      (fun e => hD.max_le _) g3 hsgn g4 (by simp) (fun p => by simp [deg])
    refine ⟨Y', h1, fun p q => ?_, fun p hp => h3 p fun h => hp (mem_filter.1 h).2,
      fun p q h => h4 _ h, h5⟩
    rw [h2]
    constructor
    · rintro ⟨h6, -, h7⟩
      exact ⟨h6, fun h => h7 p (Sym2.mem_mk_left _ _) (mem_filter.2 ⟨mem_univ _, h⟩),
        fun h => h7 q (Sym2.mem_mk_right _ _) (mem_filter.2 ⟨mem_univ _, h⟩)⟩
    · rintro ⟨h6, h7, h8⟩
      refine ⟨h6, by simp, fun r hr => ?_⟩
      rcases Sym2.mem_iff.1 hr with rfl | rfl
      · exact fun h => h7 (mem_filter.1 h).2
      · exact fun h => h8 (mem_filter.1 h).2
  choose Y' y1 y2 y3 y4 y5 using hone
  -- the matrix of the free weights
  let σ : ι → ZMod k × (Bool × Bool) := fun x => (lev x, ptype o (out x))
  have hox : ∀ x, out x ∈ Sec (σ x).1 (σ x).2 := fun x => (hSec _ _ _).2 ((sec_out hD).2 ⟨rfl, rfl⟩)
  let w : ι → ι → ℝ := fun x y => if h : inn y ∈ Sec (σ x).1 (σ x).2 then
    Y' (σ x).1 (σ x).2 s(⟨out x, hox x⟩, ⟨inn y, h⟩) else 0
  have hw0 : ∀ x y, 0 ≤ w x y := fun x y => by
    simp only [w]; split_ifs <;> [exact y1 _ _ _; exact le_rfl]
  have hTo : ∀ x, Tch (out x) ↔ ExitSet R x := fun x => by
    constructor
    · rintro (⟨x', h, h'⟩ | ⟨y, -, h'⟩)
      · rwa [hS.out_inj h']
      · exact absurd h'.symm (hS.inn_ne_out _ _)
    · exact fun h => Or.inl ⟨x, h, rfl⟩
  have hTi : ∀ y, Tch (inn y) ↔ EntrySet R y := fun y => by
    constructor
    · rintro (⟨x', -, h'⟩ | ⟨y', h, h'⟩)
      · exact absurd h' (hS.inn_ne_out _ _)
      · rwa [hS.inn_inj h']
    · exact fun h => Or.inr ⟨y, h, rfl⟩
  have hin : ∀ x y, W s(out x, inn y) ≠ 0 → inn y ∈ Sec (σ x).1 (σ x).2 := fun x y h =>
    (hSec _ _ _).2 (sec_supp hD h ((hSec _ _ _).1 (hox x)))
  have hwne : ∀ x y, w x y ≠ 0 ↔ W s(out x, inn y) ≠ 0 ∧ ¬ ExitSet R x ∧ ¬ EntrySet R y := by
    intro x y
    by_cases h : inn y ∈ Sec (σ x).1 (σ x).2
    · simp only [w, dif_pos h]
      rw [y2, hTo, hTi]
    · simp only [w, dif_neg h]
      exact ⟨fun h' => absurd rfl h', fun h' => absurd (hin x y h'.1) h⟩
  have hmk : ∀ x y, liftW inn out w s(out x, inn y) = w x y :=
    liftW_mk hS.inn_inj hS.out_inj hS.inn_ne_out
  -- in a sector, the lifted weight is the weight given by the removal
  have hsub : ∀ i t, subW (liftW inn out w) (Sec i t) = Y' i t := by
    intro i t
    funext e
    have hoi : ∀ (x y : ι) (hx : out x ∈ Sec i t) (hy : inn y ∈ Sec i t),
        liftW inn out w s(out x, inn y) = Y' i t s(⟨out x, hx⟩, ⟨inn y, hy⟩) := by
      intro x y hx hy
      obtain ⟨h1, h2⟩ := (sec_out hD).1 ((hSec _ _ _).1 hx)
      rw [hmk]
      subst h1 h2
      simp only [w, σ]
      rw [dif_pos hy]
    induction e using Sym2.ind with
    | h p q =>
      rw [subW_mk]
      obtain ⟨p, hp⟩ := p
      obtain ⟨q, hq⟩ := q
      -- a pair that is not exit–entry has weight zero on both sides
      have hzero : (∀ x y, s(p, q) ≠ s(out x, inn y)) →
          liftW inn out w s(p, q) = Y' i t s(⟨p, hp⟩, ⟨q, hq⟩) := by
        intro h
        have h1 : liftW inn out w s(p, q) = 0 := by
          by_contra h0
          obtain ⟨x, y, h2, -⟩ := exists_of_liftW_ne h0
          exact h x y h2
        have h2 : Y' i t s(⟨p, hp⟩, ⟨q, hq⟩) = 0 := by
          by_contra h0
          obtain ⟨-, x, y, -, h3⟩ := hD.supp p q ((y2 i t _ _).1 h0).1
          exact h x y h3
        rw [h1, h2]
      by_cases h : ∃ x y, s(p, q) = s(out x, inn y)
      · obtain ⟨x, y, h⟩ := h
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hoi x y hp hq
        · have h1 := hoi x y hq hp
          have h2 : (s((⟨inn y, hp⟩ : {p // p ∈ Sec i t}), ⟨out x, hq⟩)) =
              s((⟨out x, hq⟩ : {p // p ∈ Sec i t}), ⟨inn y, hp⟩) := Sym2.eq_swap
          show liftW inn out w s(inn y, out x) = _
          rw [h2, ← h1, Sym2.eq_swap]
      · push Not at h; exact hzero h
  -- degrees
  have hdeg : ∀ i t p, ∀ hp : p ∈ Sec i t, wdeg (liftW inn out w) p = wdeg (Y' i t) ⟨p, hp⟩ := by
    intro i t p hp
    rw [← hsub i t, wdeg_subW]
    symm
    refine sum_congr rfl fun q _ => ?_
    rw [restrictTo_mk]
    by_cases hq : q ∈ Sec i t
    · rw [if_pos ⟨hp, hq⟩]
    · rw [if_neg fun h => hq h.2]
      by_contra h0
      obtain ⟨x, y, h1, h2⟩ := exists_of_liftW_ne (Ne.symm h0)
      have h3 := ((hwne x y).1 h2).1
      rw [← h1] at h3
      exact hq ((hSec _ _ _).2 (sec_supp hD h3 ((hSec _ _ _).1 hp)))
  refine ⟨liftW inn out w,
    { nonneg := liftW_nonneg hw0
      form := fun p q h => by obtain ⟨x, y, h1, -⟩ := exists_of_liftW_ne h; exact ⟨x, y, h1⟩
      supp := fun x y => by rw [hmk]; exact hwne x y
      close := fun x y h => ?_, row := fun x hx => ?_, col := fun y hy => ?_
      gap := fun i t S hS' g₀ hg₀ hg => ?_ }⟩
  · rw [hmk] at h ⊢
    have h1 := hin x y ((hwne x y).1 h).1
    simp only [w, dif_pos h1] at h ⊢
    exact y4 _ _ _ _ h
  · rw [hdeg _ _ _ (hox x)]
    exact y3 _ _ _ fun h => hx ((hTo x).1 h)
  · -- the entry is in the sector `(lev y - 1, …)`
    have hy' : inn y ∈ Sec (lev y - 1) ((ptype o (inn y)).1, !(ptype o (inn y)).2) :=
      (hSec _ _ _).2 ((sec_inn hD).2 ⟨by ring, by simp⟩)
    rw [hdeg _ _ _ hy']
    exact y3 _ _ _ fun h => hy ((hTi y).1 h)
  · have h1 : S = Sec i t := by ext p; rw [hS', hSec]
    subst h1
    rw [← hasGap_subW, hsub]
    exact y5 i t g₀ hg₀ ((hasGap_subW W (Sec i t) g₀).2 hg)

end Combined.Skel
