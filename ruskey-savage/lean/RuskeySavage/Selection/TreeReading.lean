module

public import RuskeySavage.Selection.ReadingLaw
public import RuskeySavage.Selection.TreeLaw

@[expose] public section

/-!
# The reading of a selection datum selects with the tree law `treeW`

* `SForest.reading_fweight`: for any rooted forest `F`, the edges selected by a reading have the law
  `fweight` of the local laws (`ordLaw`, and `regLaw` with the parent edge at a regular vertex).
* `rooting`: a forest (in the peeling sense `IsAcyc`) can be rooted so that no vertex of an independent set
  `R` is a root of a nontrivial tree.
* `reading_of_datum`: every selection datum (with `qP n ≤ 1/36`) has a rooted forest whose readings select `G`
  with the law `treeW x par`, for either parity.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined

namespace SForest

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SForest V)

/-! ## Edges of a rooted forest -/

/-- The vertices that have a parent. -/
def nonroot : Finset V := univ.filter fun j => F.par j ≠ none

/-- The parent edge of `j` (a loop at a root). -/
def pe (j : V) : Sym2 V := s(j, (F.par j).getD j)

def edges : Finset (Sym2 V) := F.nonroot.image F.pe

def xw (e : Sym2 V) : ℝ := ∑ j ∈ F.nonroot, if F.pe j = e then F.w j else 0

/-- The local laws. -/
noncomputable def loc (v : V) : Finset (Sym2 V) → ℝ :=
  if 0 < F.q v then regLaw (inc F.edges v) (F.pe v) F.xw else ordLaw (inc F.edges v) F.xw

lemma mem_nonroot {j : V} : j ∈ F.nonroot ↔ F.par j ≠ none := by simp [nonroot]

lemma pe_of {j u : V} (h : F.par j = some u) : F.pe j = s(j, u) := by simp [pe, h]

lemma pe_inj {i j : V} (hi : F.par i ≠ none) (hj : F.par j ≠ none) (e : F.pe i = F.pe j) : i = j := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.1 hj
  rw [F.pe_of hu, F.pe_of hu', Sym2.eq_iff] at e
  rcases e with ⟨e, -⟩ | ⟨e1, e2⟩
  · exact e
  have h1 := F.depth_par i u hu
  have h2 := F.depth_par j u' hu'
  rw [e2] at h1
  rw [← e1] at h2
  omega

lemma xw_pe {j : V} (hj : F.par j ≠ none) : F.xw (F.pe j) = F.w j := by
  unfold xw
  rw [sum_eq_single j]
  · rw [if_pos rfl]
  · intro i hi ne
    exact if_neg fun c => ne (F.pe_inj (F.mem_nonroot.1 hi) hj c)
  · exact fun c => absurd (F.mem_nonroot.2 hj) c

lemma pe_ch {u j : V} (h : j ∈ F.ch u) : F.par j ≠ none ∧ F.xw (F.pe j) = F.w j := by
  have : F.par j ≠ none := by rw [F.mem_ch.1 h]; simp
  exact ⟨this, F.xw_pe this⟩

/-- The edges at `u`: the parent edge and the edges to the children. -/
lemma inc_edges (u : V) :
    inc F.edges u = (if F.par u = none then ∅ else {F.pe u}) ∪ (F.ch u).image F.pe := by
  ext e
  rw [mem_inc, mem_union, mem_image]
  constructor
  · rintro ⟨he, hu⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.1 he
    have hj' := F.mem_nonroot.1 hj
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hj'
    rw [F.pe_of hp, Sym2.mem_iff] at hu
    rcases hu with c | c
    · subst c
      exact Or.inl (by rw [if_neg hj']; exact mem_singleton_self _)
    · exact Or.inr ⟨j, F.mem_ch.2 (c ▸ hp), rfl⟩
  · rintro (h | ⟨j, hj, rfl⟩)
    · split_ifs at h with c
      · exact absurd h (notMem_empty _)
      rw [mem_singleton] at h
      subst h
      exact ⟨mem_image_of_mem _ (F.mem_nonroot.2 c), Sym2.mem_mk_left _ _⟩
    · refine ⟨mem_image_of_mem _ (F.mem_nonroot.2 (F.pe_ch hj).1), ?_⟩
      rw [F.pe_of (F.mem_ch.1 hj)]
      exact Sym2.mem_mk_right _ _

lemma pe_notMem {u : V} (h : F.par u ≠ none) : F.pe u ∉ (F.ch u).image F.pe := by
  intro c
  obtain ⟨j, hj, e⟩ := mem_image.1 c
  have := F.pe_inj (F.pe_ch hj).1 h e
  subst this
  have := F.depth_par j j (F.mem_ch.1 hj)
  omega

lemma sum_ch_image (u : V) : ∑ e ∈ (F.ch u).image F.pe, F.xw e = F.mass u := by
  rw [sum_image fun i hi j hj e => F.pe_inj (F.pe_ch hi).1 (F.pe_ch hj).1 e]
  exact sum_congr rfl fun j hj => (F.pe_ch hj).2

lemma sum_inc (u : V) : ∑ e ∈ inc F.edges u, F.xw e = F.w u + F.mass u := by
  rw [F.inc_edges]
  split_ifs with h
  · rw [empty_union, F.sum_ch_image, (F.root u h).1, zero_add]
  · rw [← insert_eq, sum_insert (F.pe_notMem h), F.sum_ch_image, F.xw_pe h]

/-! ## The kernel at one vertex -/

lemma muPick_nonchild {u j : V} (h : F.par j ≠ some u) : F.muPick u (some j) = 0 := by
  simp [muPick, h]

lemma muPick_child {u j : V} (h : j ∈ F.ch u) :
    F.muPick u (some j) = F.w j / (if 0 < F.q u then F.mass u else 1 - F.w u) := by
  simp [muPick, F.mem_ch.1 h]

/-- The probability that `pick u` designates exactly the children in `S`. -/
noncomputable def pik (u : V) (S : Finset V) : ℝ :=
  ∑ x : Option V, if ∀ j ∈ F.ch u, decide (x = some j) = decide (j ∈ S) then F.muPick u x else 0

private lemma agree_iff {u : V} {S : Finset V} (x : Option V) :
    (∀ j ∈ F.ch u, decide (x = some j) = decide (j ∈ S)) ↔
      ∀ j, j ∈ F.ch u → (x = some j ↔ j ∈ S) := by
  simp only [decide_eq_decide]

lemma pik_empty {u : V} {S : Finset V} (h : F.ch u ∩ S = ∅) : F.pik u S = F.muPick u none := by
  have no : ∀ j ∈ F.ch u, j ∉ S := fun j hj c =>
    notMem_empty j (h ▸ mem_inter.2 ⟨hj, c⟩)
  unfold pik
  rw [sum_eq_single none]
  · rw [if_pos]
    intro j hj
    simp [no j hj]
  · intro x _ ne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ne
    subst hy
    split_ifs with c
    · refine F.muPick_nonchild fun p => ?_
      have := (F.agree_iff _).1 c y (F.mem_ch.2 p)
      exact no y (F.mem_ch.2 p) (this.1 rfl)
    · rfl
  · exact fun c => absurd (mem_univ _) c

lemma pik_single {u j0 : V} {S : Finset V} (h : F.ch u ∩ S = {j0}) : F.pik u S = F.muPick u (some j0) := by
  have h0 : j0 ∈ F.ch u ∧ j0 ∈ S := mem_inter.1 (h ▸ mem_singleton_self _)
  have only : ∀ j ∈ F.ch u, j ∈ S → j = j0 := fun j hj c =>
    mem_singleton.1 (h ▸ mem_inter.2 ⟨hj, c⟩)
  unfold pik
  rw [sum_eq_single (some j0)]
  · rw [if_pos]
    refine (F.agree_iff _).2 fun j hj => ⟨fun e => Option.some.inj e ▸ h0.2, fun c => ?_⟩
    rw [only j hj c]
  · intro x _ ne
    refine if_neg fun c => ne ?_
    exact ((F.agree_iff _).1 c j0 h0.1).2 h0.2
  · exact fun c => absurd (mem_univ _) c

lemma pik_many {u a b : V} {S : Finset V} (ha : a ∈ F.ch u ∩ S) (hb : b ∈ F.ch u ∩ S) (ne : a ≠ b) :
    F.pik u S = 0 := by
  refine sum_eq_zero fun x _ => if_neg fun c => ne ?_
  rw [mem_inter] at ha hb
  have h1 := ((F.agree_iff _).1 c a ha.1).2 ha.2
  have h2 := ((F.agree_iff _).1 c b hb.1).2 hb.2
  exact Option.some.inj (h1.symm.trans h2)

lemma kern_eq (u : V) (a : Bool) (S : Finset V) :
    F.kern u a S =
      if 0 < F.q u then
        (if a then F.q u / F.w u * F.pik u S + (1 - F.q u / F.w u) * (if F.ch u ∩ S = ∅ then 1 else 0)
          else F.pik u S)
      else (if a then (if F.ch u ∩ S = ∅ then 1 else 0) else F.pik u S) := by
  have nil : (∀ j ∈ F.ch u, false = decide (j ∈ S)) ↔ F.ch u ∩ S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    constructor
    · intro h j hj
      rw [mem_inter] at hj
      have := h j hj.1
      simp [hj.2] at this
    · intro h j hj
      exact (decide_eq_false fun c => h j (mem_inter.2 ⟨hj, c⟩)).symm
  have coin : ∑ c : Bool, F.muCoin u c = 1 := F.muCoin_sum u
  have const : ∀ (p : Prop) [Decidable p],
      ∑ x : Option V, ∑ c : Bool, (if p then F.muPick u x * F.muCoin u c else 0) = if p then 1 else 0 := by
    intro p _
    split_ifs with h
    · simp_rw [← mul_sum, coin, mul_one]; exact F.muPick_sum u
    · simp
  have free : ∑ x : Option V, ∑ c : Bool, (if ∀ j ∈ F.ch u, decide (x = some j) = decide (j ∈ S)
      then F.muPick u x * F.muCoin u c else 0) = F.pik u S := by
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [← mul_sum, coin, mul_one]
    · simp
  unfold kern
  rw [Fintype.sum_prod_type]
  unfold outv
  by_cases hq : 0 < F.q u
  swap
  · simp only [hq, if_false]
    cases a
    · exact free
    · simp only [if_true, nil]
      exact const _
  simp only [hq, if_true]
  cases a
  · exact free
  · simp only [if_true]
    have e : ∀ x : Option V, ∑ c : Bool, (if ∀ j ∈ F.ch u, (c && decide (x = some j)) = decide (j ∈ S)
          then F.muPick u x * F.muCoin u c else 0) =
        F.q u / F.w u * (if ∀ j ∈ F.ch u, decide (x = some j) = decide (j ∈ S) then F.muPick u x else 0) +
          (1 - F.q u / F.w u) * (if F.ch u ∩ S = ∅ then F.muPick u x else 0) := by
      intro x
      rw [Fintype.sum_bool]
      simp only [Bool.true_and, Bool.false_and, nil, muCoin, if_true, Bool.false_eq_true, if_false]
      split_ifs <;> ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    unfold pik
    congr 2
    split_ifs
    · exact F.muPick_sum u
    · simp

/-! ## The local law at the selected edges -/

private lemma ord_two (I : Finset (Sym2 V)) (x : Sym2 V → ℝ) {T : Finset (Sym2 V)} {a b : Sym2 V}
    (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) : ordLaw I x T = 0 := by
  by_contra c
  exact ne (card_le_one.1 (ord_card I x c) a ha b hb)

private lemma ord_empty (I : Finset (Sym2 V)) (x : Sym2 V → ℝ) : ordLaw I x ∅ = 1 - ∑ e ∈ I, x e := by
  unfold ordLaw atoms
  rw [sum_insertNone]
  have : ∀ e ∈ I, (if (∅ : Finset (Sym2 V)) = ordA (some e) then ordR I x (some e) else 0) = 0 :=
    fun e _ => if_neg (singleton_ne_empty e).symm
  rw [sum_eq_zero this, add_zero]
  simp [ordA, ordR]

private lemma ord_one (I : Finset (Sym2 V)) (x : Sym2 V → ℝ) {a : Sym2 V} (ha : a ∈ I) :
    ordLaw I x {a} = x a := by
  unfold ordLaw atoms
  rw [sum_insertNone]
  have e : ∀ e ∈ I, (if ({a} : Finset (Sym2 V)) = ordA (some e) then ordR I x (some e) else 0) =
      if a = e then x e else 0 := fun e _ => by simp [ordA, ordR, singleton_inj]
  rw [sum_congr rfl e, sum_ite_eq I a, if_pos ha]
  simp [ordA]

private lemma reg_no (I : Finset (Sym2 V)) (p : Sym2 V) (x : Sym2 V → ℝ) {T : Finset (Sym2 V)}
    (h1 : T ≠ {p}) (h2 : ∀ y ∈ I.erase p, T ≠ {y}) (h3 : ∀ y ∈ I.erase p, T ≠ {p, y}) :
    regLaw I p x T = 0 := by
  unfold regLaw atoms regJ
  rw [sum_disjSum, sum_disjSum, Fintype.sum_unique]
  have a : (if T = regA p (Sum.inl default) then regR I p x (Sum.inl default) else 0) = 0 := if_neg h1
  have b : ∑ y ∈ I.erase p, (if T = regA p (Sum.inr (Sum.inl y)) then regR I p x (Sum.inr (Sum.inl y)) else 0) =
      0 := sum_eq_zero fun y hy => if_neg (show T ≠ regA p (Sum.inr (Sum.inl y)) from h2 y hy)
  have c : ∑ y ∈ I.erase p, (if T = regA p (Sum.inr (Sum.inr y)) then regR I p x (Sum.inr (Sum.inr y)) else 0) =
      0 := sum_eq_zero fun y hy => if_neg (show T ≠ regA p (Sum.inr (Sum.inr y)) from h3 y hy)
  rw [a, b, c]
  simp

private lemma reg_parent (I : Finset (Sym2 V)) (p : Sym2 V) (x : Sym2 V → ℝ) :
    regLaw I p x {p} = x p - ((∑ e ∈ I, x e) - 1) := by
  have ne : ∀ y ∈ I.erase p, y ≠ p := fun y hy => (mem_erase.1 hy).1
  unfold regLaw atoms regJ
  rw [sum_disjSum, sum_disjSum, Fintype.sum_unique]
  have a : (if ({p} : Finset (Sym2 V)) = regA p (Sum.inl default) then regR I p x (Sum.inl default) else 0) =
      x p - ((∑ e ∈ I, x e) - 1) := if_pos rfl
  rw [a, sum_eq_zero fun y hy => if_neg ?_, sum_eq_zero fun y hy => if_neg ?_, add_zero, add_zero]
  · intro c
    have : y ∈ ({p} : Finset (Sym2 V)) := by rw [c]; exact mem_insert_of_mem (mem_singleton_self y)
    exact ne y hy (mem_singleton.1 this)
  · intro c
    exact ne y hy (singleton_inj.1 c).symm

private lemma reg_child (I : Finset (Sym2 V)) (p : Sym2 V) (x : Sym2 V → ℝ) {b : Sym2 V}
    (hb : b ∈ I.erase p) : regLaw I p x {b} = (1 - x p) * x b / ∑ e ∈ I.erase p, x e := by
  have ne : b ≠ p := (mem_erase.1 hb).1
  unfold regLaw atoms regJ
  rw [sum_disjSum, sum_disjSum, Fintype.sum_unique]
  have a : (if ({b} : Finset (Sym2 V)) = regA p (Sum.inl default) then regR I p x (Sum.inl default) else 0) =
      0 := if_neg fun c => ne (singleton_inj.1 c)
  have mid : ∀ y ∈ I.erase p, (if ({b} : Finset (Sym2 V)) = regA p (Sum.inr (Sum.inl y))
      then regR I p x (Sum.inr (Sum.inl y)) else 0) =
      if b = y then (1 - x p) * x y / ∑ e ∈ I.erase p, x e else 0 :=
    fun y _ => by simp [regA, regR, singleton_inj]
  have last : ∀ y ∈ I.erase p, (if ({b} : Finset (Sym2 V)) = regA p (Sum.inr (Sum.inr y))
      then regR I p x (Sum.inr (Sum.inr y)) else 0) = 0 := by
    intro y _
    refine if_neg fun c => ne ?_
    have : p ∈ ({b} : Finset (Sym2 V)) := by rw [c]; exact mem_insert_self _ _
    exact (mem_singleton.1 this).symm
  rw [a, sum_congr rfl mid, sum_eq_zero last, sum_ite_eq (I.erase p) b, if_pos hb, zero_add, add_zero]

private lemma reg_both (I : Finset (Sym2 V)) (p : Sym2 V) (x : Sym2 V → ℝ) {b : Sym2 V}
    (hb : b ∈ I.erase p) :
    regLaw I p x {p, b} = ((∑ e ∈ I, x e) - 1) * x b / ∑ e ∈ I.erase p, x e := by
  have ne : b ≠ p := (mem_erase.1 hb).1
  have two : ∀ y : Sym2 V, ({p, b} : Finset (Sym2 V)) ≠ {y} := by
    intro y c
    have h1 : p ∈ ({y} : Finset (Sym2 V)) := by rw [← c]; exact mem_insert_self _ _
    have h2 : b ∈ ({y} : Finset (Sym2 V)) := by rw [← c]; exact mem_insert_of_mem (mem_singleton_self _)
    exact ne ((mem_singleton.1 h2).trans (mem_singleton.1 h1).symm)
  unfold regLaw atoms regJ
  rw [sum_disjSum, sum_disjSum, Fintype.sum_unique]
  have a : (if ({p, b} : Finset (Sym2 V)) = regA p (Sum.inl default)
      then regR I p x (Sum.inl default) else 0) = 0 := if_neg (two p)
  have mid : ∀ y ∈ I.erase p, (if ({p, b} : Finset (Sym2 V)) = regA p (Sum.inr (Sum.inl y))
      then regR I p x (Sum.inr (Sum.inl y)) else 0) = 0 := fun y _ => if_neg (two y)
  have last : ∀ y ∈ I.erase p, (if ({p, b} : Finset (Sym2 V)) = regA p (Sum.inr (Sum.inr y))
      then regR I p x (Sum.inr (Sum.inr y)) else 0) =
      if b = y then ((∑ e ∈ I, x e) - 1) * x y / ∑ e ∈ I.erase p, x e else 0 := by
    intro y hy
    have : ({p, b} : Finset (Sym2 V)) = {p, y} ↔ b = y := by
      constructor
      · intro c
        have : b ∈ ({p, y} : Finset (Sym2 V)) := by rw [← c]; exact mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h | h
        · exact absurd h ne
        · exact mem_singleton.1 h
      · rintro rfl; rfl
    simp only [regA, regR, this]
  rw [a, sum_eq_zero mid, sum_congr rfl last, sum_ite_eq (I.erase p) b, if_pos hb, zero_add, zero_add]

/-- The local identity: kernel times the probability of the state of the parent edge. -/
lemma kern_loc {T : Finset V} (hT : ∀ j ∈ T, F.par j ≠ none) {S : Finset (Sym2 V)}
    (hS : ∀ j, F.par j ≠ none → (F.pe j ∈ S ↔ j ∈ T)) (u : V) :
    F.kern u (decide (u ∈ T)) T * (if u ∈ T then F.w u else 1 - F.w u) = F.loc u (S ∩ inc F.edges u) := by
  set C := F.ch u ∩ T with hC
  have set_eq : S ∩ inc F.edges u = (if u ∈ T then {F.pe u} else ∅) ∪ C.image F.pe := by
    ext e
    rw [mem_inter, F.inc_edges, mem_union, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨h1, h2 | ⟨j, hj, rfl⟩⟩
      · split_ifs at h2 with c
        · exact absurd h2 (notMem_empty _)
        rw [mem_singleton] at h2
        subst h2
        exact Or.inl (by rw [if_pos ((hS u c).1 h1)]; exact mem_singleton_self _)
      · exact Or.inr ⟨j, mem_inter.2 ⟨hj, (hS j (F.pe_ch hj).1).1 h1⟩, rfl⟩
    · rintro (h | ⟨j, hj, rfl⟩)
      · split_ifs at h with c
        swap
        · exact absurd h (notMem_empty _)
        rw [mem_singleton] at h
        subst h
        refine ⟨(hS u (hT u c)).2 c, Or.inl ?_⟩
        rw [if_neg (hT u c)]; exact mem_singleton_self _
      · rw [hC, mem_inter] at hj
        exact ⟨(hS j (F.pe_ch hj.1).1).2 hj.2, Or.inr ⟨j, hj.1, rfl⟩⟩
  have child : ∀ j ∈ C, j ∈ F.ch u := fun j hj => (mem_inter.1 hj).1
  have img : ∀ j ∈ C, F.pe j ∈ (inc F.edges u).erase (F.pe u) := by
    intro j hj
    have cj := child j hj
    refine mem_erase.2 ⟨fun c => ?_, ?_⟩
    · by_cases r : F.par u = none
      · have h1 : F.pe u = s(u, u) := by simp [pe, r]
        rw [h1, F.pe_of (F.mem_ch.1 cj), Sym2.eq_iff] at c
        have ju : j = u := by rcases c with ⟨c, -⟩ | ⟨c, -⟩ <;> exact c
        have := F.depth_par j u (F.mem_ch.1 cj)
        rw [ju] at this; omega
      · have := F.pe_inj (F.pe_ch cj).1 r c
        have d := F.depth_par j u (F.mem_ch.1 cj)
        rw [this] at d; omega
    · rw [F.inc_edges]
      exact mem_union_right _ (mem_image_of_mem _ cj)
  have q0 := F.q_nonneg u
  have w0 := F.w_nonneg u
  have w1 := F.w_le u
  have mass0 : 0 ≤ F.mass u := sum_nonneg fun i _ => F.w_nonneg i
  -- two selected children
  have many : ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      F.kern u (decide (u ∈ T)) T = 0 ∧ F.loc u (S ∩ inc F.edges u) = 0 := by
    intro a ha b hb ne
    have ne' : F.pe a ≠ F.pe b := fun c => ne (F.pe_inj (F.pe_ch (child a ha)).1 (F.pe_ch (child b hb)).1 c)
    have nonempty : F.ch u ∩ T ≠ ∅ := ne_empty_of_mem ha
    have pz : F.pik u T = 0 := F.pik_many ha hb ne
    have ma : F.pe a ∈ S ∩ inc F.edges u := by
      rw [set_eq]; exact mem_union_right _ (mem_image_of_mem _ ha)
    have mb : F.pe b ∈ S ∩ inc F.edges u := by
      rw [set_eq]; exact mem_union_right _ (mem_image_of_mem _ hb)
    constructor
    · rw [F.kern_eq, pz, if_neg nonempty]
      split_ifs <;> simp
    · unfold loc
      split_ifs
      swap
      · exact ord_two _ _ ma mb ne'
      have pa := (mem_erase.1 (img a ha)).1
      have pb := (mem_erase.1 (img b hb)).1
      refine reg_no _ _ _ (fun c => ?_) (fun y _ c => ?_) (fun y _ c => ?_)
      · rw [c] at ma; exact pa (mem_singleton.1 ma)
      · rw [c] at ma mb
        exact ne' ((mem_singleton.1 ma).trans (mem_singleton.1 mb).symm)
      · rw [c] at ma mb
        rcases mem_insert.1 ma with h | h
        · exact pa h
        rcases mem_insert.1 mb with h' | h'
        · exact pb h'
        exact ne' ((mem_singleton.1 h).trans (mem_singleton.1 h').symm)
  by_cases two : ∃ a ∈ C, ∃ b ∈ C, a ≠ b
  · obtain ⟨a, ha, b, hb, ne⟩ := two
    obtain ⟨k, l⟩ := many a ha b hb ne
    rw [k, l, zero_mul]
  push Not at two
  have cases : C = ∅ ∨ ∃ j, C = {j} := by
    rcases C.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => two i hi j hj⟩⟩
  have total := F.sum_inc u
  by_cases hq : 0 < F.q u
  · have reg := F.reg' hq
    have qw := F.q_le u
    have wpos := F.w_pos_of_reg hq
    have mpos := F.mass_reg_pos hq
    have nr : F.par u ≠ none := fun c => by have := (F.root u c).2; linarith
    have erase : ∑ e ∈ (inc F.edges u).erase (F.pe u), F.xw e = F.mass u := by
      have mem : F.pe u ∈ inc F.edges u := by
        rw [F.inc_edges, if_neg nr]; exact mem_union_left _ (mem_singleton_self _)
      have := sum_erase_add (inc F.edges u) F.xw mem
      rw [total, F.xw_pe nr] at this
      linarith
    have xu := F.xw_pe nr
    rw [F.kern_eq, set_eq]
    unfold loc
    simp only [hq, if_true]
    rcases cases with h | ⟨j, h⟩
    · have h' : F.ch u ∩ T = ∅ := hC.symm.trans h
      rw [F.pik_empty h', if_pos h', h, image_empty, union_empty]
      have none0 : F.muPick u none = 0 := by simp [muPick, hq]
      rw [none0]
      by_cases t : u ∈ T
      · simp only [t, decide_true, if_true]
        rw [reg_parent, total, xu, mul_zero, zero_add, mul_one]
        field_simp
        linarith
      · simp only [t, decide_false, Bool.false_eq_true, if_false, zero_mul]
        symm
        refine reg_no _ _ _ (singleton_ne_empty _).symm (fun y _ => (singleton_ne_empty _).symm)
          (fun y _ => (insert_ne_empty _ _).symm)
    · have h' : F.ch u ∩ T = {j} := hC.symm.trans h
      have jc : j ∈ C := h ▸ mem_singleton_self _
      have cj := child j jc
      rw [F.pik_single h', if_neg (show F.ch u ∩ T ≠ ∅ by rw [h']; exact singleton_ne_empty _),
        F.muPick_child cj, if_pos hq, h, image_singleton]
      by_cases t : u ∈ T
      · simp only [t, decide_true, if_true]
        rw [← insert_eq, reg_both _ _ _ (img j jc), total, erase, (F.pe_ch cj).2, mul_zero, add_zero,
          show F.w u + F.mass u - 1 = F.q u by linarith]
        field_simp
      · simp only [t, decide_false, Bool.false_eq_true, if_false, empty_union]
        rw [reg_child _ _ _ (img j jc), xu, erase, (F.pe_ch cj).2]
        ring
  · have ord := F.ord' hq
    rw [F.kern_eq, set_eq]
    unfold loc
    simp only [hq, if_false]
    have nonrootT : u ∈ T → F.par u ≠ none := hT u
    rcases cases with h | ⟨j, h⟩
    · have h' : F.ch u ∩ T = ∅ := hC.symm.trans h
      rw [F.pik_empty h', if_pos h', h, image_empty, union_empty]
      have none_eq : F.muPick u none = 1 - F.mass u / (1 - F.w u) := by simp [muPick, hq]
      by_cases t : u ∈ T
      · simp only [t, decide_true, if_true]
        have mem : F.pe u ∈ inc F.edges u := by
          rw [F.inc_edges, if_neg (nonrootT t)]; exact mem_union_left _ (mem_singleton_self _)
        rw [ord_one _ _ mem, F.xw_pe (nonrootT t), one_mul]
      · simp only [t, decide_false, Bool.false_eq_true, if_false]
        rw [ord_empty, total, none_eq]
        rcases eq_or_ne (F.w u) 1 with e | e
        · have : F.mass u = 0 := by linarith
          rw [e, this]; ring
        · have : (1 : ℝ) - F.w u ≠ 0 := sub_ne_zero.2 (Ne.symm e)
          field_simp
          ring
    · have h' : F.ch u ∩ T = {j} := hC.symm.trans h
      have jc : j ∈ C := h ▸ mem_singleton_self _
      have cj := child j jc
      have mj : F.pe j ∈ inc F.edges u := mem_of_mem_erase (img j jc)
      rw [F.pik_single h', if_neg (show F.ch u ∩ T ≠ ∅ by rw [h']; exact singleton_ne_empty _),
        F.muPick_child cj, if_neg hq, h, image_singleton]
      by_cases t : u ∈ T
      · simp only [t, decide_true, if_true, zero_mul]
        have ne : F.pe u ≠ F.pe j := (mem_erase.1 (img j jc)).1.symm
        exact (ord_two _ _ (mem_union_left _ (mem_singleton_self _))
          (mem_union_right _ (mem_singleton_self _)) ne).symm
      · simp only [t, decide_false, Bool.false_eq_true, if_false, empty_union]
        rw [ord_one _ _ mj, (F.pe_ch cj).2]
        rcases eq_or_ne (F.w u) 1 with e | e
        · have h1 := F.w_le_mass (F.mem_ch.1 cj)
          have h2 := F.w_nonneg j
          have : F.w j = 0 := by linarith
          rw [this]; simp
        · have : (1 : ℝ) - F.w u ≠ 0 := sub_ne_zero.2 (Ne.symm e)
          field_simp

/-- A kernel vanishes when every value of positive weight misses the prescribed state of a child. -/
lemma kern_zero {u j : V} {a : Bool} {T : Finset V} (hj : j ∈ F.ch u)
    (h : ∀ (x : Option V) (c : Bool), F.muPick u x ≠ 0 → F.muCoin u c ≠ 0 →
      F.outv u a x c j ≠ decide (j ∈ T)) : F.kern u a T = 0 := by
  refine sum_eq_zero fun z _ => ?_
  split_ifs with k
  · by_contra c
    obtain ⟨c1, c2⟩ := mul_ne_zero_iff.1 c
    exact h z.1 z.2 c1 c2 (k j hj)
  · rfl

/-- An edge that is selected with weight `0`, or dropped with weight `1`, has probability `0`. -/
lemma kern_prod_zero {T : Finset V} (hT : ∀ j ∈ T, F.par j ≠ none) {u : V} (nr : F.par u ≠ none)
    (h : (if u ∈ T then F.w u else 1 - F.w u) = 0) : ∏ v, F.kern v (decide (v ∈ T)) T = 0 := by
  -- a selected edge of weight zero
  have zero_edge : ∀ j ∈ T, F.w j = 0 → ∏ v, F.kern v (decide (v ∈ T)) T = 0 := by
    intro j jT wj
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (hT j jT)
    refine prod_eq_zero (mem_univ p) (F.kern_zero (F.mem_ch.2 hp) fun x c hx _ => ?_)
    have : x ≠ some j := by
      intro e
      rw [e, F.muPick_child (F.mem_ch.2 hp), wj, zero_div] at hx
      exact hx rfl
    rw [decide_eq_true jT]
    unfold outv
    rw [decide_eq_false this]
    split_ifs <;> simp
  by_cases bad : ∃ j ∈ T, F.w j = 0
  · obtain ⟨j, jT, wj⟩ := bad
    exact zero_edge j jT wj
  push Not at bad
  split_ifs at h with t
  · exact zero_edge u t h
  have w1 : F.w u = 1 := by linarith
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 nr
  have cu := F.mem_ch.2 hp
  have m1 := F.w_le_mass hp
  rw [w1] at m1
  have wp0 := F.w_nonneg p
  have pT : p ∈ T → 0 < F.w p := fun c => (F.w_nonneg p).lt_of_ne' (bad p c)
  have mass1 : F.mass p = 1 ∧ (0 < F.q p → F.w p = F.q p) ∧ (¬ 0 < F.q p → F.w p = 0) := by
    by_cases hq : 0 < F.q p
    · have := F.reg' hq
      have := F.q_le p
      exact ⟨by linarith, fun _ => by linarith, fun c => absurd hq c⟩
    · have := F.ord' hq
      exact ⟨by linarith, fun c => absurd c hq, fun _ => by linarith⟩
  obtain ⟨m, wq, w0⟩ := mass1
  -- the designated child of `p` is almost surely `u`
  have pick : ∀ x, F.muPick p x ≠ 0 → x = some u := by
    intro x hx
    cases x with
    | none =>
      exfalso
      apply hx
      by_cases hq : 0 < F.q p
      · simp [muPick, hq]
      · simp [muPick, hq, m, w0 hq]
    | some y =>
      by_contra ne
      apply hx
      by_cases hy : F.par y = some p
      swap
      · exact F.muPick_nonchild hy
      have yu : y ≠ u := fun c => ne (by rw [c])
      have two : F.w y + F.w u ≤ F.mass p := by
        unfold mass
        rw [← sum_pair yu]
        refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => F.w_nonneg z
        rcases mem_insert.1 hz with rfl | hz
        · exact F.mem_ch.2 hy
        · rw [mem_singleton] at hz; subst hz; exact cu
      have := F.w_nonneg y
      have wy : F.w y = 0 := by linarith
      rw [F.muPick_child (F.mem_ch.2 hy), wy, zero_div]
  refine prod_eq_zero (mem_univ p) (F.kern_zero cu fun x c hx hc => ?_)
  rw [decide_eq_false t, pick x hx]
  unfold outv
  by_cases hq : 0 < F.q p
  · rw [if_pos hq]
    cases hd : decide (p ∈ T)
    · simp
    have : c = true := by
      by_contra cf
      have cf' : c = false := by simpa using cf
      apply hc
      rw [cf']
      simp only [muCoin, Bool.false_eq_true, if_false, wq hq]
      rw [div_self hq.ne', sub_self]
    simp [this]
  · rw [if_neg hq]
    cases hd : decide (p ∈ T)
    · simp
    have := pT (of_decide_eq_true hd)
    rw [w0 hq] at this
    exact absurd this (lt_irrefl 0)

/-- **The product formula for the selected edges.** -/
theorem edges_law {S : Finset (Sym2 V)} (hS : S ⊆ F.edges) :
    ∑ P : V → Option V, ∑ C : V → Bool, F.hw P C * (if (F.takenSet P C).image F.pe = S then 1 else 0) =
      fweight F.edges F.xw F.loc S := by
  set T := F.nonroot.filter (fun j => F.pe j ∈ S) with hT
  have hTn : ∀ j ∈ T, F.par j ≠ none := fun j hj => F.mem_nonroot.1 (mem_filter.1 hj).1
  have hST : ∀ j, F.par j ≠ none → (F.pe j ∈ S ↔ j ∈ T) := fun j hj => by
    rw [hT, mem_filter, F.mem_nonroot]
    exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩
  have img : T.image F.pe = S := by
    ext e
    rw [mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact (mem_filter.1 hj).2
    · intro he
      obtain ⟨j, hj, rfl⟩ := mem_image.1 (hS he)
      exact ⟨j, mem_filter.2 ⟨hj, he⟩, rfl⟩
  have nr : ∀ P C, ∀ j ∈ F.takenSet P C, F.par j ≠ none := by
    intro P C j hj c
    have := (mem_filter.1 hj).2
    rw [F.taken_root P C c] at this
    exact Bool.noConfusion this
  have iff : ∀ P C, (F.takenSet P C).image F.pe = S ↔ F.takenSet P C = T := by
    intro P C
    refine ⟨fun h => ?_, fun h => by rw [h, img]⟩
    ext j
    constructor
    · intro hj
      exact (hST j (nr P C j hj)).1 (h ▸ mem_image_of_mem _ hj)
    · intro hj
      have : F.pe j ∈ (F.takenSet P C).image F.pe := h.symm ▸ (hST j (hTn j hj)).2 hj
      obtain ⟨i, hi, e⟩ := mem_image.1 this
      rwa [F.pe_inj (nr P C i hi) (hTn j hj) e] at hi
  simp only [iff]
  rw [F.takenSet_law hTn]
  -- the denominator of `fweight`, vertex by vertex
  have den : ∏ e ∈ F.edges, edgeP F.xw e (e ∈ S) = ∏ u, (if u ∈ T then F.w u else 1 - F.w u) := by
    unfold edges
    rw [prod_image fun i hi j hj e => F.pe_inj (F.mem_nonroot.1 hi) (F.mem_nonroot.1 hj) e]
    rw [← prod_subset (subset_univ F.nonroot)]
    · refine prod_congr rfl fun j hj => ?_
      have hj' := F.mem_nonroot.1 hj
      unfold edgeP
      rw [F.xw_pe hj']
      exact if_congr (hST j hj') rfl rfl
    · intro u _ hu
      have r : F.par u = none := by
        by_contra c; exact hu (F.mem_nonroot.2 c)
      rw [if_neg fun c => hTn u c r, (F.root u r).1, sub_zero]
  unfold fweight
  rw [den]
  by_cases z : ∏ u, (if u ∈ T then F.w u else 1 - F.w u) = 0
  · rw [z, div_zero]
    obtain ⟨u, -, hu⟩ := prod_eq_zero_iff.1 z
    refine F.kern_prod_zero hTn (fun r => ?_) hu
    rw [if_neg fun c => hTn u c r, (F.root u r).1, sub_zero] at hu
    exact one_ne_zero hu
  · rw [eq_div_iff z, ← prod_mul_distrib]
    exact prod_congr rfl fun u _ => F.kern_loc hTn hST u

/-- **A reading selects the edges with the law `fweight` of the local laws.** -/
theorem reading_fweight {up down : List V} (O : F.Orders up down) (h : Finset (Sym2 V) → ℝ) :
    Dist.ex (F.runAll (trials up down) init) (fun r => h ((sel r.1).image F.pe)) =
      ∑ S ∈ F.edges.powerset, fweight F.edges F.xw F.loc S * h S := by
  rw [F.reading_law O (fun A _ => h (A.image F.pe))]
  have sub : ∀ P C, (F.takenSet P C).image F.pe ∈ F.edges.powerset := by
    intro P C
    refine mem_powerset.2 (image_subset_image fun j hj => F.mem_nonroot.2 fun c => ?_)
    have := (mem_filter.1 hj).2
    rw [F.taken_root P C c] at this
    exact Bool.noConfusion this
  have e : ∀ S ∈ F.edges.powerset, fweight F.edges F.xw F.loc S * h S =
      ∑ P : V → Option V, ∑ C : V → Bool,
        F.hw P C * (if (F.takenSet P C).image F.pe = S then 1 else 0) * h S := by
    intro S hS
    rw [← F.edges_law (mem_powerset.1 hS), sum_mul]
    exact sum_congr rfl fun P _ => sum_mul _ _ _
  rw [sum_congr rfl e]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_ite_eq F.edges.powerset, if_pos (sub P C)]

end SForest

/-! ## Rooting a forest -/

section Rooting

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Rooted (F : Finset (Sym2 V)) (R : V → Prop) (par : V → Option V) (depth : V → ℕ) : Prop where
  depth_par : ∀ v u, par v = some u → depth v = depth u + 1
  mem : ∀ v u, par v = some u → s(v, u) ∈ F
  cover : ∀ e ∈ F, ∃ v u, par v = some u ∧ e = s(v, u)
  root : ∀ v, par v = none → R v → deg F v = 0

private lemma not_mem_of_deg_zero {F : Finset (Sym2 V)} {c : V} (h : deg F c = 0) {e : Sym2 V}
    (he : e ∈ F) : c ∉ e := by
  intro hc
  unfold deg at h
  rw [card_eq_zero] at h
  have : e ∈ F.filter (fun e => c ∈ e) := mem_filter.2 ⟨he, hc⟩
  rw [h] at this
  exact notMem_empty _ this

/-- Hang the isolated vertex `c` below `p`. -/
private lemma attach {F : Finset (Sym2 V)} {R : V → Prop} {par : V → Option V} {depth : V → ℕ} {c p : V}
    (H : Rooted F R par depth) (hc : deg F c = 0) (cp : c ≠ p)
    (hp : par p = none → R p → deg (insert s(c, p) F) p = 0) :
    Rooted (insert s(c, p) F) R (Function.update par c (some p)) (Function.update depth c (depth p + 1)) := by
  have noc : ∀ e ∈ F, c ∉ e := fun e he => not_mem_of_deg_zero hc he
  have child : ∀ v u, par v = some u → v ≠ c ∧ u ≠ c := by
    intro v u h
    have m := H.mem v u h
    constructor
    · intro e; exact noc _ m (e ▸ Sym2.mem_mk_left _ _)
    · intro e; exact noc _ m (e ▸ Sym2.mem_mk_right _ _)
  have upd : ∀ v u, Function.update par c (some p) v = some u → (v = c ∧ u = p) ∨ (v ≠ c ∧ par v = some u) := by
    intro v u h
    rcases eq_or_ne v c with e | e
    · subst e
      rw [Function.update_self, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm⟩
    · rw [Function.update_of_ne e] at h
      exact Or.inr ⟨e, h⟩
  refine ⟨fun v u h => ?_, fun v u h => ?_, fun e he => ?_, fun v h r => ?_⟩
  · rcases upd v u h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b, Function.update_self, Function.update_of_ne cp.symm]
    · rw [Function.update_of_ne a, Function.update_of_ne (child v u b).2]
      exact H.depth_par v u b
  · rcases upd v u h with ⟨a, b⟩ | ⟨-, b⟩
    · rw [a, b]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (H.mem v u b)
  · rcases mem_insert.1 he with he | he
    · exact ⟨c, p, Function.update_self _ _ _, he⟩
    · obtain ⟨v, u, h, e'⟩ := H.cover e he
      exact ⟨v, u, by rw [Function.update_of_ne (child v u h).1]; exact h, e'⟩
  · have vc : v ≠ c := fun e => by
      rw [e, Function.update_self] at h; simp at h
    rw [Function.update_of_ne vc] at h
    rcases eq_or_ne v p with vp | vp
    · subst vp; exact hp h r
    have z := H.root v h r
    unfold deg at z ⊢
    rw [filter_insert, if_neg, z]
    rw [Sym2.mem_iff, not_or]
    exact ⟨vc, vp⟩

/-- A forest can be rooted so that no vertex of the independent set `R` is the root of a nontrivial tree. -/
theorem rooting {R : V → Prop} (F : Finset (Sym2 V)) (ac : IsAcyc F) (lo : IsLoopless F)
    (ind : ∀ a b, s(a, b) ∈ F → R a → R b → False) : ∃ par depth, Rooted F R par depth := by
  classical
  induction F using Finset.strongInduction with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => none, fun _ => 0, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
        fun e he => absurd he (notMem_empty _), fun v _ _ => by simp [deg]⟩
    obtain ⟨v, hv⟩ := ac F subset_rfl ne
    unfold deg at hv
    obtain ⟨e, he⟩ := card_eq_one.1 hv
    have em : e ∈ F.filter (fun e => v ∈ e) := by rw [he]; exact mem_singleton_self _
    obtain ⟨eF, ve⟩ := mem_filter.1 em
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 ve
    have vu : v ≠ u := fun c => lo _ eF (Sym2.mk_isDiag_iff.2 c)
    set F' := F.erase s(v, u) with hF'
    have sub : F' ⊂ F := erase_ssubset eF
    obtain ⟨par, depth, H⟩ := ih F' sub (fun S hS h => ac S (hS.trans (erase_subset _ _)) h)
      (fun e h => lo e (mem_of_mem_erase h)) (fun a b h => ind a b (mem_of_mem_erase h))
    have dv : deg F' v = 0 := by
      unfold deg
      rw [hF', filter_erase, he, erase_singleton, card_empty]
    have back : insert s(v, u) F' = F := insert_erase eF
    by_cases c : R u ∧ deg F' u = 0
    · have nv : ¬ R v := fun h => ind v u eF h c.1
      have := attach (c := u) (p := v) H c.2 vu.symm (fun _ r => absurd r nv)
      rw [Sym2.eq_swap, back] at this
      exact ⟨_, _, this⟩
    · have := attach (c := v) (p := u) H dv vu (fun h r => absurd ⟨r, H.root u h r⟩ c)
      rw [back] at this
      exact ⟨_, _, this⟩

end Rooting

/-! ## The forest of a selection datum -/

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

/-- **The reading of a selection datum.** For either parity (`side`), there is a rooted forest on the support of `x`
whose readings, in any allowed order, select the edges with the tree law. -/
theorem reading_of_datum (hD : DrawData B₀ M o k x Y BB) (small : qP n ≤ 1 / 36) (side : Bool) :
    ∃ (F : SForest (V n)) (par : V n → Sym2 (V n)), ParentOK x par ∧ F.edges = wsupp x ∧ F.pe = par ∧
      (∀ v, F.q v = if 1 < wdeg x v then wdeg x v - 1 else 0) ∧
      (∀ v, F.isP v = (decide (IsEvenV v) == side)) ∧
      (∀ v u, F.par v = some u → F.w v = x s(v, u)) ∧ (∀ v, F.w v + F.mass v = wdeg x v) ∧
      ∀ up down, F.Orders up down → ∀ h : Finset (Sym2 (V n)) → ℝ,
        Dist.ex (F.runAll (SForest.trials up down) SForest.init) (fun r => h ((SForest.sel r.1).image par)) =
          ∑ S ∈ (wsupp x).powerset, treeW x par S * h S := by
  classical
  have qsmall : ∀ v, 1 < wdeg x v → wdeg x v - 1 ≤ qP n := by
    intro v hv
    have : v ∈ holes M := by
      by_contra c
      exact absurd (hD.x_covered v c) (not_le.2 hv)
    have := hD.x_hole v this
    linarith
  obtain ⟨par, depth, H⟩ := rooting (R := fun v => 1 < wdeg x v) (wsupp x) hD.x_forest (supp_loopless hD)
    (fun a b h ha hb => by
      have hole : ∀ v, 1 < wdeg x v → v ∈ holes M := by
        intro v hv
        by_contra c
        exact absurd (hD.x_covered v c) (not_le.2 hv)
      exact holes_indep hD (supp_free hD h) (hole a ha) (hole b hb))
  set w : V n → ℝ := fun v => match par v with | some u => x s(v, u) | none => 0 with hw
  set q : V n → ℝ := fun v => if 1 < wdeg x v then wdeg x v - 1 else 0 with hq
  have w_some : ∀ v u, par v = some u → w v = x s(v, u) := fun v u h => by simp [hw, h]
  have w_none : ∀ v, par v = none → w v = 0 := fun v h => by simp [hw, h]
  have x0 : ∀ e, 0 ≤ x e := fun e => (hD.x_weight.nonneg e)
  -- the degree of `v` is the weight of its parent edge plus that of its children
  have deg_split : ∀ v, wdeg x v = w v + ∑ j ∈ univ.filter (fun j => par j = some v), w j := by
    intro v
    rw [wdeg_inc v]
    have inj : ∀ i ∈ univ.filter (fun j => par j = some v), ∀ j ∈ univ.filter (fun j => par j = some v),
        s(i, v) = s(j, v) → i = j := by
      intro i _ j _ e
      rcases Sym2.eq_iff.1 e with ⟨a, -⟩ | ⟨a, b⟩
      · exact a
      · exact a.trans b
    have kids : ∑ j ∈ univ.filter (fun j => par j = some v), w j =
        ∑ e ∈ (univ.filter (fun j => par j = some v)).image (fun j => s(j, v)), x e := by
      rw [sum_image inj]
      exact sum_congr rfl fun j hj => w_some j v (mem_filter.1 hj).2
    have inc_eq : inc (wsupp x) v =
        (match par v with | some u => {s(v, u)} | none => ∅) ∪
          (univ.filter (fun j => par j = some v)).image (fun j => s(j, v)) := by
      ext e
      rw [mem_inc, mem_union, mem_image]
      constructor
      · rintro ⟨he, hv⟩
        obtain ⟨a, b, hab, rfl⟩ := H.cover e he
        rcases Sym2.mem_iff.1 hv with c | c
        · subst c
          left
          rw [hab]; exact mem_singleton_self _
        · subst c
          exact Or.inr ⟨a, mem_filter.2 ⟨mem_univ _, hab⟩, rfl⟩
      · rintro (h | ⟨j, hj, rfl⟩)
        · cases hp : par v with
          | none => rw [hp] at h; exact absurd h (notMem_empty _)
          | some u =>
            rw [hp] at h
            rw [mem_singleton] at h
            subst h
            exact ⟨H.mem v u hp, Sym2.mem_mk_left _ _⟩
        · exact ⟨H.mem j v (mem_filter.1 hj).2, Sym2.mem_mk_right _ _⟩
    rw [inc_eq, kids, sum_union]
    · congr 1
      cases hp : par v with
      | none => simp [w_none v hp]
      | some u => simp [w_some v u hp]
    · rw [Finset.disjoint_left]
      intro e h1 h2
      cases hp : par v with
      | none => rw [hp] at h1; exact notMem_empty _ h1
      | some u =>
        rw [hp] at h1
        rw [mem_singleton] at h1
        obtain ⟨j, hj, e'⟩ := mem_image.1 h2
        have hj' := (mem_filter.1 hj).2
        rw [h1] at e'
        have d1 := H.depth_par v u hp
        have d2 := H.depth_par j v hj'
        rcases Sym2.eq_iff.1 e' with ⟨a, -⟩ | ⟨a, -⟩
        · rw [a] at d2; omega
        · rw [a] at d2; omega
  have root_low : ∀ v, par v = none → ¬ 1 < wdeg x v := by
    intro v h c
    have z := H.root v h c
    have : inc (wsupp x) v = ∅ := card_eq_zero.1 z
    rw [wdeg_inc v, this, sum_empty] at c
    linarith
  let F : SForest (V n) :=
    { par := par
      depth := depth
      depth_par := H.depth_par
      isP := fun v => decide (IsEvenV v) == side
      isP_par := by
        intro v u h
        have sg := Combined.sgn_adj (mem_freeE.1 (supp_free hD (H.mem v u h))).1
        have : IsEvenV v ↔ ¬ IsEvenV u := by
          unfold sgn at sg
          by_cases a : IsEvenV v <;> by_cases b : IsEvenV u
          · rw [if_pos a, if_pos b] at sg; norm_num at sg
          · exact ⟨fun _ => b, fun _ => a⟩
          · exact ⟨fun c => absurd c a, fun c => absurd b c⟩
          · rw [if_neg a, if_neg b] at sg; norm_num at sg
        by_cases b : IsEvenV u <;> cases side <;> simp [this, b]
      w := w
      q := q
      w_nonneg := by
        intro v
        cases hp : par v with
        | none => rw [w_none v hp]
        | some u => rw [w_some v u hp]; exact x0 _
      w_le := by
        intro v
        cases hp : par v with
        | none => rw [w_none v hp]; exact zero_le_one
        | some u => rw [w_some v u hp]; exact x_le_one hD (H.mem v u hp)
      q_nonneg := by
        intro v
        simp only [hq]
        split_ifs <;> linarith
      root := by
        intro v h
        exact ⟨w_none v h, if_neg (root_low v h)⟩
      ord := by
        intro v h
        rw [← deg_split v]
        simp only [hq] at h
        split_ifs at h with c
        · linarith
        · exact not_lt.1 c
      reg := by
        intro v h
        rw [← deg_split v]
        simp only [hq] at h ⊢
        split_ifs at h ⊢ with c
        · ring
        · exact absurd h (lt_irrefl 0)
      q_le := by
        intro v
        simp only [hq]
        split_ifs with c
        · cases hp : par v with
          | none => exact absurd c (root_low v hp)
          | some u => rw [w_some v u hp]; exact excess_le hD c (H.mem v u hp)
        · cases hp : par v with
          | none => rw [w_none v hp]
          | some u => rw [w_some v u hp]; exact x0 _
      q_small := by
        intro v _
        simp only [hq]
        split_ifs with c
        · exact (qsmall v c).trans small
        · norm_num }
  have Fpe : ∀ v u, par v = some u → F.pe v = s(v, u) := fun v u h => F.pe_of h
  have Fedges : F.edges = wsupp x := by
    ext e
    unfold SForest.edges
    rw [mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (F.mem_nonroot.1 hj)
      rw [Fpe j u hu]
      exact H.mem j u hu
    · intro he
      obtain ⟨a, b, hab, rfl⟩ := H.cover e he
      exact ⟨a, F.mem_nonroot.2 (show par a ≠ none by rw [hab]; simp), Fpe a b hab⟩
  have Fx : F.xw = x := by
    funext e
    by_cases he : e ∈ wsupp x
    · rw [← Fedges] at he
      obtain ⟨j, hj, rfl⟩ := mem_image.1 he
      have hj' := F.mem_nonroot.1 hj
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hj'
      rw [F.xw_pe hj', Fpe j u hu]
      exact w_some j u hu
    · have : x e = 0 := by
        by_contra c
        exact he (mem_wsupp.2 c)
      rw [this]
      unfold SForest.xw
      refine sum_eq_zero fun j hj => if_neg fun c => he ?_
      rw [← Fedges, ← c]
      exact mem_image_of_mem _ hj
  have pok : ParentOK x F.pe := by
    intro v hv
    cases hp : par v with
    | none => exact absurd hv (root_low v hp)
    | some u =>
      rw [mem_inc, Fpe v u hp]
      exact ⟨H.mem v u hp, Sym2.mem_mk_left _ _⟩
  have Floc : F.loc = treeLocal x F.pe := by
    funext v
    unfold SForest.loc treeLocal
    rw [Fedges, Fx]
    by_cases c : 1 < wdeg x v
    · have : 0 < F.q v := by change 0 < q v; simp only [hq, if_pos c]; linarith
      rw [if_pos this, if_pos c]
    · have : ¬ 0 < F.q v := by change ¬ 0 < q v; simp only [hq, if_neg c]; exact lt_irrefl 0
      rw [if_neg this, if_neg c]
  refine ⟨F, F.pe, pok, Fedges, rfl, fun _ => rfl, fun _ => rfl, w_some, fun v => (deg_split v).symm,
    fun up down O h => ?_⟩
  rw [F.reading_fweight O h, Fedges, Fx, Floc]
  rfl

end Combined.Draw
