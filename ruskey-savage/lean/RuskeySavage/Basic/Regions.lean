module

public import RuskeySavage.Basic.MaximalMatchings
public import RuskeySavage.Basic.Weights

@[expose] public section

/-!
# The cube, its regions, the detour lists

* Encoding of the cases: `o : Option (Fin n)`. `none` = one region (case (a)); `some s` = two regions
  separated by the vertical direction `s` (case (b)).
* `region o j`: the region of index `j`. With one region, `region none j` is the whole cube for both values
  of `j`; so "for each region" is written `∀ j : Bool` without loss.
* The lists 1 to 4 are sets of indices. A row of list 1, 2 or 3 is a direction; a row of list 4 is
  the edge `{x, x^i}`, represented by its end with `x_i = 0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- `v^i`: flip the coordinate `i`. -/
abbrev fl (i : Fin n) (v : V n) : V n := RuskeySavage.flip i v

/-- Parity sign `σ_v`. -/
def sgn (v : V n) : ℝ := if IsEvenV v then 1 else -1

/-- `R`: the free edges. -/
noncomputable def freeE (M : Finset (Sym2 (V n))) : Finset (Sym2 (V n)) := by
  classical exact univ.filter fun e => IsFree M e

/-- Number of free edges of direction `i`. -/
noncomputable def freeDir (M : Finset (Sym2 (V n))) (i : Fin n) : ℕ := Wcount M i

/-- The holes. -/
abbrev holes (M : Finset (Sym2 (V n))) : Finset (V n) := uncovered M

/-- The region of index `j`. -/
def region (o : Option (Fin n)) (j : Bool) : Finset (V n) :=
  univ.filter fun v => ∀ s, o = some s → v s = j

/-- Index of the region that contains `v` (`false` if there is only one region). -/
def regBit (o : Option (Fin n)) (v : V n) : Bool := match o with
  | none => false
  | some s => v s

/-- Horizontal directions. -/
def hdirs (o : Option (Fin n)) : Finset (Fin n) := univ.filter fun i => o ≠ some i

/-- Size `L = 2^d` of a region. -/
def regSize (o : Option (Fin n)) : ℕ := 2 ^ (hdirs o).card

/-- Vertical free edges (empty if there is only one region). -/
noncomputable def freeVert (M : Finset (Sym2 (V n))) (o : Option (Fin n)) :
    Finset (Sym2 (V n)) := by
  classical exact (freeE M).filter fun e => ∃ s, o = some s ∧ IsDir s e

/-- Horizontal free edges. -/
noncomputable def freeHor (M : Finset (Sym2 (V n))) (o : Option (Fin n)) :
    Finset (Sym2 (V n)) := by
  classical exact (freeE M).filter fun e => ∀ s, o = some s → ¬ IsDir s e

/-- Cases (a) and (b) of the three-case proposition. -/
def InCase (M : Finset (Sym2 (V n))) (o : Option (Fin n)) : Prop := match o with
  | none => ∀ i, (2 : ℝ) ^ n / 100 ≤ freeDir M i
  | some s => (2 : ℝ) ^ (freeExp * n) ≤ freeDir M s ∧ (freeDir M s : ℝ) < (2 : ℝ) ^ n / 100

/-- `t_i(x)`: number of prescribed translates of `{x, x^i}` in the region. -/
def tcount (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i : Fin n) (x : V n) : ℕ :=
  ((hdirs o).filter fun j => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M).card

/-- The pair `{x, x^i}`, free or prescribed, is *good*: `t_i(x) ≤ d/2`. -/
def GoodPair (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i : Fin n) (x : V n) : Prop :=
  i ∈ hdirs o ∧ 2 * tcount M o i x ≤ (hdirs o).card

/-- `x x^i` is an edge of the detour graph: free, horizontal, `t_i(x) ≤ n/4`. -/
def Detour (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i : Fin n) (x : V n) : Prop :=
  i ∈ hdirs o ∧ s(x, fl i x) ∈ freeE M ∧ 4 * tcount M o i x ≤ n

open Classical in
/-- List 1, index `x`: rows `x^i` with `x x^i` in the detour graph. -/
noncomputable def list1 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (x : V n) :
    Finset (Fin n) := univ.filter fun i => Detour M o i x

open Classical in
/-- List 2, index the pair `{x, x^i}`: rows `x^j, x^{ij}`. -/
noncomputable def list2 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i : Fin n) (x : V n) :
    Finset (Fin n) :=
  univ.filter fun j => j ≠ i ∧ Detour M o j x ∧ Detour M o j (fl i x) ∧
    s(fl j x, fl i (fl j x)) ∈ freeE M

open Classical in
/-- List 3, indices `x`, `a = x^i`, `b = x^{i'}`: rows `a^j, x^j, b^j`. -/
noncomputable def list3 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i i' : Fin n) (x : V n) :
    Finset (Fin n) :=
  univ.filter fun j => j ∈ hdirs o ∧ j ≠ i ∧ j ≠ i' ∧
    s(fl i x, fl j (fl i x)) ∈ freeE M ∧ s(fl j (fl i x), fl j x) ∈ freeE M ∧
    s(fl j x, fl j (fl i' x)) ∈ freeE M ∧ s(fl j (fl i' x), fl i' x) ∈ freeE M

open Classical in
/-- List 4 of the region `j`, direction `i`: free rows `{x, x^i}`, `x` being the end with `x_i = 0`. -/
noncomputable def list4 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool) (i : Fin n) :
    Finset (V n) :=
  univ.filter fun x => x ∈ region o j ∧ x i = false ∧ s(x, fl i x) ∈ freeE M

/-! ## Checks -/

lemma mem_freeE {M : Finset (Sym2 (V n))} {e : Sym2 (V n)} :
    e ∈ freeE M ↔ e ∈ (Q n).edgeSet ∧ e ∉ M := by
  classical
  unfold freeE
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma mem_region {o : Option (Fin n)} {j : Bool} {v : V n} :
    v ∈ region o j ↔ ∀ s, o = some s → v s = j := by simp [region]

@[simp] lemma region_none (j : Bool) : region (none : Option (Fin n)) j = univ := by
  ext v; simp [mem_region]

@[simp] lemma mem_region_some {s : Fin n} {j : Bool} {v : V n} :
    v ∈ region (some s) j ↔ v s = j := by simp [mem_region]

/-- Every vertex is in the region of its index. -/
lemma mem_region_regBit (o : Option (Fin n)) (v : V n) : v ∈ region o (regBit o v) := by
  cases o <;> simp [regBit]

lemma regBit_of_mem {o : Option (Fin n)} {s : Fin n} (ho : o = some s) {j : Bool} {v : V n}
    (h : v ∈ region o j) : regBit o v = j := by
  subst ho; simpa [regBit] using h

@[simp] lemma mem_hdirs {o : Option (Fin n)} {i : Fin n} : i ∈ hdirs o ↔ o ≠ some i := by
  simp [hdirs]

/-- Check: a region `region o j` has `L = regSize o` vertices. -/
theorem card_region (o : Option (Fin n)) (j : Bool) : (region o j).card = regSize o := by
  unfold regSize
  cases o with
  | none =>
    rw [region_none, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp [hdirs]
  | some s =>
    have h1 : (hdirs (some s)).card = n - 1 := by
      have : hdirs (some s) = univ.erase s := by ext i; simp [hdirs, eq_comm]
      rw [this, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
    have h2 : (region (some s) j).card = (region (some s) (!j)).card :=
      card_bij (fun v _ => RuskeySavage.flip s v)
        (fun v hv => by
          rw [mem_region_some] at hv ⊢; rw [flip_apply_self, hv])
        (fun v _ w _ h => by simpa using congrArg (RuskeySavage.flip s) h)
        (fun w hw => ⟨RuskeySavage.flip s w, by
          rw [mem_region_some] at hw ⊢; rw [flip_apply_self, hw]; simp, by simp⟩)
    have h3 : (region (some s) j).card + (region (some s) (!j)).card = 2 ^ n := by
      rw [← card_union_of_disjoint]
      · have : region (some s) j ∪ region (some s) (!j) = univ := by
          ext v; simp only [mem_union, mem_region_some, mem_univ, iff_true]
          cases v s <;> cases j <;> simp
        rw [this, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      · rw [Finset.disjoint_left]
        intro v hv hv'
        rw [mem_region_some] at hv hv'
        rw [hv] at hv'; cases j <;> simp at hv'
    have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; have := s.2; omega
    rw [h1]
    omega

/-- A horizontal direction does not change the region. -/
lemma fl_mem_region {o : Option (Fin n)} {i : Fin n} (hi : i ∈ hdirs o) {j : Bool} {v : V n} :
    fl i v ∈ region o j ↔ v ∈ region o j := by
  rw [mem_region, mem_region]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have : s ≠ i := fun h => (mem_hdirs.1 hi) (h ▸ hs)
  rw [fl, flip_apply_ne this]

lemma regBit_fl {o : Option (Fin n)} {i : Fin n} (hi : i ∈ hdirs o) (v : V n) :
    regBit o (fl i v) = regBit o v := by
  cases o with
  | none => rfl
  | some s =>
    have : s ≠ i := fun h => (mem_hdirs.1 hi) (h ▸ rfl)
    simp [regBit, fl, flip_apply_ne this]

lemma sgn_fl (i : Fin n) (v : V n) : sgn (fl i v) = -sgn v := by
  unfold sgn
  have h := CubeParity.even_flip i v
  by_cases hv : IsEvenV v
  · rw [if_neg (fun h' => h.1 h' hv), if_pos hv]
  · rw [if_pos (h.2 hv), if_neg hv, neg_neg]

/-- The sign changes along every edge of the cube. -/
lemma sgn_adj {u v : V n} (h : (Q n).Adj u v) : sgn u = -sgn v := by
  obtain ⟨i, rfl⟩ := adj_iff_flip.1 h
  rw [show RuskeySavage.flip i u = fl i u from rfl, sgn_fl, neg_neg]

lemma isDir_mk_iff {i s : Fin n} {v : V n} : IsDir s s(v, fl i v) ↔ s = i := by
  constructor
  · rintro ⟨w, hw⟩
    rcases Sym2.eq_iff.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h2; exact (flip_inj_left h2).symm
    · rw [← h2] at h1
      have h3 : v = RuskeySavage.flip s (fl i v) := h1
      have h4 : RuskeySavage.flip s v = fl i v :=
        (congrArg (RuskeySavage.flip s) h3).trans (RuskeySavage.flip_flip s _)
      exact flip_inj_left h4
  · rintro rfl; exact ⟨v, rfl⟩

/-- A horizontal free edge is `{v, v^i}` with `i` horizontal. -/
lemma mem_freeHor_mk {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {i : Fin n} {v : V n} :
    s(v, fl i v) ∈ freeHor M o ↔ s(v, fl i v) ∈ freeE M ∧ i ∈ hdirs o := by
  classical
  unfold freeHor
  rw [mem_filter, mem_hdirs]
  refine and_congr_right fun _ => ⟨fun h ho => h i ho (isDir_mk_iff.2 rfl), fun h s hs hd => h ?_⟩
  rw [hs, isDir_mk_iff.1 hd]

/-- `t_i(x) = t_i(x^i)`: "good" depends only on the pair. -/
lemma tcount_fl (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i : Fin n) (x : V n) :
    tcount M o i (fl i x) = tcount M o i x := by
  unfold tcount
  congr 1
  refine filter_congr fun j _ => and_congr_right fun hji => ?_
  have hc : fl j (fl i x) = fl i (fl j x) := by
    funext k
    simp only [fl, RuskeySavage.flip, Function.update_apply]
    by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp_all
  rw [hc]
  simp only [fl, RuskeySavage.flip_flip]
  rw [Sym2.eq_swap]

lemma GoodPair.symm {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {i : Fin n} {x : V n}
    (h : GoodPair M o i x) : GoodPair M o i (fl i x) := ⟨h.1, by rw [tcount_fl]; exact h.2⟩

/-- Check: `t_i ≤ n/4` implies `t_i ≤ d/2`; a detour edge is a good pair (part (i) of the lemma on the lists). -/
theorem Detour.goodPair (hn : 2 ≤ n) {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {i : Fin n}
    {x : V n} (h : Detour M o i x) : GoodPair M o i x := by
  refine ⟨h.1, ?_⟩
  have h4 := h.2.2
  have hd : n - 1 ≤ (hdirs o).card := by
    cases o with
    | none => simp [hdirs]
    | some s =>
      have : hdirs (some s) = univ.erase s := by
        ext i; simp [hdirs, eq_comm]
      rw [this, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
  omega

end Combined
