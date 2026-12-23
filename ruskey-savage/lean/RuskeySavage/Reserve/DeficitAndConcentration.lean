module

public import RuskeySavage.Reserve.Columns
public import RuskeySavage.Reserve.Matrices

@[expose] public section

/-!
# Deficit and concentration of the columns
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Reserve

open Finset SimpleGraph RuskeySavage Combined.Ranks Filter Topology Matrix

noncomputable section

open Classical

variable {n : ℕ}

/-- `v ∈ S_i`: the translation in direction `i` gives an edge at `v`. -/
def SS (M : Finset (Sym2 (V n))) (i : Fin n) (v : V n) : Prop :=
  ∃ e, (e, i) ∈ T M ∧ fl i v ∈ e

open Classical in
/-- The admitted edges. -/
def Adm (M : Finset (Sym2 (V n))) (i : Fin n) : Finset (Sym2 (V n)) :=
  (freeE M).filter fun e => ¬ IsDir i e ∧ ∀ v ∈ e, SS M i v

lemma mem_Adm {M : Finset (Sym2 (V n))} {i : Fin n} {e : Sym2 (V n)} :
    e ∈ Adm M i ↔ e ∈ freeE M ∧ ¬ IsDir i e ∧ ∀ v ∈ e, SS M i v := by
  classical
  unfold Adm
  rw [mem_filter]

/-- The weights `p^i`: degree one on `S_i`, limits of scalings on the admitted edges. -/
structure Scaled (M : Finset (Sym2 (V n))) (p : Fin n → Sym2 (V n) → ℝ) : Prop where
  weight : ∀ i, IsWeight (Adm M i) (p i)
  deg : ∀ i v, wdeg (p i) v = chi (SS M i v)
  lim : ∀ i, ∃ a : ℕ → V n → ℝ, ∀ u v, s(u, v) ∈ Adm M i →
    Tendsto (fun k => Real.exp (a k u + a k v)) atTop (𝓝 (p i s(u, v)))

/-! ## The signed matrix on the columns -/

/-- Columns of direction `i`, named by their position with bit `i` zero. -/
abbrev Col (i : Fin n) := {y : V n // y i = false}

/-- The column of `v`. -/
def col (i : Fin n) (v : V n) : Col i :=
  ⟨if v i = true then fl i v else v, by
    split_ifs with h
    · simp [fl, RuskeySavage.flip, h]
    · simpa using h⟩

lemma col_cases (i : Fin n) (v : V n) : (col i v).1 = v ∨ (col i v).1 = fl i v := by
  unfold col; dsimp only; split_ifs
  exacts [Or.inr rfl, Or.inl rfl]

lemma col_self (i : Fin n) (y : Col i) : col i y.1 = y := by
  apply Subtype.ext
  unfold col; dsimp only
  rw [if_neg (by simp [y.2])]

lemma col_fl (i : Fin n) (v : V n) : col i (fl i v) = col i v := by
  apply Subtype.ext
  have h : (fl i v) i = !v i := by simp [fl, RuskeySavage.flip]
  unfold col; dsimp only
  cases hv : v i <;> simp [h, hv, fl_fl]

lemma col_eq {i : Fin n} {v w : V n} (h : col i v = col i w) : v = w ∨ v = fl i w := by
  have h1 := col_cases i v
  have h2 := col_cases i w
  rw [h] at h1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.symm.trans h2)
  · exact Or.inr (h1.symm.trans h2)
  · have := h1.symm.trans h2
    exact Or.inr (by rw [← this, fl_fl])
  · exact Or.inl (fl_inj i (h1.symm.trans h2))

lemma col_fl_ne {i j : Fin n} (hj : j ≠ i) (v : V n) : (col i (fl j v)).1 = fl j (col i v).1 := by
  have h : (fl j v) i = v i := by simp [fl, RuskeySavage.flip, hj.symm]
  unfold col; dsimp only
  rw [h]
  split_ifs
  · rw [fl_comm]
  · rfl

/-- Sum over positions of a function of the column. -/
lemma sum_col (i : Fin n) (f : Col i → ℝ) : ∑ v, f (col i v) = 2 * ∑ y, f y := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := col i) (fun _ _ => mem_univ _),
    mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h : univ.filter (fun v => col i v = y) = {y.1, fl i y.1} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      exact col_eq (h.trans (col_self i y).symm)
    · rintro (rfl | rfl)
      · exact col_self i y
      · rw [col_fl]; exact col_self i y
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, h,
    card_pair (fl_ne i y.1).symm, two_nsmul, two_mul]

lemma cnt_col (i : Fin n) (P : V n → Prop) (hP : ∀ v, P (fl i v) ↔ P v)
    [Fintype {y : Col i // P y.1}] : cnt P = 2 * (Fintype.card {y : Col i // P y.1} : ℝ) := by
  have h : ∀ v, chi (P v) = chi (P (col i v).1) := fun v => by
    rcases col_cases i v with h | h
    · rw [h]
    · rw [h]
      by_cases hv : P v
      · rw [chi_pos hv, chi_pos ((hP v).2 hv)]
      · rw [chi_neg hv, chi_neg fun c => hv ((hP v).1 c)]
  unfold cnt
  rw [sum_congr rfl fun v _ => h v, sum_col i fun y => chi (P y.1), Fintype.card_subtype]
  congr 1
  unfold chi
  rw [sum_boole]

/-- The sign of the step `j` from `y`. -/
def sg (i j : Fin n) (y : V n) : ℝ :=
  ∏ k ∈ univ.filter (fun k => k < j ∧ k ≠ i), if y k = true then -1 else 1

lemma sg_sq (i j : Fin n) (y : V n) : sg i j y * sg i j y = 1 := by
  unfold sg
  rw [← prod_mul_distrib]
  exact prod_eq_one fun k _ => by split_ifs <;> norm_num

lemma sg_fl (i j k : Fin n) (y : V n) :
    sg i j (fl k y) = sg i j y * (if k < j ∧ k ≠ i then -1 else 1) := by
  have h : ∀ l, (if (fl k y) l = true then (-1 : ℝ) else 1)
      = (if y l = true then (-1 : ℝ) else 1) * (if l = k then -1 else 1) := by
    intro l
    by_cases hl : l = k
    · subst hl
      cases h : y l <;> simp [fl, RuskeySavage.flip, h]
    · simp [fl, RuskeySavage.flip, hl]
  unfold sg
  rw [prod_congr rfl fun l _ => h l, prod_mul_distrib, prod_ite_eq']
  simp

lemma sg_fl_self (i j : Fin n) (y : V n) : sg i j (fl j y) = sg i j y := by
  rw [sg_fl, if_neg (fun h => lt_irrefl _ h.1), mul_one]

lemma sg_anti {i j k : Fin n} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) (y : V n) :
    sg i j y * sg i k (fl j y) + sg i k y * sg i j (fl k y) = 0 := by
  rw [sg_fl, sg_fl]
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [if_pos ⟨h, hj⟩, if_neg (fun c => lt_asymm h c.1)]
    ring
  · rw [if_neg (fun c => lt_asymm h c.1), if_pos ⟨h, hk⟩]
    ring

/-- The signed adjacency matrix of the columns. -/
def Gs (i : Fin n) (y z : Col i) : ℝ :=
  ∑ j ∈ univ.erase i, if z.1 = fl j y.1 then sg i j y.1 else 0

lemma Gs_step {i j : Fin n} (hj : j ≠ i) {y z : Col i} (h : z.1 = fl j y.1) :
    Gs i y z = sg i j y.1 := by
  unfold Gs
  rw [sum_eq_single j, if_pos h]
  · intro k _ hk
    exact if_neg fun c => hk (fl_dir_inj (c.symm.trans h))
  · intro c; exact absurd (mem_erase.2 ⟨hj, mem_univ _⟩) c

lemma Gs_ne {i : Fin n} {y z : Col i} (h : Gs i y z ≠ 0) : ∃ j, j ≠ i ∧ z.1 = fl j y.1 := by
  obtain ⟨j, hj, h'⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨j, ne_of_mem_erase hj, ?_⟩
  by_contra c
  exact h' (if_neg c)

lemma Gs_comm (i : Fin n) (y z : Col i) : Gs i y z = Gs i z y := by
  refine sum_congr rfl fun j _ => ?_
  by_cases h : z.1 = fl j y.1
  · have h' : y.1 = fl j z.1 := by rw [h, fl_fl]
    rw [if_pos h, if_pos h', h, sg_fl_self]
  · rw [if_neg h, if_neg fun c => h (by rw [c, fl_fl])]

/-- `G* G* = (n - 1) I`. -/
lemma Gs_orth (i : Fin n) (z z' : Col i) :
    ∑ y, Gs i y z * Gs i y z' = if z = z' then (n : ℝ) - 1 else 0 := by
  have h1 : ∑ y, Gs i y z * Gs i y z' = ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i,
      if z'.1 = fl k (fl j z.1) then sg i j z.1 * sg i k (fl j z.1) else 0 := by
    have e : ∀ y, Gs i y z * Gs i y z' = ∑ j ∈ univ.erase i,
        (if y = col i (fl j z.1) then sg i j z.1 * Gs i y z' else 0) := by
      intro y
      rw [Gs_comm i y z]
      unfold Gs
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hj' := ne_of_mem_erase hj
      have hc : (col i (fl j z.1)).1 = fl j z.1 := by
        rw [col_fl_ne hj', col_self]
      by_cases h : y.1 = fl j z.1
      · have : y = col i (fl j z.1) := Subtype.ext (h.trans hc.symm)
        rw [if_pos h, if_pos this]
      · have : y ≠ col i (fl j z.1) := fun c => h (by rw [c, hc])
        rw [if_neg h, if_neg this, zero_mul]
    rw [sum_congr rfl fun y _ => e y, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' := ne_of_mem_erase hj
    have hc : (col i (fl j z.1)).1 = fl j z.1 := by rw [col_fl_ne hj', col_self]
    rw [sum_ite_eq', if_pos (mem_univ _)]
    unfold Gs
    rw [hc, mul_sum]
    exact sum_congr rfl fun k _ => by rw [mul_ite, mul_zero]
  rw [h1]
  split_ifs with h
  · subst h
    have : ∀ j ∈ univ.erase i, ∑ k ∈ univ.erase i,
        (if z.1 = fl k (fl j z.1) then sg i j z.1 * sg i k (fl j z.1) else 0) = 1 := by
      intro j hj
      rw [sum_eq_single j]
      · rw [if_pos (fl_fl _ _).symm, sg_fl_self, sg_sq]
      · intro k _ hk
        refine if_neg fun c => hk (fl_dir_inj (v := fl j z.1) ?_)
        rw [fl_fl]; exact c.symm
      · exact fun c => absurd hj c
    rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_sub (by have := i.2; omega), Nat.cast_one]
  · rw [← sum_product']
    refine sum_involution (fun q _ => (q.2, q.1)) (fun q hq => ?_) (fun q _ hne => ?_)
      (fun q hq => ?_) (fun q _ => rfl)
    · obtain ⟨j, k⟩ := q
      rw [mem_product] at hq
      have hj := ne_of_mem_erase hq.1
      have hk := ne_of_mem_erase hq.2
      dsimp only
      rw [fl_comm k j z.1]
      split_ifs with c
      · have hjk : j ≠ k := by
          rintro rfl
          rw [fl_fl] at c
          exact h (Subtype.ext c.symm)
        exact sg_anti hj hk hjk _
      · exact add_zero 0
    · obtain ⟨j, k⟩ := q
      intro c
      have hjk : k = j := (Prod.mk.inj c).1
      subst hjk
      dsimp only at hne
      rw [fl_fl] at hne
      exact hne (if_neg fun c' => h (Subtype.ext c'.symm))
    · rw [mem_product] at hq ⊢
      exact ⟨hq.2, hq.1⟩

/-- The sign rule. -/
lemma Gs_sign {i : Fin n} {y y' z z' : Col i} (hy : y ≠ y') (hz : z ≠ z') :
    Gs i y z * Gs i y' z * (Gs i y z' * Gs i y' z') ≤ 0 := by
  by_cases h : Gs i y z * Gs i y' z * (Gs i y z' * Gs i y' z') = 0
  · rw [h]
  have h1 : Gs i y z ≠ 0 := fun c => h (by rw [c]; ring)
  have h2 : Gs i y' z ≠ 0 := fun c => h (by rw [c]; ring)
  have h3 : Gs i y z' ≠ 0 := fun c => h (by rw [c]; ring)
  have h4 : Gs i y' z' ≠ 0 := fun c => h (by rw [c]; ring)
  obtain ⟨j, hj, e1⟩ := Gs_ne h1
  obtain ⟨k, hk, e3⟩ := Gs_ne h3
  rw [Gs_comm] at h2 h4
  obtain ⟨j', hj', e2⟩ := Gs_ne h2
  obtain ⟨k', hk', e4⟩ := Gs_ne h4
  have hjk : j ≠ k := fun c => hz (Subtype.ext (by rw [e1, e3, c]))
  have hjj : j' ≠ j := fun c => hy (Subtype.ext (by rw [e2, c, e1, fl_fl]))
  have hkk : k' ≠ k := fun c => hy (Subtype.ext (by rw [e4, c, e3, fl_fl]))
  -- the two paths from `y` to `y'`
  have e : fl j' (fl j y.1) = fl k' (fl k y.1) := by rw [← e1, ← e3, ← e2, ← e4]
  have hj'k : j' = k := by
    by_contra c
    by_cases c' : j' = k'
    · rw [← c'] at e
      exact hjk (fl_dir_inj (fl_inj j' e))
    · have := congrFun e j'
      simp [fl, RuskeySavage.flip, hjj, c, c'] at this
  have hk'j : k' = j := by
    subst hj'k
    by_contra c
    have := congrFun e k'
    have c' : k' ≠ j' := hkk
    simp [fl, RuskeySavage.flip, c, c'] at this
  subst j' k'
  have v1 : Gs i y z = sg i j y.1 := Gs_step hj e1
  have v3 : Gs i y z' = sg i k y.1 := Gs_step hk e3
  have v2 : Gs i y' z = sg i k (fl j y.1) := by
    rw [Gs_comm, Gs_step hk e2, e1]
  have v4 : Gs i y' z' = sg i j (fl k y.1) := by
    rw [Gs_comm, Gs_step hj e4, e3]
  rw [v1, v2, v3, v4]
  have a := sg_anti hj hk hjk y.1
  have : sg i k y.1 * sg i j (fl k y.1) = -(sg i j y.1 * sg i k (fl j y.1)) := by linarith
  rw [this, mul_neg]
  exact neg_nonpos.2 (mul_self_nonneg _)

/-! ## The lemma -/

variable (X : Cut n)

open Classical in
/-- `L = I \ V(A)`. -/
def Cut.L : Finset (V n) := X.I.filter fun w => ¬ X.Ap w

lemma Cut.mem_L {w : V n} : w ∈ X.L ↔ w ∈ X.I ∧ ¬ X.Ap w := by
  classical
  unfold Cut.L
  rw [mem_filter]

/-- `v ∈ Z_i ∩ V(T₀)`. -/
def Cut.ZT (i : Fin n) (v : V n) : Prop := X.T0 v ∧ X.out (fl i v) ∧ ¬ X.par i v

/-- `|Z_i|`. -/
def Cut.Zc (i : Fin n) : ℝ := cnt fun v => X.out v ∧ X.out (fl i v) ∧ ¬ X.par i v

variable (p : Fin n → Sym2 (V n) → ℝ)

def Cut.cc (i : Fin n) (w : V n) : ℝ := ∑ v, chi (X.ZT i v) * p i s(v, w)

def Cut.Bi (i : Fin n) : ℝ := ∑ w ∈ X.L, X.cc p i w

def Cut.Fi (i : Fin n) : ℝ := ∑ w ∈ X.L, ∑ v, chi (X.ZT i v) * p i s(v, w) ^ 2

def Cut.Hi (i : Fin n) : ℝ := ∑ w ∈ X.L, X.cc p i w * (1 - X.cc p i w)

variable {p} (hp : Scaled X.M p)

include hp in
lemma Cut.p_nonneg (i : Fin n) (e : Sym2 (V n)) : 0 ≤ p i e := (hp.weight i).nonneg e

include hp in
/-- A nonzero weight is on an admitted edge. -/
lemma Cut.p_adm {i : Fin n} {v w : V n} (h : p i s(v, w) ≠ 0) :
    s(v, w) ∈ freeE X.M ∧ (∃ j, j ≠ i ∧ v = fl j w) ∧ SS X.M i v ∧ SS X.M i w := by
  have h1 := mem_Adm.1 ((hp.weight i).mem_of_ne h)
  have hadj : (Q n).Adj w v := (mem_freeE.1 h1.1).1.symm
  obtain ⟨j, hj⟩ := adj_dir hadj
  refine ⟨h1.1, ⟨j, ?_, hj⟩, h1.2.2 v (Sym2.mem_mk_left _ _), h1.2.2 w (Sym2.mem_mk_right _ _)⟩
  rintro rfl
  refine h1.2.1 ?_
  rw [hj, Sym2.eq_swap]
  exact ⟨w, rfl⟩

include hp in
lemma Cut.sum_p_le (i : Fin n) (v : V n) (s : Finset (V n)) : ∑ w ∈ s, p i s(v, w) ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => X.p_nonneg hp _ _).trans ?_
  change wdeg (p i) v ≤ 1
  rw [hp.deg]
  exact chi_le_one _

/-! ### Missing mass -/

include hp in
lemma Cut.deficit (i : Fin n) : X.Zc i - 6 * X.Dd i ≤ X.Bi p i ∧ X.Bi p i ≤ X.Zc i := by
  classical
  have p0 := X.p_nonneg hp i
  have B_eq : X.Bi p i = ∑ v, chi (X.ZT i v) * ∑ w ∈ X.L, p i s(v, w) := by
    unfold Cut.Bi Cut.cc
    rw [sum_comm]
    exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm
  constructor
  swap
  · rw [B_eq]
    refine sum_le_sum fun v _ => ?_
    by_cases h : X.ZT i v
    · rw [chi_pos h, one_mul, chi_pos ⟨h.1.1, h.2.1, h.2.2⟩]
      exact X.sum_p_le hp i v _
    · rw [chi_neg h, zero_mul]
      exact chi_nonneg _
  set pA : V n → ℝ := fun v => ∑ w, chi (X.Ap w) * p i s(v, w) with hpA
  set pO : V n → ℝ := fun v => ∑ w, chi (X.out w) * p i s(v, w) with hpO
  have split : ∀ v, chi (SS X.M i v) = (∑ w ∈ X.L, p i s(v, w)) + pA v + pO v := by
    intro v
    rw [← hp.deg i v, ← sum_chi_mul X.L]
    unfold wdeg
    rw [hpA, hpO]
    simp only [← sum_add_distrib, ← add_mul]
    refine sum_congr rfl fun w _ => ?_
    have : chi (w ∈ X.L) + chi (X.Ap w) + chi (X.out w) = 1 := by
      by_cases h1 : w ∈ X.I <;> by_cases h2 : X.Ap w
      · rw [chi_neg (fun c => (X.mem_L.1 c).2 h2), chi_pos h2,
          chi_neg (show ¬ X.out w from not_not_intro h1)]; ring
      · rw [chi_pos (X.mem_L.2 ⟨h1, h2⟩), chi_neg h2,
          chi_neg (show ¬ X.out w from not_not_intro h1)]; ring
      · exact absurd h2.1 h1
      · rw [chi_neg (fun c => h1 (X.mem_L.1 c).1), chi_neg h2, chi_pos (show X.out w from h1)]; ring
    rw [this, one_mul]
  have pA0 : ∀ v, 0 ≤ pA v := fun v => sum_nonneg fun _ _ => mul_nonneg (chi_nonneg _) (p0 _)
  have pO0 : ∀ v, 0 ≤ pO v := fun v => sum_nonneg fun _ _ => mul_nonneg (chi_nonneg _) (p0 _)
  -- (a) the positions of `Z_i` outside `S_i ∩ V(T₀)`
  have ha : X.Zc i ≤ cnt (fun v => X.ZT i v ∧ SS X.M i v) + cnt (X.lc i) + cnt (X.lc i)
      + cnt (X.Qc i) := by
    rw [← cnt_invol (fl i) (fl_fl i) (X.Qc i)]
    conv_rhs => arg 1; arg 2; rw [← cnt_invol (fl i) (fl_fl i) (X.lc i)]
    unfold Cut.Zc cnt
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have n1 := chi_nonneg (X.ZT i v ∧ SS X.M i v)
    have n2 := chi_nonneg (X.lc i v)
    have n3 := chi_nonneg (X.lc i (fl i v))
    have n4 := chi_nonneg (X.Qc i (fl i v))
    by_cases h : X.out v ∧ X.out (fl i v) ∧ ¬ X.par i v
    swap
    · rw [chi_neg h]; linarith
    rw [chi_pos h]
    obtain ⟨o1, o2, np⟩ := h
    by_cases t1 : X.T0 v
    swap
    · rw [chi_pos (show X.lc i v from ⟨o1, o2, t1⟩)]; linarith
    by_cases t2 : X.T0 (fl i v)
    swap
    · rw [chi_pos (show X.lc i (fl i v) from ⟨o2, by rwa [fl_fl], t2⟩)]; linarith
    have hm := X.pt_mem t2.2.1
    set u := X.pt (fl i v) with hu
    have huv : u ≠ v := by
      intro c
      rw [c, Sym2.eq_swap] at hm
      exact np ⟨t1.2.1, X.pt_eq hm⟩
    have np' : ¬ X.par i (fl i v) := by
      intro c
      have := c.2
      rw [fl_fl] at this
      exact huv this
    by_cases o3 : X.out (fl i u)
    · rw [chi_pos (show X.Qc i (fl i v) from ⟨t2, np', by rwa [fl_fl], o3⟩)]; linarith
    have hS : SS X.M i v := by
      refine ⟨s(fl i v, u), mem_T.2 ⟨hm, ?_, ?_⟩, Sym2.mem_mk_left _ _⟩
      · rw [isDir_iff, fl_fl]; exact huv
      · change s(fl i (fl i v), fl i u) ∉ X.M
        rw [fl_fl]
        intro c
        have := X.pt_eq c
        exact o3 (this ▸ t1.2.2)
    rw [chi_pos (show X.ZT i v ∧ SS X.M i v from ⟨⟨t1, o2, np⟩, hS⟩)]; linarith
  -- the partner in `J_i`
  set Jp : V n → V n := fun v => fl i (X.pt (fl i v)) with hJp
  have Jfacts : ∀ v, SS X.M i v → s(fl i v, X.pt (fl i v)) ∈ X.M ∧ X.pt (fl i v) ≠ v ∧
      s(v, Jp v) ∈ freeE X.M ∧ SS X.M i (Jp v) ∧ Jp (Jp v) = v := by
    intro v hv
    obtain ⟨e, he, hm⟩ := hv
    have hT := mem_T.1 he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hm
    have hmem : s(fl i v, w) ∈ X.M := hw ▸ hT.1
    have hpt : X.pt (fl i v) = w := X.pt_eq hmem
    have htr : tr i e = s(v, fl i w) := by
      rw [hw]; change s(fl i (fl i v), fl i w) = _
      rw [fl_fl]
    have hfree := img_free X.hM (t := (e, i)) he
    change tr i e ∈ freeE X.M at hfree
    rw [htr] at hfree
    have hwv : w ≠ v := by
      intro c
      exact hT.2.1 (by rw [hw, c]; exact ⟨v, Sym2.eq_swap⟩)
    have hJ : Jp v = fl i w := by simp only [hJp, hpt]
    refine ⟨hpt ▸ hmem, hpt ▸ hwv, hJ ▸ hfree, ?_, ?_⟩
    · rw [hJ]
      refine ⟨e, he, ?_⟩
      rw [fl_fl, hw]
      exact Sym2.mem_mk_right _ _
    · have : X.pt w = fl i v := X.pt_eq (by rw [Sym2.eq_swap]; exact hmem)
      rw [hJ]
      simp only [hJp, fl_fl, this]
  -- (b) the mass internal to `O'`
  have hb : ∑ v, chi (X.out v) * pO v ≤ cnt (X.Qc i) + cnt (X.Rc i) + 2 * cnt (X.lc i) := by
    set σ : V n → V n := fun v => if SS X.M i v then Jp v else v with hσ
    have σσ : ∀ v, σ (σ v) = v := by
      intro v
      by_cases h : SS X.M i v
      · have j := Jfacts v h
        simp only [hσ, if_pos h, if_pos j.2.2.2.1]
        exact j.2.2.2.2
      · simp only [hσ, if_neg h]
    have indep0 : ∀ v w, v ∈ X.I → w ∈ X.I → p i s(v, w) = 0 := by
      intro v w hv hw
      by_contra c
      exact X.indep v w (X.p_adm hp c).1 hv hw
    have inI : ∀ v, chi (v ∈ X.I) * pO v = chi (v ∈ X.I ∧ SS X.M i v) := by
      intro v
      by_cases h : v ∈ X.I
      · rw [chi_pos h, one_mul]
        have : pO v = chi (SS X.M i v) := by
          rw [← hp.deg i v]
          refine sum_congr rfl fun w _ => ?_
          by_cases hw : w ∈ X.I
          · rw [indep0 v w h hw, mul_zero]
          · rw [chi_pos (show X.out w from hw), one_mul]
        rw [this]
        by_cases hS : SS X.M i v
        · rw [chi_pos hS, chi_pos ⟨h, hS⟩]
        · rw [chi_neg hS, chi_neg fun c => hS c.2]
      · rw [chi_neg h, zero_mul, chi_neg fun c => h c.1]
    have total : ∀ v, chi (X.out v) * pO v + ∑ w, chi (X.out v) * (chi (w ∈ X.I) * p i s(v, w))
        = chi (X.out v ∧ SS X.M i v) := by
      intro v
      rw [hpO]
      simp only [mul_sum, ← sum_add_distrib]
      rw [chi_and, ← hp.deg i v]
      unfold wdeg
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ X.I
      · rw [chi_pos hw, chi_neg (show ¬ X.out w from not_not_intro hw)]; ring
      · rw [chi_neg hw, chi_pos (show X.out w from hw)]; ring
    have cross : ∑ v, ∑ w, chi (X.out v) * (chi (w ∈ X.I) * p i s(v, w))
        = cnt (fun v => v ∈ X.I ∧ SS X.M i v) := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← inI w, hpO, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [Sym2.eq_swap]; ring
    have e1 : ∑ v, chi (X.out v) * pO v
        = cnt (fun v => X.out v ∧ SS X.M i v) - cnt (fun v => v ∈ X.I ∧ SS X.M i v) := by
      have := sum_congr rfl (s₁ := univ) fun v _ => total v
      rw [sum_add_distrib, cross] at this
      unfold cnt at this ⊢
      linarith
    have e2 : cnt (fun v => v ∈ X.I ∧ SS X.M i v)
        = cnt (fun v => X.out v ∧ SS X.M i v ∧ Jp v ∈ X.I) := by
      rw [← cnt_invol σ σσ (fun v => X.out v ∧ SS X.M i v ∧ Jp v ∈ X.I)]
      refine cnt_congr fun v => ?_
      constructor
      · rintro ⟨h1, h2⟩
        have j := Jfacts v h2
        have hs : σ v = Jp v := by simp only [hσ, if_pos h2]
        rw [hs]
        exact ⟨X.indep v (Jp v) j.2.2.1 h1, j.2.2.2.1, by rw [j.2.2.2.2]; exact h1⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hv : SS X.M i v
        · have j := Jfacts v hv
          have hs : σ v = Jp v := by simp only [hσ, if_pos hv]
          rw [hs, j.2.2.2.2] at h3
          exact ⟨h3, hv⟩
        · have hs : σ v = v := by simp only [hσ, if_neg hv]
          rw [hs] at h2
          exact absurd h2 hv
    have e3 : cnt (fun v => X.out v ∧ SS X.M i v)
        = cnt (fun v => X.out v ∧ SS X.M i v ∧ X.out (Jp v))
          + cnt (fun v => X.out v ∧ SS X.M i v ∧ Jp v ∈ X.I) := by
      refine cnt_split (fun v => ?_) (fun v h c => h.2.2 c.2.2)
      unfold Cut.out
      tauto
    have e4 : cnt (fun v => X.out v ∧ SS X.M i v ∧ X.out (Jp v))
        ≤ cnt (X.Qc i) + cnt (X.Rc i) + 2 * cnt (X.lc i) := by
      have r1 := cnt_invol (fl i) (fl_fl i) (X.Qc i)
      have r2 := cnt_invol (fl i) (fl_fl i) (X.Rc i)
      have r3 := cnt_invol (fl i) (fl_fl i) (X.lc i)
      have r4 := cnt_invol (fl i) (fl_fl i) (fun u => X.lc i (X.pt u))
      have r5 := cnt_invol X.pt X.pt_invol (X.lc i)
      have main : cnt (fun v => X.out v ∧ SS X.M i v ∧ X.out (Jp v))
          ≤ cnt (fun v => X.Qc i (fl i v)) + cnt (fun v => X.Rc i (fl i v))
            + cnt (fun v => X.lc i (fl i v)) + cnt (fun v => X.lc i (X.pt (fl i v))) := by
        unfold cnt
        rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun v _ => ?_
        have n1 := chi_nonneg (X.Qc i (fl i v))
        have n2 := chi_nonneg (X.Rc i (fl i v))
        have n3 := chi_nonneg (X.lc i (fl i v))
        have n4 := chi_nonneg (X.lc i (X.pt (fl i v)))
        by_cases h : X.out v ∧ SS X.M i v ∧ X.out (Jp v)
        swap
        · rw [chi_neg h]; linarith
        rw [chi_pos h]
        obtain ⟨o1, hS, o2⟩ := h
        have j := Jfacts v hS
        have hcov : X.cov (fl i v) := ⟨_, j.1⟩
        have np : ¬ X.par i (fl i v) := by
          intro c
          have := c.2
          rw [fl_fl] at this
          exact j.2.1 this
        have nm : s(v, Jp v) ∉ X.M := (mem_freeE.1 j.2.2.1).2
        by_cases u0 : X.out (fl i v) <;> by_cases u1 : X.out (X.pt (fl i v))
        · have : X.Qc i (fl i v) := ⟨⟨u0, hcov, u1⟩, np, by rwa [fl_fl], o2⟩
          rw [chi_pos this]; linarith
        · have : X.lc i (fl i v) := ⟨u0, by rwa [fl_fl], fun c => u1 c.2.2⟩
          rw [chi_pos this]; linarith
        · have : X.lc i (X.pt (fl i v)) :=
            ⟨u1, o2, fun c => u0 (by have := c.2.2; rwa [X.pt_pt hcov] at this)⟩
          rw [chi_pos this]; linarith
        · have : X.Rc i (fl i v) := by
            refine ⟨⟨not_not.1 u0, hcov, not_not.1 u1⟩, np, fun c => nm ?_⟩
            have h1 := c.1
            rw [fl_fl] at h1
            exact h1
          rw [chi_pos this]; linarith
      linarith
    linarith
  -- (c) the mass going to `V(A)`
  have hc : ∑ v, pA v ≤ cnt (X.Rc i) := by
    have : ∑ v, pA v = ∑ w, chi (X.Ap w) * chi (SS X.M i w) := by
      rw [hpA, sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← hp.deg i w]
      unfold wdeg
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by rw [Sym2.eq_swap]
    rw [this]
    unfold cnt
    refine sum_le_sum fun w _ => ?_
    rw [← chi_and]
    by_cases h : X.Ap w ∧ SS X.M i w
    swap
    · rw [chi_neg h]; exact chi_nonneg _
    obtain ⟨hA, e, he, hm⟩ := h
    have hT := mem_T.1 he
    have np : ¬ X.par i w := by
      intro c
      have h1 : s(w, fl i w) ∈ X.M := c.2 ▸ X.pt_mem c.1
      have h2 : e = s(w, fl i w) := edge_unique X.hM hT.1 h1 hm (Sym2.mem_mk_right _ _)
      exact hT.2.1 (by
        change IsDir i e
        rw [h2]; exact ⟨w, rfl⟩)
    have : X.Rc i w := by
      refine ⟨hA, np, fun c => ?_⟩
      have h2 : e = s(fl i w, fl i (X.pt w)) :=
        edge_unique X.hM hT.1 c.1 hm (Sym2.mem_mk_left _ _)
      apply hT.2.2
      change tr i e ∈ X.M
      rw [h2]
      have : tr i s(fl i w, fl i (X.pt w)) = s(w, X.pt w) := by
        change s(fl i (fl i w), fl i (fl i (X.pt w))) = _
        rw [fl_fl, fl_fl]
      rw [this]
      exact X.pt_mem hA.2.1
    rw [chi_pos this]
    exact chi_le_one _
  have main : cnt (fun v => X.ZT i v ∧ SS X.M i v) - (∑ v, pA v) - (∑ v, chi (X.out v) * pO v)
      ≤ X.Bi p i := by
    rw [B_eq]
    unfold cnt
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases h : X.ZT i v
    · rw [chi_pos h, chi_pos (show X.out v from h.1.1), one_mul, one_mul]
      have e : chi (X.ZT i v ∧ SS X.M i v) = chi (SS X.M i v) := by
        rw [chi_and, chi_pos h, one_mul]
      rw [e, split v]; linarith
    · rw [chi_neg h, zero_mul, chi_neg fun c => h c.1]
      have := mul_nonneg (chi_nonneg (X.out v)) (pO0 v)
      linarith [pA0 v]
  have q0 := cnt_nonneg (X.Qc i)
  have r0 := cnt_nonneg (X.Rc i)
  have l0 := cnt_nonneg (X.lc i)
  unfold Cut.Dd
  linarith

/-! ### The trace -/

/-- The position of the column `y` whose parity is not `α`. -/
def vpos (i : Fin n) (α : Bool) (y : V n) : V n := if decide (IsEvenV y) = α then fl i y else y

lemma parity_fl (j : Fin n) (v : V n) : decide (IsEvenV (fl j v)) = !decide (IsEvenV v) := by
  have h : IsEvenV (fl j v) ↔ ¬ IsEvenV v := CubeParity.even_flip j v
  by_cases hv : IsEvenV v <;> simp [h, hv]

lemma vpos_parity (i : Fin n) (α : Bool) (y : V n) : decide (IsEvenV (vpos i α y)) ≠ α := by
  unfold vpos
  split_ifs with h
  · rw [parity_fl, h]; cases α <;> simp
  · exact h

lemma col_vpos (i : Fin n) (α : Bool) (y : Col i) : col i (vpos i α y.1) = y := by
  unfold vpos
  split_ifs
  · rw [col_fl, col_self]
  · rw [col_self]

/-- The position of a column with parity `≠ α` is `vpos`. -/
lemma vpos_eq {i : Fin n} {α : Bool} {v : V n} (hv : decide (IsEvenV v) ≠ α) :
    vpos i α (col i v).1 = v := by
  unfold vpos
  rcases col_cases i v with h | h
  · rw [h, if_neg hv]
  · rw [h, parity_fl, if_pos, fl_fl]
    cases hc : decide (IsEvenV v) <;> cases α <;> simp_all

/-- A position adjacent, transversally, to `w ∈ L` is in `O'`. -/
lemma Cut.out_of_adj {i j : Fin n} {w : V n} (hw : w ∈ X.L) : X.out (fl j w) := by
  intro hc
  obtain ⟨h1, h2⟩ := X.mem_L.1 hw
  by_cases hm : s(w, fl j w) ∈ X.M
  · exact h2 ⟨h1, ⟨_, hm⟩, (X.pt_eq hm).symm ▸ hc⟩
  · exact X.indep w (fl j w) (mem_freeE_dir.2 hm) h1 hc

lemma Cut.L_fl {i : Fin n} {w : V n} (hw : w ∈ X.L) : fl i w ∉ X.I := fun hc =>
  X.out_of_adj (i := i) hw hc

/-- Columns of `X_i`. -/
abbrev Cut.XC (i : Fin n) := {y : Col i // X.out y.1 ∧ X.out (fl i y.1)}

/-- Columns of `H_i`. -/
abbrev Cut.HC (i : Fin n) := {y : Col i // y.1 ∈ X.I ∧ fl i y.1 ∈ X.I}

/-- Positions of `L` of parity `α`. -/
abbrev Cut.WL (α : Bool) := {w : V n // w ∈ X.L ∧ decide (IsEvenV w) = α}

def Cut.GH (i : Fin n) : Matrix (X.XC i) (X.HC i) ℝ := fun y h => Gs i y.1 h.1

def Cut.GA (i : Fin n) (α : Bool) : Matrix (X.XC i) (X.WL α) ℝ := fun y w => Gs i y.1 (col i w.1)

/-- The matrix `C_α`. -/
def Cut.Cm (p : Fin n → Sym2 (V n) → ℝ) (i : Fin n) (α : Bool) : Matrix (X.XC i) (X.WL α) ℝ :=
  fun y w => Gs i y.1 (col i w.1) *
    (chi (X.T0 (vpos i α y.1.1)) * Real.sqrt (p i s(vpos i α y.1.1, w.1)))

lemma col_inj_WL {i : Fin n} {α : Bool} {w w' : X.WL α} (h : col i w.1 = col i w'.1) : w = w' := by
  rcases col_eq h with h | h
  · exact Subtype.ext h
  · have h2 := w.2.2
    rw [h, parity_fl, w'.2.2] at h2
    cases α <;> simp at h2

/-- Adjacency of a column and of the column of `w`. -/
lemma adj_vpos {i : Fin n} {α : Bool} {y : Col i} {w : V n} (hw : decide (IsEvenV w) = α)
    (h : Gs i y (col i w) ≠ 0) : ∃ j, j ≠ i ∧ vpos i α y.1 = fl j w := by
  obtain ⟨j, hj, e⟩ := Gs_ne h
  refine ⟨j, hj, ?_⟩
  have hy : y = col i (fl j w) := by
    apply Subtype.ext
    rw [col_fl_ne hj, e, fl_fl]
  rw [hy]
  refine vpos_eq ?_
  rw [parity_fl, hw]; cases α <;> simp

include hp in
/-- The entries of `C_α` in one column. -/
lemma Cut.sum_entries (i : Fin n) (α : Bool) (w : X.WL α) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ y : X.XC i, f (X.Cm p i α y w ^ 2) = ∑ v, chi (X.ZT i v) * f (p i s(v, w.1)) := by
  have key : ∀ y : X.XC i, X.Cm p i α y w ^ 2 ≠ 0 →
      X.ZT i (vpos i α y.1.1) ∧ X.Cm p i α y w ^ 2 = p i s(vpos i α y.1.1, w.1) := by
    intro y hy
    have h0 : X.Cm p i α y w ≠ 0 := fun c => hy (by rw [c]; ring)
    unfold Cut.Cm at h0
    have hG := left_ne_zero_of_mul h0
    have h1 := right_ne_zero_of_mul h0
    have hT : X.T0 (vpos i α y.1.1) := by
      by_contra c
      exact left_ne_zero_of_mul h1 (chi_neg c)
    have hs := right_ne_zero_of_mul h1
    have hpne : p i s(vpos i α y.1.1, w.1) ≠ 0 := fun c => hs (by rw [c, Real.sqrt_zero])
    obtain ⟨j, hj, e⟩ := Gs_ne hG
    have hv := (X.p_adm hp hpne).2.2.1
    have hz : X.ZT i (vpos i α y.1.1) := by
      refine ⟨hT, ?_, fun c => ?_⟩
      · unfold vpos
        split_ifs
        · rw [fl_fl]; exact y.2.1
        · exact y.2.2
      · obtain ⟨e', he', hm⟩ := hv
        have ht := mem_T.1 he'
        have h1 : s(vpos i α y.1.1, fl i (vpos i α y.1.1)) ∈ X.M := c.2 ▸ X.pt_mem c.1
        have h2 : e' = s(vpos i α y.1.1, fl i (vpos i α y.1.1)) :=
          edge_unique X.hM ht.1 h1 hm (Sym2.mem_mk_right _ _)
        exact ht.2.1 (by
          change IsDir i e'
          rw [h2]; exact ⟨_, rfl⟩)
    refine ⟨hz, ?_⟩
    unfold Cut.Cm
    have g1 : Gs i y.1 (col i w.1) ^ 2 = 1 := by
      rw [Gs_step hj e, sq, sg_sq]
    rw [mul_pow, mul_pow, g1, chi_pos hT, Real.sq_sqrt (X.p_nonneg hp _ _)]
    ring
  refine sum_bij_ne_zero (fun y _ _ => vpos i α y.1.1) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _ _ b _ _ h
    have := congrArg (col i) h
    rw [col_vpos, col_vpos] at this
    exact Subtype.ext this
  · intro v _ hv
    have hz : X.ZT i v := by
      by_contra c
      exact hv (by rw [chi_neg c, zero_mul])
    have hpne : p i s(v, w.1) ≠ 0 := fun c => hv (by rw [c, hf, mul_zero])
    obtain ⟨_, ⟨j, hj, e⟩, _, _⟩ := X.p_adm hp hpne
    have hpar : decide (IsEvenV v) ≠ α := by
      rw [e, parity_fl, w.2.2]; cases α <;> simp
    have hxc : X.out (col i v).1 ∧ X.out (fl i (col i v).1) := by
      rcases col_cases i v with h | h
      · rw [h]; exact ⟨hz.1.1, hz.2.1⟩
      · rw [h, fl_fl]; exact ⟨hz.2.1, hz.1.1⟩
    set y : X.XC i := ⟨col i v, hxc⟩ with hy
    have hvp : vpos i α y.1.1 = v := vpos_eq hpar
    have hG : Gs i y.1 (col i w.1) = sg i j (col i v).1 := by
      refine Gs_step hj ?_
      change (col i w.1).1 = fl j (col i v).1
      rw [e, col_fl_ne hj, fl_fl]
    have hC : X.Cm p i α y w ^ 2 = p i s(v, w.1) := by
      unfold Cut.Cm
      rw [hvp, hG, chi_pos hz.1, mul_pow, mul_pow, sq (sg _ _ _), sg_sq,
        Real.sq_sqrt (X.p_nonneg hp _ _)]
      ring
    refine ⟨y, mem_univ _, ?_, hvp⟩
    rw [hC]
    intro c
    exact hv (by rw [c, mul_zero])
  · intro y _ hy
    have h0 : X.Cm p i α y w ^ 2 ≠ 0 := fun c => hy (by rw [c, hf])
    obtain ⟨h1, h2⟩ := key y h0
    rw [chi_pos h1, one_mul, h2]

include hp in
/-- The trace inequality for `C_α`. -/
lemma Cut.trace_bound (i : Fin n) (α : Bool) :
    ∑ w : X.WL α, (3 * X.cc p i w.1 - X.cc p i w.1 ^ 2
      + ∑ v, chi (X.ZT i v) * p i s(v, w.1) ^ 2) ≤ 4 * ((X.GA i α).rank : ℝ) := by
  classical
  set C := X.Cm p i α with hC
  have s2 : ∀ w : X.WL α, ∑ y, C y w ^ 2 = X.cc p i w.1 := fun w =>
    X.sum_entries hp i α w (fun t => t) rfl
  have s4 : ∀ w : X.WL α, ∑ y, C y w ^ 4 = ∑ v, chi (X.ZT i v) * p i s(v, w.1) ^ 2 := by
    intro w
    rw [← X.sum_entries hp i α w (fun t => t ^ 2) (by norm_num)]
    exact sum_congr rfl fun y _ => by ring
  have hrow : ∀ y, ∑ w, C y w ^ 2 ≤ 1 := by
    intro y
    have h1 : ∀ w : X.WL α, C y w ^ 2 ≤ p i s(vpos i α y.1.1, w.1) := by
      intro w
      simp only [hC, Cut.Cm]
      rw [mul_pow, mul_pow, Real.sq_sqrt (X.p_nonneg hp _ _), ← mul_assoc]
      refine mul_le_of_le_one_left (X.p_nonneg hp _ _) ?_
      have g1 : Gs i y.1 (col i w.1) ^ 2 ≤ 1 := by
        by_cases h : Gs i y.1 (col i w.1) = 0
        · rw [h]; norm_num
        · obtain ⟨j, hj, e⟩ := Gs_ne h
          rw [Gs_step hj e, sq, sg_sq]
      have c0 := chi_nonneg (X.T0 (vpos i α y.1.1))
      have c1 := chi_le_one (X.T0 (vpos i α y.1.1))
      have c2 : chi (X.T0 (vpos i α y.1.1)) ^ 2 ≤ 1 := pow_le_one₀ c0 c1
      exact (mul_le_mul g1 c2 (sq_nonneg _) zero_le_one).trans (one_mul 1).le
    refine (sum_le_sum fun w _ => h1 w).trans ?_
    rw [← sum_image (s := univ) (g := fun w : X.WL α => w.1)
      (f := fun w => p i s(vpos i α y.1.1, w)) (fun a _ b _ h => Subtype.ext h)]
    exact X.sum_p_le hp _ _ _
  have hsign : ∀ y y' w w', y ≠ y' → w ≠ w' → C y w * C y' w * (C y w' * C y' w') ≤ 0 := by
    intro y y' w w' hy hw
    have hg := Gs_sign (i := i) (y := y.1) (y' := y'.1) (z := col i w.1) (z' := col i w'.1)
      (fun c => hy (Subtype.ext c)) (fun c => hw (col_inj_WL X c))
    simp only [hC, Cut.Cm]
    set t : X.XC i → X.WL α → ℝ := fun y w =>
      chi (X.T0 (vpos i α y.1.1)) * Real.sqrt (p i s(vpos i α y.1.1, w.1)) with ht
    have t0 : ∀ y w, 0 ≤ t y w := fun _ _ => mul_nonneg (chi_nonneg _) (Real.sqrt_nonneg _)
    have := mul_nonpos_of_nonpos_of_nonneg hg
      (mul_nonneg (mul_nonneg (t0 y w) (t0 y' w)) (mul_nonneg (t0 y w') (t0 y' w')))
    refine le_trans (le_of_eq ?_) this
    simp only [ht]
    ring
  -- the rank inequality on the approximants, then the limit
  obtain ⟨a, ha⟩ := hp.lim i
  set Mk : ℕ → Matrix (X.XC i) (X.WL α) ℝ := fun k =>
    diagonal (fun y : X.XC i => chi (X.T0 (vpos i α y.1.1) ∧ SS X.M i (vpos i α y.1.1))
        * Real.exp (a k (vpos i α y.1.1) / 2)) * X.GA i α
      * diagonal (fun w : X.WL α => chi (SS X.M i w.1) * Real.exp (a k w.1 / 2)) with hMk
  have hrank : ∀ k, (Mk k).rank ≤ (X.GA i α).rank := fun k =>
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hlim : ∀ y w, Tendsto (fun k => Mk k y w) atTop (𝓝 (C y w)) := by
    intro y w
    set v := vpos i α y.1.1 with hv
    have e : ∀ k, Mk k y w = Gs i y.1 (col i w.1) * (chi (X.T0 v) *
        (chi (SS X.M i v ∧ SS X.M i w.1) * Real.exp ((a k v + a k w.1) / 2))) := by
      intro k
      simp only [hMk, mul_diagonal, diagonal_mul, Cut.GA, ← hv]
      rw [chi_and, chi_and, add_div, Real.exp_add]
      ring
    simp only [e, hC, Cut.Cm, ← hv]
    by_cases hG : Gs i y.1 (col i w.1) = 0
    · simp only [hG, zero_mul]; exact tendsto_const_nhds
    refine Tendsto.const_mul _ ?_
    by_cases hT : X.T0 v
    swap
    · simp only [chi_neg hT, zero_mul]; exact tendsto_const_nhds
    refine Tendsto.const_mul _ ?_
    obtain ⟨j, hj, evj⟩ := adj_vpos w.2.2 hG
    rw [← hv] at evj
    by_cases hS : SS X.M i v ∧ SS X.M i w.1
    swap
    · have h0 : p i s(v, w.1) = 0 := by
        by_contra c
        exact hS (X.p_adm hp c).2.2
      simp only [chi_neg hS, zero_mul, h0, Real.sqrt_zero]; exact tendsto_const_nhds
    have hfree : s(v, w.1) ∈ freeE X.M := by
      rw [Sym2.eq_swap, evj]
      refine mem_freeE_dir.2 fun c => ?_
      have h1 : s(v, w.1) ∈ X.M := by rw [Sym2.eq_swap, evj]; exact c
      have h2 := X.pt_eq h1
      exact hT.2.2 (h2.symm ▸ (X.mem_L.1 w.2.1).1)
    have hadm : s(v, w.1) ∈ Adm X.M i := by
      refine mem_Adm.2 ⟨hfree, ?_, fun u hu => ?_⟩
      · rw [Sym2.eq_swap, isDir_iff, evj]
        exact fun c => hj (fl_dir_inj c)
      · rcases Sym2.mem_iff.1 hu with rfl | rfl
        exacts [hS.1, hS.2]
    simp only [chi_pos hS, one_mul]
    have := (ha _ _ hadm).sqrt
    refine this.congr fun k => ?_
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add,
      add_halves]
  have hfr : ∑ y, ∑ w, C y w ^ 2 - (∑ y, ∑ y', (∑ w, C y w * C y' w) ^ 2) / 4
      ≤ ((X.GA i α).rank : ℝ) := by
    have h1 : Tendsto (fun k => ∑ y, ∑ w, Mk k y w ^ 2
        - (∑ y, ∑ y', (∑ w, Mk k y w * Mk k y' w) ^ 2) / 4) atTop
        (𝓝 (∑ y, ∑ w, C y w ^ 2 - (∑ y, ∑ y', (∑ w, C y w * C y' w) ^ 2) / 4)) := by
      refine (tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun w _ => (hlim y w).pow 2).sub
        ((tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun y' _ =>
          (tendsto_finsetSum _ fun w _ => (hlim y w).mul (hlim y' w)).pow 2).div_const _)
    refine le_of_tendsto' h1 fun k => (frobenius_le_rank (Mk k)).trans ?_
    exact_mod_cast hrank k
  have hg := gram_le C hrow hsign
  have e1 : ∑ y, ∑ w, C y w ^ 2 = ∑ w : X.WL α, X.cc p i w.1 := by
    rw [sum_comm]; exact sum_congr rfl fun w _ => s2 w
  have e2 : ∑ w, (∑ y, C y w ^ 2) ^ 2 = ∑ w : X.WL α, X.cc p i w.1 ^ 2 :=
    sum_congr rfl fun w _ => by rw [s2]
  have e3 : ∑ y, ∑ w, C y w ^ 4 = ∑ w : X.WL α, ∑ v, chi (X.ZT i v) * p i s(v, w.1) ^ 2 := by
    rw [sum_comm]; exact sum_congr rfl fun w _ => s4 w
  rw [e1, e2, e3] at hg
  rw [e1] at hfr
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith

/-- The three families of columns are orthogonal, hence `rg G₀ + rg G₁ ≤ |X_i| - a_i`. -/
lemma Cut.rank_bound (i : Fin n) :
    (X.GA i false).rank + (X.GA i true).rank + Fintype.card (X.HC i)
      ≤ Fintype.card (X.XC i) := by
  classical
  have h3 := X.hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast h3
    intro c; linarith
  -- sums over `X_i` that can be extended to all columns
  have ext : ∀ f : Col i → ℝ, (∀ y, f y ≠ 0 → X.out y.1 ∧ X.out (fl i y.1)) →
      ∑ y : X.XC i, f y.1 = ∑ y, f y := by
    intro f hf
    rw [← sum_subtype (univ.filter fun y : Col i => X.out y.1 ∧ X.out (fl i y.1))
      (fun y => by simp) f]
    exact sum_filter_of_ne fun y _ h => hf y h
  have Hadj : ∀ (y : Col i) (h : X.HC i), Gs i y h.1 ≠ 0 → X.out y.1 ∧ X.out (fl i y.1) := by
    intro y h hG
    rw [Gs_comm] at hG
    obtain ⟨j, hj, e⟩ := Gs_ne hG
    have key : ∀ z : V n, z ∈ X.I → fl i z ∈ X.I → X.out (fl j z) := by
      intro z z1 z2 c
      by_cases hm : s(z, fl j z) ∈ X.M
      · have hpar := (X.par_of_both_in i z z1 z2).2.2
        rw [X.pt_eq hm] at hpar
        exact hj (fl_dir_inj hpar)
      · exact X.indep _ _ (mem_freeE_dir.2 hm) z1 c
    rw [e]
    refine ⟨key _ h.2.1 h.2.2, ?_⟩
    rw [fl_comm]
    exact key _ h.2.2 (by rw [fl_fl]; exact h.2.1)
  have hne : ∀ (h : X.HC i) (α : Bool) (w : X.WL α), h.1 ≠ col i w.1 := by
    intro h α w c
    have hL := X.L_fl (i := i) w.2.1
    rcases col_cases i w.1 with e | e
    · have h2 := h.2.2; rw [c, e] at h2; exact hL h2
    · have h2 := h.2.1; rw [c, e] at h2; exact hL h2
  have o1 : (X.GH i)ᵀ * X.GH i = ((n : ℝ) - 1) • (1 : Matrix (X.HC i) (X.HC i) ℝ) := by
    ext h h'
    change ∑ y : X.XC i, Gs i y.1 h.1 * Gs i y.1 h'.1
      = ((n : ℝ) - 1) * if h = h' then 1 else 0
    rw [ext (fun y => Gs i y h.1 * Gs i y h'.1) fun y hy => Hadj y h (left_ne_zero_of_mul hy),
      Gs_orth]
    by_cases e : h = h'
    · rw [if_pos (by rw [e]), if_pos e, mul_one]
    · rw [if_neg (fun c => e (Subtype.ext c)), if_neg e, mul_zero]
  have o2 : ∀ α, (X.GH i)ᵀ * X.GA i α = 0 := by
    intro α
    ext h w
    change ∑ y : X.XC i, Gs i y.1 h.1 * Gs i y.1 (col i w.1) = 0
    rw [ext (fun y => Gs i y h.1 * Gs i y (col i w.1)) fun y hy =>
      Hadj y h (left_ne_zero_of_mul hy), Gs_orth, if_neg (hne h α w)]
  have o3 : (X.GA i false)ᵀ * X.GA i true = 0 := by
    ext w w'
    change ∑ y : X.XC i, Gs i y.1 (col i w.1) * Gs i y.1 (col i w'.1) = 0
    have hcol : col i w.1 ≠ col i w'.1 := by
      intro c
      rcases col_eq c with e | e
      · have h1 := w.2.2
        rw [e, w'.2.2] at h1
        exact Bool.noConfusion h1
      · exact X.L_fl (i := i) w'.2.1 (e ▸ (X.mem_L.1 w.2.1).1)
    rw [ext (fun y => Gs i y (col i w.1) * Gs i y (col i w'.1)) fun y hy => ?_, Gs_orth,
      if_neg hcol]
    obtain ⟨j, _, e1⟩ := adj_vpos w.2.2 (left_ne_zero_of_mul hy)
    obtain ⟨j', _, e2⟩ := adj_vpos w'.2.2 (right_ne_zero_of_mul hy)
    have a1 : X.out (vpos i false y.1) := e1 ▸ X.out_of_adj (i := i) w.2.1
    have a2 : X.out (vpos i true y.1) := e2 ▸ X.out_of_adj (i := i) w'.2.1
    unfold vpos at a1 a2
    by_cases c : decide (IsEvenV y.1) = true
    · rw [if_neg (by rw [c]; simp)] at a1
      rw [if_pos c] at a2
      exact ⟨a1, a2⟩
    · have c' : decide (IsEvenV y.1) = false := by simpa using c
      rw [if_pos c'] at a1
      rw [if_neg c] at a2
      exact ⟨a2, a1⟩
  have hr : (X.GH i).rank = Fintype.card (X.HC i) := by
    rw [← rank_transpose_mul_self, o1, rank_of_isUnit]
    rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact (pow_ne_zero _ hn1).isUnit
  have := rank_add_le (X.GH i) (X.GA i false) (X.GA i true) (o2 false) (o2 true) o3
  omega

include hp in
/-- **The lemma on deficit and concentration**, concentration. -/
lemma Cut.concentration_i (i : Fin n) : X.Fi p i + X.Hi p i ≤ 4 * X.lam + 8 * X.Dd i := by
  classical
  have split : ∀ f : V n → ℝ, ∑ w ∈ X.L, f w
      = (∑ w : X.WL false, f w.1) + ∑ w : X.WL true, f w.1 := by
    intro f
    have h : ∀ α : Bool, ∑ w : X.WL α, f w.1
        = ∑ w ∈ X.L.filter (fun w => decide (IsEvenV w) = α), f w := by
      intro α
      exact (sum_subtype (X.L.filter fun w => decide (IsEvenV w) = α) (fun w => by simp) f).symm
    rw [h, h, ← sum_filter_add_sum_filter_not X.L (fun w => decide (IsEvenV w) = false)]
    congr 1
    exact sum_congr (filter_congr fun w _ => by simp) fun _ _ => rfl
  have t0 := X.trace_bound hp i false
  have t1 := X.trace_bound hp i true
  have key : ∑ w ∈ X.L, (3 * X.cc p i w - X.cc p i w ^ 2
      + ∑ v, chi (X.ZT i v) * p i s(v, w) ^ 2)
      = 2 * X.Bi p i + X.Hi p i + X.Fi p i := by
    unfold Cut.Bi Cut.Hi Cut.Fi
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [split] at key
  have hr := X.rank_bound i
  have hr' : ((X.GA i false).rank : ℝ) + (X.GA i true).rank + Fintype.card (X.HC i)
      ≤ Fintype.card (X.XC i) := by exact_mod_cast hr
  have cx : cnt (fun v => X.out v ∧ X.out (fl i v)) = 2 * (Fintype.card (X.XC i) : ℝ) :=
    cnt_col i (fun v => X.out v ∧ X.out (fl i v)) fun v => by rw [fl_fl, and_comm]
  have ch : cnt (fun v => v ∈ X.I ∧ fl i v ∈ X.I) = 2 * (Fintype.card (X.HC i) : ℝ) :=
    cnt_col i (fun v => v ∈ X.I ∧ fl i v ∈ X.I) fun v => by rw [fl_fl, and_comm]
  have ch' : cnt (fun v => X.Ap v ∧ X.par i v) = cnt (fun v => v ∈ X.I ∧ fl i v ∈ X.I) :=
    cnt_congr fun v => ⟨fun ⟨ha, _, hp⟩ => ⟨ha.1, hp ▸ ha.2.2⟩,
      fun ⟨h1, h2⟩ => X.par_of_both_in i v h1 h2⟩
  have cz : cnt (fun v => X.out v ∧ X.out (fl i v))
      = cnt (fun v => X.T0 v ∧ X.par i v) + X.Zc i := by
    refine cnt_split (fun v => ?_) (fun v h c => c.2.2 h.2)
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp : X.par i v
      · exact Or.inl ⟨⟨h1, hp.1, hp.2 ▸ h2⟩, hp⟩
      · exact Or.inr ⟨h1, h2, hp⟩
    · rintro (⟨h, hp⟩ | h)
      · exact ⟨h.1, hp.2 ▸ h.2.2⟩
      · exact ⟨h.1, h.2.1⟩
  have hl := X.lam_col i
  have hd := (X.deficit hp i).1
  linarith

include hp in
/-- **The lemma on deficit and concentration**, the sum over the directions. -/
theorem Cut.concentration : ∑ i, (X.Fi p i + X.Hi p i) ≤ 20 * n * X.lam := by
  have h1 := sum_le_sum (s := univ) fun i _ => X.concentration_i hp i
  rw [sum_add_distrib (f := fun _ => 4 * X.lam), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum] at h1
  have h2 := X.sum_Dd
  linarith

end

end Combined.Reserve
