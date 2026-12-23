module

public import RuskeySavage.Statements.Selection

@[expose] public section

/-!
# A maximal matching with many holes (design for the selection data (D1) to (D4))

The cube is `Q_3 × Q_{3m}`. A linear map `cl` sends the second factor to `𝔽₂²`, and each of the three nonzero
values is the image of `m` coordinates. In the fibres `Q_3` of class `0` the matching has three edges and two
antipodal holes `000` and `111`; in the fibres of the three other classes it is the perfect matching of
direction `0`, `1` or `2`. Two adjacent fibres never have the same class, so the matching is maximal. One
vertex out of sixteen is a hole.

* `MH`: the matching; `inCase_MH`: it is in case (a); `maximal_MH`.
* `xH`: weight `1/2` on two edges at each hole. Together with the matching, these edges form a hexagon in every
  fibre of class `0`.
* `YH`: the reserve, with degrees `b - w deg x` and all the values of order `1/n`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Realize.Holes

open Finset SimpleGraph RuskeySavage Combined

/-! ## Weights read direction by direction -/

section Dir

variable {n : ℕ}

/-- The weight on edges given by `W v j` on the edge `{v, v^j}`. -/
def symW (W : V n → Fin n → ℝ) (hW : ∀ v j, W (fl j v) j = W v j) : Sym2 (V n) → ℝ :=
  Sym2.lift ⟨fun u v => ∑ j, if v = fl j u then W u j else 0, fun u v => by
    refine sum_congr rfl fun j _ => ?_
    by_cases h : v = fl j u
    · subst h
      rw [if_pos rfl, if_pos (RuskeySavage.flip_flip j u).symm, hW]
    · rw [if_neg h, if_neg]
      rintro rfl
      exact h (RuskeySavage.flip_flip j v).symm⟩

variable {W : V n → Fin n → ℝ} {hW : ∀ v j, W (fl j v) j = W v j}

lemma symW_fl (v : V n) (j : Fin n) : symW W hW s(v, fl j v) = W v j := by
  show (∑ i, if fl j v = fl i v then W v i else 0) = _
  rw [sum_eq_single j]
  · rw [if_pos rfl]
  · intro i _ hi; exact if_neg fun h => hi (flip_inj_left h).symm
  · exact fun h => absurd (mem_univ j) h

lemma symW_ne {e : Sym2 (V n)} (h : symW W hW e ≠ 0) : ∃ v j, e = s(v, fl j v) ∧ W v j ≠ 0 := by
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j, if v = fl j u then W u j else 0) ≠ 0
      from h)
    by_cases hv : v = fl j u
    · rw [if_pos hv] at hj; exact ⟨u, j, by rw [hv], hj⟩
    · rw [if_neg hv] at hj; exact absurd rfl hj

lemma symW_deg (v : V n) : wdeg (symW W hW) v = ∑ j, W v j := by
  show (∑ u, ∑ j, if u = fl j v then W v j else 0) = _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_ite_eq']; simp

lemma symW_nonneg (h : ∀ v j, 0 ≤ W v j) (e : Sym2 (V n)) : 0 ≤ symW W hW e := by
  by_cases h0 : symW W hW e = 0
  · rw [h0]
  · obtain ⟨v, j, rfl, -⟩ := symW_ne h0
    rw [symW_fl]; exact h v j

end Dir

/-! ## The fibre patterns -/

/-- Classes. -/
abbrev Kl := ZMod 2 × ZMod 2

/-- Points of the fibre. -/
abbrev B3 := Fin 3 → Bool

/-- The three nonzero classes. -/
def sg : Fin 3 → Kl := ![(0, 1), (1, 0), (1, 1)]

/-- Flip in the fibre. -/
def fb (i : Fin 3) (a : B3) : B3 := Function.update a i (!a i)

/-- Direction of the matching at the point `a` of a fibre of class `c`; `none` at the holes. -/
def md (c : Kl) (a : B3) : Option (Fin 3) :=
  if c = (0, 1) then some 0 else if c = (1, 0) then some 1 else if c = (1, 1) then some 2 else
    if a 0 ∧ ¬ a 2 then some 1 else if a 1 ∧ ¬ a 0 then some 2 else if a 2 ∧ ¬ a 1 then some 0 else none

/-- The edges of the support of `x` in a fibre of class `0`: `000–100`, `000–010`, `111–110`, `111–011`. -/
def ed (a : B3) (i : Fin 3) : Bool :=
  (i = 0 ∧ a 1 = a 2) || (i = 1 ∧ a 0 = false ∧ a 2 = false) || (i = 2 ∧ a 0 = true ∧ a 1 = true)

lemma md_fb : ∀ (c : Kl) (a : B3) (i : Fin 3), md c (fb i a) = some i ↔ md c a = some i := by
  decide +kernel
lemma ed_fb : ∀ (a : B3) (i : Fin 3), ed (fb i a) i = ed a i := by decide +kernel
lemma sg_ne : ∀ i, sg i ≠ 0 := by decide
lemma add_add_self : ∀ c d : Kl, c + d + d = c := by decide
/-- An edge of the support joins a hole and a covered vertex, and is free. -/
lemma ed_hole : ∀ (a : B3) (i : Fin 3), ed a i = true → md 0 a ≠ some i ∧
    (md 0 a = none ↔ md 0 (fb i a) ≠ none) := by decide +kernel
lemma hole_two : ∀ a : B3, md 0 a = none →
    (univ.filter fun i => ed a i = true).card = 2 := by decide +kernel
lemma cov_one : ∀ a : B3, md 0 a ≠ none → (univ.filter fun i => ed a i = true).card ≤ 1 := by
  decide +kernel
lemma hole_class : ∀ (c : Kl) (a : B3), md c a = none → c = 0 := by decide +kernel
/-- Two holes of a fibre are not adjacent. -/
lemma hole_fb : ∀ (c : Kl) (a : B3) (i : Fin 3), md c a = none → md c (fb i a) ≠ none := by
  decide +kernel
lemma free_two : ∀ (c : Kl) (a : B3), c ≠ 0 →
    (univ.filter fun i => md c a ≠ some i).card = 2 := by decide +kernel
lemma free_card : ∀ (c : Kl) (a : B3), (univ.filter fun i => md c a ≠ some i).card =
    if md c a = none then 3 else 2 := by decide +kernel

/-! ## The matching -/

section Design

variable {n m : ℕ} (ix : Fin 3 ⊕ (Fin 3 × Fin m) ≃ Fin n)

/-- The point of the fibre. -/
def ac (v : V n) : B3 := fun i => v (ix (Sum.inl i))

/-- The class of the fibre. -/
def cl (v : V n) : Kl :=
  ∑ j, if v j then Sum.elim (fun _ => 0) (fun p => sg p.1) (ix.symm j) else 0

lemma cl_fl (j : Fin n) (v : V n) :
    cl ix (fl j v) = cl ix v + Sum.elim (fun _ => 0) (fun p => sg p.1) (ix.symm j) := by
  unfold cl
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun i => if v i then
    Sum.elim (fun _ => (0 : Kl)) (fun p => sg p.1) (ix.symm i) else 0) (mem_univ j)]
  have h1 : ∑ i ∈ univ.erase j, (if fl j v i then
      Sum.elim (fun _ => (0 : Kl)) (fun p => sg p.1) (ix.symm i) else 0) = ∑ i ∈ univ.erase j,
        if v i then Sum.elim (fun _ => (0 : Kl)) (fun p => sg p.1) (ix.symm i) else 0 :=
    sum_congr rfl fun i hi => by rw [fl, flip_apply_ne (ne_of_mem_erase hi)]
  rw [h1, fl, flip_apply_self]
  generalize Sum.elim (fun _ => (0 : Kl)) (fun p => sg p.1) (ix.symm j) = s
  generalize ∑ i ∈ univ.erase j, (if v i then
    Sum.elim (fun _ => (0 : Kl)) (fun p => sg p.1) (ix.symm i) else 0) = t
  cases v j
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]; abel
  · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
    revert s t; decide

@[simp] lemma cl_inl (i : Fin 3) (v : V n) : cl ix (fl (ix (Sum.inl i)) v) = cl ix v := by
  rw [cl_fl]; simp

@[simp] lemma cl_inr (p : Fin 3 × Fin m) (v : V n) :
    cl ix (fl (ix (Sum.inr p)) v) = cl ix v + sg p.1 := by
  rw [cl_fl]; simp

@[simp] lemma ac_inl (i : Fin 3) (v : V n) : ac ix (fl (ix (Sum.inl i)) v) = fb i (ac ix v) := by
  funext k
  unfold ac fb
  by_cases h : k = i
  · subst h; rw [fl, flip_apply_self, Function.update_self]
  · rw [fl, flip_apply_ne (by simpa using h), Function.update_of_ne h]

@[simp] lemma ac_inr (p : Fin 3 × Fin m) (v : V n) : ac ix (fl (ix (Sum.inr p)) v) = ac ix v := by
  funext k
  unfold ac
  rw [fl, flip_apply_ne (by simp)]

/-- The matching. -/
noncomputable def MH : Finset (Sym2 (V n)) := by
  classical exact univ.filter fun e => ∃ v i, md (cl ix v) (ac ix v) = some i ∧
    e = s(v, fl (ix (Sum.inl i)) v)

lemma mem_MH {v : V n} {j : Fin n} :
    s(v, fl j v) ∈ MH ix ↔ ∃ i, md (cl ix v) (ac ix v) = some i ∧ j = ix (Sum.inl i) := by
  classical
  unfold MH
  rw [mem_filter]
  constructor
  · rintro ⟨-, u, i, hu, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact ⟨i, hu, flip_inj_left h2⟩
    · refine ⟨i, by rw [cl_inl, ac_inl, md_fb]; exact hu, ?_⟩
      have : fl j (fl (ix (Sum.inl i)) u) = fl (ix (Sum.inl i)) (fl (ix (Sum.inl i)) u) := by
        rw [h2]; exact (RuskeySavage.flip_flip _ _).symm
      exact flip_inj_left this
  · rintro ⟨i, hi, rfl⟩
    exact ⟨mem_univ _, v, i, hi, rfl⟩

lemma deg_MH (v : V n) : deg (MH ix) v = if md (cl ix v) (ac ix v) = none then 0 else 1 := by
  classical
  have hform : ∀ e ∈ MH ix, v ∈ e → ∃ i, md (cl ix v) (ac ix v) = some i ∧
      e = s(v, fl (ix (Sum.inl i)) v) := by
    intro e he hv
    obtain ⟨-, u, i, hu, rfl⟩ := mem_filter.1 (show e ∈ univ.filter _ from by unfold MH at he; exact he)
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact ⟨i, hu, rfl⟩
    · refine ⟨i, by rw [cl_inl, ac_inl, md_fb]; exact hu, ?_⟩
      rw [Sym2.eq_swap]
      exact congrArg (fun z => s(fl (ix (Sum.inl i)) u, z)) (RuskeySavage.flip_flip _ _).symm
  split_ifs with h
  · rw [deg_eq_zero_iff]
    intro e he hv
    obtain ⟨i, hi, -⟩ := hform e he hv
    rw [h] at hi; exact absurd hi (by simp)
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
    unfold deg
    rw [card_eq_one]
    refine ⟨s(v, fl (ix (Sum.inl i)) v), ?_⟩
    ext e
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨i', hi', rfl⟩ := hform e he hv
      rw [hi] at hi'; rw [Option.some.inj hi']
    · rintro rfl
      exact ⟨(mem_MH ix).2 ⟨i, hi, rfl⟩, Sym2.mem_mk_left _ _⟩

lemma mem_holes {v : V n} : v ∈ holes (MH ix) ↔ md (cl ix v) (ac ix v) = none := by
  classical
  have h := deg_MH ix v
  have : v ∈ holes (MH ix) ↔ deg (MH ix) v = 0 := by simp [holes, uncovered]
  rw [this, h]
  split_ifs with h' <;> simp [h']

lemma matching_MH : IsMatchingOf (Q n) (MH ix) := by
  classical
  refine ⟨fun e he => ?_, fun v => by rw [deg_MH]; split_ifs <;> norm_num⟩
  obtain ⟨-, u, i, -, rfl⟩ := mem_filter.1 (show e ∈ univ.filter _ from by unfold MH at he; exact he)
  exact edge_flip_mem _ u

/-- Two adjacent vertices are not both holes. -/
lemma not_both_holes {v : V n} {j : Fin n} (h : md (cl ix v) (ac ix v) = none) :
    md (cl ix (fl j v)) (ac ix (fl j v)) ≠ none := by
  obtain ⟨i | p, rfl⟩ := ix.surjective j
  · rw [cl_inl, ac_inl]; exact hole_fb _ _ i h
  · intro h'
    rw [cl_inr, ac_inr] at h'
    have h1 := hole_class _ _ h
    have h2 := hole_class _ _ h'
    rw [h1, zero_add] at h2
    exact sg_ne _ h2

theorem maximal_MH : IsMaximalMatchingOf (Q n) (MH ix) := by
  classical
  refine ⟨matching_MH ix, fun e he hne hbad => ?_⟩
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨j, rfl⟩ := adj_iff_flip.1 (show (Q n).Adj u v from he)
    have h1 := hbad.2 u
    have h2 := hbad.2 (RuskeySavage.flip j u)
    rw [deg_insert hne, if_pos (Sym2.mem_mk_left _ _), deg_MH] at h1
    rw [deg_insert hne, if_pos (Sym2.mem_mk_right _ _), deg_MH] at h2
    have h3 : md (cl ix u) (ac ix u) = none := by
      by_contra h; rw [if_neg h] at h1; omega
    have h4 : md (cl ix (fl j u)) (ac ix (fl j u)) = none := by
      by_contra h
      rw [if_neg h] at h2; omega
    exact not_both_holes ix h3 h4

/-- The matching is in case (a). -/
theorem inCase_MH (hm : 0 < m) : InCase (MH ix) none := by
  classical
  intro j
  -- in two of the four classes the direction `j` is free at every vertex
  have hhalf : ∃ s : Fin 3, ∀ v : V n, s(v, fl j v) ∈ MH ix →
      s(fl (ix (Sum.inr (s, ⟨0, hm⟩))) v, fl j (fl (ix (Sum.inr (s, ⟨0, hm⟩))) v)) ∉ MH ix ∧
        j ≠ ix (Sum.inr (s, ⟨0, hm⟩)) := by
    obtain ⟨i | p, rfl⟩ := ix.surjective j
    · have key : ∀ i : Fin 3, ∃ s : Fin 3, ∀ (c : Kl) (a : B3), md c a = some i →
          md (c + sg s) a ≠ some i := by decide +kernel
      obtain ⟨s, hs⟩ := key i
      refine ⟨s, fun v hv => ⟨fun h => ?_, by simp⟩⟩
      obtain ⟨i', h1, h2⟩ := (mem_MH ix).1 hv
      obtain ⟨i'', h3, h4⟩ := (mem_MH ix).1 h
      have e1 : i = i' := by simpa using h2
      have e2 : i = i'' := by simpa using h4
      rw [cl_inr, ac_inr] at h3
      exact hs _ _ (e1 ▸ h1) (e2 ▸ h3)
    · refine ⟨0, fun v hv => ?_⟩
      obtain ⟨i', -, h2⟩ := (mem_MH ix).1 hv
      simp at h2
  obtain ⟨s, hs⟩ := hhalf
  set t := ix (Sum.inr (s, ⟨0, hm⟩)) with ht
  set A := univ.filter fun v : V n => v j = false with hA
  set S := A.filter fun v => s(v, fl j v) ∉ MH ix with hS
  have h1 : 2 ^ n ≤ 2 * A.card := by
    have hc : (univ : Finset (V n)).card = 2 ^ n := by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hu : (univ : Finset (V n)) ⊆ A ∪ A.image (fl j) := by
      intro v _
      by_cases hv : v j = false
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ v, hv⟩)
      · refine mem_union_right _ (mem_image.2 ⟨fl j v, mem_filter.2 ⟨mem_univ _, ?_⟩,
          RuskeySavage.flip_flip j v⟩)
        rw [fl, flip_apply_self]; simpa using hv
    have h2 := (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    rw [hc] at h2; omega
  have h2 : A.card ≤ 2 * S.card := by
    have hu : A ⊆ S ∪ S.image (fl t) := by
      intro v hv
      by_cases h : s(v, fl j v) ∈ MH ix
      · obtain ⟨h3, h4⟩ := hs v h
        refine mem_union_right _ (mem_image.2 ⟨fl t v, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, h3⟩,
          RuskeySavage.flip_flip t v⟩)
        rw [fl, flip_apply_ne h4]; exact (mem_filter.1 hv).2
      · exact mem_union_left _ (mem_filter.2 ⟨hv, h⟩)
    have h3 := (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    omega
  have h3 : S.card ≤ freeDir (MH ix) j := by
    unfold freeDir Wcount
    refine card_le_card_of_injOn (fun v => s(v, fl j v)) ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨⟨edge_flip_mem j v, (mem_filter.1 (mem_coe.1 hv)).2⟩, v, rfl⟩
    · intro v hv w hw h
      have hv' := (mem_filter.1 (mem_filter.1 (mem_coe.1 hv)).1).2
      have hw' := (mem_filter.1 (mem_filter.1 (mem_coe.1 hw)).1).2
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · rw [h1, fl, flip_apply_self, hw'] at hv'
        exact absurd hv' (by decide)
  have h4 : ((2 : ℕ) ^ n : ℝ) ≤ 4 * freeDir (MH ix) j := by
    have : 2 ^ n ≤ 4 * freeDir (MH ix) j := by omega
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ freeDir (MH ix) j := Nat.cast_nonneg _
  push_cast at h4
  linarith

/-- Free edges, read direction by direction. -/
lemma free_inl {v : V n} {i : Fin 3} :
    s(v, fl (ix (Sum.inl i)) v) ∈ freeE (MH ix) ↔ md (cl ix v) (ac ix v) ≠ some i := by
  rw [mem_freeE, mem_MH]
  constructor
  · rintro ⟨-, h⟩ h'; exact h ⟨i, h', rfl⟩
  · refine fun h => ⟨edge_flip_mem _ v, ?_⟩
    rintro ⟨i', h1, h2⟩
    have : i = i' := by simpa using h2
    exact h (this ▸ h1)

lemma free_inr {v : V n} {p : Fin 3 × Fin m} : s(v, fl (ix (Sum.inr p)) v) ∈ freeE (MH ix) := by
  rw [mem_freeE, mem_MH]
  refine ⟨edge_flip_mem _ v, ?_⟩
  rintro ⟨i', -, h2⟩
  simp at h2

lemma sum_dirs (f : Fin n → ℝ) : ∑ j, f j = ∑ i, f (ix (Sum.inl i)) +
    ∑ s, ∑ k, f (ix (Sum.inr (s, k))) := by
  rw [← ix.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-! ## The weight `x` -/

/-- `x`, direction by direction. -/
noncomputable def xD (v : V n) (j : Fin n) : ℝ :=
  Sum.elim (fun i => if cl ix v = 0 ∧ ed (ac ix v) i = true then 1 / 2 else 0) (fun _ => 0) (ix.symm j)

lemma xD_symm (v : V n) (j : Fin n) : xD ix (fl j v) j = xD ix v j := by
  obtain ⟨i | p, rfl⟩ := ix.surjective j
  · simp only [xD, Equiv.symm_apply_apply, Sum.elim_inl, cl_inl, ac_inl, ed_fb]
  · simp only [xD, Equiv.symm_apply_apply, Sum.elim_inr]

/-- The weight `x`: `1/2` on two edges at each hole. -/
noncomputable def xH : Sym2 (V n) → ℝ := symW (xD ix) (xD_symm ix)

lemma xH_inl (v : V n) (i : Fin 3) : xH ix s(v, fl (ix (Sum.inl i)) v) =
    if cl ix v = 0 ∧ ed (ac ix v) i = true then 1 / 2 else 0 := by
  unfold xH; rw [symW_fl]; simp [xD]

lemma xH_ne {e : Sym2 (V n)} (h : xH ix e ≠ 0) : ∃ v i, cl ix v = 0 ∧ ed (ac ix v) i = true ∧
    e = s(v, fl (ix (Sum.inl i)) v) ∧ xH ix e = 1 / 2 := by
  obtain ⟨v, j, rfl, hj⟩ := symW_ne h
  obtain ⟨i | p, rfl⟩ := ix.surjective j
  · have h1 := xH_inl ix v i
    by_cases hc : cl ix v = 0 ∧ ed (ac ix v) i = true
    · exact ⟨v, i, hc.1, hc.2, rfl, by rw [h1, if_pos hc]⟩
    · rw [if_neg hc] at h1; exact absurd h1 h
  · simp [xD] at hj

/-- Half the number of edges of the support at the point `a` of a fibre of class `0`. -/
noncomputable def xd (a : B3) : ℝ := ((univ.filter fun i => ed a i = true).card : ℝ) / 2

lemma xH_deg (v : V n) : wdeg (xH ix) v = if cl ix v = 0 then xd (ac ix v) else 0 := by
  unfold xH
  rw [symW_deg, sum_dirs ix]
  simp only [xD, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero]
  by_cases h : cl ix v = 0
  · simp only [h, true_and, if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, xd]; ring
  · simp [h]

/-! ## The reserve `Y` -/

/-- Demand of the reserve at the point `a` of a fibre of class `0`. -/
noncomputable def r0 (n : ℕ) (a : B3) : ℝ := (if md 0 a = none then 2 else 1) - wP n * xd a

/-- Part of this demand that goes to the other fibres. -/
noncomputable def rz (n : ℕ) (a : B3) : ℝ := r0 n a - (if md 0 a = none then 3 else 2) / n

/-- Mass between a fibre of class `c` and the adjacent fibres of class `c'`. -/
noncomputable def zw (n : ℕ) (a : B3) (c c' : Kl) : ℝ :=
  if c = 0 ∨ c' = 0 then rz n a / 3 else (1 - 2 / (n : ℝ) - rz n a / 3) / 2

lemma zw_symm (a : B3) (c c' : Kl) : zw n a c c' = zw n a c' c := by
  unfold zw; exact if_congr or_comm rfl rfl

/-- `Y`, direction by direction. -/
noncomputable def yD (v : V n) (j : Fin n) : ℝ :=
  Sum.elim (fun i => if md (cl ix v) (ac ix v) = some i then 0 else 1 / (n : ℝ))
    (fun p => zw n (ac ix v) (cl ix v) (cl ix v + sg p.1) / m) (ix.symm j)

lemma yD_symm (v : V n) (j : Fin n) : yD ix (fl j v) j = yD ix v j := by
  obtain ⟨i | p, rfl⟩ := ix.surjective j
  · simp only [yD, Equiv.symm_apply_apply, Sum.elim_inl, cl_inl, ac_inl, md_fb]
  · simp only [yD, Equiv.symm_apply_apply, Sum.elim_inr, cl_inr, ac_inr, add_add_self]
    rw [zw_symm]

/-- The reserve. -/
noncomputable def YH : Sym2 (V n) → ℝ := symW (yD ix) (yD_symm ix)

lemma YH_inl (v : V n) (i : Fin 3) : YH ix s(v, fl (ix (Sum.inl i)) v) =
    if md (cl ix v) (ac ix v) = some i then 0 else 1 / (n : ℝ) := by
  unfold YH; rw [symW_fl]; simp [yD]

lemma YH_inr (v : V n) (p : Fin 3 × Fin m) : YH ix s(v, fl (ix (Sum.inr p)) v) =
    zw n (ac ix v) (cl ix v) (cl ix v + sg p.1) / m := by
  unfold YH; rw [symW_fl]; simp [yD]

/-- Degrees of the reserve. -/
theorem YH_deg (hm : 0 < m) (v : V n) :
    wdeg (YH ix) v = if cl ix v = 0 then r0 n (ac ix v) else 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold YH
  rw [symW_deg, sum_dirs ix]
  simp only [yD, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h1 : (∑ i, if md (cl ix v) (ac ix v) = some i then (0 : ℝ) else 1 / (n : ℝ)) =
      (if md (cl ix v) (ac ix v) = none then 3 else 2) / (n : ℝ) := by
    have : ∀ i, (if md (cl ix v) (ac ix v) = some i then (0 : ℝ) else 1 / (n : ℝ)) =
        if md (cl ix v) (ac ix v) ≠ some i then 1 / (n : ℝ) else 0 := fun i => by
      by_cases h : md (cl ix v) (ac ix v) = some i <;> simp [h]
    rw [sum_congr rfl fun i _ => this i, ← sum_filter, sum_const, nsmul_eq_mul, free_card]
    split_ifs <;> push_cast <;> ring
  have h2 : ∀ s, (m : ℝ) * (zw n (ac ix v) (cl ix v) (cl ix v + sg s) / m) =
      zw n (ac ix v) (cl ix v) (cl ix v + sg s) := fun s => by field_simp
  rw [h1, sum_congr rfl fun s _ => h2 s, Fin.sum_univ_three]
  by_cases h : cl ix v = 0
  · rw [h]
    simp only [zw, true_or, if_true, rz]
    ring
  · rw [if_neg h]
    have hh : md (cl ix v) (ac ix v) ≠ none := fun h' => h (hole_class _ _ h')
    rw [if_neg hh]
    have key : ∀ c : Kl, c ≠ 0 → (c + sg 0 = 0 ∧ c + sg 1 ≠ 0 ∧ c + sg 2 ≠ 0) ∨
        (c + sg 0 ≠ 0 ∧ c + sg 1 = 0 ∧ c + sg 2 ≠ 0) ∨
        (c + sg 0 ≠ 0 ∧ c + sg 1 ≠ 0 ∧ c + sg 2 = 0) := by decide
    unfold zw
    rcases key _ h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp only [h, h0, h1, h2, or_false, or_true, false_or, if_true, if_false] <;> ring

end Design

end Combined.Realize.Holes
