module

public import Tests.PerfectMatchings

@[expose] public section

/-!
# Two regions (case (b)): a perfect matching that satisfies the hypotheses of the steps

Explicit matching `twoM`: the vertical `0` everywhere, except on the subcube `v₃ = … = v₉ = 0`, where direction
`1` is used. It is perfect, has `2^{n-8}` vertical free edges, and couples of neighbouring prescribed verticals
(direction `2`). We get

* `twoM_perfect`, `inCase_two`: case (b) is realized by a perfect matching;
* `marks_two`: `Marks (1/100) M (some s) (marked M ∅) K`;

and `placesState_perfect` gives `PlacesState`. So the premises of `StepCross` are realizable.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-! ## Lists, for an arbitrary encoding of the regions -/

section Lists

variable {M : Finset (Sym2 (V n))}

lemma tcount_le_none (o : Option (Fin n)) (i : Fin n) (x : V n) :
    tcount M o i x ≤ tcount M none i x := by
  unfold tcount
  exact card_le_card (filter_subset_filter _ fun j _ => by simp)

lemma detour_of_none {s i : Fin n} {x : V n} (hi : i ≠ s) (h : Detour M none i x) :
    Detour M (some s) i x :=
  ⟨by simpa using Ne.symm hi, h.2.1, (Nat.mul_le_mul_left 4 (tcount_le_none _ i x)).trans h.2.2⟩

lemma list1_ge_some (hM : ∀ v, deg M v ≤ 1) (s : Fin n) (x : V n) :
    n ≤ 2 * (list1 M (some s) x).card + 20 := by
  classical
  have h1 := list1_ge hM x
  have h2 : list1 M none x ⊆ insert s (list1 M (some s) x) := fun i hi => by
    by_cases h : i = s
    · exact mem_insert.2 (Or.inl h)
    · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, detour_of_none h (mem_filter.1 hi).2⟩)
  have := (card_le_card h2).trans (card_insert_le _ _)
  omega

lemma list2_ge_some (hM : ∀ v, deg M v ≤ 1) {s i : Fin n} {x : V n}
    (hg : GoodPair M (some s) i x) : n ≤ 2 * (list2 M (some s) i x).card + 20 := by
  classical
  have hd : (hdirs (some s)).card ≤ n := (card_le_univ _).trans (by simp)
  have h2 : 2 * tcount M (some s) i x ≤ n := hg.2.trans hd
  have h := card_filter_ge (p := fun j => j ≠ i ∧ Detour M (some s) j x ∧
    Detour M (some s) j (fl i x) ∧ s(fl j x, fl i (fl j x)) ∈ freeE M)
    (S := ({i, s} ∪ ((univ.filter fun j => ¬ Detour M none j x) ∪
      univ.filter fun j => ¬ Detour M none j (fl i x))) ∪
      (hdirs (some s)).filter fun j : Fin n => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M) (by
    intro j hj
    have hj := (mem_filter.1 hj).2
    by_contra hn
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, mem_insert, not_or, not_not,
      not_and, mem_hdirs] at hn
    obtain ⟨⟨⟨h1, h1'⟩, h2, h3⟩, h4⟩ := hn
    exact hj ⟨h1, detour_of_none h1' h2, detour_of_none h1' h3,
      mem_freeE.2 ⟨edge_flip_mem i _, h4 (by simpa using Ne.symm h1') h1⟩⟩)
  have e1 := card_not_detour_le hM x
  have e2 := card_not_detour_le hM (fl i x)
  have e4 := card_union_le ({i, s} ∪ ((univ.filter fun j => ¬ Detour M none j x) ∪
      univ.filter fun j => ¬ Detour M none j (fl i x)))
      ((hdirs (some s)).filter fun j : Fin n => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M)
  have e5 := card_union_le {i, s} ((univ.filter fun j => ¬ Detour M none j x) ∪
      univ.filter fun j => ¬ Detour M none j (fl i x))
  have e6 := card_union_le (univ.filter fun j => ¬ Detour M none j x)
      (univ.filter fun j => ¬ Detour M none j (fl i x))
  have e8 : ({i, s} : Finset (Fin n)).card ≤ 2 := card_le_two
  have e3 : ((hdirs (some s)).filter fun j : Fin n => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M).card =
      tcount M (some s) i x := by unfold tcount; congr!
  have e7 : (list2 M (some s) i x).card = (univ.filter fun j => j ≠ i ∧ Detour M (some s) j x ∧
      Detour M (some s) j (fl i x) ∧ s(fl j x, fl i (fl j x)) ∈ freeE M).card := by
    unfold list2; congr!
  omega

lemma list3_ge_some (hM : ∀ v, deg M v ≤ 1) {s i i' : Fin n} {x : V n}
    (hi : Detour M (some s) i x) (hi' : Detour M (some s) i' x) :
    n ≤ 2 * (list3 M (some s) i i' x).card + 20 := by
  classical
  have h2 := hi.2.2
  have h2' := hi'.2.2
  set S₁ := univ.filter fun j : Fin n => s(fl i x, fl j (fl i x)) ∈ M with hS₁
  set S₂ := univ.filter fun j : Fin n => s(fl i' x, fl j (fl i' x)) ∈ M with hS₂
  set T₁ := (hdirs (some s)).filter fun j : Fin n => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M with hT₁
  set T₂ := (hdirs (some s)).filter fun j : Fin n => j ≠ i' ∧ s(fl j x, fl i' (fl j x)) ∈ M with hT₂
  have h := card_filter_ge (p := fun j => j ∈ hdirs (some s) ∧ j ≠ i ∧ j ≠ i' ∧
    s(fl i x, fl j (fl i x)) ∈ freeE M ∧ s(fl j (fl i x), fl j x) ∈ freeE M ∧
    s(fl j x, fl j (fl i' x)) ∈ freeE M ∧ s(fl j (fl i' x), fl i' x) ∈ freeE M)
    (S := ({i, i', s} ∪ (S₁ ∪ S₂)) ∪ (T₁ ∪ T₂)) (by
    intro j hj
    have hj := (mem_filter.1 hj).2
    by_contra hn
    simp only [hS₁, hS₂, hT₁, hT₂, mem_union, mem_filter, mem_univ, true_and, mem_singleton,
      mem_insert, not_or, not_and] at hn
    obtain ⟨⟨⟨h1, h1', h1s⟩, h3, h3'⟩, h4, h4'⟩ := hn
    have hs : j ∈ hdirs (some s) := by simpa using Ne.symm h1s
    refine hj ⟨hs, h1, h1', mem_freeE.2 ⟨edge_flip_mem j _, h3⟩, ?_, ?_, ?_⟩
    · rw [Sym2.eq_swap, fl_comm j i]; exact mem_freeE.2 ⟨edge_flip_mem i _, h4 hs h1⟩
    · rw [fl_comm j i']; exact mem_freeE.2 ⟨edge_flip_mem i' _, h4' hs h1'⟩
    · rw [Sym2.eq_swap]; exact mem_freeE.2 ⟨edge_flip_mem j _, h3'⟩)
  have e1 : S₁.card ≤ 1 := card_presc_le hM (fl i x)
  have e2 : S₂.card ≤ 1 := card_presc_le hM (fl i' x)
  have e3 : T₁.card = tcount M (some s) i x := by unfold tcount; congr!
  have e4 : T₂.card = tcount M (some s) i' x := by unfold tcount; congr!
  have e5 := card_union_le ({i, i', s} ∪ (S₁ ∪ S₂)) (T₁ ∪ T₂)
  have e6 := card_union_le ({i, i', s} : Finset (Fin n)) (S₁ ∪ S₂)
  have e7 := card_union_le S₁ S₂
  have e8 := card_union_le T₁ T₂
  have e9 : ({i, i', s} : Finset (Fin n)).card ≤ 3 := card_le_three
  have e10 : (list3 M (some s) i i' x).card = (univ.filter fun j => j ∈ hdirs (some s) ∧ j ≠ i ∧
      j ≠ i' ∧ s(fl i x, fl j (fl i x)) ∈ freeE M ∧ s(fl j (fl i x), fl j x) ∈ freeE M ∧
      s(fl j x, fl j (fl i' x)) ∈ freeE M ∧ s(fl j (fl i' x), fl i' x) ∈ freeE M).card := by
    unfold list3; congr!
  omega

end Lists

/-- Number of vertices whose coordinates in `T` are imposed. -/
lemma card_fix (T : Finset (Fin n)) (g : V n) :
    (univ.filter fun v : V n => ∀ j ∈ T, v j = g j).card = 2 ^ (n - T.card) := by
  classical
  have : (univ.filter fun v : V n => ∀ j ∈ T, v j = g j) =
      Fintype.piFinset fun j => if j ∈ T then {g j} else univ := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun j => ?_
    by_cases h : j ∈ T <;> simp [h]
  rw [this, Fintype.card_piFinset]
  have h2 : ∀ j : Fin n, (if j ∈ T then ({g j} : Finset Bool) else univ).card =
      if j ∈ T then 1 else 2 := fun j => by split_ifs <;> simp
  rw [prod_congr rfl fun j _ => h2 j, prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have h3 : (univ.filter fun j => j ∉ T) = univ \ T := by ext j; simp
  rw [h3, card_sdiff_of_subset (subset_univ T)]; simp

/-! ## The matching -/

section Two

/-- Coordinate `k < 10`. -/
def cd (hn : 10 ≤ n) (k : ℕ) (hk : k < 10) : Fin n := ⟨k, by omega⟩

/-- The seven control coordinates `3, …, 9`. -/
def ctl (hn : 10 ≤ n) : Finset (Fin n) := univ.filter fun j => 3 ≤ j.1 ∧ j.1 < 10

lemma card_ctl (hn : 10 ≤ n) : (ctl hn).card = 7 := by
  have : ctl hn = (Finset.Ico 3 10).attachFin fun m hm => by
      have := (mem_Ico.1 hm).2; omega := by
    ext j; simp [ctl]
  rw [this, card_attachFin]; simp

/-- The exceptional subcube. -/
def Zr (hn : 10 ≤ n) (v : V n) : Prop := ∀ j ∈ ctl hn, v j = false

instance (hn : 10 ≤ n) (v : V n) : Decidable (Zr hn v) := by unfold Zr; infer_instance

/-- Prescribed direction at `v`. -/
def dirc (hn : 10 ≤ n) (v : V n) : Fin n := if Zr hn v then cd hn 1 (by norm_num) else cd hn 0 (by norm_num)

lemma Zr_fl (hn : 10 ≤ n) {i : Fin n} (hi : i ∉ ctl hn) (v : V n) : Zr hn (fl i v) ↔ Zr hn v := by
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hne : j ≠ i := fun h => hi (by rw [← h]; exact hj)
  rw [fl, flip_apply_ne hne]

lemma dirc_not_ctl (hn : 10 ≤ n) (v : V n) : dirc hn v ∉ ctl hn := by
  unfold dirc; split_ifs <;> simp [ctl, cd]

lemma dirc_fl (hn : 10 ≤ n) {i : Fin n} (hi : i ∉ ctl hn) (v : V n) : dirc hn (fl i v) = dirc hn v := by
  unfold dirc; simp only [Zr_fl hn hi v]

/-- The matching `{v, v^{dirc v}}`. -/
def twoM (hn : 10 ≤ n) : Finset (Sym2 (V n)) := univ.image fun v => s(v, fl (dirc hn v) v)

lemma mem_twoM (hn : 10 ≤ n) {v : V n} {i : Fin n} : s(v, fl i v) ∈ twoM hn ↔ i = dirc hn v := by
  constructor
  · intro h
    obtain ⟨w, -, hw⟩ := mem_image.1 h
    rcases Sym2.eq_iff.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h2; exact (flip_inj_left h2).symm
    · have h3 : dirc hn v = dirc hn w := by rw [← h2]; exact dirc_fl hn (dirc_not_ctl hn w) w
      have h4 : fl (dirc hn w) v = w := by rw [← h2]; exact RuskeySavage.flip_flip _ _
      rw [h3]; exact (flip_inj_left (v := v) (h4.trans h1)).symm
  · rintro rfl; exact mem_image_of_mem _ (mem_univ v)

lemma twoM_perfect (hn : 10 ≤ n) : IsPerfectMatchingOf (Q n) (twoM hn) := by
  have hdeg : ∀ v, deg (twoM hn) v = 1 := by
    intro v
    unfold deg
    rw [card_eq_one]
    refine ⟨s(v, fl (dirc hn v) v), ?_⟩
    ext e
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨w, -, rfl⟩ := mem_image.1 he
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · rfl
      · rw [dirc_fl hn (dirc_not_ctl hn w) w]
        simp only [fl, RuskeySavage.flip_flip]; rw [Sym2.eq_swap]
    · rintro rfl
      exact ⟨mem_image_of_mem _ (mem_univ v), Sym2.mem_mk_left _ _⟩
  refine ⟨⟨fun e he => ?_, fun v => (hdeg v).le⟩, hdeg⟩
  obtain ⟨v, -, rfl⟩ := mem_image.1 he
  exact edge_flip_mem _ v

/-- Vertical direction. -/
abbrev vs (hn : 10 ≤ n) : Fin n := cd hn 0 (by norm_num)

lemma vs_not_ctl (hn : 10 ≤ n) : vs hn ∉ ctl hn := by simp [ctl, cd]

lemma vs_free_iff (hn : 10 ≤ n) {v : V n} : s(v, fl (vs hn) v) ∈ freeE (twoM hn) ↔ Zr hn v := by
  rw [mem_freeE, mem_twoM]
  constructor
  · rintro ⟨-, h⟩
    by_contra hz
    exact h (by unfold dirc; rw [if_neg hz])
  · intro hz
    refine ⟨edge_flip_mem _ v, ?_⟩
    unfold dirc; rw [if_pos hz]; simp [cd]

/-- There are `2^{n-8}` vertical free edges. -/
lemma freeDir_two (hn : 10 ≤ n) : freeDir (twoM hn) (vs hn) = 2 ^ (n - 8) := by
  classical
  have hT : (insert (vs hn) (ctl hn)).card = 8 := by
    rw [card_insert_of_notMem (vs_not_ctl hn), card_ctl]
  rw [← hT, ← card_fix (insert (vs hn) (ctl hn)) fun _ => false]
  unfold freeDir Wcount
  symm
  refine card_bij (fun v _ => s(v, fl (vs hn) v)) ?_ ?_ ?_
  · intro v hv
    have hv := (mem_filter.1 hv).2
    have hz : Zr hn v := fun j hj => hv j (mem_insert_of_mem hj)
    exact mem_filter.2 ⟨mem_univ _, mem_freeE.1 ((vs_free_iff hn).2 hz), v, rfl⟩
  · intro v hv w hw h
    have e1 := (mem_filter.1 hv).2 _ (mem_insert_self _ _)
    have e2 := (mem_filter.1 hw).2 _ (mem_insert_self _ _)
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · rw [h1, fl, flip_apply_self, e2] at e1; exact absurd e1 (by decide)
  · intro e he
    obtain ⟨hf, v, rfl⟩ := (mem_filter.1 he).2
    have hz := (vs_free_iff hn).1 (mem_freeE.2 hf)
    by_cases hv : v (vs hn) = false
    · refine ⟨v, mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩, rfl⟩
      rcases mem_insert.1 hj with rfl | hj
      exacts [hv, hz j hj]
    · have hv' : v (vs hn) = true := by simpa using hv
      refine ⟨fl (vs hn) v, mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩, ?_⟩
      · rcases mem_insert.1 hj with rfl | hj
        · rw [fl, flip_apply_self, hv']; rfl
        · exact (Zr_fl hn (vs_not_ctl hn) v).2 hz j hj
      · simp only [fl, RuskeySavage.flip_flip]; exact Sym2.eq_swap

lemma pow_sub_eq {k : ℕ} (hk : k ≤ n) : (2 : ℝ) ^ (n - k) * 2 ^ k = 2 ^ n := by
  rw [← pow_add, Nat.sub_add_cancel hk]

/-- **Check**: case (b) is realized. -/
theorem inCase_two (hn : 10 ≤ n) (h16 : 16 ≤ n) : InCase (twoM hn) (some (vs hn)) := by
  have h8 := pow_sub_eq (n := n) (k := 8) (by omega)
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  show (2 : ℝ) ^ (freeExp * n) ≤ freeDir (twoM hn) (vs hn) ∧
    (freeDir (twoM hn) (vs hn) : ℝ) < (2 : ℝ) ^ n / 100
  rw [freeDir_two]
  push_cast
  constructor
  · refine (two_free_le_half n).trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_sub (by omega)]
    have : (16 : ℝ) ≤ n := by exact_mod_cast h16
    push_cast; linarith
  · norm_num at h8 ⊢; linarith

/-- The couples: `(v, 2)` with `v₀ = v₂ = 0`, `v` outside the exceptional subcube. -/
def twoK (hn : 10 ≤ n) : Finset (V n × Fin n) :=
  (univ.filter fun v : V n => (v (vs hn) = false ∧ v (cd hn 2 (by norm_num)) = false) ∧
    ¬ Zr hn v).image fun v => (v, cd hn 2 (by norm_num))

lemma marked_two (hn : 10 ≤ n) : marked (twoM hn) ∅ = univ := marked_empty _

/-- **Check, the marking proposition with two regions.** With `placesState_perfect`, the premises of `StepCross` are
realizable. -/
theorem marks_two (hn : 10 ≤ n) (h40 : 40 ≤ n) :
    Marks (1 / 100) (twoM hn) (some (vs hn)) (marked (twoM hn) ∅) (twoK hn) := by
  classical
  have hM := (twoM_perfect hn).1.2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn40 : (40 : ℝ) ≤ n := by exact_mod_cast h40
  have hp : (n : ℝ) ^ (7 / 10 : ℝ) ≤ n := by
    calc (n : ℝ) ^ (7 / 10 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have key : ∀ m : ℕ, n ≤ 2 * m + 20 → 1 / 100 * (n : ℝ) ^ (7 / 10 : ℝ) ≤ m := fun m hm => by
    have : (n : ℝ) ≤ 2 * m + 20 := by exact_mod_cast hm
    linarith
  have h5 : (n : ℝ) ^ (-(1 / 5) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have h5' : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 5) : ℝ) := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h02 : vs hn ≠ cd hn 2 (by norm_num) := by simp [cd]
  have h2c : cd hn 2 (by norm_num) ∉ ctl hn := by simp [ctl, cd]
  rw [marked_two]
  refine
    { l1 := fun x => key _ ?_, l2 := fun i x hg => key _ ?_, l3 := fun x i i' _ hi hi' => key _ ?_,
      l4 := fun j i hi => ?_, one := fun h => absurd h (by simp), two_free := fun s hs => ?_,
      two_couple := fun s hs κ hκ => ?_, two_disjoint := fun s hs κ hκ κ' hκ' hne => ?_,
      two_card := fun s hs => ?_ }
  · have := list1_ge_some hM (vs hn) x
    simp only [mem_univ, filter_true]; exact this
  · have := list2_ge_some hM hg
    simp only [mem_univ, and_self, filter_true]; exact this
  · have := list3_ge_some hM hi hi'
    simp only [mem_univ, and_self, filter_true]; exact this
  · -- list 4: a control coordinate equal to `1` makes the pair free
    simp only [mem_univ, and_self, filter_true]
    have his : i ≠ vs hn := fun h => (mem_hdirs.1 hi) (by rw [h])
    obtain ⟨t, htc, hti⟩ : ∃ t ∈ ctl hn, t ≠ i := by
      by_cases h : cd hn 3 (by norm_num) = i
      · exact ⟨cd hn 4 (by norm_num), by simp [ctl, cd], by rw [← h]; simp [cd]⟩
      · exact ⟨cd hn 3 (by norm_num), by simp [ctl, cd], h⟩
    have hts : t ≠ vs hn := fun h => vs_not_ctl hn (h ▸ htc)
    let g : V n := fun k => if k = vs hn then j else if k = t then true else false
    have hsub : (univ.filter fun v : V n => ∀ k ∈ ({vs hn, i, t} : Finset (Fin n)), v k = g k) ⊆
        list4 (twoM hn) (some (vs hn)) j i := by
      intro v hv
      have hv := (mem_filter.1 hv).2
      have e1 : v (vs hn) = j := by rw [hv _ (by simp)]; simp [g]
      have e2 : v i = false := by rw [hv _ (by simp)]; simp [g, his, hti.symm]
      have e3 : v t = true := by rw [hv _ (by simp)]; simp [g, hts]
      refine mem_filter.2 ⟨mem_univ _, by simpa using e1, e2, mem_freeE.2 ⟨edge_flip_mem i v, ?_⟩⟩
      rw [mem_twoM]
      have hz : ¬ Zr hn v := fun h => by have := h t htc; rw [e3] at this; exact absurd this (by decide)
      unfold dirc; rw [if_neg hz]; exact his
    have hc := card_le_card hsub
    rw [card_fix, card_insert_of_notMem (by simp [his.symm, hts.symm]), card_pair hti.symm] at hc
    have hc' : (2 : ℝ) ^ (n - 3) ≤ (list4 (twoM hn) (some (vs hn)) j i).card := by exact_mod_cast hc
    have h3 := pow_sub_eq (n := n) (k := 3) (by omega)
    have hr : regSize (some (vs hn)) = 2 ^ (n - 1) := by
      unfold regSize
      have : hdirs (some (vs hn)) = univ.erase (vs hn) := by ext i; simp [hdirs, eq_comm]
      rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [hr]; push_cast
    have h1 := pow_sub_eq (n := n) (k := 1) (by omega)
    refine le_trans ?_ hc'
    norm_num at h3 h1 ⊢
    nlinarith
  · obtain rfl : vs hn = s := by simpa using hs
    simp only [mem_univ, implies_true, filter_true]
    have h1 : freeDir (twoM hn) (vs hn) ≤ (freeVert (twoM hn) (some (vs hn))).card := by
      unfold freeDir Wcount
      refine card_le_card fun e he => ?_
      obtain ⟨hf, hd⟩ := (mem_filter.1 he).2
      unfold freeVert
      exact mem_filter.2 ⟨mem_freeE.2 hf, _, rfl, hd⟩
    have h1' : (freeDir (twoM hn) (vs hn) : ℝ) ≤ (freeVert (twoM hn) (some (vs hn))).card := by
      exact_mod_cast h1
    have h0 : (0 : ℝ) ≤ freeDir (twoM hn) (vs hn) := Nat.cast_nonneg _
    refine le_trans ?_ h1'
    nlinarith
  · obtain rfl : vs hn = s := by simpa using hs
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hκ
    obtain ⟨-, ⟨hv0, hv2⟩, hz⟩ := mem_filter.1 hv
    refine ⟨h02.symm, hv0, subset_univ _, ?_, ?_⟩
    · rw [mem_twoM]; unfold dirc; rw [if_neg hz]
    · rw [mem_twoM, dirc_fl hn h2c]; unfold dirc; rw [if_neg hz]
  · obtain rfl : vs hn = s := by simpa using hs
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hκ
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hκ'
    obtain ⟨-, ⟨hv0, hv2⟩, -⟩ := mem_filter.1 hv
    obtain ⟨-, ⟨hw0, hw2⟩, -⟩ := mem_filter.1 hw
    -- `v` is recovered by setting the coordinates `0` and `2` back to zero
    let r : V n → V n := fun x => Function.update (Function.update x (vs hn) false)
      (cd hn 2 (by norm_num)) false
    have hr : ∀ v : V n, v (vs hn) = false → v (cd hn 2 (by norm_num)) = false →
        ∀ x ∈ couplePos (vs hn) (v, cd hn 2 (by norm_num)), r x = v := by
      intro v h0 h2 x hx
      simp only [couplePos, mem_insert, mem_singleton] at hx
      funext k
      rcases hx with rfl | rfl | rfl | rfl <;>
        by_cases hk0 : k = vs hn <;> by_cases hk2 : k = cd hn 2 (by norm_num) <;>
        simp_all [r, fl, RuskeySavage.flip, Function.update_apply]
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne (by rw [← hr v hv0 hv2 x hx, hr w hw0 hw2 x hx'])
  · obtain rfl : vs hn = s := by simpa using hs
    unfold twoK
    rw [card_image_of_injective _ fun v w h => congrArg Prod.fst h]
    have h1 : 2 ^ (n - 2) ≤ (univ.filter fun v : V n => (v (vs hn) = false ∧
        v (cd hn 2 (by norm_num)) = false) ∧ ¬ Zr hn v).card + 2 ^ (n - 7) := by
      have e1 := card_fix ({vs hn, cd hn 2 (by norm_num)} : Finset (Fin n)) fun _ => false
      rw [card_pair h02] at e1
      have e2 := card_fix (ctl hn) fun _ => false
      rw [card_ctl] at e2
      rw [← e1, ← e2]
      refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
      have hv := (mem_filter.1 hv).2
      by_cases hz : Zr hn v
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hz⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ⟨hv _ (by simp), hv _ (by simp)⟩, hz⟩)
    have h1' : (2 : ℝ) ^ (n - 2) ≤ (univ.filter fun v : V n => (v (vs hn) = false ∧
        v (cd hn 2 (by norm_num)) = false) ∧ ¬ Zr hn v).card + 2 ^ (n - 7) := by exact_mod_cast h1
    have h2 := pow_sub_eq (n := n) (k := 2) (by omega)
    have h7 := pow_sub_eq (n := n) (k := 7) (by omega)
    norm_num at h2 h7 ⊢
    nlinarith

/-- **Premises of `StepCross`, and of `StepOpen` to `StepPlaces`, with two regions**: realizable for all
`n ≥ 40`. -/
theorem premises_two (hn : 40 ≤ n) : ∃ (M : Finset (Sym2 (V n))) (s : Fin n)
    (K : Finset (V n × Fin n)), IsMaximalMatchingOf (Q n) M ∧ InCase M (some s) ∧
      Marks (1 / 100) M (some s) (marked M ∅) K ∧ PlacesState (1 / 2) 1 M ∅ M (unifW M) := by
  have h10 : 10 ≤ n := by omega
  exact ⟨twoM h10, vs h10, twoK h10, maximal_of_perfect (twoM_perfect h10),
    inCase_two h10 (by omega), marks_two h10 hn, placesState_perfect (by omega) (twoM_perfect h10)⟩

end Two

end Combined
