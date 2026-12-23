module

public import Tests.TwoRegions

@[expose] public section

/-!
# Non-vacuity with two regions: conclusion of `StepCross`, premise of `StepTypes`

For `M` perfect in case (b) and a horizontal weight `Zh` of degrees one, `wiring_of_weight` gives (F1) to (F3)
with `P = M`, and `couplesReady_of_weight` the protected couples. `horW` is such a weight for the explicit
matching `twoM`. So `Marks`, `Wiring` and `CouplesReady` are realizable together (`premises_types`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

section General

variable {M : Finset (Sym2 (V n))} {s : Fin n} {Zh : Sym2 (V n) → ℝ}

lemma active_perfect (hM : IsPerfectMatchingOf (Q n) M) {p : Place n} :
    Active M p ↔ p.2 = false := by
  obtain ⟨v, c⟩ := p
  cases c <;> simp [Active, hM.2 v]

lemma splitW_perfect (hM : IsPerfectMatchingOf (Q n) M) (hd : ∀ v, wdeg Zh v = 1) (p q : Place n) :
    splitW M Zh s(p, q) = if p.2 = false ∧ q.2 = false then Zh s(p.1, q.1) else 0 := by
  rw [splitW_mk]; simp only [active_perfect hM, hd, mul_one, div_one]

lemma reach_perfect (hM : IsPerfectMatchingOf (Q n) M) {u v : V n} (h : Reach M u v) :
    v = u ∨ s(u, v) ∈ M :=
  block_marked hM.1.2 (F := ∅) (by rw [marked_empty]; exact mem_univ u) (by rwa [union_empty])

open Classical in
/-- (F1) to (F3) with `P = M`, all the positions being protected. -/
theorem wiring_of_weight {a B c : ℝ} {K : Finset (V n × Fin n)} (hn : 1 ≤ n)
    (hM : IsPerfectMatchingOf (Q n) M) (hMk : Marks c M (some s) (marked M ∅) K)
    (hw : IsWeight (freeHor M (some s)) Zh) (hd : ∀ v, wdeg Zh v = 1)
    (hmax : ∀ e, Zh e ≤ (n : ℝ) ^ (-a)) (hfl : ∀ e ∈ freeHor M (some s), (n : ℝ) ^ (-B) ≤ Zh e) :
    Wiring a B (c * (n : ℝ) ^ (7 / 10 : ℝ)) (c * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ)) M
      (some s) M (splitW M Zh) univ (fun _ => false)
      (fun x => univ.filter fun y => ∃ i, y = fl i x ∧ Detour M (some s) i x) := by
  classical
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hW := splitW_perfect hM hd
  have hpos : ∀ e ∈ freeHor M (some s), Zh e ≠ 0 := fun e he =>
    ((Real.rpow_pos_of_pos hnp _).trans_le (hfl e he)).ne'
  have hhor : ∀ {i : Fin n} {v : V n}, i ∈ hdirs (some s) → s(v, fl i v) ∈ freeE M →
      s(v, fl i v) ∈ freeHor M (some s) := fun hi h => mem_freeHor_mk.2 ⟨h, hi⟩
  have hA : ∀ x i, (fl i x ∈ univ.filter fun y => ∃ i, y = fl i x ∧ Detour M (some s) i x) ↔
      Detour M (some s) i x := by
    intro x i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i', h, hd⟩ => by rw [fl_inj h]; exact hd, fun h => ⟨i, rfl, h⟩⟩
  have hU : ∀ x, x ∈ marked M ∅ := fun x => by rw [marked_empty]; exact mem_univ x
  refine
    { sub := Subset.refl _, le := subset_union_left, forest := isLinearForest_perfect hM,
      nonneg := ?_, link := ?_, deg_one := ?_, max_le := ?_, floor := ?_,
      prot_active := fun v _ => (active_perfect hM).2 rfl, prot_piece := fun _ _ _ _ => mem_univ _,
      prot_pair := fun v _ v' _ hne _ hr => (reach_perfect hM hr).resolve_left hne.symm,
      A_sub := fun x y hy => ⟨mem_univ _, (mem_filter.1 hy).2⟩, A_card := ?_, A_link := ?_,
      list2 := ?_, list3 := ?_, list4 := ?_ }
  · intro e
    induction e using Sym2.ind with
    | h p q => rw [hW]; split_ifs; exacts [hw.nonneg _, le_rfl]
  · intro p q hpq
    rw [hW] at hpq
    split_ifs at hpq with h
    · have he := hw.mem_of_ne hpq
      refine ⟨(active_perfect hM).2 h.1, (active_perfect hM).2 h.2, he, fun hs => ?_⟩
      have hf : s(p.1, q.1) ∈ freeE M := by unfold freeHor at he; exact (mem_filter.1 he).1
      rcases reach_perfect hM hs.2.2.2 with h' | h'
      · exact hs.2.2.1 (Prod.ext h'.symm (h.1.trans h.2.symm))
      · exact (mem_freeE.1 hf).2 h'
    · exact absurd rfl hpq
  · intro p hp
    have hp := (active_perfect hM).1 hp
    unfold wdeg
    rw [Fintype.sum_prod_type, ← hd p.1]
    unfold wdeg
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_bool, hW, hW]; simp [hp]
  · intro e
    induction e using Sym2.ind with
    | h p q => rw [hW]; split_ifs; exacts [hmax _, by positivity]
  · intro e he
    induction e using Sym2.ind with
    | h p q =>
      rw [hW] at he ⊢
      split_ifs at he ⊢ with h
      · exact hfl _ (hw.mem_of_ne he)
      · exact absurd rfl he
  · intro x
    refine (hMk.l1 x).trans ?_
    norm_cast
    refine card_le_card_of_injOn (fun i => fl i x) ?_ (fun i _ i' _ h => fl_inj h)
    intro i hi
    exact mem_coe.2 ((hA x i).2 (mem_filter.1 (mem_filter.1 (mem_coe.1 hi)).1).2)
  · intro p hp y hy
    obtain ⟨i, rfl, hi⟩ := (mem_filter.1 hy).2
    rw [hW, if_pos ⟨(active_perfect hM).1 hp, rfl⟩]
    exact hpos _ (hhor hi.1 hi.2.1)
  · intro i x hg
    refine (hMk.l2 i x hg).trans ?_
    norm_cast
    refine card_le_card fun j hj => ?_
    have hj := (mem_filter.1 hj).1
    have hl := (mem_filter.1 hj).2
    refine mem_filter.2 ⟨hj, (hA x j).2 hl.2.1, ?_, ?_⟩
    · rw [fl_comm]; exact (hA _ j).2 hl.2.2.1
    · rw [hW, if_pos ⟨rfl, rfl⟩]; exact hpos _ (hhor hg.1 hl.2.2.2)
  · intro x i i' hne hi hi'
    have hi := (hA x i).1 hi
    have hi' := (hA x i').1 hi'
    refine (hMk.l3 x i i' hne hi hi').trans ?_
    norm_cast
    refine card_le_card fun j hj => ?_
    have hj := (mem_filter.1 hj).1
    obtain ⟨hjh, -, -, f1, f2, f3, f4⟩ := (mem_filter.1 hj).2
    refine mem_filter.2 ⟨hj, ⟨mem_univ _, mem_univ _, mem_univ _⟩, ?_, ?_, ?_, ?_⟩ <;>
      rw [hW, if_pos ⟨rfl, rfl⟩] <;> refine hpos _ ?_
    · exact hhor hjh f1
    · rw [fl_comm j i, Sym2.eq_swap] at f2 ⊢; exact hhor hi.1 f2
    · rw [fl_comm j i'] at f3 ⊢; exact hhor hi'.1 f3
    · rw [Sym2.eq_swap] at f4 ⊢; exact hhor hjh f4
  · intro j i hi
    refine (hMk.l4 j i hi).trans ?_
    norm_cast
    refine card_le_card fun x hx => ?_
    have hx := (mem_filter.1 hx).1
    refine mem_filter.2 ⟨hx, mem_univ _, mem_univ _, ?_⟩
    rw [hW, if_pos ⟨rfl, rfl⟩]
    exact hpos _ (hhor hi (mem_filter.1 hx).2.2.2)

theorem couplesReady_of_weight {B c : ℝ} {K : Finset (V n × Fin n)} (hn : 1 ≤ n)
    (hM : IsPerfectMatchingOf (Q n) M) (hMk : Marks c M (some s) (marked M ∅) K)
    (hd : ∀ v, wdeg Zh v = 1) (hfl : ∀ e ∈ freeHor M (some s), (n : ℝ) ^ (-B) ≤ Zh e) :
    CouplesReady s K (splitW M Zh) univ (fun _ => false) := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ e ∈ freeHor M (some s), Zh e ≠ 0 := fun e he =>
    ((Real.rpow_pos_of_pos hnp _).trans_le (hfl e he)).ne'
  intro κ hκ
  obtain ⟨h1, -, -, h2, h3⟩ := hMk.two_couple s rfl κ hκ
  -- a position whose vertical is prescribed has all its other edges free
  have key : ∀ (v : V n) (i : Fin n), i ≠ s → s(v, fl s v) ∈ M → s(v, fl i v) ∈ freeHor M (some s) := by
    intro v i hi hv
    refine mem_freeHor_mk.2 ⟨mem_freeE.2 ⟨edge_flip_mem i v, fun h => hi ?_⟩, by simpa using hi.symm⟩
    exact fl_inj (Sym2.congr_right.1 (eq_of_deg_le_one (hM.1.2 v) h hv (Sym2.mem_mk_left _ _)
      (Sym2.mem_mk_left _ _)))
  refine ⟨subset_univ _, ?_, ?_⟩ <;> rw [splitW_perfect hM hd, if_pos ⟨rfl, rfl⟩] <;>
    refine hpos _ ?_
  · exact key _ _ h1 h2
  · rw [fl_comm s κ.2]
    refine key _ _ h1 ?_
    simp only [fl, RuskeySavage.flip_flip]; rw [Sym2.eq_swap]; exact h2

end General

/-! ## The horizontal weight for `twoM` -/

/-- Directions of weight `1/n`: the control coordinates and the direction `1`. -/
def spec (hn : 10 ≤ n) : Finset (Fin n) := insert (cd hn 1 (by norm_num)) (ctl hn)

open Classical in
/-- `1/n` in the directions of `spec`, and the complement to one spread over the others. -/
noncomputable def horW (hn : 10 ≤ n) (e : Sym2 (V n)) : ℝ :=
  if e ∈ freeHor (twoM hn) (some (vs hn)) then
    if ∃ j ∈ spec hn, IsDir j e then 1 / (n : ℝ)
    else if ∃ v ∈ e, Zr hn v then (1 - 7 / n) / ((n : ℝ) - 9) else (1 - 8 / n) / ((n : ℝ) - 9)
  else 0

lemma horW_mk (hn : 10 ≤ n) (v : V n) (i : Fin n) : horW hn s(v, fl i v) =
    if i ≠ dirc hn v ∧ i ≠ vs hn then
      if i ∈ spec hn then 1 / (n : ℝ)
      else if Zr hn v then (1 - 7 / n) / ((n : ℝ) - 9) else (1 - 8 / n) / ((n : ℝ) - 9)
    else 0 := by
  classical
  have h1 : s(v, fl i v) ∈ freeHor (twoM hn) (some (vs hn)) ↔ i ≠ dirc hn v ∧ i ≠ vs hn := by
    rw [mem_freeHor_mk, mem_freeE, mem_twoM, mem_hdirs]
    refine ⟨fun h => ⟨h.1.2, fun h' => h.2 (by rw [h'])⟩, fun h => ⟨⟨edge_flip_mem i v, h.1⟩, ?_⟩⟩
    simpa using h.2.symm
  have h2 : (∃ j ∈ spec hn, IsDir j s(v, fl i v)) ↔ i ∈ spec hn := by
    constructor
    · rintro ⟨j, hj, hd⟩; rw [← isDir_mk_iff.1 hd]; exact hj
    · exact fun h => ⟨i, h, isDir_mk_iff.2 rfl⟩
  unfold horW
  simp only [h1, h2]
  by_cases hs : i ∈ spec hn
  · simp only [if_pos hs]
  · have hi : i ∉ ctl hn := fun h => hs (mem_insert_of_mem h)
    have h3 : (∃ w ∈ s(v, fl i v), Zr hn w) ↔ Zr hn v := by
      constructor
      · rintro ⟨w, hw, hz⟩
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        exacts [hz, (Zr_fl hn hi v).1 hz]
      · exact fun h => ⟨v, Sym2.mem_mk_left _ _, h⟩
    simp only [if_neg hs, h3]

lemma card_spec (hn : 10 ≤ n) : (spec hn).card = 8 := by
  unfold spec
  rw [card_insert_of_notMem (by simp [ctl, cd]), card_ctl]

lemma horW_off (hn : 10 ≤ n) {e : Sym2 (V n)} (h : e ∉ freeHor (twoM hn) (some (vs hn))) :
    horW hn e = 0 := by unfold horW; rw [if_neg h]

/-- Degree of a weight carried by edges of the cube, read direction by direction. -/
lemma wdeg_dirs {Y : Sym2 (V n) → ℝ} (hY : ∀ u v, ¬ (Q n).Adj u v → Y s(u, v) = 0) (v : V n) :
    wdeg Y v = ∑ i, Y s(v, fl i v) := by
  classical
  unfold wdeg
  rw [← sum_subset (subset_univ (univ.image fun i : Fin n => fl i v)) fun u _ hu => hY v u fun h => hu ?_]
  · rw [sum_image fun i _ j _ h => fl_inj h]
  · obtain ⟨i, rfl⟩ := adj_iff_flip.1 h
    exact mem_image_of_mem _ (mem_univ i)

lemma hor_adj {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {u v : V n}
    (h : s(u, v) ∈ freeHor M o) : (Q n).Adj u v := by
  classical
  unfold freeHor at h
  exact (mem_freeE.1 (mem_filter.1 h).1).1

lemma wdeg_horW (hn : 10 ≤ n) (v : V n) : wdeg (horW hn) v = 1 := by
  classical
  have h10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have h9 : (n : ℝ) - 9 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  rw [wdeg_dirs (fun u v h => horW_off hn fun h' => h (hor_adj h')) v]
  simp_rw [horW_mk]
  have hv0 : vs hn ∉ spec hn := by simp [spec, ctl, cd]
  have h1s : cd hn 1 (by norm_num) ∈ spec hn := mem_insert_self _ _
  -- directions that are neither vertical nor in `spec`
  set N := univ \ insert (vs hn) (spec hn) with hN
  have hNc : (N.card : ℝ) = n - 9 := by
    rw [hN, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hv0, card_spec, card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega)]; norm_num
  rw [← sum_sdiff (subset_univ (insert (vs hn) (spec hn))), sum_insert hv0, ← hN]
  rw [if_neg (show ¬ (vs hn ≠ dirc hn v ∧ vs hn ≠ vs hn) by simp), zero_add]
  have hdN : ∀ i ∈ N, i ≠ dirc hn v ∧ i ≠ vs hn ∧ i ∉ spec hn := by
    intro i hi
    simp only [hN, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hi
    refine ⟨fun h => ?_, hi⟩
    unfold dirc at h
    split_ifs at h
    · exact hi.2 (h ▸ h1s)
    · exact hi.1 h
  by_cases hz : Zr hn v
  · have hd : dirc hn v = cd hn 1 (by norm_num) := by unfold dirc; rw [if_pos hz]
    have e1 : ∑ i ∈ N, (if i ≠ dirc hn v ∧ i ≠ vs hn then if i ∈ spec hn then 1 / (n : ℝ)
        else if Zr hn v then (1 - 7 / n) / ((n : ℝ) - 9) else (1 - 8 / n) / ((n : ℝ) - 9)
        else 0) = (n - 9) * ((1 - 7 / n) / ((n : ℝ) - 9)) := by
      rw [← hNc, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨a1, a2, a3⟩ := hdN i hi
      rw [if_pos ⟨a1, a2⟩, if_neg a3, if_pos hz]
    have e2 : ∑ i ∈ spec hn, (if i ≠ dirc hn v ∧ i ≠ vs hn then if i ∈ spec hn then 1 / (n : ℝ)
        else if Zr hn v then (1 - 7 / n) / ((n : ℝ) - 9) else (1 - 8 / n) / ((n : ℝ) - 9)
        else 0) = 7 * (1 / (n : ℝ)) := by
      unfold spec
      rw [sum_insert (by simp [ctl, cd]), if_neg (by simp [hd]), zero_add]
      rw [show (7 : ℝ) = ((ctl hn).card : ℝ) by rw [card_ctl]; norm_num, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi => ?_
      rw [if_pos ⟨fun h => dirc_not_ctl hn v (h ▸ hi), fun h => vs_not_ctl hn (h ▸ hi)⟩,
        if_pos (mem_insert_of_mem hi)]
    rw [e1, e2]; field_simp; ring
  · have hd : dirc hn v = vs hn := by unfold dirc; rw [if_neg hz]
    have e1 : ∑ i ∈ N, (if i ≠ dirc hn v ∧ i ≠ vs hn then if i ∈ spec hn then 1 / (n : ℝ)
        else if Zr hn v then (1 - 7 / n) / ((n : ℝ) - 9) else (1 - 8 / n) / ((n : ℝ) - 9)
        else 0) = (n - 9) * ((1 - 8 / n) / ((n : ℝ) - 9)) := by
      rw [← hNc, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨a1, a2, a3⟩ := hdN i hi
      rw [if_pos ⟨a1, a2⟩, if_neg a3, if_neg hz]
    have e2 : ∑ i ∈ spec hn, (if i ≠ dirc hn v ∧ i ≠ vs hn then if i ∈ spec hn then 1 / (n : ℝ)
        else if Zr hn v then (1 - 7 / n) / ((n : ℝ) - 9) else (1 - 8 / n) / ((n : ℝ) - 9)
        else 0) = 8 * (1 / (n : ℝ)) := by
      rw [show (8 : ℝ) = ((spec hn).card : ℝ) by rw [card_spec]; norm_num, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi => ?_
      have : i ≠ vs hn := fun h => hv0 (h ▸ hi)
      rw [if_pos ⟨by rw [hd]; exact this, this⟩, if_pos hi]
    rw [e1, e2]; field_simp; ring

lemma horW_bounds (hn : 10 ≤ n) (h40 : 40 ≤ n) (e : Sym2 (V n)) :
    0 ≤ horW hn e ∧ horW hn e ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) ∧
      (e ∈ freeHor (twoM hn) (some (vs hn)) → (n : ℝ) ^ (-(1 : ℝ)) ≤ horW hn e) := by
  classical
  have h4 : (40 : ℝ) ≤ n := by exact_mod_cast h40
  have hnp : (0 : ℝ) < n := by linarith
  have h9 : (0 : ℝ) < (n : ℝ) - 9 := by linarith
  -- `1/(n-9) ≤ n^{-1/2}`
  have hs : 1 / ((n : ℝ) - 9) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hnp.le, ← one_div]
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnp _) ?_
    rw [← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnp.le
    have h2 : (6 : ℝ) ≤ Real.sqrt n := by
      rw [show (6 : ℝ) = Real.sqrt 36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num]; simp]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have k7 : (0 : ℝ) ≤ 7 / n := by positivity
  have k8 : (0 : ℝ) ≤ 8 / n := by positivity
  have b7 : (1 - 7 / (n : ℝ)) / (n - 9) ≤ 1 / (n - 9) := by gcongr; linarith
  have b8 : (1 - 8 / (n : ℝ)) / (n - 9) ≤ 1 / (n - 9) := by gcongr; linarith
  have bn : 1 / (n : ℝ) ≤ 1 / (n - 9) := one_div_le_one_div_of_le h9 (by linarith)
  have l8 : 1 / (n : ℝ) ≤ (1 - 8 / (n : ℝ)) / (n - 9) := by
    rw [div_le_div_iff₀ hnp h9]
    have : (1 - 8 / (n : ℝ)) * n = n - 8 := by field_simp
    rw [this]; linarith
  have l7 : 1 / (n : ℝ) ≤ (1 - 7 / (n : ℝ)) / (n - 9) := by
    rw [div_le_div_iff₀ hnp h9]
    have : (1 - 7 / (n : ℝ)) * n = n - 7 := by field_simp
    rw [this]; linarith
  have h0 : (0 : ℝ) < 1 / n := by positivity
  rw [Real.rpow_neg_one, ← one_div]
  unfold horW
  split_ifs with h1 h2 h3
  · exact ⟨h0.le, bn.trans hs, fun _ => le_rfl⟩
  · exact ⟨h0.le.trans l7, b7.trans hs, fun _ => l7⟩
  · exact ⟨h0.le.trans l8, b8.trans hs, fun _ => l8⟩
  · exact ⟨le_rfl, by positivity, fun h => absurd h h1⟩

/-- **Check, two regions.** For all `n ≥ 40` there are a maximal matching in case (b), marks,
and (F1) to (F3) with the thresholds of `StepCross`, the couples being ready. So the premises of `StepTypes`
are realizable, and the conclusion of `StepCross` is not contradictory. -/
theorem premises_types (hn : 40 ≤ n) : ∃ (M : Finset (Sym2 (V n))) (s : Fin n) (U : Finset (V n))
    (K : Finset (V n × Fin n)) (P : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ)
    (Prot : Finset (V n)) (priv : V n → Bool) (A : V n → Finset (V n)),
    IsMaximalMatchingOf (Q n) M ∧ InCase M (some s) ∧ Marks (1 / 100) M (some s) U K ∧
      Wiring (1 / 2) 1 (1 / 100 * (n : ℝ) ^ (7 / 10 : ℝ))
        (1 / 100 * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ)) M (some s) P W Prot priv A ∧
      CouplesReady s K W Prot priv := by
  have h10 : 10 ≤ n := by omega
  have hM := twoM_perfect h10
  have hMk := marks_two h10 hn
  have hb := horW_bounds h10 hn
  exact ⟨twoM h10, vs h10, marked (twoM h10) ∅, twoK h10, twoM h10, _, _, _, _, maximal_of_perfect hM,
    inCase_two h10 (by omega), hMk,
    wiring_of_weight (by omega) hM hMk ⟨fun e => (hb e).1, fun e he => horW_off h10 he⟩
      (wdeg_horW h10) (fun e => (hb e).2.1) (fun e he => (hb e).2.2 he),
    couplesReady_of_weight (by omega) hM hMk (wdeg_horW h10) (fun e he => (hb e).2.2 he)⟩

end Combined
