module

public import RuskeySavage.Crossing.SpoiledRows
public import RuskeySavage.Cases.Lists

@[expose] public section

/-!
# The crossing proposition: the lists as sets of rows, and the test family of the last draw
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage Filter Topology
open Combined.Proofs

variable {n : ℕ}

/-- Index of a list: lists 1, 2, 3 (local) and 4 (global). -/
abbrev TIx (n : ℕ) := (V n ⊕ (Fin n × V n) ⊕ (V n × Fin n × Fin n)) ⊕ (Bool × Fin n)

/-- A row of list 1. -/
def line1' (x : V n) (i : Fin n) : Finset (V n) := {fl i x}

section Lists

variable (M : Finset (Sym2 (V n))) (s : Fin n) (U : Finset (V n))

open Classical in
noncomputable def L1 (x : V n) : Finset (Fin n) := (list1 M (some s) x).filter fun i => fl i x ∈ U

open Classical in
noncomputable def L2 (i : Fin n) (x : V n) : Finset (Fin n) :=
  if GoodPair M (some s) i x then
    (list2 M (some s) i x).filter fun j => fl j x ∈ U ∧ fl i (fl j x) ∈ U
  else ∅

open Classical in
noncomputable def L3 (x : V n) (i i' : Fin n) : Finset (Fin n) :=
  if i ≠ i' ∧ Detour M (some s) i x ∧ Detour M (some s) i' x then
    (list3 M (some s) i i' x).filter fun j =>
      fl j (fl i x) ∈ U ∧ fl j x ∈ U ∧ fl j (fl i' x) ∈ U
  else ∅

open Classical in
noncomputable def L4 (j : Bool) (i : Fin n) : Finset (V n) :=
  if i ∈ hdirs (some s) then (list4 M (some s) j i).filter fun x => x ∈ U ∧ fl i x ∈ U else ∅

/-- The rows of the list `t`. -/
noncomputable def rowsT : TIx n → Finset (Finset (V n))
  | .inl (.inl x) => (L1 M s U x).image (line1' x)
  | .inl (.inr (.inl (i, x))) => (L2 M s U i x).image (line2 i x)
  | .inl (.inr (.inr (x, i, i'))) => (L3 M s U x i i').image (line3 i i' x)
  | .inr (j, i) => (L4 M s U j i).image (line4 i)

lemma card_rows1 (x : V n) : (rowsT M s U (.inl (.inl x))).card = (L1 M s U x).card :=
  card_image_of_injective _ fun _ _ h => flip_inj_left (singleton_injective h)

lemma disj1 (x : V n) {i j : Fin n} (h : i ≠ j) : Disjoint (line1' x i) (line1' x j) := by
  unfold line1'
  rw [disjoint_singleton]
  exact fun e => h (flip_inj_left e)

lemma inj_of_disj {β : Type*} [DecidableEq β] {T : Finset β} {f : β → Finset (V n)}
    (hne : ∀ a ∈ T, (f a).Nonempty) (hd : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (f a) (f b)) :
    (T.image f).card = T.card := by
  refine card_image_of_injOn fun a ha b hb h => ?_
  by_contra hab
  have h1 := hd a ha b hb hab
  rw [h, disjoint_self_iff_empty] at h1
  exact (hne b hb).ne_empty h1

lemma sub2 (i : Fin n) (x : V n) {j : Fin n} (hj : j ∈ L2 M s U i x) : j ∈ list2 M (some s) i x := by
  unfold L2 at hj; split_ifs at hj
  · exact (mem_filter.1 hj).1
  · exact absurd hj (notMem_empty _)

lemma sub3 (x : V n) (i i' : Fin n) {j : Fin n} (hj : j ∈ L3 M s U x i i') :
    j ∈ list3 M (some s) i i' x := by
  unfold L3 at hj; split_ifs at hj
  · exact (mem_filter.1 hj).1
  · exact absurd hj (notMem_empty _)

lemma sub4 (j : Bool) (i : Fin n) {x : V n} (hx : x ∈ L4 M s U j i) : x ∈ list4 M (some s) j i := by
  unfold L4 at hx; split_ifs at hx
  · exact (mem_filter.1 hx).1
  · exact absurd hx (notMem_empty _)

lemma card_rows2 (i : Fin n) (x : V n) :
    (rowsT M s U (.inl (.inr (.inl (i, x))))).card = (L2 M s U i x).card :=
  inj_of_disj (fun a _ => ⟨fl a x, by simp [line2]⟩) fun a ha b _ hab =>
    line2_disjoint (sub2 M s U i x ha) hab

lemma card_rows3 (x : V n) (i i' : Fin n) :
    (rowsT M s U (.inl (.inr (.inr (x, i, i'))))).card = (L3 M s U x i i').card :=
  inj_of_disj (fun a _ => ⟨fl a x, by simp [line3]⟩) fun a ha b _ hab =>
    line3_disjoint (sub3 M s U x i i' ha) hab

lemma card_rows4 (j : Bool) (i : Fin n) : (rowsT M s U (.inr (j, i))).card = (L4 M s U j i).card :=
  inj_of_disj (fun a _ => ⟨a, by simp [line4]⟩) fun a ha b hb hab =>
    line4_disjoint (sub4 M s U j i ha) (sub4 M s U j i hb) hab

lemma rows_card_le (t : TIx n) : ∀ r ∈ rowsT M s U t, r.card ≤ 3 := by
  intro r hr
  rcases t with (x | ⟨i, x⟩ | ⟨x, i, i'⟩) | ⟨j, i⟩ <;> simp only [rowsT] at hr <;>
    obtain ⟨a, -, rfl⟩ := mem_image.1 hr
  · simp [line1']
  · exact card_le_two.trans (by norm_num)
  · exact card_le_three
  · exact card_le_two.trans (by norm_num)

lemma rows_disj (t : TIx n) : ∀ r ∈ rowsT M s U t, ∀ r' ∈ rowsT M s U t, r ≠ r' →
    Disjoint r r' := by
  intro r hr r' hr' hne
  rcases t with (x | ⟨i, x⟩ | ⟨x, i, i'⟩) | ⟨j, i⟩ <;> simp only [rowsT] at hr hr' <;>
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hr <;> obtain ⟨b, hb, rfl⟩ := mem_image.1 hr' <;>
    have hab : a ≠ b := fun h => hne (by rw [h])
  · exact disj1 x hab
  · exact line2_disjoint (sub2 M s U i x ha) hab
  · exact line3_disjoint (sub3 M s U x i i' ha) hab
  · exact line4_disjoint (sub4 M s U j i ha) (sub4 M s U j i hb) hab

/-- Positions within two flips of `z`. -/
noncomputable def near2 (z : V n) : Finset (V n) :=
  univ.image fun p : Option (Fin n) × Option (Fin n) =>
    let y := p.1.elim z fun i => fl i z
    p.2.elim y fun i => fl i y

lemma card_near2 (z : V n) : (near2 z).card ≤ (n + 1) * (n + 1) := by
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]

lemma near2_one (i : Fin n) (x : V n) : x ∈ near2 (fl i x) :=
  mem_image.2 ⟨(some i, none), mem_univ _, by simp [fl_fl']⟩

lemma near2_two (i j : Fin n) (x : V n) : x ∈ near2 (fl i (fl j x)) :=
  mem_image.2 ⟨(some i, some j), mem_univ _, by simp [fl_fl']⟩

open Classical in
/-- The local lists that test `z`. -/
noncomputable def testsAt (z : V n) : Finset (TIx n) :=
  (near2 z).biUnion fun x =>
    ({.inl (.inl x)} : Finset (TIx n)) ∪
      (univ.image fun i : Fin n => .inl (.inr (.inl (i, x)))) ∪
      (univ.image fun p : Fin n × Fin n => .inl (.inr (.inr (x, p.1, p.2))))

open Classical in
lemma card_testsAt (z : V n) : (testsAt z).card ≤ (n + 1) * (n + 1) * (1 + n + n * n) := by
  refine card_biUnion_le.trans ?_
  have h : ∀ x ∈ near2 z, (({.inl (.inl x)} : Finset (TIx n)) ∪
      (univ.image fun i : Fin n => .inl (.inr (.inl (i, x)))) ∪
      (univ.image fun p : Fin n × Fin n => .inl (.inr (.inr (x, p.1, p.2))))).card ≤
      1 + n + n * n := by
    intro x _
    refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add (card_singleton _).le (card_image_le.trans ?_))) (card_image_le.trans ?_))
    · rw [card_univ, Fintype.card_fin]
    · rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  refine (sum_le_sum h).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_near2 z)

open Classical in
lemma mem_testsAt {t : TIx n} {z : V n} {r : Finset (V n)} (hr : r ∈ rowsT M s U t) (hz : z ∈ r)
    (hloc : t.isLeft) : t ∈ testsAt z := by
  rcases t with (x | ⟨i, x⟩ | ⟨x, i, i'⟩) | ⟨j, i⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hr
    rw [mem_singleton.1 hz]
    exact mem_biUnion.2 ⟨x, near2_one a x,
      mem_union_left _ (mem_union_left _ (mem_singleton_self _))⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hr
    refine mem_biUnion.2 ⟨x, ?_, mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))⟩
    simp only [line2, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [near2_one a x, near2_two i a x]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hr
    refine mem_biUnion.2 ⟨x, ?_, mem_union_right _ (mem_image_of_mem _ (mem_univ (i, i')))⟩
    simp only [line3, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [near2_two a i x, near2_one a x, near2_two a i' x]
  · simp at hloc

end Lists

/-- The thresholds of the tests. -/
structure TNum (cm C : ℝ) (n : ℕ) : Prop where
  n40 : 40 ≤ n
  loc : 12288 * (Real.log n ^ 2 + 1) ≤ cm * (n : ℝ) ^ (7 / 10 : ℝ)
  glob : (2 : ℝ) ^ (freeExp * (n : ℝ)) * (n : ℝ) ^ (-C) ≤ cm * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ (-(1 / 5) : ℝ)
  big : 24576 ≤ cm * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ (-(1 / 5) : ℝ)
  two : 2 ≤ cm * (n : ℝ) ^ (C - 1 / 5)
  C12 : 12 ≤ C
  cm0 : 0 < cm

lemma eventually_TNum {cm C : ℝ} (hcm : 0 < cm) (hC : 12 ≤ C) : ∀ᶠ n : ℕ in atTop, TNum cm C n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- `log² n + 1 = o(n^{7/10})`
  have h1 : ∀ᶠ n : ℕ in atTop, 12288 * (Real.log n ^ 2 + 1) ≤ cm * (n : ℝ) ^ (7 / 10 : ℝ) := by
    have e1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 7 / 20 by norm_num)).bound
      (show (0 : ℝ) < Real.sqrt (cm / 24576) by positivity)
    have e2 := (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 10 by norm_num)).eventually_ge_atTop
      (24576 / cm)
    filter_upwards [hcast.eventually e1, hcast.eventually e2, eventually_ge_atTop 1] with n a1 a2 a3
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast a3
    have hn0 : (0 : ℝ) < n := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hn1),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at a1
    have a4 := mul_self_le_mul_self (Real.log_nonneg hn1) a1
    have a5 : Real.sqrt (cm / 24576) * (n : ℝ) ^ (7 / 20 : ℝ) *
        (Real.sqrt (cm / 24576) * (n : ℝ) ^ (7 / 20 : ℝ)) = cm / 24576 * (n : ℝ) ^ (7 / 10 : ℝ) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), ← Real.rpow_add hn0]
      norm_num
    rw [a5] at a4
    rw [div_le_iff₀ hcm] at a2
    nlinarith [a4, a2]
  -- the exponential terms
  have hexp : ∀ r : ℝ, ∀ K : ℝ, ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ r ≤ (2 : ℝ) ^ (freeExp * (n : ℝ)) := by
    intro r K
    have hb : 0 < Real.log 2 * freeExp := log_free_pos
    have e1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r (Real.log 2 * freeExp) hb).comp
      hcast).const_mul K
    rw [mul_zero] at e1
    filter_upwards [e1.eventually (gt_mem_nhds one_pos)] with n a1
    simp only [Function.comp_apply] at a1
    have e2 : (2 : ℝ) ^ (freeExp * (n : ℝ)) = Real.exp (Real.log 2 * freeExp * n) := by
      rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
    have e3 : Real.exp (-(Real.log 2 * freeExp) * n) * Real.exp (Real.log 2 * freeExp * n) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    rw [e2]
    have := mul_le_mul_of_nonneg_right a1.le (Real.exp_pos (Real.log 2 * freeExp * n)).le
    rw [one_mul] at this
    refine le_trans (le_of_eq ?_) this
    calc K * (n : ℝ) ^ r = K * (n : ℝ) ^ r * (Real.exp (-(Real.log 2 * freeExp) * n) *
          Real.exp (Real.log 2 * freeExp * n)) := by rw [e3, mul_one]
      _ = _ := by ring
  have h2 : ∀ᶠ n : ℕ in atTop, cm * (n : ℝ) ^ (C - 1 / 5) ≥ 2 := by
    have e1 := (tendsto_rpow_atTop (show (0 : ℝ) < C - 1 / 5 by linarith)).eventually_ge_atTop (2 / cm)
    filter_upwards [hcast.eventually e1] with n a1
    rw [div_le_iff₀ hcm] at a1
    linarith
  filter_upwards [eventually_ge_atTop 40, h1, h2, hexp (1 / 5) (24576 * 2 / cm),
    hexp (1 / 5) (2 / cm)] with n a0 a1 a2 a3 a4
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hsplit : (2 : ℝ) ^ (freeExp * (n : ℝ)) * (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ (2 : ℝ) ^ (n - 1) * 2 := by
    have e1 : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast, ← pow_succ]
      congr 1; omega
    rw [← Real.rpow_add two_pos, e1]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [freeExp_mul_le_half n])
  have hh : 1 ≤ (2 : ℝ) ^ (freeExp * (n : ℝ)) := Real.one_le_rpow one_le_two (freeExp_mul_nonneg n)
  have hpow : 0 < (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hneg : (n : ℝ) ^ (-(1 / 5) : ℝ) = ((n : ℝ) ^ (1 / 5 : ℝ))⁻¹ := Real.rpow_neg hn0.le _
  have key : ∀ K : ℝ, K * 2 / cm * (n : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (freeExp * (n : ℝ)) →
      K * (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ cm * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ (-(1 / 5) : ℝ) := by
    intro K hK
    rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hpow]
    have h3 := mul_le_mul_of_nonneg_left hK (show 0 ≤ cm / 2 * (2 : ℝ) ^ (freeExp * (n : ℝ)) by positivity)
    have e1 : cm / 2 * (2 : ℝ) ^ (freeExp * (n : ℝ)) * (K * 2 / cm * (n : ℝ) ^ (1 / 5 : ℝ)) =
        K * (2 : ℝ) ^ (freeExp * (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) := by field_simp
    have e2 : cm / 2 * (2 : ℝ) ^ (freeExp * (n : ℝ)) * (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤
        cm * (2 : ℝ) ^ (n - 1) := by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left hsplit (by positivity)).trans_eq ?_
      ring
    rw [e1] at h3
    exact h3.trans e2
  have k1 := key 24576 a3
  have k2 := key 1 (by rwa [one_mul])
  rw [one_mul] at k2
  have hC0 : (n : ℝ) ^ (-C) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  refine ⟨a0, a1, ?_, ?_, a2, hC, hcm⟩
  · refine le_trans ?_ k2
    exact (mul_le_mul_of_nonneg_left hC0 (by positivity)).trans_eq (mul_one _)
  · exact le_trans (le_mul_of_one_le_right (by norm_num) hh) k1

/-- **The test family of the last draw.** -/
theorem testFamily {L : ℕ} {s : Fin n} (d : Draw n L s) {cm C : ℝ} (hN : TNum cm C n)
    (hL24 : 24 ≤ L) (hLn : L ≤ n) (U : Finset (V n))
    (hl1 : ∀ x, cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ (L1 d.M s U x).card)
    (hl2 : ∀ i x, GoodPair d.M (some s) i x → cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ (L2 d.M s U i x).card)
    (hl3 : ∀ x i i', i ≠ i' → Detour d.M (some s) i x → Detour d.M (some s) i' x →
      cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ (L3 d.M s U x i i').card)
    (hl4 : ∀ j, ∀ i ∈ hdirs (some s),
      cm * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ (-(1 / 5) : ℝ) ≤ (L4 d.M s U j i).card) :
    TestFamily C n d.Pr (fun t : TIx n => d.Bad (rowsT d.M s U t)) := by
  classical
  have hn40 := hN.n40
  have hC12 := hN.C12
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hcm := hN.cm0
  set Mt : ℝ := cm * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ (-(1 / 5) : ℝ) with hMt
  set T : TIx n → Finset (Finset (V n)) := rowsT d.M s U with hT
  have hpowC : ∀ k : ℕ, (k : ℝ) ≤ C → (n : ℝ) ^ k ≤ (n : ℝ) ^ C := fun k hk => by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hk
  have h8 : ∀ a : ℕ, a ≤ n ^ 12 → (a : ℝ) ≤ (n : ℝ) ^ C := fun a ha => by
    refine le_trans ?_ (hpowC 12 (by exact_mod_cast hC12))
    exact_mod_cast ha
  have hsize : ∀ t : TIx n, t.isLeft → (T t).card ≤ n := by
    intro t ht
    rcases t with (x | ⟨i, x⟩ | ⟨x, i, i'⟩) | ⟨j, i⟩
    · exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
    · exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
    · exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
    · simp at ht
  have hbad0 : ∀ t, T t = ∅ → d.Pr.prob (d.Bad (T t)) = 0 := by
    intro t ht
    unfold FinProd.prob
    refine sum_eq_zero fun ω _ => if_neg fun h => ?_
    unfold Draw.Bad Draw.lost at h
    rw [ht] at h
    simp at h
  -- size of the nonempty lists
  have hbigloc : ∀ t : TIx n, t.isLeft → T t ≠ ∅ → cm * (n : ℝ) ^ (7 / 10 : ℝ) ≤ (T t).card := by
    intro t ht hne
    rcases t with (x | ⟨i, x⟩ | ⟨x, i, i'⟩) | ⟨j, i⟩
    · rw [hT, card_rows1]; exact hl1 x
    · rw [hT, card_rows2]
      by_cases hg : GoodPair d.M (some s) i x
      · exact hl2 i x hg
      · refine absurd ?_ hne
        simp [hT, rowsT, L2, hg]
    · rw [hT, card_rows3]
      by_cases hg : i ≠ i' ∧ Detour d.M (some s) i x ∧ Detour d.M (some s) i' x
      · exact hl3 x i i' hg.1 hg.2.1 hg.2.2
      · refine absurd ?_ hne
        simp only [hT, rowsT, L3, if_neg hg, image_empty]
    · simp at ht
  have hbigglob : ∀ t : TIx n, ¬ t.isLeft → T t ≠ ∅ → Mt ≤ (T t).card := by
    intro t ht hne
    rcases t with (x | ⟨i, x⟩ | ⟨x, i, i'⟩) | ⟨j, i⟩
    · simp at ht
    · simp at ht
    · simp at ht
    · rw [hT, card_rows4]
      by_cases hi : i ∈ hdirs (some s)
      · exact hl4 j i hi
      · refine absurd ?_ hne
        simp only [hT, rowsT, L4, if_neg hi, image_empty]
  have hprob : ∀ t, T t ≠ ∅ → d.Pr.prob (d.Bad (T t)) ≤ 2 * Real.exp (-(((T t).card : ℝ) / 12288)) :=
    fun t hne => d.prob_bad hL24 (T t) (rows_card_le _ _ _ t) (rows_disj _ _ _ t)
      (card_pos.2 (nonempty_iff_ne_empty.2 hne))
  have hln2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2e : ∀ x : ℝ, 2 * Real.exp x ≤ Real.exp (x + 1) := fun x => by
    rw [Real.exp_add, mul_comm (Real.exp x)]
    exact mul_le_mul_of_nonneg_right (by have := Real.add_one_le_exp (1 : ℝ); linarith)
      (Real.exp_pos _).le
  refine ⟨⟨fun t => d.readsT (T t), fun t => t.isLeft, fun _ => Mt, fun t => ?_, fun t ht => ?_,
    fun i => ?_, ?_, fun t ht => ⟨hN.glob, ?_, ?_⟩⟩⟩
  · intro ω η h
    unfold Draw.Bad
    rw [d.lost_dep (T t) h]
  · constructor
    · refine h8 _ ((d.card_readsT_le (T t) (rows_card_le _ _ _ t)).trans ?_)
      have h1 := hsize t ht
      have h2 : n * n ≤ n ^ 12 := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 6 * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
      omega
    · by_cases hne : T t = ∅
      · rw [hbad0 t hne]; exact (Real.exp_pos _).le
      refine (hprob t hne).trans ((h2e _).trans (Real.exp_le_exp.2 ?_))
      have h1 := hbigloc t ht hne
      have h2 := hN.loc
      have : Real.log n ^ 2 + 1 ≤ (T t).card / 12288 := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      linarith
  · -- multiplicity
    set A := univ.filter fun z : V n => d.ix z = i with hA
    set Vi := A ∪ A.biUnion (fun w => univ.filter fun z => s(w, z) ∈ d.M) with hVi
    have hAc : A.card ≤ 2 * n := by
      have h1 : A ⊆ (d.S.filter fun x => d.g x = i) ∪ (d.S.filter fun x => d.g x = i).image (fl s) ∪
          {i, fl s i} := by
        intro z hz
        have h2 := (mem_filter.1 hz).2
        unfold Draw.ix at h2
        split_ifs at h2 with h3
        · refine mem_union_left _ ?_
          have h4 : base s z ∈ d.S.filter fun x => d.g x = i := mem_filter.2 ⟨h3, h2⟩
          rcases base_or s z with e | e
          · rw [e] at h4; exact mem_union_left _ h4
          · exact mem_union_right _ (mem_image.2 ⟨_, h4, by rw [e, fl_fl']⟩)
        · refine mem_union_right _ ?_
          rcases base_or s z with e | e
          · rw [e] at h2; rw [h2]; exact mem_insert_self _ _
          · rw [e] at h2
            rw [← h2, fl_fl']
            exact mem_insert_of_mem (mem_singleton_self _)
      have h2 := d.hg.fib i
      have h3 := card_le_card h1
      have h4 := card_union_le ((d.S.filter fun x => d.g x = i) ∪
        (d.S.filter fun x => d.g x = i).image (fl s)) ({i, fl s i} : Finset (V n))
      have h5 := card_union_le (d.S.filter fun x => d.g x = i)
        ((d.S.filter fun x => d.g x = i).image (fl s))
      have h6 := card_image_le (s := d.S.filter fun x => d.g x = i) (f := fl s)
      have h7 := card_le_two (a := i) (b := fl s i)
      -- a group of at most `L` elements
      by_cases hgr : (d.S.filter fun x => d.g x = i) = ∅
      · rw [hgr] at h3 h4
        simp only [image_empty, union_empty, empty_union] at h3
        omega
      · have h8' : A ⊆ (d.S.filter fun x => d.g x = i) ∪
            (d.S.filter fun x => d.g x = i).image (fl s) := by
          intro z hz
          have h2' := (mem_filter.1 hz).2
          unfold Draw.ix at h2'
          split_ifs at h2' with h3'
          · have h4' : base s z ∈ d.S.filter fun x => d.g x = i := mem_filter.2 ⟨h3', h2'⟩
            rcases base_or s z with e | e
            · rw [e] at h4'; exact mem_union_left _ h4'
            · exact mem_union_right _ (mem_image.2 ⟨_, h4', by rw [e, fl_fl']⟩)
          · exfalso
            obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hgr
            obtain ⟨hyS, hyi⟩ := mem_filter.1 hy
            have h9 := d.hg.rep y hyS
            rw [hyi, ← h2'] at h9
            exact h3' h9
        have h9 := (card_le_card h8').trans h5
        omega
    have hVc : Vi.card ≤ 4 * n := by
      have h1 : (A.biUnion (fun w => univ.filter fun z => s(w, z) ∈ d.M)).card ≤ A.card * 1 :=
        card_biUnion_le.trans ((sum_le_sum fun w _ => d.partner_card w).trans
          (by rw [sum_const, smul_eq_mul]))
      have h2 := card_union_le A (A.biUnion (fun w => univ.filter fun z => s(w, z) ∈ d.M))
      rw [hVi]; omega
    have hsub : (univ.filter fun t : TIx n => t.isLeft ∧ i ∈ d.readsT (T t)) ⊆ Vi.biUnion testsAt := by
      intro t ht
      obtain ⟨-, hloc, hi⟩ := mem_filter.1 ht
      obtain ⟨z, hz, hi⟩ := mem_biUnion.1 hi
      obtain ⟨r, hr, hzr⟩ := mem_biUnion.1 hz
      rcases mem_insert.1 hi with h | h
      · refine mem_biUnion.2 ⟨z, mem_union_left _ (mem_filter.2 ⟨mem_univ _, h.symm⟩), ?_⟩
        exact mem_testsAt _ _ _ hr hzr hloc
      · obtain ⟨w, hw, hwi⟩ := mem_image.1 h
        have hzw := (mem_filter.1 hw).2
        refine mem_biUnion.2 ⟨z, mem_union_right _ (mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, hwi⟩,
          mem_filter.2 ⟨mem_univ _, by rwa [Sym2.eq_swap]⟩⟩), ?_⟩
        exact mem_testsAt _ _ _ hr hzr hloc
    have h1 := (card_le_card hsub).trans (card_biUnion_le.trans
      ((sum_le_sum fun z _ => card_testsAt z).trans (by rw [sum_const, smul_eq_mul])))
    have h2 : Vi.card * ((n + 1) * (n + 1) * (1 + n + n * n)) ≤ n ^ 12 := by
      have a1 : n + 1 ≤ 2 * n := by omega
      have a2 : 1 + n + n * n ≤ 3 * (n * n) := by
        have : n ≤ n * n := Nat.le_mul_self n
        omega
      have a3 := Nat.mul_le_mul hVc (Nat.mul_le_mul (Nat.mul_le_mul a1 a1) a2)
      have a4 : 4 * n * (2 * n * (2 * n) * (3 * (n * n))) = 48 * n ^ 5 := by ring
      have a5 : 48 ≤ n ^ 7 := le_trans (by omega : 48 ≤ 2 * n) (le_trans
        (Nat.mul_le_mul_right n (by omega : 2 ≤ n)) (by
          rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)))
      have a6 : 48 * n ^ 5 ≤ n ^ 7 * n ^ 5 := Nat.mul_le_mul_right _ a5
      rw [← pow_add] at a6
      exact a3.trans (a4 ▸ a6)
    exact le_trans (le_of_eq (by congr!)) (h8 _ (h1.trans h2))
  · have h1 : (univ.filter fun t : TIx n => ¬ t.isLeft).card ≤ 2 * n := by
      have h2 : (univ.filter fun t : TIx n => ¬ t.isLeft) ⊆
          (univ : Finset (Bool × Fin n)).image Sum.inr := by
        intro t ht
        rcases t with t | p
        · simp at ht
        · exact mem_image_of_mem _ (mem_univ _)
      refine (card_le_card h2).trans (card_image_le.trans_eq ?_)
      rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have h3 : 2 * n ≤ n ^ 12 := (Nat.mul_le_mul_right n (by omega : 2 ≤ n)).trans
      (by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega))
    exact le_trans (le_of_eq (by congr!)) (h8 _ (h1.trans h3))
  · have h1 : ((d.readsT (T t)).card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h2 := card_le_univ (d.readsT (T t))
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
      exact_mod_cast h2
    refine h1.trans ?_
    have h3 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : Mt * (n : ℝ) ^ C = (cm * (n : ℝ) ^ (C - 1 / 5)) * 2 ^ (n - 1) := by
      rw [hMt, show C - 1 / 5 = -(1 / 5) + C by ring, Real.rpow_add hn0]; ring
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_right hN.two (by positivity)
  · by_cases hne : T t = ∅
    · rw [hbad0 t hne]; exact (Real.exp_pos _).le
    refine (hprob t hne).trans ((h2e _).trans (Real.exp_le_exp.2 ?_))
    have h1 := hbigglob t ht hne
    have h2 := hN.big
    rw [← hMt] at h2
    have h3 : Mt * (n : ℝ) ^ (-C) ≤ Mt / 24576 := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [Real.rpow_neg hn0.le]
      refine inv_anti₀ (by norm_num) ?_
      have h4 : (24576 : ℝ) ≤ (n : ℝ) ^ 12 := by
        have h5 : (40 : ℝ) ≤ n := by exact_mod_cast hn40
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5 12)
      exact h4.trans (hpowC 12 (by exact_mod_cast hC12))
    have h5 : Mt / 12288 ≤ (T t).card / 12288 := div_le_div_of_nonneg_right h1 (by norm_num)
    linarith

end Combined.Proofs.Cr
