module

public import RuskeySavage.Tools.Choice.Main
public import Tests.CubeWalk

@[expose] public section

/-!
# The hypotheses of the choice theorem are satisfiable

The graph is the cube with the uniform weight `1/n`. One coin per pair `{v, v^i}` of a fixed direction `i`
decides whether both demands of the pair are `1/2` or `3/2`. So the demands are random, they stay
balanced, and `c_{uv} = 5/4` on the edges of direction `i`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- The end `x_i = 0` of the pair `{x, x^i}`. -/
def rep (i : Fin n) (x : V n) : V n := if x i = true then fl i x else x

lemma rep_fl (i : Fin n) (x : V n) : rep i (fl i x) = rep i x := by
  unfold rep
  cases hx : x i <;> simp [fl_same, hx, fl_fl]

lemma rep_eq {i : Fin n} {x y : V n} (h : rep i x = rep i y) : y = x ∨ y = fl i x := by
  unfold rep at h
  split_ifs at h
  · exact Or.inl (fl_injective i h).symm
  · exact Or.inr h.symm
  · right; rw [h, fl_fl]
  · exact Or.inl h.symm

/-- Multiplier: `3/2` or `1/2`, according to the coin of the pair. -/
noncomputable def exEl (i : Fin n) (x : V n) (ω : (coins (V n)).Outcome) : ℝ :=
  1 / 2 + coinEl false (rep i x) ω / 2

lemma exEl_val (i : Fin n) (x : V n) (ω : (coins (V n)).Outcome) :
    exEl i x ω = 1 / 2 ∨ exEl i x ω = 3 / 2 := by
  unfold exEl coinEl; split_ifs <;> norm_num

lemma exEl_fl (i : Fin n) (x : V n) (ω : (coins (V n)).Outcome) :
    exEl i (fl i x) ω = exEl i x ω := by unfold exEl; rw [rep_fl]

lemma exEl_dep (i : Fin n) (x : V n) : (coins (V n)).DependsOn (exEl i x) {rep i x} := by
  intro ω η h
  unfold exEl coinEl coinVal
  rw [h (rep i x) rfl]

lemma exEl_mean (i : Fin n) (x : V n) : (coins (V n)).expect (exEl i x) = 1 := by
  unfold exEl
  have h1 : (coins (V n)).expect (fun ω => 1 / 2 + coinEl false (rep i x) ω / 2) =
      (coins (V n)).expect (fun ω => 1 / 2 + 1 / 2 * coinEl false (rep i x) ω) :=
    (coins (V n)).expect_congr fun ω => by ring
  rw [h1, expect_add, (coins (V n)).expect_const, expect_smul, expect_coinEl]; norm_num

lemma exEl_sq_mean (i : Fin n) (x : V n) :
    (coins (V n)).expect (fun ω => exEl i x ω * exEl i x ω) = 5 / 4 := by
  -- `ℓ² = 2 ℓ - 3/4` for `ℓ ∈ {1/2, 3/2}`
  have h1 : ∀ ω, exEl i x ω * exEl i x ω = -(3 / 4) + 2 * exEl i x ω := fun ω => by
    rcases exEl_val i x ω with h | h <;> rw [h] <;> norm_num
  rw [(coins (V n)).expect_congr h1, expect_add, (coins (V n)).expect_const, expect_smul, exEl_mean]
  norm_num

open Classical in
/-- `c_{uv}`: `5/4` on the edges of direction `i`, `1` elsewhere. -/
noncomputable def exC (i : Fin n) (e : Sym2 (V n)) : ℝ :=
  if e ∈ cubeHor (none : Option (Fin n)) ∧ IsDir i e then 5 / 4 else 1

lemma exC_ge (i : Fin n) (e : Sym2 (V n)) : 1 ≤ exC i e ∧ exC i e ≤ 5 / 4 := by
  unfold exC; split_ifs <;> norm_num

/-- **Check for the choice theorem.** With one region, `a = A = 1`, `B = C = 2`, all the hypotheses of `ToolChoice`
hold for
`n ≥ 15`, and the demands are not deterministic. -/
theorem choice_example (hn : 15 ≤ n) (i : Fin n) :
    ChoiceData 1 1 2 (fun v : V n => v) (cubeHor none) (cubeU n) (coins (V n)) (rep i) (exEl i)
      (exC i) ∧
    (∀ ω, ∑ v : V n, sgn v * (wdeg (cubeU n) v * exEl i v ω) = 0) ∧
    (∀ ω, (∀ v, wdeg (choiceZ (cubeU n) (exEl i) (exC i) ω) v ≤ 2 * (wdeg (cubeU n) v * exEl i v ω)) →
      ∀ j, HasGap (restrictTo (choiceZ (cubeU n) (exEl i) (exC i) ω)
        (univ.filter fun v : V n => v ∈ region none j)) ((n : ℝ) ^ (-(2 : ℝ)))) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn15 : (15 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 2
  have hdeg := cubeU_deg (n := n) hn1
  have hel0 : ∀ v ω, 1 / 2 ≤ exEl i v ω ∧ exEl i v ω ≤ 3 / 2 := fun v ω => by
    rcases exEl_val i v ω with h | h <;> rw [h] <;> norm_num
  have hinv : (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ)⁻¹ := Real.rpow_neg_one _
  have hinv15 : (n : ℝ)⁻¹ ≤ 1 / 15 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hn15
  have hfib : ∀ y : V n, (univ.filter fun v => rep i v = y).card ≤ 2 := fun y => by
    by_cases h : ∃ x, rep i x = y
    · obtain ⟨x, rfl⟩ := h
      refine (card_le_card (t := {x, fl i x}) fun v hv => ?_).trans card_le_two
      have := rep_eq (mem_filter.1 hv).2.symm
      simpa using this
    · rw [filter_eq_empty_iff.2 fun v _ hv => h ⟨v, hv⟩]; simp
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  have hpolylog : (8 : ℝ) ≤ 2 * (1 + Real.log n) ^ (2 : ℝ) := by
    have h1 : (1 + Real.log n) ^ (2 : ℝ) = (1 + Real.log n) ^ 2 := by
      exact_mod_cast Real.rpow_natCast (1 + Real.log n) 2
    rw [h1]; nlinarith
  refine ⟨?_, fun ω => ?_, fun ω hω j g => ?_⟩
  · constructor
    · intro _ _; change (0 : ℝ) < 1 / 2; norm_num
    · exact fun u v h => (mem_cubeHor h).1
    · intro v
      have h1 : deg (cubeHor (none : Option (Fin n))) v ≤ n := by
        have h2 : (cubeHor (none : Option (Fin n))).filter (fun e => v ∈ e) ⊆
            univ.image fun k : Fin n => s(v, fl k v) := by
          intro e he
          obtain ⟨he, hv⟩ := mem_filter.1 he
          obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
          obtain ⟨k, hk⟩ := adj_iff_flip.1 (mem_cubeHor he).1
          exact mem_image.2 ⟨k, mem_univ _, by rw [hk]⟩
        exact (card_le_card h2).trans (card_image_le.trans_eq (by simp))
      have h3 : (deg (cubeHor (none : Option (Fin n))) v : ℝ) ≤ n := by exact_mod_cast h1
      rw [hsq]; nlinarith
    · intro x
      rw [filter_eq' univ x, if_pos (mem_univ x), card_singleton, hsq]; push_cast; nlinarith
    · exact cubeU_weight
    · intro v; rw [hdeg, hinv]; linarith
    · intro u v; rw [hdeg, hdeg, hinv, mul_one, mul_one]; exact cubeU_le _
    · exact exEl_dep i
    · exact fun v ω => by linarith [(hel0 v ω).1]
    · exact exEl_mean i
    · intro v ω; right; rw [hdeg, hinv, one_mul]; linarith [(hel0 v ω).1]
    · intro x ω
      rw [filter_eq' univ x, if_pos (mem_univ x), sum_singleton, hdeg, one_mul]
      linarith [(hel0 x ω).2]
    · intro y ω
      have h1 : ∀ y : V n, ∑ v ∈ univ.filter (fun v => rep i v = y),
          wdeg (cubeU n) v * exEl i v ω ≤ 2 * (1 + Real.log n) ^ (2 : ℝ) := fun y => by
        have h2 : ((univ.filter fun v => rep i v = y).card : ℝ) ≤ 2 := by exact_mod_cast hfib y
        calc ∑ v ∈ univ.filter (fun v => rep i v = y), wdeg (cubeU n) v * exEl i v ω
            ≤ ∑ _v ∈ univ.filter (fun v => rep i v = y), (3 / 2 : ℝ) :=
              sum_le_sum fun v _ => by rw [hdeg, one_mul]; exact (hel0 v ω).2
          _ = (univ.filter fun v => rep i v = y).card * (3 / 2 : ℝ) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := by linarith
      convert h1 y; exact Iff.rfl
    · intro y
      have h1 : ∀ y : V n, ((univ.filter fun v => rep i v = y).card : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
        fun y => by
          have : ((univ.filter fun v => rep i v = y).card : ℝ) ≤ 2 := by exact_mod_cast hfib y
          rw [hsq]; nlinarith
      convert h1 y; exact Iff.rfl
    · intro u v hY
      have hadj := cubeU_adj hY
      have hmem := cubeU_weight.mem_of_ne hY
      obtain ⟨k, hk⟩ := adj_iff_flip.1 hadj
      have hk' : v = fl k u := hk
      subst hk'
      refine ⟨?_, (exC_ge i _).1⟩
      by_cases hki : k = i
      · subst hki
        unfold exC
        rw [if_pos ⟨hmem, isDir_mk_iff.2 rfl⟩, ← exEl_sq_mean k u]
        exact (coins (V n)).expect_congr fun ω => by rw [exEl_fl]
      · unfold exC
        rw [if_neg fun h => hki (isDir_mk_iff.1 h.2).symm]
        have hne : rep i u ≠ rep i (fl k u) := fun h => by
          rcases rep_eq h with h1 | h1
          · exact RuskeySavage.flip_ne k u h1
          · exact hki (flip_inj_left h1)
        have hdep : ∀ x : V n, (coins (V n)).DependsOn (exEl i x)
            (({rep i x} : Finset (coins (V n)).ι) : Set (coins (V n)).ι) := fun x ω η h =>
          exEl_dep i x ω η fun l hl => h l (by
            rw [Set.mem_singleton_iff.1 hl]; exact mem_coe.2 (mem_singleton_self _))
        rw [(coins (V n)).expect_independent (hdep u) (hdep (fl k u))
          (disjoint_singleton.2 hne), exEl_mean, exEl_mean, one_mul]
    · intro e he
      unfold exC
      refine if_neg fun h => ?_
      induction e using Sym2.ind with
      | h u v =>
        obtain ⟨k, hk⟩ := adj_iff_flip.1 (mem_cubeHor h.1).1
        have hk' : v = fl k u := hk
        rw [hk', cubeU_fl] at he
        exact (inv_ne_zero hn0.ne') he
    · intro u v h
      unfold exC at h
      split_ifs at h with h1
      · obtain ⟨w, hw⟩ := h1.2
        rcases Sym2.eq_iff.1 hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (rep_fl i u).symm
        · exact rep_fl i v
      · exact absurd rfl h
  · -- each pair is balanced
    have h1 : ∑ v : V n, sgn (fl i v) * (wdeg (cubeU n) (fl i v) * exEl i (fl i v) ω) =
        ∑ v : V n, sgn v * (wdeg (cubeU n) v * exEl i v ω) := by
      have := sum_region_fl (o := none) (i := i) (by simp) false
        fun v => sgn v * (wdeg (cubeU n) v * exEl i v ω)
      simpa using this
    simp only [sgn_fl, hdeg, exEl_fl, neg_mul, sum_neg_distrib] at h1
    simp only [hdeg]
    linarith
  · -- comparison with the uniform weight
    have hfull : (univ.filter fun v : V n => v ∈ region none j) = univ := by simp
    rw [hfull, restrictTo_univ]
    obtain ⟨b, hb⟩ := cubeU_gap hn1 g
    refine ⟨b, ?_⟩
    simp only [hdeg, one_mul] at hb
    set R := ∑ v : V n, (g v - b) ^ 2
    have hR : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
    have h1 : 1 / 5 * energy (cubeU n) g ≤ energy (choiceZ (cubeU n) (exEl i) (exC i) ω) g := by
      unfold energy; rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sqDiff_nonneg g e)
      induction e using Sym2.ind with
      | h u v =>
        rw [choiceZ_mk, le_div_iff₀ (by linarith [(exC_ge i s(u, v)).1])]
        have h2 := (exC_ge i s(u, v)).2
        have h3 := hel0 u ω
        have h4 := hel0 v ω
        have h5 := cubeU_nonneg (n := n) s(u, v)
        have h6 : 1 / 4 ≤ exEl i u ω * exEl i v ω := by nlinarith
        have h7 : 1 / 5 * exC i s(u, v) ≤ exEl i u ω * exEl i v ω := by linarith
        calc _ = cubeU n s(u, v) * (1 / 5 * exC i s(u, v)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h7 h5
    have h2 : ∑ v, wdeg (choiceZ (cubeU n) (exEl i) (exC i) ω) v * (g v - b) ^ 2 ≤ 3 * R := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := hω v
      rw [hdeg, one_mul] at this
      linarith [(hel0 v ω).2]
    have h3 : (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
      rw [Real.rpow_neg hn0.le, hsq, sq, mul_inv]
    have hi0 : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
    calc (n : ℝ) ^ (-(2 : ℝ)) * ∑ v, wdeg (choiceZ (cubeU n) (exEl i) (exC i) ω) v * (g v - b) ^ 2
        ≤ (n : ℝ) ^ (-(2 : ℝ)) * (3 * R) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * R) := by rw [h3]; ring
      _ ≤ 1 / 5 * ((n : ℝ)⁻¹ * R) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 / 5 * energy (cubeU n) g := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ ≤ _ := h1

end Combined.Proofs
