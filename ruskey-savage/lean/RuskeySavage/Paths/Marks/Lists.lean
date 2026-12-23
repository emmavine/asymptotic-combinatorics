module

public import RuskeySavage.Paths.Marks.TestFamilies
public import RuskeySavage.Cases.Lists
public import RuskeySavage.Cases.ThreeCases

@[expose] public section

/-!
# The marking proposition, the marks of the lists 1 to 4 and of the prescribed pairs

The families of rows, and the conclusion `Marks` in a state where no family has too few marked rows. The
common lower bound of the success probabilities is `θ = n^{-1/10}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-! ## The families of rows -/

open Classical in
/-- Rows of list 2, if the pair is good. -/
noncomputable def J2 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (t : Fin n × V n) : Finset (Fin n) :=
  if GoodPair M o t.1 t.2 then list2 M o t.1 t.2 else ∅

open Classical in
/-- Rows of list 3, if the two edges are detour edges. -/
noncomputable def J3 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (t : (Fin n × Fin n) × V n) :
    Finset (Fin n) :=
  if Detour M o t.1.1 t.2 ∧ Detour M o t.1.2 t.2 then list3 M o t.1.1 t.1.2 t.2 else ∅

open Classical in
/-- Rows of list 4, if the direction is horizontal. -/
noncomputable def J4 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (t : Bool × Fin n) : Finset (V n) :=
  if t.2 ∈ hdirs o then list4 M o t.1 t.2 else ∅

open Classical in
/-- Prescribed pairs, with one region. -/
noncomputable def J5 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) : Finset (Sym2 (V n)) :=
  if o = none then M else ∅

/-- Ends of an edge. -/
def endsOf (e : Sym2 (V n)) : Finset (V n) := univ.filter fun v => v ∈ e

open Classical in
/-- Couples of prescribed verticals `{v, v^s}`, `{v^i, v^{is}}` in the fixed direction `i`, with two
regions. -/
noncomputable def J6 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (i : Fin n) : Finset (V n) :=
  univ.filter fun v => ∃ s, o = some s ∧ v s = false ∧ v i = false ∧ s(v, fl s v) ∈ M ∧
    s(fl i v, fl s (fl i v)) ∈ M

open Classical in
/-- Positions of a couple. -/
noncomputable def U6 (o : Option (Fin n)) (i : Fin n) (v : V n) : Finset (V n) :=
  univ.filter fun x => ∃ s, o = some s ∧ x ∈ couplePos s (v, i)

lemma mem_endsOf {e : Sym2 (V n)} {v : V n} : v ∈ endsOf e ↔ v ∈ e := by simp [endsOf]

lemma U6_some (s i : Fin n) (v : V n) : U6 (some s) i v = couplePos s (v, i) := by
  classical
  ext x; unfold U6
  rw [mem_filter]
  constructor
  · rintro ⟨-, s', hs, h⟩
    rwa [Option.some.inj hs]
  · exact fun h => ⟨mem_univ _, s, rfl, h⟩

/-- The vertex `v` is read on any position of its couple. -/
lemma couple_coord {s i : Fin n} {v x : V n} (hvs : v s = false) (hvi : v i = false)
    (hx : x ∈ couplePos s (v, i)) (k : Fin n) : v k = if k = s ∨ k = i then false else x k := by
  simp only [couplePos, mem_insert, mem_singleton] at hx
  split_ifs with h
  · rcases h with rfl | rfl <;> assumption
  · rw [not_or] at h
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rw [fl_other h.1]
    · rw [fl_other h.2]
    · rw [fl_other h.1, fl_other h.2]

lemma couple_disjoint {s i : Fin n} {v w : V n} (hvs : v s = false) (hvi : v i = false)
    (hws : w s = false) (hwi : w i = false) (hne : v ≠ w) :
    Disjoint (couplePos s (v, i)) (couplePos s (w, i)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  refine hne (funext fun k => ?_)
  rw [couple_coord hvs hvi hx k, couple_coord hws hwi hx' k]

lemma card_couplePos_le (s : Fin n) (c : V n × Fin n) : (couplePos s c).card ≤ 4 := card_le_four

/-- At least `2^n / 5` couples. -/
lemma card_J6 {M : Finset (Sym2 (V n))} {s i : Fin n} (his : i ≠ s)
    (hm : (freeDir M s : ℝ) < (2 : ℝ) ^ n / 100) :
    (2 : ℝ) ^ n / 5 ≤ (J6 M (some s) i).card := by
  classical
  have hih : i ∈ hdirs (some s) := mem_hdirs.2 fun h => his (Option.some.inj h).symm
  set B := (region (some s) false).filter fun x => x i = false with hB
  have h1 : 2 * B.card = regSize (some s) := two_mul_card_half hih false
  have h2 : 2 * regSize (some s) = 2 ^ n := by
    have h3 := card_region (some s) false
    have h4 := card_region (some s) true
    have h5 : (region (some s) false).card + (region (some s) true).card = 2 ^ n := by
      rw [← card_union_of_disjoint]
      · have : region (some s) false ∪ region (some s) true = (univ : Finset (V n)) := by
          ext v; simp only [mem_union, mem_region_some, mem_univ, iff_true]
          cases v s <;> simp
        rw [this, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      · rw [Finset.disjoint_left]
        intro v hv hv'
        rw [mem_region_some] at hv hv'
        rw [hv] at hv'; simp at hv'
    omega
  -- a couple that is not prescribed gives a vertical free edge
  have h3 : (B \ J6 M (some s) i).card ≤ freeDir M s := by
    unfold freeDir Wcount
    have hcase : ∀ v ∈ B \ J6 M (some s) i, ∃ x ∈ couplePos s (v, i), s(x, fl s x) ∉ M := fun v hv => by
      obtain ⟨hvB, hvJ⟩ := mem_sdiff.1 hv
      obtain ⟨hvr, hvi⟩ := mem_filter.1 hvB
      by_contra hcon
      push Not at hcon
      refine hvJ (mem_filter.2 ⟨mem_univ _, s, rfl, mem_region_some.1 hvr, hvi,
        hcon v (by simp [couplePos]), hcon (fl i v) (by simp [couplePos])⟩)
    choose! f hf hfM using hcase
    have hB' : ∀ v ∈ B \ J6 M (some s) i, v s = false ∧ v i = false := fun v hv =>
      ⟨mem_region_some.1 (mem_filter.1 (mem_sdiff.1 hv).1).1, (mem_filter.1 (mem_sdiff.1 hv).1).2⟩
    refine card_le_card_of_injOn (fun v => s(f v, fl s (f v))) (fun v hv => ?_) fun v hv w hw h => ?_
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, ⟨fl_mem_edge s _, hfM v (mem_coe.1 hv)⟩, f v, rfl⟩)
    · have hv' := mem_coe.1 hv
      have hw' := mem_coe.1 hw
      obtain ⟨hvs, hvi⟩ := hB' v hv'
      obtain ⟨hws, hwi⟩ := hB' w hw'
      funext k
      rw [couple_coord hvs hvi (hf v hv') k, couple_coord hws hwi (hf w hw') k]
      split_ifs with hk
      · rfl
      · rw [not_or] at hk
        rcases Sym2.eq_iff.1 h with ⟨h4, -⟩ | ⟨h4, -⟩
        · rw [h4]
        · rw [h4, fl_other hk.1]
  have h4 : B.card ≤ (J6 M (some s) i).card + (B \ J6 M (some s) i).card := by
    have := card_sdiff_add_card_inter B (J6 M (some s) i)
    have := card_le_card (inter_subset_right (s₁ := B) (s₂ := J6 M (some s) i))
    omega
  have h5 : (2 : ℝ) ^ n = 4 * B.card := by
    have : 2 ^ n = 4 * B.card := by omega
    exact_mod_cast this
  have h6 : (B.card : ℝ) ≤ (J6 M (some s) i).card + freeDir M s := by
    exact_mod_cast h4.trans (Nat.add_le_add_left h3 _)
  linarith

/-! ## Marks in a good state -/

lemma count_of_good {ρ : Type} [DecidableEq ρ] {M F : Finset (Sym2 (V n))} {θ : ℝ} {J : Finset ρ}
    {U : ρ → Finset (V n)} {ω : Sym2 (V n) → Bool} (h : ¬ rowBad M F θ J U ω) {T : Finset ρ}
    (hT : ∀ r ∈ J, U r ⊆ marked M (kept F ω) → r ∈ T) : J.card * θ / 2 ≤ T.card := by
  classical
  unfold rowBad at h
  refine (not_lt.1 h).trans ?_
  exact_mod_cast card_le_card fun r hr => hT r (mem_filter.1 hr).1 (mem_filter.1 hr).2

open Classical in
/-- **The marking proposition (i) and (ii)** in a state where every family of rows has enough marked rows. -/
theorem marks_of_good (hn : 40 ≤ n) {M F : Finset (Sym2 (V n))} {o : Option (Fin n)}
    (hM : IsMaximalMatchingOf (Q n) M) (hc : InCase M o) {i₀ : Fin n} (hi₀ : o ≠ some i₀) {θ : ℝ}
    (hθ : θ = (n : ℝ) ^ (-(1 / 10) : ℝ)) {ω : Sym2 (V n) → Bool}
    (g1 : ∀ x, ¬ rowBad M F θ (list1 M o x) (fun i => {fl i x}) ω)
    (g2 : ∀ t, ¬ rowBad M F θ (J2 M o t) (line2 t.1 t.2) ω)
    (g3 : ∀ t, ¬ rowBad M F θ (J3 M o t) (line3 t.1.1 t.1.2 t.2) ω)
    (g4 : ∀ t, ¬ rowBad M F θ (J4 M o t) (line4 t.2) ω)
    (g5 : ¬ rowBad M F θ (J5 M o) endsOf ω) (gf : ¬ rowBad M F θ (freeVert M o) endsOf ω)
    (g6 : ¬ rowBad M F θ (J6 M o i₀) (U6 o i₀) ω) :
    ∃ K, Marks (1 / 200) M o (marked M (kept F ω)) K := by
  have hn40 : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  -- comparisons
  have e1 : (n : ℝ) ^ (7 / 10 : ℝ) ≤ n * θ := by
    calc (n : ℝ) ^ (7 / 10 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n * θ := by
          rw [hθ]; nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0]; norm_num
  have e2 : (n : ℝ) ^ (-(1 / 5) : ℝ) ≤ θ := by
    rw [hθ]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hrow : ∀ {J T : Finset (Fin n)}, n ≤ 4 * J.card → J.card * θ / 2 ≤ (T.card : ℝ) →
      1 / 200 * (n : ℝ) ^ (7 / 10 : ℝ) ≤ T.card := fun {J T} h3 h4 => by
    have h5 : (n : ℝ) ≤ 4 * J.card := by exact_mod_cast h3
    have h6 := mul_le_mul_of_nonneg_right h5 hθ0.le
    have h7 : 0 ≤ n * θ := by positivity
    linarith
  set Mk := marked M (kept F ω) with hMk
  refine ⟨((J6 M o i₀).filter fun v => U6 o i₀ v ⊆ Mk).image fun v => (v, i₀), ?_⟩
  have hK : ∀ s, o = some s → ∀ κ ∈ ((J6 M o i₀).filter fun v => U6 o i₀ v ⊆ Mk).image fun v => (v, i₀),
      κ.2 = i₀ ∧ κ.1 s = false ∧ κ.1 i₀ = false ∧ couplePos s κ ⊆ Mk ∧
        s(κ.1, fl s κ.1) ∈ M ∧ s(fl κ.2 κ.1, fl s (fl κ.2 κ.1)) ∈ M := by
    intro s hs κ hκ
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hκ
    obtain ⟨hv, hvU⟩ := mem_filter.1 hv
    obtain ⟨-, s', hs', h1, h2, h3, h4⟩ := mem_filter.1 hv
    rw [hs] at hs'
    obtain rfl := Option.some.inj hs'
    rw [hs, U6_some] at hvU
    exact ⟨rfl, h1, h2, hvU, h3, h4⟩
  refine ⟨fun x => ?_, fun i x hg => ?_, fun x i i' hne hi hi' => ?_, fun j i hi => ?_, fun ho => ?_,
    fun s hs => ?_, fun s hs κ hκ => ?_, fun s hs κ hκ κ' hκ' hne => ?_, fun s hs => ?_⟩
  · exact hrow (list1_large hM.1.2 o hn x) (count_of_good (g1 x) fun r hr h =>
      mem_filter.2 ⟨hr, h (mem_singleton_self _)⟩)
  · have h3 : J2 M o (i, x) = list2 M o i x := if_pos hg
    have h4 := g2 (i, x)
    rw [h3] at h4
    exact hrow (list2_large hM.1.2 hn hg) (count_of_good h4 fun r hr h =>
      mem_filter.2 ⟨hr, h (by simp [line2]), h (by simp [line2])⟩)
  · have h3 : J3 M o ((i, i'), x) = list3 M o i i' x := if_pos ⟨hi, hi'⟩
    have h4 := g3 ((i, i'), x)
    rw [h3] at h4
    exact hrow (list3_large hM.1.2 hn hi hi') (count_of_good h4 fun r hr h =>
      mem_filter.2 ⟨hr, h (by simp [line3]), h (by simp [line3]), h (by simp [line3])⟩)
  · have h3 : J4 M o (j, i) = list4 M o j i := if_pos hi
    have h4 := g4 (j, i)
    rw [h3] at h4
    have h5 := count_of_good h4 (T := (list4 M o j i).filter fun x => x ∈ Mk ∧ fl i x ∈ Mk) fun r hr h =>
      mem_filter.2 ⟨hr, h (by simp [line4]), h (by simp [line4])⟩
    have h6 : (regSize o : ℝ) ≤ 100 * (list4 M o j i).card := by exact_mod_cast list4_large hM.1.2 hc j hi
    have h7 := mul_le_mul_of_nonneg_right h6 hθ0.le
    have h8 := mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) (regSize o))
    linarith
  · have h3 : J5 M o = M := if_pos ho
    rw [h3] at g5
    have h5 := count_of_good g5 (T := M.filter fun e => ∀ v ∈ e, v ∈ Mk) fun r hr h =>
      mem_filter.2 ⟨hr, fun v hv => h (mem_endsOf.2 hv)⟩
    have h6 := card_matching_ge (by omega) hM
    have h6' : (2 : ℝ) ^ n ≤ 4 * M.card := by exact_mod_cast h6
    have h7 := mul_le_mul_of_nonneg_right h6' hθ0.le
    rw [← hθ]
    have h8 : 0 ≤ (2 : ℝ) ^ n * θ := by positivity
    linarith
  · have h5 := count_of_good gf (T := (freeVert M o).filter fun e => ∀ v ∈ e, v ∈ Mk) fun r hr h =>
      mem_filter.2 ⟨hr, fun v hv => h (mem_endsOf.2 hv)⟩
    have h6 : (freeDir M s : ℝ) ≤ (freeVert M o).card := by
      refine Nat.cast_le.2 (card_le_card fun e he => ?_)
      obtain ⟨-, h1, h2⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨mem_freeE.2 h1, s, hs, h2⟩
    have h7 := mul_le_mul_of_nonneg_right h6 hθ0.le
    have h8 := mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) (freeDir M s))
    have h9 : 0 ≤ (freeDir M s : ℝ) * θ := by positivity
    linarith
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hK s hs κ hκ
    exact ⟨fun h => hi₀ (by rw [hs, ← h, h1]), h2, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, -⟩ := hK s hs κ hκ
    obtain ⟨h1', h2', h3', -⟩ := hK s hs κ' hκ'
    obtain ⟨v, i⟩ := κ
    obtain ⟨w, i'⟩ := κ'
    simp only at h1 h1' h2 h2' h3 h3'
    subst h1 h1'
    exact couple_disjoint h2 h3 h2' h3' fun h => hne (by rw [h])
  · have h3 : i₀ ≠ s := fun h => hi₀ (by rw [hs, h])
    have h4 := count_of_good g6 (T := (J6 M o i₀).filter fun v => U6 o i₀ v ⊆ Mk) fun r hr h =>
      mem_filter.2 ⟨hr, h⟩
    rw [card_image_of_injective _ fun v w h => (Prod.mk.inj h).1]
    have h5 : (2 : ℝ) ^ n / 5 ≤ (J6 M o i₀).card := by
      rw [hs] at hc ⊢; exact card_J6 h3 hc.2
    have h6 := mul_le_mul_of_nonneg_right h5 hθ0.le
    have h7 := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ 2 ^ n by positivity)
    have h8 : 0 ≤ (2 : ℝ) ^ n * θ := by positivity
    linarith

end Combined.Proofs.Mk
