module

public import RuskeySavage.Tools.CubePoincare

@[expose] public section

/-!
# The Poincaré inequality in a region, and sets with a small boundary

* `cubeE_le_good`: if the bad pairs of a region form a matching, their share of `cubeE` is at most
  `4 ‖h‖²`. Used by the Poincaré inequality in a region (bad means prescribed) and by the relay lemma (bad means not
  good).
* `region_poincare`: the Poincaré inequality in a region (i), constant 151.
* `two_values`: the Poincaré inequality in a region (ii), constant 302.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-! ## Energy of a weight carried by the cube -/

/-- A sum over the neighbors of `u`, written by directions. -/
lemma sum_nbr (u : V n) (f : V n → ℝ) (hf : ∀ v, ¬ (Q n).Adj u v → f v = 0) :
    ∑ v, f v = ∑ i, f (fl i u) := by
  classical
  have h1 : ∑ i, f (fl i u) = ∑ v ∈ univ.image fun i => fl i u, f v :=
    (sum_image fun i _ k _ h => flip_inj_left h).symm
  rw [h1]
  refine (sum_subset (subset_univ _) fun v _ hv => hf v fun h => hv ?_).symm
  obtain ⟨i, rfl⟩ := adj_iff_flip.1 h
  exact mem_image.2 ⟨i, mem_univ _, rfl⟩

/-- Energy of the free edges of a region, each edge counted twice. -/
def freeE2 (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool) (g : V n → ℝ) : ℝ :=
  ∑ i ∈ hdirs o, ∑ x ∈ region o j, if s(x, fl i x) ∈ M then 0 else (g x - g (fl i x)) ^ 2

lemma restrict_freeHor_fl (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool) (i : Fin n)
    (x : V n) : restrictTo (indic (freeHor M o)) (region o j) s(x, fl i x) =
      if x ∈ region o j ∧ i ∈ hdirs o ∧ s(x, fl i x) ∉ M then 1 else 0 := by
  classical
  rw [restrictTo_mk]
  unfold indic
  by_cases hi : i ∈ hdirs o
  · simp only [fl_mem_region hi]
    by_cases hx : x ∈ region o j <;> by_cases hM : s(x, fl i x) ∈ M <;>
      simp [hx, hM, hi, mem_freeHor_mk, mem_freeE, -mem_hdirs, fl_mem_edge i x]
  · have : s(x, fl i x) ∉ freeHor M o := fun h => hi (mem_freeHor_mk.1 h).2
    simp [hi, this, -mem_hdirs]

theorem two_mul_energy_free (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool)
    (g : V n → ℝ) :
    2 * energy (restrictTo (indic (freeHor M o)) (region o j)) g = freeE2 M o j g := by
  classical
  rw [← two_mul_energy]
  have h1 : ∀ u, ∑ v, restrictTo (indic (freeHor M o)) (region o j) s(u, v) * (g u - g v) ^ 2 =
      ∑ i, (if u ∈ region o j ∧ i ∈ hdirs o ∧ s(u, fl i u) ∉ M then 1 else 0) *
        (g u - g (fl i u)) ^ 2 := by
    intro u
    rw [sum_nbr u (fun v => restrictTo (indic (freeHor M o)) (region o j) s(u, v) *
      (g u - g v) ^ 2)]
    · exact sum_congr rfl fun i _ => by rw [restrict_freeHor_fl]
    · intro v hv
      have : s(u, v) ∉ freeHor M o := fun h => hv (mem_freeE.1 (mem_filter.1 h).1).1
      rw [restrictTo_mk]
      simp [indic, this]
  simp only [h1]
  unfold freeE2
  rw [sum_comm]
  have h2 : ∀ i ∈ (univ : Finset (Fin n)), i ∉ hdirs o →
      ∑ u, (if u ∈ region o j ∧ i ∈ hdirs o ∧ s(u, fl i u) ∉ M then (1 : ℝ) else 0) *
        (g u - g (fl i u)) ^ 2 = 0 := fun i _ hi =>
    sum_eq_zero fun u _ => by rw [if_neg fun h => hi h.2.1, zero_mul]
  rw [← sum_subset (subset_univ (hdirs o)) h2]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_subset (subset_univ (region o j)) fun u _ hu => by
    rw [if_neg fun h => hu h.1, zero_mul]]
  refine sum_congr rfl fun u hu => ?_
  by_cases hM : s(u, fl i u) ∈ M
  · simp [hM]
  · rw [if_pos ⟨hu, hi, hM⟩, if_neg hM, one_mul]

/-! ## The pairs of a matching cost at most `4 ‖h‖²` -/

/-- `B i x` means that the pair `{x, x^i}` is bad. If the bad pairs form a matching, their share of
`cubeE` is at most `4 ‖h‖²`. -/
theorem cubeE_le_good (o : Option (Fin n)) (j : Bool) (B : Fin n → V n → Prop)
    [∀ i x, Decidable (B i x)] (hs : ∀ i ∈ hdirs o, ∀ x, B i (fl i x) ↔ B i x)
    (hu : ∀ x, ∀ i ∈ hdirs o, ∀ i' ∈ hdirs o, B i x → B i' x → i = i') (h : V n → ℝ) :
    cubeE o j h ≤ ∑ i ∈ hdirs o, ∑ x ∈ region o j, (if B i x then 0 else (h x - h (fl i x)) ^ 2) +
      4 * ∑ x ∈ region o j, h x ^ 2 := by
  have h1 : ∀ i ∈ hdirs o, ∑ x ∈ region o j, (h x - h (fl i x)) ^ 2 ≤
      ∑ x ∈ region o j, (if B i x then 0 else (h x - h (fl i x)) ^ 2) +
        ∑ x ∈ region o j, if B i x then 4 * h x ^ 2 else 0 := by
    intro i hi
    have h2 := sum_region_fl hi j fun x => if B i x then 2 * h x ^ 2 else 0
    simp only [hs i hi] at h2
    have h3 : ∑ x ∈ region o j, (if B i x then 4 * h x ^ 2 else 0) =
        ∑ x ∈ region o j, (if B i x then 2 * h x ^ 2 else 0) +
          ∑ x ∈ region o j, (if B i x then 2 * h (fl i x) ^ 2 else 0) := by
      rw [h2, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [h3, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split_ifs
    · nlinarith [sq_nonneg (h x + h (fl i x))]
    · linarith
  have h4 : ∑ i ∈ hdirs o, ∑ x ∈ region o j, (if B i x then 4 * h x ^ 2 else 0) ≤
      4 * ∑ x ∈ region o j, h x ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : ((hdirs o).filter fun i => B i x).card ≤ 1 := card_le_one.2 fun i hi i' hi' =>
      hu x i (mem_filter.1 hi).1 i' (mem_filter.1 hi').1 (mem_filter.1 hi).2 (mem_filter.1 hi').2
    have hc' : (((hdirs o).filter fun i => B i x).card : ℝ) ≤ 1 := by exact_mod_cast hc
    nlinarith [sq_nonneg (h x)]
  calc cubeE o j h ≤ _ := sum_le_sum h1
    _ ≤ _ := by rw [sum_add_distrib]; linarith

lemma matched_fl {M : Finset (Sym2 (V n))} (i : Fin n) (x : V n) :
    s(fl i x, fl i (fl i x)) ∈ M ↔ s(x, fl i x) ∈ M := by rw [fl_fl, Sym2.eq_swap]

/-- In a given direction, `2 |list 4|` positions of the region lie on a free edge. -/
lemma sum_free_eq {M : Finset (Sym2 (V n))} {o : Option (Fin n)} (j : Bool) {i : Fin n}
    (hi : i ∈ hdirs o) (c : ℝ) :
    ∑ x ∈ region o j, (if s(x, fl i x) ∈ M then 0 else c) = 2 * (list4 M o j i).card * c := by
  classical
  have h1 := sum_region_fl hi j fun x =>
    if s(x, fl i x) ∉ M ∧ x i = false then c else 0
  have h2 : ∑ x ∈ region o j, (if s(x, fl i x) ∉ M ∧ x i = false then c else 0) =
      (list4 M o j i).card * c := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    refine congrArg _ (Finset.ext fun x => ?_)
    rw [mem_filter, mem_list4, mem_freeE]
    exact ⟨fun h => ⟨h.1, h.2.2, fl_mem_edge i x, h.2.1⟩, fun h => ⟨h.1, h.2.2.2, h.2.1⟩⟩
  have h3 : ∀ x : V n, (if s(x, fl i x) ∈ M then 0 else c) =
      (if s(fl i x, fl i (fl i x)) ∉ M ∧ fl i x i = false then c else 0) +
        if s(x, fl i x) ∉ M ∧ x i = false then c else 0 := by
    intro x
    simp only [matched_fl, fl_same]
    by_cases hM : s(x, fl i x) ∈ M <;> cases hx : x i <;> simp [hM]
  rw [sum_congr rfl fun x _ => h3 x, sum_add_distrib, h1, h2]
  ring

lemma freeE2_sub_const (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool) (g : V n → ℝ)
    (c : ℝ) : freeE2 M o j (fun x => g x - c) = freeE2 M o j g := by
  unfold freeE2
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by split_ifs <;> ring

/-- Centered form of the Poincaré inequality in a region (i). -/
theorem region_poincare_centered {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1)
    {o : Option (Fin n)} (hc : InCase M o) (j : Bool) (h : V n → ℝ)
    (h0 : ∑ x ∈ region o j, h x = 0) :
    2 * ∑ x ∈ region o j, h x ^ 2 ≤ 151 * freeE2 M o j h := by
  classical
  obtain ⟨a, g₂, hrep, hnorm, hg₂, hE₂⟩ := degree_split o j h h0
  have hgood := cubeE_le_good o j (fun i x => s(x, fl i x) ∈ M) (fun i _ x => matched_fl i x)
    (fun x i _ i' _ h1 h2 => matched_unique hM h1 h2) h
  change cubeE o j h ≤ freeE2 M o j h + _ at hgood
  have hE₂' : freeE2 M o j g₂ ≤ cubeE o j g₂ :=
    sum_le_sum fun i _ => sum_le_sum fun x _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  -- degree one
  have hd : ∀ i ∈ hdirs o, ∀ x, h x - h (fl i x) = 2 * a i * sg i x + (g₂ x - g₂ (fl i x)) := by
    intro i hi x
    rw [hrep x, hrep (fl i x)]
    have : ∑ k ∈ hdirs o, a k * sg k x - ∑ k ∈ hdirs o, a k * sg k (fl i x) = 2 * a i * sg i x := by
      rw [← sum_sub_distrib, sum_eq_single_of_mem i hi fun k _ hk => by
        rw [sg_fl_other hk, sub_self], sg_fl_same]
      ring
    linarith
  have h1 : ∑ i ∈ hdirs o, ∑ x ∈ region o j, (if s(x, fl i x) ∈ M then 0 else 4 * a i ^ 2) ≤
      5 / 2 * freeE2 M o j h + 5 / 3 * freeE2 M o j g₂ := by
    unfold freeE2
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split_ifs
    · simp
    · have h3 := hd i hi x
      have h4 : 4 * a i ^ 2 = ((h x - h (fl i x)) - (g₂ x - g₂ (fl i x))) ^ 2 := by
        rw [h3]
        have := sg_sq i x
        linear_combination (-4 * a i ^ 2) * this
      rw [h4]
      nlinarith [sq_nonneg (3 * (h x - h (fl i x)) + 2 * (g₂ x - g₂ (fl i x)))]
  have h2 : ∑ i ∈ hdirs o, ∑ x ∈ region o j, (if s(x, fl i x) ∈ M then 0 else 4 * a i ^ 2) ≥
      8 / 100 * (regSize o * ∑ i ∈ hdirs o, a i ^ 2) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sum_free_eq j hi]
    have : (regSize o : ℝ) ≤ 100 * (list4 M o j i).card := by exact_mod_cast list4_large hM hc j hi
    nlinarith [sq_nonneg (a i)]
  have hT : 0 ≤ freeE2 M o j h :=
    sum_nonneg fun i _ => sum_nonneg fun x _ => by split_ifs <;> positivity
  rw [hnorm]
  linarith

/-- **The Poincaré inequality in a region (i).** -/
theorem region_poincare {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {o : Option (Fin n)}
    (hc : InCase M o) (j : Bool) (g : V n → ℝ) :
    ∑ v ∈ region o j, (g v - regMean o j g) ^ 2 ≤
      151 * energy (restrictTo (indic (freeHor M o)) (region o j)) g := by
  have h1 := region_poincare_centered hM hc j _ (sum_sub_regMean o j g)
  rw [freeE2_sub_const, ← two_mul_energy_free] at h1
  linarith

/-! ## (ii) -/

/-- `g` changes value along `e`. -/
def Changes (g : V n → Bool) (e : Sym2 (V n)) : Prop := ∃ u v, e = s(u, v) ∧ g u ≠ g v

lemma changes_mk {g : V n → Bool} {u v : V n} : Changes g s(u, v) ↔ g u ≠ g v := by
  constructor
  · rintro ⟨a, b, h, hab⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  · exact fun h => ⟨u, v, rfl, h⟩

open Classical in
/-- Horizontal free edges of region `j` along which `g` changes. -/
noncomputable def cutHor (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool)
    (g : V n → Bool) : Finset (Sym2 (V n)) :=
  (freeHor M o).filter fun e => (∀ v ∈ e, v ∈ region o j) ∧ Changes g e

lemma energy_bool (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (j : Bool) (g : V n → Bool) :
    energy (restrictTo (indic (freeHor M o)) (region o j)) (fun v => if g v then 1 else 0) =
      (cutHor M o j g).card := by
  classical
  unfold energy cutHor
  rw [card_filter, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ (fun e => e ∈ freeHor M o)]
  rw [sum_eq_zero (s := univ.filter fun e => e ∉ freeHor M o), add_zero,
    filter_mem_eq_inter, univ_inter]
  · refine sum_congr rfl fun e he => ?_
    unfold restrictTo indic
    rw [if_pos he]
    induction e using Sym2.ind with
    | h u v =>
      rw [sqDiff_mk, changes_mk]
      by_cases h1 : ∀ w ∈ s(u, v), w ∈ region o j <;> cases hu : g u <;> cases hv : g v <;>
        simp [h1]
  · intro e he
    unfold restrictTo indic
    rw [if_neg (mem_filter.1 he).2]
    split_ifs <;> simp

/-- In a region, the minority value of `g` is taken at most `302` times the number of horizontal free
edges along which `g` changes. -/
theorem region_majority {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {o : Option (Fin n)}
    (hc : InCase M o) (j : Bool) (g : V n → Bool) :
    ∃ b : Bool, ((region o j).filter fun v => g v ≠ b).card ≤ 302 * (cutHor M o j g).card := by
  classical
  have h1 := region_poincare hM hc j fun v => if g v then 1 else 0
  rw [energy_bool] at h1
  set L : ℝ := ((regSize o : ℕ) : ℝ) with hL
  have hLpos : 0 < L := regSize_pos o
  set k := ((region o j).filter fun v => g v = true).card with hk
  set k' := ((region o j).filter fun v => ¬ g v = true).card with hk'
  have hkk : (k : ℝ) + k' = L := by
    rw [hL, ← card_region o j, ← card_filter_add_card_filter_not (s := region o j)
      (fun v => g v = true)]
    push_cast; rfl
  have hsum : ∑ v ∈ region o j, (if g v then (1 : ℝ) else 0) = k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hvar : L * ∑ v ∈ region o j, ((if g v then (1 : ℝ) else 0) -
      regMean o j fun v => if g v then 1 else 0) ^ 2 = k * k' := by
    unfold regMean
    rw [hsum, ← sum_filter_add_sum_filter_not (region o j) (fun v => g v = true)]
    rw [sum_congr (g := fun _ => (1 - (k : ℝ) / L) ^ 2) rfl
        fun v hv => by rw [if_pos (mem_filter.1 hv).2],
      sum_congr (s₁ := (region o j).filter fun v => ¬ g v = true)
        (g := fun _ => (0 - (k : ℝ) / L) ^ 2) rfl
        fun v hv => by rw [if_neg (mem_filter.1 hv).2],
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hk, ← hk', ← hkk]
    have : (k : ℝ) + k' ≠ 0 := by rw [hkk]; exact hLpos.ne'
    field_simp
    ring
  have h2 : (k : ℝ) * k' ≤ L * (151 * (cutHor M o j g).card) := by
    rw [← hvar]; exact mul_le_mul_of_nonneg_left h1 hLpos.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  rcases le_total (k : ℝ) k' with hle | hle
  · refine ⟨false, ?_⟩
    have h3 : (k : ℝ) ≤ 302 * (cutHor M o j g).card := by
      refine le_of_mul_le_mul_left ?_ hLpos
      nlinarith
    have h4 : (region o j).filter (fun v => g v ≠ false) =
        (region o j).filter fun v => g v = true := filter_congr fun v _ => by simp
    rw [h4]
    exact_mod_cast h3
  · refine ⟨true, ?_⟩
    have h3 : (k' : ℝ) ≤ 302 * (cutHor M o j g).card := by
      refine le_of_mul_le_mul_left ?_ hLpos
      nlinarith
    exact_mod_cast h3

open Classical in
/-- **The Poincaré inequality in a region (ii).** -/
theorem two_values {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {o : Option (Fin n)}
    (hc : InCase M o) (g : V n → Bool) (j₀ : ℕ)
    (hj : ((freeE M).filter fun e => Changes g e).card ≤ j₀) :
    ∃ g₀ : Bool → Bool, (univ.filter fun v => g v ≠ g₀ (regBit o v)).card ≤ 302 * j₀ ∧
      ∀ s, o = some s → g₀ false ≠ g₀ true → freeDir M s ≤ 302 * j₀ := by
  choose b hb using fun j => region_majority hM hc j g
  have hsub : ∀ j, cutHor M o j g ⊆ (freeE M).filter fun e => Changes g e := fun j e he => by
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2.2⟩
  cases o with
  | none =>
    refine ⟨b, ?_, fun s hs => by cases hs⟩
    have h1 : (univ.filter fun v => g v ≠ b (regBit none v)) ⊆
        (region none false).filter fun v => g v ≠ b false := fun v hv =>
      mem_filter.2 ⟨by simp, (mem_filter.1 hv).2⟩
    exact ((card_le_card h1).trans (hb false)).trans
      (Nat.mul_le_mul_left _ ((card_le_card (hsub false)).trans hj))
  | some s =>
    set bad := univ.filter fun v => g v ≠ b (regBit (some s) v) with hbad
    let vert := (freeE M).filter fun e => IsDir s e ∧ Changes g e
    have hd1 : Disjoint (cutHor M (some s) false g) (cutHor M (some s) true g) := by
      rw [Finset.disjoint_left]
      intro e he he'
      have h1 := (mem_filter.1 he).2.1
      have h2 := (mem_filter.1 he').2.1
      induction e using Sym2.ind with
      | h u v =>
        have a1 := mem_region_some.1 (h1 u (Sym2.mem_mk_left _ _))
        have a2 := mem_region_some.1 (h2 u (Sym2.mem_mk_left _ _))
        rw [a1] at a2; cases a2
    have hd2 : Disjoint (cutHor M (some s) false g ∪ cutHor M (some s) true g) vert := by
      rw [Finset.disjoint_left]
      intro e he he'
      have h2 := (mem_filter.1 he').2.1
      rcases mem_union.1 he with he | he <;>
      · exact (mem_filter.1 (mem_filter.1 he).1).2 s rfl h2
    have htot : (cutHor M (some s) false g).card + (cutHor M (some s) true g).card + vert.card ≤
        j₀ := by
      rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2]
      refine (card_le_card (union_subset (union_subset (hsub _) (hsub _)) ?_)).trans hj
      intro e he
      exact mem_filter.2 ⟨(mem_filter.1 he).1, (mem_filter.1 he).2.2⟩
    have hbadc : bad.card ≤ 302 * ((cutHor M (some s) false g).card +
        (cutHor M (some s) true g).card) := by
      have h1 : bad ⊆ ((region (some s) false).filter fun v => g v ≠ b false) ∪
          (region (some s) true).filter fun v => g v ≠ b true := by
        intro v hv
        have hv' : g v ≠ b (v s) := (mem_filter.1 hv).2
        rw [mem_union, mem_filter, mem_filter, mem_region_some, mem_region_some]
        cases hvs : v s
        · left; rw [hvs] at hv'; exact ⟨rfl, hv'⟩
        · right; rw [hvs] at hv'; exact ⟨rfl, hv'⟩
      have := (card_le_card h1).trans (card_union_le _ _)
      have := hb false
      have := hb true
      omega
    have hbadj : bad.card ≤ 302 * j₀ := by omega
    refine ⟨b, hbadj, ?_⟩
    intro s' hs' hne
    obtain rfl : s = s' := Option.some_injective _ hs'
    have h1 : univ.filter (fun e : Sym2 (V n) => IsFree M e ∧ IsDir s e) ⊆
        vert ∪ bad.image fun v => s(v, fl s v) := by
      intro e he
      obtain ⟨hf, v, rfl⟩ := (mem_filter.1 he).2
      rw [mem_union]
      by_cases hch : g v = g (fl s v)
      · right
        by_cases hv : g v = b (v s)
        · refine mem_image.2 ⟨fl s v, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · change g (fl s v) ≠ b (fl s v s)
            rw [← hch, hv, fl_same]
            cases v s
            · exact hne
            · exact hne.symm
          · rw [fl_fl]; exact Sym2.eq_swap
        · exact mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩
      · left
        exact mem_filter.2 ⟨mem_freeE.2 hf, ⟨v, rfl⟩, changes_mk.2 hch⟩
    have h2 : freeDir M s ≤ vert.card + bad.card :=
      ((card_le_card h1).trans (card_union_le _ _)).trans (Nat.add_le_add_left card_image_le _)
    omega

end Combined.Proofs
