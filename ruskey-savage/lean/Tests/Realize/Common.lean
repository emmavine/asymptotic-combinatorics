module

public import RuskeySavage.Statements.Landmarks

@[expose] public section

/-!
# Tools for concrete realizations of `LevelData` and `LandmarkData`

* `exists_gap`: a connected nonnegative weight on a finite set has some positive spectral gap.
* `exists_exp`, `exists_exp'`: for fixed `n ≥ 2` any constant is a power of `n`.
* `matchLinks`, `pieces_of_perfect`: the pieces of a perfect matching, with all free links.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Realize

open Finset SimpleGraph RuskeySavage Combined

section Gap

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- One edge controls the energy. -/
lemma sq_le_energy {Y : Sym2 α → ℝ} (h0 : ∀ e, 0 ≤ Y e) {u v : α} (h : Y s(u, v) ≠ 0) (g : α → ℝ) :
    (g u - g v) ^ 2 ≤ (Y s(u, v))⁻¹ * energy Y g := by
  have hp : 0 < Y s(u, v) := lt_of_le_of_ne (h0 _) (Ne.symm h)
  have h1 : Y s(u, v) * (g u - g v) ^ 2 ≤ energy Y g := by
    unfold energy
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun e => Y e * sqDiff g e)
      (fun e _ => mul_nonneg (h0 e) ?_) (mem_univ s(u, v)))
    · simp only [sqDiff_mk]
    · induction e using Sym2.ind with
      | h a b => rw [sqDiff_mk]; positivity
  rw [← div_eq_inv_mul, le_div_iff₀ hp]
  linarith

/-- Along a connection the difference is controlled by the energy, with a constant that does not depend
on the function. -/
lemma sq_le_of_conn {Y : Sym2 α → ℝ} (h0 : ∀ e, 0 ≤ Y e) {u v : α}
    (h : Relation.EqvGen (fun a b => Y s(a, b) ≠ 0) u v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : α → ℝ, (g u - g v) ^ 2 ≤ K * energy Y g := by
  have hE : ∀ g : α → ℝ, 0 ≤ energy Y g := fun g => sum_nonneg fun e _ => mul_nonneg (h0 e) (by
    induction e using Sym2.ind with
    | h a b => rw [sqDiff_mk]; positivity)
  induction h with
  | rel u v h => exact ⟨_, inv_nonneg.2 (h0 _), sq_le_energy h0 h⟩
  | refl u => exact ⟨0, le_rfl, fun g => by simp⟩
  | symm u v _ ih =>
    obtain ⟨K, hK, h⟩ := ih
    exact ⟨K, hK, fun g => by rw [← neg_sq, neg_sub]; exact h g⟩
  | trans u v w _ _ ih1 ih2 =>
    obtain ⟨K, hK, h⟩ := ih1
    obtain ⟨K', hK', h'⟩ := ih2
    refine ⟨2 * (K + K'), by positivity, fun g => ?_⟩
    have := h g; have := h' g
    nlinarith [sq_nonneg ((g u - g v) - (g v - g w))]

/-- **A connected weight has a positive gap.** -/
theorem exists_gap {Y : Sym2 α → ℝ} (h0 : ∀ e, 0 ≤ Y e)
    (hc : ∀ u v, wdeg Y u ≠ 0 → wdeg Y v ≠ 0 → Relation.EqvGen (fun a b => Y s(a, b) ≠ 0) u v) :
    ∃ c : ℝ, 0 < c ∧ HasGap Y c := by
  classical
  have hE : ∀ g : α → ℝ, 0 ≤ energy Y g := fun g => sum_nonneg fun e _ => mul_nonneg (h0 e) (by
    induction e using Sym2.ind with
    | h a b => rw [sqDiff_mk]; positivity)
  have hd : ∀ v, 0 ≤ wdeg Y v := fun v => sum_nonneg fun _ _ => h0 _
  by_cases ha : ∃ a, wdeg Y a ≠ 0
  · obtain ⟨a, ha⟩ := ha
    have hK : ∀ v, ∃ K : ℝ, 0 ≤ K ∧ (wdeg Y v ≠ 0 → ∀ g : α → ℝ, (g v - g a) ^ 2 ≤ K * energy Y g) := by
      intro v
      by_cases hv : wdeg Y v = 0
      · exact ⟨0, le_rfl, fun h => absurd hv h⟩
      · obtain ⟨K, h1, h2⟩ := sq_le_of_conn h0 (hc v a hv ha)
        exact ⟨K, h1, fun _ => h2⟩
    choose K hK0 hK using hK
    set S := ∑ v, wdeg Y v * K v with hS
    have hS0 : 0 ≤ S := sum_nonneg fun v _ => mul_nonneg (hd v) (hK0 v)
    refine ⟨(S + 1)⁻¹, by positivity, fun g => ⟨g a, ?_⟩⟩
    have h1 : ∑ v, wdeg Y v * (g v - g a) ^ 2 ≤ S * energy Y g := by
      rw [hS, sum_mul]
      refine sum_le_sum fun v _ => ?_
      by_cases hv : wdeg Y v = 0
      · simp [hv]
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK v hv g) (hd v)
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [hE g]
  · push Not at ha
    refine ⟨1, one_pos, fun g => ⟨0, ?_⟩⟩
    simp only [ha, zero_mul, sum_const_zero, mul_zero]
    exact hE g

end Gap

/-- For fixed `n ≥ 2`, every `c < 1` is at most a negative power of `n`. -/
lemma exists_exp {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ a : ℝ, 0 < a ∧ c ≤ (n : ℝ) ^ (-a) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos hn1
  refine ⟨-Real.log c / Real.log n, div_pos (neg_pos.2 (Real.log_neg hc hc1)) hl, le_of_eq ?_⟩
  rw [Real.rpow_def_of_pos (by linarith)]
  rw [show Real.log n * -(-Real.log c / Real.log n) = Real.log c by field_simp]
  exact (Real.exp_log hc).symm

/-- For fixed `n ≥ 2`, every `c > 0` is at least some power `n^{-B}` with `B ≥ 1`. -/
lemma exists_exp' {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 1 ≤ B ∧ (n : ℝ) ^ (-B) ≤ c := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos hn1
  refine ⟨max 1 (-Real.log c / Real.log n), le_max_left _ _, ?_⟩
  calc (n : ℝ) ^ (-max 1 (-Real.log c / Real.log n))
      ≤ (n : ℝ) ^ (-(-Real.log c / Real.log n)) :=
        Real.rpow_le_rpow_of_exponent_le hn1.le (neg_le_neg (le_max_right _ _))
    _ = c := by
        rw [Real.rpow_def_of_pos (by linarith)]
        rw [show Real.log n * -(-Real.log c / Real.log n) = Real.log c by field_simp]
        exact Real.exp_log hc

section Pieces

variable {n : ℕ}

open Classical in
/-- All the free links, between first copies. -/
noncomputable def matchLinks (M : Finset (Sym2 (V n))) : Finset (Sym2 (Place n)) :=
  (freeE M).image (Sym2.map fun v => (v, false))

lemma mem_matchLinks {M : Finset (Sym2 (V n))} {p q : Place n} :
    s(p, q) ∈ matchLinks M ↔ p.2 = false ∧ q.2 = false ∧ s(p.1, q.1) ∈ freeE M := by
  classical
  unfold matchLinks
  rw [mem_image]
  constructor
  · rintro ⟨e, he, h⟩
    induction e using Sym2.ind with
    | h u v =>
      rw [Sym2.map_mk] at h
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl, he⟩
      · exact ⟨rfl, rfl, by rwa [Sym2.eq_swap]⟩
  · obtain ⟨u, a⟩ := p
    obtain ⟨v, b⟩ := q
    rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1 h2
    exact ⟨s(u, v), h3, rfl⟩

lemma active_perfect {M : Finset (Sym2 (V n))} (hM : IsPerfectMatchingOf (Q n) M) (p : Place n) :
    Active M p ↔ p.2 = false := by
  obtain ⟨v, c⟩ := p
  cases c <;> simp [Active, hM.2 v]

/-- In a matching, a component is a vertex or an edge. -/
lemma reach_matching {M : Finset (Sym2 (V n))} (hM : IsMatchingOf (Q n) M) {u v : V n}
    (h : Reach M u v) : v = u ∨ s(u, v) ∈ M := by
  classical
  by_cases hu : ∃ w, s(u, w) ∈ M
  · obtain ⟨w, hw⟩ := hu
    refine Components.reach_closed (W := fun x => x = u ∨ s(u, x) ∈ M) (fun x y hx hxy => ?_) h
      (Or.inl rfl)
    rcases hx with rfl | hx
    · exact Or.inr hxy
    · have h1 : s(u, x) = s(x, y) := eq_of_deg_le_one (hM.2 x) hx hxy (Sym2.mem_mk_right _ _)
        (Sym2.mem_mk_left _ _)
      rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, -⟩
      · exact Or.inl (h3.symm.trans h2.symm)
      · exact Or.inl h2.symm
  · push Not at hu
    left
    refine (ForestPieces.reach_isolated ?_ h).symm
    rw [deg_eq_zero_iff]
    intro e he hue
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hue
    exact hu w he

/-- **The pieces of a perfect matching.** `m` is the partner, `io v = true` marks the exits. -/
theorem pieces_of_perfect {M : Finset (Sym2 (V n))} (hM : IsPerfectMatchingOf (Q n) M) {m : V n → V n}
    (hm : ∀ v, s(v, m v) ∈ M) (hmm : ∀ v, m (m v) = v) {io : V n → Bool}
    (hio : ∀ v, io (m v) = !io v) :
    PieceSystem M none M (matchLinks M) (fun x : {v // io v = true} => (m x.1, false))
      (fun x => (x.1, false)) := by
  classical
  have hinj : Function.Injective m := fun u v h => by rw [← hmm u, h, hmm]
  refine
    { sub := Subset.refl _, le := subset_union_left,
      forest := ⟨fun e he => not_isDiag_of_edge (hM.1.1 e he), fun v => by rw [hM.2 v]; norm_num,
        deg_le_one_isAcyc hM.1.2⟩,
      inn_inj := fun x y h => Subtype.ext (hinj (congrArg Prod.fst h)),
      out_inj := fun x y h => Subtype.ext (congrArg Prod.fst h),
      inn_ne_out := fun x y h => by
        have := congrArg io (congrArg Prod.fst h)
        simp only [hio, x.2, y.2] at this
        exact absurd this (by decide),
      active := fun p => ?_, same := fun x => ?_, link := fun p q h => ?_ }
  · rw [active_perfect hM]
    constructor
    · obtain ⟨v, c⟩ := p
      rintro rfl
      by_cases hv : io v = true
      · exact Or.inr ⟨⟨v, hv⟩, rfl⟩
      · exact Or.inl ⟨⟨m v, by rw [hio]; simpa using hv⟩, by simp [hmm]⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> rfl
  · refine ⟨(active_perfect hM _).2 rfl, (active_perfect hM _).2 rfl, fun h => ?_, ?_⟩
    · exact not_isDiag_of_edge (hM.1.1 _ (hm x.1)) (Sym2.mk_isDiag_iff.2 (congrArg Prod.fst h).symm)
    · exact (Components.reach_of_pair_mem (hm x.1)).symm'
  · obtain ⟨h1, h2, h3⟩ := mem_matchLinks.1 h
    refine ⟨(active_perfect hM _).2 h1, (active_perfect hM _).2 h2, ?_, fun h' => ?_⟩
    · unfold freeHor
      exact mem_filter.2 ⟨h3, fun s hs => absurd hs (by simp)⟩
    · rcases reach_matching hM.1 h'.2.2.2 with h4 | h4
      · exact not_isDiag_of_edge (mem_freeE.1 h3).1 (Sym2.mk_isDiag_iff.2 h4.symm)
      · exact (mem_freeE.1 h3).2 h4

end Pieces

end Combined.Realize
