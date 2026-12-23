module

public import RuskeySavage.Tools.Choice.Remainder

@[expose] public section

/-!
# The choice theorem: the first tests 

Once the colors are fixed, `B_v^g ≥ r_v / 4` and `|∑_{u ∈ g} Y_{vu} (1 - ℓ_u / c_{vu})| ≤ 2 n^{-a/4} r_v`
fail with probability at most `exp(-(log n)²)`. In a state where they hold, `|e| ≤ 2 n^{-a/4} D` and
`deg Z ≤ 2 D`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

namespace ChoiceSys

variable {n : ℕ} {α Λ : Type} [Fintype α] [DecidableEq α] {S : ChoiceSys n α Λ} {a A C : ℝ}

section

variable (hS : S.Hyp a A C) (hN : GrpNum a C n)

include hS hN

/-- Concentration of `∑_{u : q u} Y_{vu} ℓ_u` for a fixed set `q` of neighbors. -/
lemma prob_part_le (v : α) (q : α → Prop) [DecidablePred q] {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    S.Pr.prob (fun ω => t * wdeg S.Y v < |∑ u ∈ univ.filter q, S.Y s(v, u) * S.el u ω -
      ∑ u ∈ univ.filter q, S.Y s(v, u)|) ≤ 2 * Real.exp (-(t ^ 2 / (4 * grpH a C n))) := by
  classical
  have hn1 : 1 ≤ n := by have := hN.one_le; omega
  have hr := r_pos hS hn1 v
  set y : α → ℝ := fun u => if q u then S.Y s(v, u) / wdeg S.Y v else 0 with hy
  have hYr : ∀ u, 0 ≤ S.Y s(v, u) / wdeg S.Y v := fun u =>
    div_nonneg (hS.data.weight.nonneg _) hr.le
  have hy0 : ∀ u, 0 ≤ y u := fun u => by
    simp only [hy]; split_ifs <;> [exact hYr u; exact le_rfl]
  have hyle : ∀ u, y u ≤ S.Y s(v, u) / wdeg S.Y v := fun u => by
    simp only [hy]; split_ifs <;> [exact le_rfl; exact hYr u]
  have hkey := index_sum S.Pr S.ix S.el hS.data.el_dep hS.data.el_nonneg hS.data.el_mean y hy0
    ((sum_le_sum fun u _ => hyle u).trans_eq (by rw [← sum_div]; exact div_self hr.ne')) hN.pos
    (fun i ω => by
      refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hyle u)
        (hS.data.el_nonneg u ω)).trans ?_
      have : ∀ u, S.Y s(v, u) / wdeg S.Y v * S.el u ω = S.Y s(v, u) * S.el u ω / wdeg S.Y v :=
        fun u => by ring
      simp only [this]
      rw [← sum_div, div_le_iff₀ hr]
      exact le_trans (le_of_eq (by congr!)) (cd_group_el hS.data v i ω)) ht ht1
  refine (S.Pr.prob_mono fun ω hω => ?_).trans hkey
  have e1 : ∑ u, y u * S.el u ω = (∑ u ∈ univ.filter q, S.Y s(v, u) * S.el u ω) / wdeg S.Y v := by
    rw [sum_filter, sum_div]
    exact sum_congr rfl fun u _ => by simp only [hy]; split_ifs <;> ring
  have e2 : ∑ u, y u = (∑ u ∈ univ.filter q, S.Y s(v, u)) / wdeg S.Y v := by
    rw [sum_filter, sum_div]
    exact sum_congr rfl fun u _ => by simp only [hy]; split_ifs <;> ring
  rw [e1, e2, ← sub_div, abs_div, abs_of_pos hr, lt_div_iff₀ hr]
  exact hω

open Classical in
/-- First test: `B_v^g ≥ r_v / 4`. -/
lemma prob_B_lt (hc : ∀ v g, wdeg S.Y v / 3 ≤ ∑ u ∈ univ.filter (Adm S.ix S.lab S.c g v), S.Y s(v, u))
    (g : Bool) (v : α) :
    S.Pr.prob (fun ω => S.B g ω v < wdeg S.Y v / 4) ≤ Real.exp (-(Real.log n) ^ 2) := by
  refine (S.Pr.prob_mono fun ω hω => ?_).trans ((prob_part_le hS hN v (Adm S.ix S.lab S.c g v)
    (t := 1 / 12) (by norm_num) (by norm_num)).trans (two_exp_neg_le ?_))
  · have h1 := hc v g
    have h2 : S.B g ω v = ∑ u ∈ univ.filter (Adm S.ix S.lab S.c g v), S.Y s(v, u) * S.el u ω := rfl
    rw [← h2, abs_sub_comm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith
  · refine hN.fixed.trans (le_of_eq ?_)
    have := hN.pos; field_simp; norm_num

/-- Second test: `|∑_{u ∈ g} Y_{vu} (1 - ℓ_u / c_{vu})| ≤ 2 n^{-a/4} r_v`. -/
lemma prob_gap_lt (g : Bool) (v : α) :
    S.Pr.prob (fun ω => 2 * (n : ℝ) ^ (-(a / 4)) * wdeg S.Y v < |S.gap g ω v|) ≤
      Real.exp (-(Real.log n) ^ 2) := by
  classical
  have hn1 : 1 ≤ n := by have := hN.one_le; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hr := r_pos hS hn1 v
  set η := (n : ℝ) ^ (-(a / 4)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hn0 _
  refine (S.Pr.prob_mono fun ω hω => ?_).trans ((prob_part_le hS hN v
    (fun u => S.c (S.ix u) = g ∧ S.ix u ≠ S.ix v) (t := η) hη0 (by linarith [hN.low])).trans
    (two_exp_neg_le hN.moving))
  -- the variable of `v` itself is negligible
  have hY := hS.data.weight.nonneg
  have hel := hS.data.el_nonneg
  have h1 : S.gap g ω v =
      ∑ u ∈ univ.filter (fun u => S.c (S.ix u) = g ∧ S.ix u = S.ix v),
        S.Y s(v, u) * (1 - S.el u ω / S.cc s(v, u)) +
      (∑ u ∈ univ.filter (fun u => S.c (S.ix u) = g ∧ S.ix u ≠ S.ix v), S.Y s(v, u) -
        ∑ u ∈ univ.filter (fun u => S.c (S.ix u) = g ∧ S.ix u ≠ S.ix v), S.Y s(v, u) * S.el u ω) := by
    unfold gap
    rw [← sum_sub_distrib, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases h2 : S.c (S.ix u) = g
    · by_cases h3 : S.ix u = S.ix v
      · rw [if_pos h2, if_pos ⟨h2, h3⟩, if_neg fun h => h.2 h3, add_zero]
      · rw [if_pos h2, if_neg fun h => h3 h.2, if_pos ⟨h2, h3⟩,
          cd_cc_eq_one hS.data (Ne.symm h3), div_one]
        ring
    · rw [if_neg h2, if_neg fun h => h2 h.1, if_neg fun h => h2 h.1]; ring
  have h2 : |∑ u ∈ univ.filter (fun u => S.c (S.ix u) = g ∧ S.ix u = S.ix v),
      S.Y s(v, u) * (1 - S.el u ω / S.cc s(v, u))| ≤ η * wdeg S.Y v := by
    calc _ ≤ ∑ u ∈ univ.filter (fun u => S.c (S.ix u) = g ∧ S.ix u = S.ix v),
          |S.Y s(v, u) * (1 - S.el u ω / S.cc s(v, u))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ univ.filter (fun u => S.ix u = S.ix v), (S.Y s(v, u) + S.Y s(v, u) * S.el u ω) := by
          refine (sum_le_sum fun u _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2⟩)
            fun u _ _ => add_nonneg (hY _) (mul_nonneg (hY _) (hel u ω)))
          have hc := cd_cc_one_le hS.data s(v, u)
          have h3 : S.el u ω / S.cc s(v, u) ≤ S.el u ω := div_le_self (hel u ω) hc
          have h4 : 0 ≤ S.el u ω / S.cc s(v, u) := div_nonneg (hel u ω) (by linarith)
          rw [abs_mul, abs_of_nonneg (hY _), ← mul_one_add]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith [hel u ω]⟩) (hY _)
      _ ≤ grpH a C n * wdeg S.Y v + grpH a C n * wdeg S.Y v := by
          rw [sum_add_distrib]
          exact add_le_add (cd_group_one hS.data v (S.ix v)) (cd_group_el hS.data v (S.ix v) ω)
      _ = 2 * grpH a C n * wdeg S.Y v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN.quarter hr.le
  rw [h1] at hω
  have h3 := hω.trans_le (abs_add_le _ _)
  rw [abs_sub_comm]
  linarith

end

/-! ## Consequences in a good state -/

/-- `∑_g ∑_{u ∈ g} Y_{vu} (1 - ℓ_u / c_{vu})`, times `ℓ_v`, is `D_v - deg_Z(v)`. -/
lemma sum_gap (ω : S.Pr.Outcome) (v : α) :
    S.el v ω * (S.gap true ω v + S.gap false ω v) = S.D ω v - wdeg (S.Z ω) v := by
  classical
  unfold gap
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  have h1 : ∀ u, ((if S.c (S.ix u) = true then S.Y s(v, u) * (1 - S.el u ω / S.cc s(v, u)) else 0) +
      if S.c (S.ix u) = false then S.Y s(v, u) * (1 - S.el u ω / S.cc s(v, u)) else 0) =
      S.Y s(v, u) * (1 - S.el u ω / S.cc s(v, u)) := fun u => by
    cases S.c (S.ix u) <;> simp
  simp only [h1]
  unfold D wdeg Z
  simp only [choiceZ_mk]
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by ring

section

variable (hS : S.Hyp a A C)

include hS

/-- `|e_v^g| ≤ 2 n^{-a/4} D_v` on the first tests. -/
lemma abs_e_le_D {g : Bool} {ω : S.Pr.Outcome} {δ : ℝ}
    (h : ∀ v, |S.gap g ω v| ≤ δ * wdeg S.Y v) (v : α) : |S.e g ω v| ≤ δ * S.D ω v := by
  have hs : |sgn (S.pos v)| = 1 := by
    rcases sgn_eq (S.pos v) with h | h <;> rw [h] <;> norm_num
  unfold e D
  rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (hS.data.el_nonneg v ω)]
  calc _ ≤ S.el v ω * (δ * wdeg S.Y v) := mul_le_mul_of_nonneg_left (h v) (hS.data.el_nonneg v ω)
    _ = _ := by ring

/-- The bound on the degrees on the first tests. -/
lemma deg_Z_le {ω : S.Pr.Outcome} {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h : ∀ g v, |S.gap g ω v| ≤ δ * wdeg S.Y v) (v : α) : wdeg (S.Z ω) v ≤ 2 * S.D ω v := by
  have h1 := sum_gap (S := S) ω v
  have h2 := (abs_le.1 (h true v)).1
  have h3 := (abs_le.1 (h false v)).1
  have hel := hS.data.el_nonneg v ω
  have hr := hS.data.weight.wdeg_nonneg v
  have h4 : S.el v ω * (-(2 * δ * wdeg S.Y v)) ≤ S.el v ω * (S.gap true ω v + S.gap false ω v) :=
    mul_le_mul_of_nonneg_left (by linarith) hel
  have h5 : 0 ≤ S.el v ω * wdeg S.Y v := mul_nonneg hel hr
  have h6 : S.D ω v = S.el v ω * wdeg S.Y v := mul_comm _ _
  rw [h1, h6] at h4
  rw [h6]
  nlinarith

/-- The horizontal degree of `Z` is at least `D_v / 4` on the first tests. -/
lemma hor_low [DecidableEq Λ] {ω : S.Pr.Outcome} {g : Bool} {v : α}
    (h : wdeg S.Y v / 4 ≤ S.B g ω v) :
    S.D ω v / 4 ≤ ∑ u ∈ univ.filter (fun u => S.lab u = S.lab v), S.Z ω s(v, u) := by
  classical
  have hel := hS.data.el_nonneg
  calc S.D ω v / 4 = S.el v ω * (wdeg S.Y v / 4) := by unfold D; ring
    _ ≤ S.el v ω * S.B g ω v := mul_le_mul_of_nonneg_left h (hel v ω)
    _ = ∑ u ∈ univ.filter (Adm S.ix S.lab S.c g v), S.Z ω s(v, u) := by
        unfold B; rw [mul_sum]
        refine sum_congr rfl fun u hu => ?_
        have h1 := (mem_filter.1 hu).2
        unfold Z
        rw [choiceZ_mk, cd_cc_eq_one hS.data (Ne.symm h1.2.1), div_one]; ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2.2⟩)
        fun u _ _ => (cd_Z_weight hS.data ω).nonneg _

end

end ChoiceSys

end Combined.Proofs
