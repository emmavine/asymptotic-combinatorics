module

public import RuskeySavage.Tools.Choice.SmallSums
public import RuskeySavage.Statements.FlowAndPaths

@[expose] public section

/-!
# The marking proposition, the draw

Every edge is removed independently with probability `q`. `ω g = true` means that `g` is removed, `kept F ω` is
what remains of `F`. `rows_prob`: among rows that read few edges each, an edge being read by at most four
rows, at least half of the expected number are entirely removed (bounded differences).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- Independent coins on the pairs of positions; `true` has probability `q`. -/
@[reducible] noncomputable def coin (n : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : FinProd where
  ι := Sym2 (V n)
  Ω := fun _ => Bool
  p := fun _ b => if b = true then q else 1 - q
  p_nonneg := fun _ b => by split_ifs <;> linarith
  p_sum := fun _ => by simp

/-- What remains of `F`. -/
def kept (F : Finset (Sym2 (V n))) (ω : Sym2 (V n) → Bool) : Finset (Sym2 (V n)) :=
  F.filter fun g => ω g = false

lemma kept_subset (F : Finset (Sym2 (V n))) (ω : Sym2 (V n) → Bool) : kept F ω ⊆ F := filter_subset _ _

lemma mem_kept {F : Finset (Sym2 (V n))} {ω : Sym2 (V n) → Bool} {g : Sym2 (V n)} :
    g ∈ kept F ω ↔ g ∈ F ∧ ω g = false := mem_filter

/-- Indicator of the removal of `g`. -/
def gone (g : Sym2 (V n)) (ω : Sym2 (V n) → Bool) : ℝ := if ω g = true then 1 else 0

lemma gone_nonneg (g : Sym2 (V n)) (ω : Sym2 (V n) → Bool) : 0 ≤ gone g ω := by
  unfold gone; split_ifs <;> norm_num

lemma gone_le_one (g : Sym2 (V n)) (ω : Sym2 (V n) → Bool) : gone g ω ≤ 1 := by
  unfold gone; split_ifs <;> norm_num

section Law

variable {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)

lemma coin_expect (g : Sym2 (V n)) (f : Bool → ℝ) :
    (coin n q h0 h1).expect (fun ω => f (ω g)) = q * f true + (1 - q) * f false := by
  have h := Resampling.expect_coord (coin n q h0 h1) g f
  refine h.trans ?_
  change ∑ b : Bool, (if b = true then q else 1 - q) * f b = _
  simp

lemma expect_gone (g : Sym2 (V n)) : (coin n q h0 h1).expect (gone g) = q := by
  have h := coin_expect h0 h1 g fun b => if b = true then 1 else 0
  simp only [if_true, mul_one, Bool.false_eq_true, if_false, mul_zero, add_zero] at h
  exact h

lemma gone_dep (g : Sym2 (V n)) : (coin n q h0 h1).DependsOn (gone g) {g} := fun ω η he => by
  unfold gone; rw [he g rfl]

/-- All the edges of `D` take the value `b`. -/
lemma prob_all (D : Finset (Sym2 (V n))) (b : Bool) :
    (coin n q h0 h1).prob (fun ω => ∀ g ∈ D, ω g = b) = (if b = true then q else 1 - q) ^ D.card := by
  classical
  set φ : Bool → ℝ := fun x => if x = b then 1 else 0 with hφ
  rw [FinProd.prob_eq_expect]
  have h2 : ∀ ω : (coin n q h0 h1).Outcome, (if ∀ g ∈ D, ω g = b then (1 : ℝ) else 0) =
      ∏ g ∈ D, φ (ω g) := fun ω => by
    by_cases h : ∀ g ∈ D, ω g = b
    · rw [if_pos h]; exact (prod_eq_one fun g hg => if_pos (h g hg)).symm
    · rw [if_neg h]
      push Not at h
      obtain ⟨g, hg, hne⟩ := h
      exact (prod_eq_zero hg (if_neg hne)).symm
  rw [FinProd.expect_congr _ h2]
  have h3 := expect_prod (coin n q h0 h1) D (fun g ω => φ (ω g)) fun g _ ω η he => by
    have : ω g = η g := he g rfl
    simp only [this]
  refine h3.trans ((prod_congr rfl fun g _ => coin_expect h0 h1 g φ).trans ((prod_const _).trans ?_))
  simp only [hφ]
  cases b <;> simp

open Classical in
/-- **Rows.** Each row `r` reads the edges `D r`, at most 16 of them, and an edge is read by at most four
rows. -/
theorem rows_prob {ρ : Type*} (J : Finset ρ) (D : ρ → Finset (Sym2 (V n)))
    (hD : ∀ r ∈ J, (D r).card ≤ 16) (hmult : ∀ g, (J.filter fun r => g ∈ D r).card ≤ 4) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ ≤ q ^ 16) :
    (coin n q h0 h1).prob (fun ω => ((J.filter fun r => ∀ g ∈ D r, ω g = true).card : ℝ) <
      J.card * θ / 2) ≤ 2 * Real.exp (-(J.card * θ ^ 2 / 128)) := by
  classical
  set P := coin n q h0 h1 with hP
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · have : P.prob (fun ω => (((∅ : Finset ρ).filter fun r => ∀ g ∈ D r, ω g = true).card : ℝ) <
        (∅ : Finset ρ).card * θ / 2) = 0 := by
      rw [FinProd.prob_eq_expect]
      have : ∀ ω : P.Outcome, (if (((∅ : Finset ρ).filter fun r => ∀ g ∈ D r, ω g = true).card : ℝ) <
        (∅ : Finset ρ).card * θ / 2 then (1 : ℝ) else 0) = 0 := fun ω => by simp
      rw [FinProd.expect_congr _ this, FinProd.expect_const]
    rw [this]; positivity
  have hJ0 : (0 : ℝ) < J.card := by exact_mod_cast card_pos.2 hJ
  set X : P.Outcome → ℝ := fun ω => ((J.filter fun r => ∀ g ∈ D r, ω g = true).card : ℝ) with hX
  have hXsum : ∀ ω, X ω = ∑ r ∈ J, if ∀ g ∈ D r, ω g = true then (1 : ℝ) else 0 := fun ω => by
    simp only [hX]; rw [card_filter]; push_cast; rfl
  have hEX : J.card * θ ≤ P.expect X := by
    rw [FinProd.expect_congr _ hXsum, expect_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun r hr => ?_
    have h3 := prob_all h0 h1 (D r) true
    rw [if_pos rfl, FinProd.prob_eq_expect] at h3
    refine hθ.trans ?_
    calc q ^ 16 ≤ q ^ (D r).card := pow_le_pow_of_le_one h0 h1 (hD r hr)
      _ = _ := by rw [← h3]
  -- bounded differences
  set c : Sym2 (V n) → ℝ := fun g => (J.filter fun r => g ∈ D r).card with hc
  have hbd : P.BoundedDiff X c := by
    intro g ω η he
    rw [hXsum, hXsum, ← sum_sub_distrib]
    calc |∑ r ∈ J, ((if ∀ g ∈ D r, ω g = true then (1 : ℝ) else 0) -
          if ∀ g ∈ D r, η g = true then (1 : ℝ) else 0)|
        ≤ ∑ r ∈ J, (if g ∈ D r then (1 : ℝ) else 0) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
          by_cases hg : g ∈ D r
          · rw [if_pos hg]; split_ifs <;> norm_num
          · rw [if_neg hg]
            have : (∀ g ∈ D r, ω g = true) ↔ ∀ g ∈ D r, η g = true :=
              forall₂_congr fun x hx => by rw [he x fun h => hg (h ▸ hx)]
            simp only [this, sub_self, abs_zero, le_refl]
      _ = c g := by simp only [hc]; rw [card_filter]; push_cast; rfl
  have hcsum : ∑ g, c g ≤ 16 * J.card := by
    have h4 : ∑ g : Sym2 (V n), (J.filter fun r => g ∈ D r).card ≤ 16 * J.card := by
      simp only [card_filter]
      rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun r hr => ?_
      rw [← card_filter, filter_mem_eq_inter, univ_inter]; exact hD r hr
    have h5 : ∑ g, c g = ((∑ g : Sym2 (V n), (J.filter fun r => g ∈ D r).card : ℕ) : ℝ) := by
      simp only [hc]; push_cast; rfl
    rw [h5]; exact_mod_cast h4
  have hV : ∑ g, c g ^ 2 ≤ 64 * J.card := by
    calc ∑ g : Sym2 (V n), c g ^ 2 ≤ ∑ g, 4 * c g := sum_le_sum fun g _ => by
          have h3 : c g ≤ 4 := by simp only [hc]; exact_mod_cast hmult g
          have h4 : 0 ≤ c g := by simp only [hc]; positivity
          nlinarith
      _ = 4 * ∑ g, c g := by rw [mul_sum]
      _ ≤ _ := by linarith
  have h3 := prob_le_two_exp P hbd (V := 64 * J.card) (t := J.card * θ / 2) (by positivity) hV
    (by positivity)
  refine (P.prob_mono fun ω hω => ?_).trans (h3.trans (le_of_eq ?_))
  · have hω' : X ω < J.card * θ / 2 := hω
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · congr 3; field_simp; ring

end Law

/-! ## Edges read by a row of positions -/

open Classical in
/-- Edges of `F` that touch `v` or its partner. -/
noncomputable def near (M F : Finset (Sym2 (V n))) (v : V n) : Finset (Sym2 (V n)) :=
  F.filter fun g => ∃ w ∈ g, w = v ∨ s(v, w) ∈ M

open Classical in
/-- Edges read by the set of positions `Q`. -/
noncomputable def reads (M F : Finset (Sym2 (V n))) (U : Finset (V n)) : Finset (Sym2 (V n)) :=
  U.biUnion (near M F)

lemma mem_near {M F : Finset (Sym2 (V n))} {v : V n} {g : Sym2 (V n)} :
    g ∈ near M F v ↔ g ∈ F ∧ ∃ w ∈ g, w = v ∨ s(v, w) ∈ M := by
  classical
  unfold near; rw [mem_filter]

lemma mem_reads {M F : Finset (Sym2 (V n))} {U : Finset (V n)} {g : Sym2 (V n)} :
    g ∈ reads M F U ↔ ∃ v ∈ U, g ∈ near M F v := by
  classical
  unfold reads; rw [mem_biUnion]

/-- Partners: at most one. -/
lemma card_partner_le {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (v : V n) :
    (univ.filter fun w => s(v, w) ∈ M).card ≤ 1 := by
  refine (card_le_card_of_injOn (fun w => s(v, w)) (fun w hw => ?_)
    fun _ _ _ _ h => Sym2.congr_right.1 h).trans (hM v)
  exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 (mem_coe.1 hw)).2, Sym2.mem_mk_left _ _⟩)

lemma card_near_le {M F : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (hF : ∀ v, deg F v ≤ 2)
    (v : V n) : (near M F v).card ≤ 4 := by
  classical
  set T := insert v (univ.filter fun w => s(v, w) ∈ M) with hT
  have h1 : near M F v ⊆ T.biUnion fun w => F.filter fun g => w ∈ g := fun g hg => by
    obtain ⟨hgF, w, hw, h⟩ := mem_near.1 hg
    refine mem_biUnion.2 ⟨w, ?_, mem_filter.2 ⟨hgF, hw⟩⟩
    rcases h with rfl | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, h⟩)
  have h2 : T.card ≤ 2 := (card_insert_le _ _).trans (by have := card_partner_le hM v; omega)
  calc _ ≤ _ := card_le_card h1
    _ ≤ T.card * 2 := card_biUnion_le_card_mul _ _ _ fun w _ => hF w
    _ ≤ _ := by omega

lemma card_reads_le {M F : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (hF : ∀ v, deg F v ≤ 2)
    {U : Finset (V n)} (hU : U.card ≤ 4) : (reads M F U).card ≤ 16 := by
  classical
  calc _ ≤ U.card * 4 := card_biUnion_le_card_mul _ _ _ fun v _ => card_near_le hM hF v
    _ ≤ _ := by omega

open Classical in
/-- An edge is read by at most four of a family of disjoint rows. -/
lemma card_rows_reading {M F : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {ρ : Type*}
    (J : Finset ρ) (U : ρ → Finset (V n)) (hU : ∀ r ∈ J, ∀ r' ∈ J, r ≠ r' → Disjoint (U r) (U r'))
    (g : Sym2 (V n)) : (J.filter fun r => g ∈ reads M F (U r)).card ≤ 4 := by
  induction g using Sym2.ind with
  | h a b =>
    -- positions that read `g`
    set T : Finset (V n) := (insert a (univ.filter fun w => s(a, w) ∈ M)) ∪
      insert b (univ.filter fun w => s(b, w) ∈ M) with hT
    have hTc : T.card ≤ 4 := by
      have h1 := card_partner_le hM a
      have h2 := card_partner_le hM b
      have h3 := card_insert_le a (univ.filter fun w => s(a, w) ∈ M)
      have h4 := card_insert_le b (univ.filter fun w => s(b, w) ∈ M)
      have h5 := card_union_le (insert a (univ.filter fun w => s(a, w) ∈ M))
        (insert b (univ.filter fun w => s(b, w) ∈ M))
      rw [hT]
      omega
    refine le_trans ?_ hTc
    have hex : ∀ r ∈ J.filter (fun r => s(a, b) ∈ reads M F (U r)), ∃ v ∈ T, v ∈ U r := fun r hr => by
      obtain ⟨v, hv, hg⟩ := mem_reads.1 (mem_filter.1 hr).2
      refine ⟨v, ?_, hv⟩
      obtain ⟨-, w, hw, h⟩ := mem_near.1 hg
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · refine mem_union_left _ (mem_insert.2 (h.imp Eq.symm fun h => mem_filter.2 ⟨mem_univ _, ?_⟩))
        rwa [Sym2.eq_swap]
      · refine mem_union_right _ (mem_insert.2 (h.imp Eq.symm fun h => mem_filter.2 ⟨mem_univ _, ?_⟩))
        rwa [Sym2.eq_swap]
    choose! f hfT hfU using hex
    refine card_le_card_of_injOn f (fun r hr => hfT r (mem_coe.1 hr)) fun r hr r' hr' h => ?_
    rw [mem_coe] at hr hr'
    by_contra hne
    exact Finset.disjoint_left.1 (hU r (mem_filter.1 hr).1 r' (mem_filter.1 hr').1 hne) (hfU r hr)
      (h ▸ hfU r' hr')

/-- If all the edges read by `U` are removed, `U` is marked. -/
lemma marked_of_reads {M F : Finset (Sym2 (V n))} {U : Finset (V n)} {ω : Sym2 (V n) → Bool}
    (h : ∀ g ∈ reads M F U, ω g = true) : U ⊆ marked M (kept F ω) := fun v hv => by
  classical
  have key : ∀ w, (w = v ∨ s(v, w) ∈ M) → deg (kept F ω) w = 0 := fun w hw => by
    rw [deg_eq_zero_iff]
    intro g hg hwg
    obtain ⟨hgF, hg0⟩ := mem_kept.1 hg
    have := h g (mem_reads.2 ⟨v, hv, mem_near.2 ⟨hgF, w, hwg, hw⟩⟩)
    rw [hg0] at this; exact absurd this (by simp)
  exact mem_filter.2 ⟨mem_univ _, key v (Or.inl rfl), fun w hw => key w (Or.inr hw)⟩

/-- An edge read by `v` has an end at distance at most one from `v`. -/
lemma near_dist {M F : Finset (Sym2 (V n))} (hM : IsMatchingOf (Q n) M) {v : V n} {g : Sym2 (V n)}
    (h : g ∈ near M F v) : ∃ w ∈ g, hammingDist v w ≤ 1 := by
  obtain ⟨-, w, hw, h⟩ := mem_near.1 h
  refine ⟨w, hw, ?_⟩
  rcases h with rfl | h
  · simp
  · exact le_of_eq (hM.1 _ h)

end Combined.Proofs.Mk
