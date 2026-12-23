module

public import RuskeySavage.Paths.Marks.Draw

@[expose] public section

/-!
# The marking proposition, families of tests

`local_family`: tests that read few edges close to a center. `rows_local`, `rows_global`: the marks. The
success of a row `U` is `U ⊆ marked M (kept F ω)`, that is, all the edges read by `U` are removed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} {q : ℝ} {h0 : 0 ≤ q} {h1 : q ≤ 1}

lemma marked_iff {M F : Finset (Sym2 (V n))} {U : Finset (V n)} {ω : Sym2 (V n) → Bool} :
    U ⊆ marked M (kept F ω) ↔ ∀ g ∈ reads M F U, ω g = true := by
  classical
  refine ⟨fun h g hg => ?_, marked_of_reads⟩
  obtain ⟨v, hv, hgv⟩ := mem_reads.1 hg
  obtain ⟨hgF, w, hw, hwv⟩ := mem_near.1 hgv
  obtain ⟨-, h1, h2⟩ := mem_filter.1 (h hv)
  have h3 : deg (kept F ω) w = 0 := by
    rcases hwv with rfl | hwv
    · exact h1
    · exact h2 w hwv
  by_contra h4
  exact deg_eq_zero_iff.1 h3 g (mem_kept.2 ⟨hgF, by simpa using h4⟩) hw

/-- A family of local tests. -/
lemma local_family {C : ℝ} {τ : Type} [Fintype τ] (bad : τ → (coin n q h0 h1).Outcome → Prop)
    (I : τ → Finset (Sym2 (V n))) (hdep : ∀ t, (coin n q h0 h1).DependsOn (bad t) (↑(I t) : Set (Sym2 (V n))))
    (hcard : ∀ t, ((I t).card : ℝ) ≤ (n : ℝ) ^ C)
    (hprob : ∀ t, (coin n q h0 h1).prob (bad t) ≤ Real.exp (-(Real.log n) ^ 2))
    (hmult : ∀ g, ∀ T : Finset τ, (∀ t ∈ T, g ∈ I t) → (T.card : ℝ) ≤ (n : ℝ) ^ C) :
    TestFamily C n (coin n q h0 h1) bad := by
  classical
  refine ⟨I, fun _ => True, fun _ => 0, hdep, fun t _ => ⟨hcard t, hprob t⟩, fun g => ?_, ?_,
    fun t ht => absurd trivial ht⟩
  · exact hmult g _ fun t ht => by
      simpa using ht
  · simp; positivity

/-- Multiplicity of the edges for tests with a center. -/
lemma mult_of_center {τ : Type} [Fintype τ] [DecidableEq τ] (I : τ → Finset (Sym2 (V n)))
    (ctr : τ → V n) (R k : ℕ) (hI : ∀ t, ∀ g ∈ I t, ∃ w ∈ g, hammingDist (ctr t) w ≤ R)
    (hk : ∀ x, (univ.filter fun t => ctr t = x).card ≤ k) (g : Sym2 (V n)) (T : Finset τ)
    (hT : ∀ t ∈ T, g ∈ I t) : T.card ≤ 2 * (n + 1) ^ R * k := by
  classical
  induction g using Sym2.ind with
  | h a b =>
    have h1 : T ⊆ (ball a R ∪ ball b R).biUnion fun x => univ.filter fun t => ctr t = x := by
      intro t ht
      obtain ⟨w, hw, hd⟩ := hI t _ (hT t ht)
      refine mem_biUnion.2 ⟨ctr t, ?_, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      rw [hammingDist_comm] at hd
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hd⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hd⟩)
    have h2 : (ball a R ∪ ball b R).card ≤ 2 * (n + 1) ^ R := by
      have h3 : (ball a R).card ≤ (n + 1) ^ R := RuskeySavage.card_ball_le a R
      have h4 : (ball b R).card ≤ (n + 1) ^ R := RuskeySavage.card_ball_le b R
      have h5 := card_union_le (ball a R) (ball b R)
      omega
    calc T.card ≤ _ := card_le_card h1
      _ ≤ (ball a R ∪ ball b R).card * k := card_biUnion_le_card_mul _ _ _ fun x _ => hk x
      _ ≤ _ := Nat.mul_le_mul_right _ h2

section Rows

variable {M F : Finset (Sym2 (V n))} (hM : IsMatchingOf (Q n) M) (hF : ∀ v, deg F v ≤ 2) {θ : ℝ}
  (hθ0 : 0 < θ) (hθ : θ ≤ q ^ 16) {ρ τ : Type} [Fintype τ] [DecidableEq ρ] (J : τ → Finset ρ)
  (U : τ → ρ → Finset (V n)) (hU4 : ∀ t, ∀ r ∈ J t, (U t r).card ≤ 4)
  (hUd : ∀ t, ∀ r ∈ J t, ∀ r' ∈ J t, r ≠ r' → Disjoint (U t r) (U t r'))

open Classical in
/-- Too few rows are marked. -/
def rowBad (M F : Finset (Sym2 (V n))) (θ : ℝ) (J : Finset ρ) (U : ρ → Finset (V n))
    (ω : Sym2 (V n) → Bool) : Prop :=
  ((J.filter fun r => U r ⊆ marked M (kept F ω)).card : ℝ) < J.card * θ / 2

/-- Edges read by all the rows. -/
noncomputable def rowRead (M F : Finset (Sym2 (V n))) (J : Finset ρ) (U : ρ → Finset (V n)) :
    Finset (Sym2 (V n)) := J.biUnion fun r => reads M F (U r)

lemma rowBad_dep (J : Finset ρ) (U : ρ → Finset (V n)) :
    (coin n q h0 h1).DependsOn (rowBad M F θ J U)
      (↑(rowRead M F J U) : Set (Sym2 (V n))) := fun ω η he => by
  classical
  have h2 : (J.filter fun r => U r ⊆ marked M (kept F ω)) =
      J.filter fun r => U r ⊆ marked M (kept F η) := filter_congr fun r hr => by
    rw [marked_iff, marked_iff]
    exact forall₂_congr fun g hg => by
      rw [he g (mem_coe.2 (mem_biUnion.2 ⟨r, hr, hg⟩))]
  unfold rowBad
  rw [h2]

include hM hF hθ0 hθ hU4 hUd

lemma rowBad_prob (t : τ) : (coin n q h0 h1).prob (rowBad M F θ (J t) (U t)) ≤
    2 * Real.exp (-((J t).card * θ ^ 2 / 128)) := by
  classical
  refine le_trans (le_of_eq ?_) (rows_prob h0 h1 (J t) (fun r => reads M F (U t r))
    (fun r hr => card_reads_le hM.2 hF (hU4 t r hr))
    (fun g => card_rows_reading hM.2 (J t) (U t) (hUd t) g) hθ0 hθ)
  congr 1
  funext ω
  unfold rowBad
  simp only [marked_iff]

omit hM hF hθ0 hθ hU4 hUd in
lemma rowBad_empty {J : Finset ρ} (hJ : J = ∅) (U : ρ → Finset (V n)) :
    (coin n q h0 h1).prob (rowBad M F θ J U) = 0 := by
  classical
  rw [FinProd.prob_eq_expect]
  have : ∀ ω : (coin n q h0 h1).Outcome, (if rowBad M F θ J U ω then (1 : ℝ) else 0) = 0 := fun ω =>
    if_neg fun h => by unfold rowBad at h; rw [hJ] at h; simp at h
  rw [FinProd.expect_congr _ this, FinProd.expect_const]

omit hθ0 hθ hUd in
lemma card_rowRead_le (t : τ) : (rowRead M F (J t) (U t)).card ≤ (J t).card * 16 :=
  card_biUnion_le_card_mul _ _ _ fun r hr => card_reads_le hM.2 hF (hU4 t r hr)

/-- **Local marks.** Each test has no row, or at least `n / 4` rows. -/
theorem rows_local {C : ℝ} [DecidableEq τ] (ctr : τ → V n) (R k : ℕ)
    (hctr : ∀ t, ∀ r ∈ J t, ∀ v ∈ U t r, hammingDist (ctr t) v ≤ R)
    (hk : ∀ x, (univ.filter fun t => ctr t = x).card ≤ k) (hJn : ∀ t, (J t).card ≤ n)
    (hJ : ∀ t, J t = ∅ ∨ n ≤ 4 * (J t).card) (hC1 : (n : ℝ) * 16 ≤ (n : ℝ) ^ C)
    (hC2 : ((2 * (n + 1) ^ (R + 1) * k : ℕ) : ℝ) ≤ (n : ℝ) ^ C)
    (hexp : 2 * Real.exp (-((n : ℝ) / 4 * θ ^ 2 / 128)) ≤ Real.exp (-(Real.log n) ^ 2)) :
    TestFamily C n (coin n q h0 h1) fun t => rowBad M F θ (J t) (U t) := by
  refine local_family _ (fun t => rowRead M F (J t) (U t)) (fun t => rowBad_dep (J t) (U t))
    (fun t => ?_) (fun t => ?_) fun g T hT => ?_
  · refine le_trans ?_ hC1
    have h3 := (card_rowRead_le hM hF J U hU4 t).trans (Nat.mul_le_mul_right 16 (hJn t))
    exact_mod_cast h3
  · rcases hJ t with h3 | h3
    · rw [rowBad_empty h3]; positivity
    · refine (rowBad_prob hM hF hθ0 hθ J U hU4 hUd t).trans (le_trans ?_ hexp)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) two_pos.le
      have h4 : (n : ℝ) / 4 ≤ (J t).card := by
        rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n ≤ (J t).card * 4)
      gcongr
  · refine le_trans ?_ hC2
    exact_mod_cast mult_of_center (fun t => rowRead M F (J t) (U t)) ctr (R + 1) k (fun t g hg => by
      obtain ⟨r, hr, hg⟩ := mem_biUnion.1 hg
      obtain ⟨v, hv, hg⟩ := mem_reads.1 hg
      obtain ⟨w, hw, hd⟩ := near_dist hM hg
      exact ⟨w, hw, (hammingDist_triangle _ v _).trans (add_le_add (hctr t r hr v hv) hd)⟩) hk g T hT

/-- **Global marks.** Each test has no row, or at least `Mt / 100` rows. -/
theorem rows_global {C : ℝ} (Mt : τ → ℝ) (hMt : ∀ t, (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ Mt t)
    (hJ : ∀ t, J t = ∅ ∨ Mt t ≤ 100 * (J t).card) (hJM : ∀ t, ((J t).card : ℝ) ≤ Mt t * n)
    (hn1 : 1 ≤ n) (hC0 : 0 ≤ C) (hC1 : (n : ℝ) * 16 ≤ (n : ℝ) ^ C)
    (hτ : (Fintype.card τ : ℝ) ≤ (n : ℝ) ^ C)
    (hexp : ∀ x : ℝ, (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ x →
      2 * Real.exp (-(x / 100 * θ ^ 2 / 128)) ≤ Real.exp (-x * (n : ℝ) ^ (-C))) :
    TestFamily C n (coin n q h0 h1) fun t => rowBad M F θ (J t) (U t) := by
  classical
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨fun t => rowRead M F (J t) (U t), fun _ => False, Mt, fun t => rowBad_dep (J t) (U t),
    fun t h => absurd h id, fun g => ?_, ?_, fun t _ => ⟨?_, ?_, ?_⟩⟩
  · simp; positivity
  · refine le_trans ?_ hτ
    exact_mod_cast card_le_univ _
  · refine le_trans ?_ (hMt t)
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith))
  · have h3 : ((rowRead M F (J t) (U t)).card : ℝ) ≤ (J t).card * 16 := by
      exact_mod_cast card_rowRead_le hM hF J U hU4 t
    have h4 : 0 ≤ Mt t := (by positivity : (0 : ℝ) ≤ 2 ^ (freeExp * (n : ℝ))).trans (hMt t)
    calc _ ≤ ((J t).card : ℝ) * 16 := h3
      _ ≤ Mt t * n * 16 := mul_le_mul_of_nonneg_right (hJM t) (by norm_num)
      _ = Mt t * (n * 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC1 h4
  · rcases hJ t with h3 | h3
    · rw [rowBad_empty h3]; positivity
    · refine (rowBad_prob hM hF hθ0 hθ J U hU4 hUd t).trans (le_trans ?_ (hexp _ (hMt t)))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) two_pos.le
      have h4 : Mt t / 100 ≤ (J t).card := by linarith
      gcongr

end Rows

end Combined.Proofs.Mk
