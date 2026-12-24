module

public import Gray.SizedMatchings

/-!
# Log-concavity of the numbers of weighted matchings
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

def ConcaveCoeffs (A : ℕ → ℝ) : Prop := ∀ i, A i * A (i+2) ≤ A (i+1)^2

structure DeletionBounds (A B : ℕ → ℝ) : Prop where
  lower : ∀ i, A i * B (i+1) ≤ A (i+1) * B i
  upper : ∀ i, A (i+2) * B i ≤ A (i+1) * B (i+1)

lemma DeletionBounds.concave_at {A B : ℕ → ℝ} (h : DeletionBounds A B)
    (ha : ∀ k, 0 ≤ A k) {i : ℕ} (hb : 0 < B i) :
    A i * A (i+2) ≤ A (i+1)^2 := by
  apply (mul_le_mul_iff_left₀ hb).mp
  calc
    _ = A i * (A (i+2) * B i) := mul_assoc _ _ _
    _ ≤ A i * (A (i+1) * B (i+1)) := mul_le_mul_of_nonneg_left (h.upper i) (ha _)
    _ = A (i+1) * (A i * B (i+1)) := mul_left_comm _ _ _
    _ ≤ A (i+1) * (A (i+1) * B i) := mul_le_mul_of_nonneg_left (h.lower i) (ha _)
    _ = _ := by rw [← mul_assoc,sq]

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {S : Finset α} {x : α} {w : Sym2 α → ℝ}

lemma deletion_step (hw : ∀ e, 0 ≤ w e) (hx : x ∈ S)
    (hc : ConcaveCoeffs (coeffOn G w (S.erase x)))
    (hb : ∀ y ∈ S.erase x, DeletionBounds (coeffOn G w (S.erase x))
      (coeffOn G w ((S.erase x).erase y))) :
    DeletionBounds (coeffOn G w S) (coeffOn G w (S.erase x)) := by
  have hn (y : α) (hy : y ∈ insideNeighbors G S x) : y ∈ S.erase x := by
    obtain ⟨hy,hxy⟩ := mem_insideNeighbors.mp hy
    exact mem_erase.mpr ⟨hxy.ne.symm,hy⟩
  constructor
  · intro i
    cases i with
    | zero =>
      simp only [coeffOn,coef_zero,one_mul,mul_one]
      exact coef_mono hw (induced_le G (erase_subset _ _)) _
    | succ i =>
      rw [coeffOn_succ G w hx i,coeffOn_succ G w hx (i+1),add_mul,add_mul,sum_mul,sum_mul]
      refine add_le_add (mul_comm _ _).le (sum_le_sum fun y hy => ?_)
      rw [mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw _)
      rw [mul_comm,mul_comm (coeffOn G w ((S.erase x).erase y) (i+1))]
      exact (hb y (hn y hy)).upper i
  · intro i
    rw [coeffOn_succ G w hx (i+1),coeffOn_succ G w hx i,add_mul,add_mul,sum_mul,sum_mul]
    refine add_le_add ?_ (sum_le_sum fun y hy => ?_)
    · rw [mul_comm,← sq]
      exact hc i
    · rw [mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw _)
      rw [mul_comm,mul_comm (coeffOn G w ((S.erase x).erase y) i)]
      exact (hb y (hn y hy)).lower i

lemma coef_pos_erase (hw : ∀ e, 0 ≤ w e) (hx : x ∈ S) {k : ℕ}
    (hp : 0 < coeffOn G w S (k+1)) : 0 < coeffOn G w (S.erase x) k := by
  by_contra! h
  have hh : coeffOn G w (S.erase x) (k+1) ≤ 0 := by
    by_contra! h'
    exact h.not_gt (coef_pos_down hw h' (Nat.le_succ k))
  apply hp.not_ge
  rw [coeffOn_succ G w hx]
  refine add_nonpos hh (sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (hw _) ?_)
  exact (coef_mono hw (induced_le G (erase_subset _ _)) k).trans h

lemma matching_bound_on {M : Finset (Sym2 α)} (hm : M ∈ matchings (restrictTo G S)) :
    2 * M.card ≤ S.card := by
  obtain ⟨he,hd⟩ := mem_matchings.mp hm
  have hl : RuskeySavage.IsLoopless M := fun _ h =>
    (restrictTo G S).not_isDiag_of_mem_edgeSet (he _ h)
  have hz := (restrict_support (mem_edgeFamily.mpr fun _ h =>
    edgeSet_mono (restrict_sub _ _) (he _ h))).mp (mem_edgeFamily.mpr he)
  rw [← RuskeySavage.WP3.sum_deg hl]
  calc
    _ ≤ ∑ v, target S v := by
      refine sum_le_sum fun v _ => ?_
      unfold target
      split
      · exact hd v
      next h => exact (hz _ h).le
    _ = _ := by simp [target]

omit [DecidableEq α] in
lemma restrict_univ (G : SimpleGraph α) : restrictTo G univ = G := by
  ext x y
  change G.Adj x y ∧ x ∈ (univ : Finset α) ∧ y ∈ (univ : Finset α) ↔ _
  simp

lemma matching_bound {M : Finset (Sym2 α)} (hm : M ∈ matchings G) :
    2 * M.card ≤ Fintype.card α := by
  rw [← restrict_univ G] at hm
  exact (matching_bound_on hm).trans_eq card_univ

theorem deletion_bounds (G : SimpleGraph α) (hw : ∀ e, 0 ≤ w e) (S : Finset α) :
    ConcaveCoeffs (coeffOn G w S) ∧
      ∀ x ∈ S, DeletionBounds (coeffOn G w S) (coeffOn G w (S.erase x)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hb (x : α) (hx : x ∈ S) :=
      deletion_step hw hx (ih _ (erase_ssubset hx)).1 (ih _ (erase_ssubset hx)).2
    refine ⟨fun i => ?_,hb⟩
    by_cases h : 0 < coeffOn G w S (i+2)
    · have hp := coef_pos_down hw h (show i + 1 ≤ i + 2 by omega)
      obtain ⟨M,hm,_⟩ := (coef_pos_iff hw).mp hp
      have hh := matching_bound_on (mem_filter.mp hm).1
      rw [(mem_sized.mp hm).2] at hh
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact (hb x hx).concave_at (coef_nonneg hw _) (coef_pos_erase hw hx hp)
    · exact (mul_nonpos_of_nonneg_of_nonpos (coef_nonneg hw _ _)
        (not_lt.mp h)).trans (sq_nonneg _)

theorem matching_log_concave (G : SimpleGraph α) (hw : ∀ e, 0 ≤ w e) :
    ConcaveCoeffs (coef G w) := by
  simpa only [coeffOn,restrict_univ] using (deletion_bounds G hw univ).1

theorem count_log_concave (G : SimpleGraph α) (k : ℕ) :
    (sized G k).card * (sized G (k+2)).card ≤ (sized G (k+1)).card^2 := by
  have h := matching_log_concave G (fun _ => zero_le_one) k
  simp only [coef_one] at h
  exact_mod_cast h

end Gray3.DegreeModel
