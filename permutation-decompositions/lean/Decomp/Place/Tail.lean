module

public import Decomp.Place.Flip

@[expose] public section

/-!
# The deviation of weighted sums of labels
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place.Sys

open Finset Function ArcMarginals

noncomputable section

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
  {X : Sys V E C} {b Δ : ℕ} {δ ε : ℝ} {h : X.Good b Δ δ ε}

/-- The event that there are few proposals near the places of `S`. -/
def Calm {ι' : Type} (S : Finset ι') (vx : ι' → V) (g : ℝ) (ω : (X.space h).Outcome) : Prop :=
  ∀ z ∈ S, (#(props ω (vx z)) : ℝ) ≤ g ∧ ∀ e ∈ X.cand (vx z), ∀ u ∈ X.verts e, (#(props ω u) : ℝ) ≤ g

lemma calm_fail (h : X.Good b Δ δ ε) {ι' : Type} [DecidableEq ι'] (S : Finset ι') (vx : ι' → V) (g : ℝ) :
    (X.space h).prob (fun ω => ¬ Calm S vx g ω) ≤ #S * (1 + Δ * b) * Real.exp (1 - g) := by
  classical
  set Z : Finset V := S.biUnion fun z => insert (vx z) ((X.cand (vx z)).biUnion X.verts) with hZ
  refine ((X.space h).prob_mono (B := fun ω => ∃ v ∈ Z, ¬ (#(props ω v) : ℝ) ≤ g) fun ω c => ?_).trans ?_
  · by_contra a
    push Not at a
    refine c fun z hz => ⟨a _ (mem_biUnion.2 ⟨z, hz, mem_insert_self _ _⟩), fun e he u hu => ?_⟩
    exact a _ (mem_biUnion.2 ⟨z, hz, mem_insert_of_mem (mem_biUnion.2 ⟨e, he, hu⟩)⟩)
  · refine (ProbTools.prob_exists_le _ Z _).trans ((sum_le_sum fun v _ => props_tail h v g).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : #Z ≤ #S * (1 + Δ * b) := card_biUnion_le_card_mul _ _ _ fun z _ => (card_insert_le _ _).trans (by
      have := (card_biUnion_le_card_mul (X.cand (vx z)) X.verts b fun e _ => h.card e).trans (Nat.mul_le_mul_right b (h.deg (vx z)))
      omega)
    exact_mod_cast this

open Classical in
lemma change_places (h : X.Good b Δ δ ε) {ι' : Type} [DecidableEq ι'] (S : Finset ι') (vx : ι' → V) (Uz : ι' → Finset C)
    (two : ∀ v, #(S.filter fun z => vx z = v) ≤ 2) (ω : (X.space h).Outcome) (i) (s) :
    (#{z ∈ S | ¬ (lab ω (vx z) ∈ Uz z ↔ lab (update ω i s) (vx z) ∈ Uz z)} : ℝ) ≤ 2 * (b + 2 * b ^ 2 + 1) := by
  have sub : (S.filter fun z => ¬ (lab ω (vx z) ∈ Uz z ↔ lab (update ω i s) (vx z) ∈ Uz z)) ⊆
      (univ.filter fun v => lab (update ω i s) v ≠ lab ω v).biUnion fun v => S.filter fun z => vx z = v := by
    intro z hz
    obtain ⟨z1, z2⟩ := mem_filter.1 hz
    refine mem_biUnion.2 ⟨vx z, mem_filter.2 ⟨mem_univ _, fun c => z2 ?_⟩, mem_filter.2 ⟨z1, rfl⟩⟩
    rw [c]
  have h0 : #(univ.filter fun v => lab (update ω i s) v ≠ lab ω v) ≤ b + 2 * b ^ 2 + 1 := by
    refine le_trans (le_of_eq ?_) (change_card h ω i s)
    congr!
  have h1 := (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 2 fun v _ => two v).trans (Nat.mul_le_mul_right 2 h0))
  have h2 : (#{z ∈ S | ¬ (lab ω (vx z) ∈ Uz z ↔ lab (update ω i s) (vx z) ∈ Uz z)} : ℝ) ≤ ((b + 2 * b ^ 2 + 1) * 2 : ℕ) := Nat.cast_le.2 h1
  exact h2.trans (le_of_eq (by push_cast; ring))

lemma wsum_mark {ι' : Type} [DecidableEq ι'] (S : Finset ι') (w : ι' → ℝ) (vx : ι' → V) (Uz : ι' → Finset C) (ω : (X.space h).Outcome) :
    ∑ z ∈ S, w z * mark (Uz z) (vx z) ω = Prob.wsum S w (fun z ω => lab ω (vx z) ∈ Uz z) ω :=
  sum_congr rfl fun z _ => by unfold mark; by_cases c : lab ω (vx z) ∈ Uz z <;> simp [c]

/-- **Deviation.** `z ∈ S` are places over the vertices `vx z`, at most two over each vertex. -/
theorem mark_tail (h : X.Good b Δ δ ε) {ι' : Type} [DecidableEq ι'] (S : Finset ι') (w : ι' → ℝ) (vx : ι' → V) (Uz : ι' → Finset C)
    (two : ∀ v, #(S.filter fun z => vx z = v) ≤ 2) {g σ t : ℝ} (k : ℕ) (g0 : 0 ≤ g) (hσ : 0 < σ) (ht : 0 < t) (hw : ∑ z ∈ S, w z ^ 2 ≤ σ)
    (hG : #S * (1 + Δ * b) * Real.exp (1 - g) * max 1 ((#S : ℝ) * ((Δ + Δ * (b * Δ) + 1 : ℕ) : ℝ)) ^ 2 ^ k ≤ 1) :
    (X.space h).prob (fun ω => t < |∑ z ∈ S, w z * mark (Uz z) (vx z) ω - (X.space h).expect fun ω => ∑ z ∈ S, w z * mark (Uz z) (vx z) ω|)
      ≤ (8 * (2 ^ k) ^ 2 * (2 * (b + 2 * b ^ 2 + 1) * ((1 + g) * (1 + b * g) + 1) * σ) / t ^ 2) ^ 2 ^ k := by
  simp only [wsum_mark]
  refine Prob.tail_of_moment _ ht k ?_
  refine Prob.moment_indicators S w (fun z ω => lab ω (vx z) ∈ Uz z) (Calm S vx g) (s := ((Δ + Δ * (b * Δ) + 1 : ℕ) : ℝ)) k
    (fun ω _ i s => le_trans (le_of_eq (by congr!)) (change_places h S vx Uz two ω i s)) (fun ω hω z hz => flips_mark h (Uz z) (vx z) ω g0 (hω z hz).1 (hω z hz).2) (fun ω z _ => ?_)
    ?_ ?_ (Nat.cast_nonneg _) hσ hw ((mul_le_mul_of_nonneg_right (calm_fail h S vx g) (by positivity)).trans hG)
  · refine (Prob.flips_le_card (T := rd h (vx z)) (fun ω η H => ?_) ω).trans (Nat.cast_le.2 (rd_card h (vx z)))
    exact congrArg (· ∈ Uz z) (lab_dep (vx z) ω η H)
  · nlinarith [sq_nonneg (b : ℝ), Nat.cast_nonneg (α := ℝ) b]
  · have : 0 ≤ (1 + g) * (1 + b * g) := by positivity
    linarith

end

end Decomp.Place.Sys
