module

public import RuskeySavage.Tools.Walk

@[expose] public section

/-!
# Loss of energy

`Y'` is what remains of `Y` after deleting the vertices of `S` and some edges. The statement allows any
`0 ≤ Y' ≤ Y` that vanishes on the edges touching `S`, and vertices of degree zero.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {α : Type*} [Fintype α] [DecidableEq α] {E : Finset (Sym2 α)} {Y Y' : Sym2 α → ℝ}

/-- `h_v`: fraction of the degree lost at a remaining vertex, and `0` on `S`. -/
noncomputable def lossFrac (Y Y' : Sym2 α → ℝ) (S : Finset α) (v : α) : ℝ :=
  if v ∈ S then 0 else (wdeg Y v - wdeg Y' v) / wdeg Y v

lemma wdeg_mono (h : ∀ e, Y' e ≤ Y e) (v : α) : wdeg Y' v ≤ wdeg Y v :=
  sum_le_sum fun _ _ => h _

lemma wdeg_sub (Y Y' : Sym2 α → ℝ) (v : α) :
    wdeg (fun e => Y e - Y' e) v = wdeg Y v - wdeg Y' v := by
  unfold wdeg; rw [sum_sub_distrib]

lemma lossFrac_nonneg (hY : IsWeight E Y) (hle : ∀ e, Y' e ≤ Y e) (S : Finset α) (v : α) :
    0 ≤ lossFrac Y Y' S v := by
  unfold lossFrac
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sub_nonneg.2 (wdeg_mono hle v)) (hY.wdeg_nonneg v)

lemma wdeg_mul_lossFrac (_hY : IsWeight E Y) (h0 : ∀ e, 0 ≤ Y' e) (hle : ∀ e, Y' e ≤ Y e)
    {S : Finset α} {v : α} (hv : v ∉ S) :
    wdeg Y v * lossFrac Y Y' S v = wdeg Y v - wdeg Y' v := by
  unfold lossFrac
  rw [if_neg hv]
  by_cases h : wdeg Y v = 0
  · have h1 : 0 ≤ wdeg Y' v := sum_nonneg fun _ _ => h0 _
    have h2 := wdeg_mono hle v
    rw [h] at h2 ⊢
    linarith
  · exact mul_div_cancel₀ _ h

/-- **The lemma on the loss of energy**: with `H ≥ h` and `H' ≥ P^j h`,
`λ(Y') ≥ (1 - 8 j² H - 4 H' / λ(Y)) λ(Y)`. -/
theorem energy_loss (hY : IsWeight E Y) (h0 : ∀ e, 0 ≤ Y' e) (hle : ∀ e, Y' e ≤ Y e) (S : Finset α)
    (hS : ∀ e, (∃ v ∈ e, v ∈ S) → Y' e = 0) {l : ℝ} (hl : 0 < l) (hg : HasGap Y l) (j : ℕ)
    {H H' : ℝ} (hH : ∀ v, lossFrac Y Y' S v ≤ H)
    (hH' : ∀ v, iterP (walkOf Y) j (lossFrac Y Y' S) v ≤ H') :
    HasGap Y' ((1 - 8 * (j : ℝ) ^ 2 * H - 4 / l * H') * l) := by
  intro f
  rcases isEmpty_or_nonempty α with hα | ⟨⟨v₀⟩⟩
  · exact ⟨0, by simp [energy]⟩
  set r := wdeg Y with hr
  set h := lossFrac Y Y' S with hh
  have hh0 : ∀ v, 0 ≤ h v := lossFrac_nonneg hY hle S
  have hH0 : 0 ≤ H := (hh0 v₀).trans (hH v₀)
  have hH'0 : 0 ≤ H' := (iterP_nonneg (walkOf_nonneg hY) hh0 j v₀).trans (hH' v₀)
  have hr0 : ∀ v, 0 ≤ r v := hY.wdeg_nonneg
  -- center `f` on the remaining vertices and extend it by zero
  set a := (∑ v ∈ univ \ S, r v * f v) / ∑ v ∈ univ \ S, r v with ha
  set φ : α → ℝ := fun v => if v ∈ S then 0 else f v - a with hφ
  have hsplit : ∀ F : α → ℝ, (∀ v ∈ S, F v = 0) → ∑ v, F v = ∑ v ∈ univ \ S, F v := fun F hF =>
    (sum_subset (sdiff_subset) fun v _ hv => hF v (by simpa using hv)).symm
  have hcent : ∑ v, r v * φ v = 0 := by
    rw [hsplit _ fun v hv => by simp only [hφ, if_pos hv, mul_zero]]
    have h1 : ∀ v ∈ univ \ S, r v * φ v = r v * f v - r v * a := fun v hv => by
      simp only [hφ, if_neg (mem_sdiff.1 hv).2]; ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← sum_mul]
    by_cases hz : ∑ v ∈ univ \ S, r v = 0
    · have hz' : ∀ v ∈ univ \ S, r v = 0 := (sum_eq_zero_iff_of_nonneg fun v _ => hr0 v).1 hz
      rw [hz, zero_mul, sub_zero]
      exact sum_eq_zero fun v hv => by rw [hz' v hv, zero_mul]
    · rw [ha, mul_div_cancel₀ _ hz, sub_self]
  set F := ∑ v, r v * φ v ^ 2 with hF
  have hF0 : 0 ≤ F := sum_nonneg fun v _ => mul_nonneg (hr0 v) (sq_nonneg _)
  have hgap : l * F ≤ energy Y φ := gap_centered hY hl.le hg hcent
  -- the energy lost is at most `2 ∑ r h φ²`
  have hloss : energy Y φ - energy Y' φ ≤ 2 * ∑ v, r v * (h v * φ v ^ 2) := by
    have h1 := two_mul_energy Y φ
    have h2 := two_mul_energy Y' φ
    have h3 : ∑ u, ∑ v, (Y s(u, v) - Y' s(u, v)) * (φ u - φ v) ^ 2 ≤
        ∑ u, ∑ v, ((Y s(u, v) - Y' s(u, v)) * φ u ^ 2 * 2 +
          (Y s(u, v) - Y' s(u, v)) * φ v ^ 2 * 2) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => by
        have := mul_nonneg (sub_nonneg.2 (hle s(u, v))) (sq_nonneg (φ u + φ v))
        nlinarith
    have h4 := sum_sum_sq (fun e => Y e - Y' e) φ
    have h5 : ∑ u, ∑ v, (Y s(u, v) - Y' s(u, v)) * (φ u - φ v) ^ 2 =
        2 * energy Y φ - 2 * energy Y' φ := by
      rw [← h1, ← h2, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by ring
    have h6 : ∑ u, ∑ v, ((Y s(u, v) - Y' s(u, v)) * φ u ^ 2 * 2 +
        (Y s(u, v) - Y' s(u, v)) * φ v ^ 2 * 2) = 4 * ∑ u, r u * (h u * φ u ^ 2) := by
      simp only [sum_add_distrib, ← sum_mul]
      have h7 : ∑ u, (r u - wdeg Y' u) * φ u ^ 2 = ∑ u, r u * (h u * φ u ^ 2) := by
        refine sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ S
        · simp [hφ, hu]
        · rw [← mul_assoc, wdeg_mul_lossFrac hY h0 hle hu]
      have h8 := h4.1
      have h9 := h4.2
      simp only [wdeg_sub] at h8 h9
      rw [h7] at h8 h9
      simp only [← sum_mul] at h8
      rw [h8, h9]; ring
    rw [h5, h6] at h3
    linarith
  -- `∑ r h φ² ≤ 4 j² H E + 2 H' ‖φ‖²`
  have hmain : ∑ v, r v * (h v * φ v ^ 2) ≤ 4 * (j : ℝ) ^ 2 * H * energy Y φ + 2 * H' * F := by
    set ψ := iterP (walkOf Y) j φ with hψ
    have h1 : ∀ v, r v * (h v * φ v ^ 2) ≤
        2 * H * (r v * (φ v - ψ v) ^ 2) + 2 * (r v * (h v * ψ v ^ 2)) := fun v => by
      have e1 : φ v ^ 2 ≤ 2 * (φ v - ψ v) ^ 2 + 2 * ψ v ^ 2 := by
        nlinarith [sq_nonneg (φ v - 2 * ψ v)]
      have e2 : r v * (h v * φ v ^ 2) ≤ r v * (h v * (2 * (φ v - ψ v) ^ 2 + 2 * ψ v ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 (hh0 v)) (hr0 v)
      have e3 : r v * (h v * (φ v - ψ v) ^ 2) ≤ r v * (H * (φ v - ψ v) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hH v) (sq_nonneg _)) (hr0 v)
      nlinarith
    have h2 : ∑ v, r v * (h v * ψ v ^ 2) ≤ H' * F := by
      calc ∑ v, r v * (h v * ψ v ^ 2)
          ≤ ∑ v, r v * (h v * iterP (walkOf Y) j (fun w => φ w ^ 2) v) := sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (iterP_sq_le (walkOf_nonneg hY) (sum_walkOf_le hY) φ j v) (hh0 v)) (hr0 v)
        _ = ∑ v, r v * (iterP (walkOf Y) j h v * φ v ^ 2) := iterP_symm hY j h _
        _ ≤ ∑ v, r v * (H' * φ v ^ 2) := sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hH' v) (sq_nonneg _)) (hr0 v)
        _ = H' * F := by rw [hF, mul_sum]; exact sum_congr rfl fun v _ => by ring
    have h3 := norm_sub_iterP_le hY φ j
    calc ∑ v, r v * (h v * φ v ^ 2)
        ≤ ∑ v, (2 * H * (r v * (φ v - ψ v) ^ 2) + 2 * (r v * (h v * ψ v ^ 2))) :=
          sum_le_sum fun v _ => h1 v
      _ = 2 * H * ∑ v, r v * (φ v - ψ v) ^ 2 + 2 * ∑ v, r v * (h v * ψ v ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 2 * H * (2 * (j : ℝ) ^ 2 * energy Y φ) + 2 * (H' * F) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) (by linarith)
      _ = _ := by ring
  -- back to `f`
  have hE' : energy Y' φ = energy Y' f := by
    unfold energy
    refine sum_congr rfl fun e _ => ?_
    by_cases he : ∃ v ∈ e, v ∈ S
    · rw [hS e he, zero_mul, zero_mul]
    · congr 1
      induction e using Sym2.ind with
      | h u v =>
        have hu : u ∉ S := fun h => he ⟨u, Sym2.mem_mk_left _ _, h⟩
        have hv : v ∉ S := fun h => he ⟨v, Sym2.mem_mk_right _ _, h⟩
        simp only [sqDiff_mk, hφ, if_neg hu, if_neg hv]; ring
  have hvar : ∑ v, wdeg Y' v * (f v - a) ^ 2 ≤ F := by
    refine sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ S
    · have : wdeg Y' v = 0 := sum_eq_zero fun u _ => hS _ ⟨v, Sym2.mem_mk_left _ _, hv⟩
      rw [this, zero_mul]; exact mul_nonneg (hr0 v) (sq_nonneg _)
    · simp only [hφ, if_neg hv]
      exact mul_le_mul_of_nonneg_right (wdeg_mono hle v) (sq_nonneg _)
  have hvar0 : 0 ≤ ∑ v, wdeg Y' v * (f v - a) ^ 2 :=
    sum_nonneg fun v _ => mul_nonneg (sum_nonneg fun _ _ => h0 _) (sq_nonneg _)
  refine ⟨a, ?_⟩
  set c := 1 - 8 * (j : ℝ) ^ 2 * H - 4 / l * H' with hc
  have hE'0 : 0 ≤ energy Y' f :=
    sum_nonneg fun e _ => mul_nonneg (h0 e) (sqDiff_nonneg f e)
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc0 hl.le) hvar0).trans hE'0
  · have h1 : H' * F ≤ H' / l * energy Y φ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_assoc, mul_comm F l]
      exact mul_le_mul_of_nonneg_left hgap hH'0
    have h2 : c * energy Y φ ≤ energy Y' f := by
      rw [← hE']
      have e1 : c * energy Y φ = energy Y φ - 8 * (j : ℝ) ^ 2 * H * energy Y φ -
          4 * (H' / l * energy Y φ) := by rw [hc]; ring
      rw [e1]; linarith
    calc c * l * ∑ v, wdeg Y' v * (f v - a) ^ 2 ≤ c * l * F :=
          mul_le_mul_of_nonneg_left hvar (mul_nonneg hc0.le hl.le)
      _ = c * (l * F) := by ring
      _ ≤ c * energy Y φ := mul_le_mul_of_nonneg_left hgap hc0.le
      _ ≤ _ := h2

end Combined.Proofs
