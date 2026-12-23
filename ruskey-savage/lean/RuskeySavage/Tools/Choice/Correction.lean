module

public import RuskeySavage.Tools.Diffusion
public import RuskeySavage.Tools.RegionPoincare
public import RuskeySavage.Statements.Tools

@[expose] public section

/-!
# The balance lemma and the last correction of the choice theorem

Vertices carry a class `lab v : G × Bool` (a graph and a region of this graph).
* `cross_correction`: the balance lemma. On the crossing edges of each graph, a variation proportional to the
  weight moves the balance of the region `false` to zero.
* `final_correction`: a defect `ρ` that is small, balanced on every graph, and whose balance on the region
  `false` is small compared with the mass of the crossing edges, is corrected exactly at a small relative
  cost.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {α G : Type} [Fintype α] [DecidableEq α] [Fintype G] [DecidableEq G]

/-- A symmetric function on edges joining opposite signs has no balance inside a set. -/
lemma sum_signed_inner {E : Finset (Sym2 α)} {H : Sym2 α → ℝ} (hH : ∀ e ∉ E, H e = 0) {σ : α → ℝ}
    (hσ : ∀ u v, s(u, v) ∈ E → σ u = -σ v) (U : Finset α) :
    ∑ v ∈ U, σ v * ∑ u ∈ U, H s(v, u) = 0 := by
  have h1 : ∑ v ∈ U, σ v * ∑ u ∈ U, H s(v, u) = ∑ v ∈ U, ∑ u ∈ U, σ v * H s(v, u) :=
    sum_congr rfl fun v _ => mul_sum _ _ _
  have h2 : ∑ v ∈ U, ∑ u ∈ U, σ v * H s(v, u) = -∑ v ∈ U, ∑ u ∈ U, σ v * H s(v, u) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : s(v, u) ∈ E
    · rw [hσ v u h, Sym2.eq_swap (a := v)]; ring
    · rw [hH _ h, hH s(u, v) (by rwa [Sym2.eq_swap])]; ring
  rw [h1]; linarith

section Cross

variable {E : Finset (Sym2 α)} {Z : Sym2 α → ℝ} (hZ : IsWeight E Z) {σ : α → ℝ}
  (hσ1 : ∀ v, σ v = 1 ∨ σ v = -1) (hσ : ∀ u v, s(u, v) ∈ E → σ u = -σ v) {lab : α → G × Bool}
  (hlab : ∀ u v, s(u, v) ∈ E → (lab u).1 = (lab v).1)

/-- Weight of the crossing edges of the graph `γ`, read from the side `false`. -/
noncomputable def crossMass (Z : Sym2 α → ℝ) (lab : α → G × Bool) (γ : G) : ℝ :=
  ∑ v ∈ univ.filter (fun v => lab v = (γ, false)), ∑ u ∈ univ.filter (fun u => lab u = (γ, true)),
    Z s(v, u)

/-- Weight of the crossing edges at `v`. -/
noncomputable def crossDeg (Z : Sym2 α → ℝ) (lab : α → G × Bool) (v : α) : ℝ :=
  ∑ u ∈ univ.filter (fun u => lab u ≠ lab v), Z s(v, u)

include hZ hσ1 hσ hlab

/-- **The balance lemma.** `β γ` is the balance to be produced on the region `false` of `γ`. -/
theorem cross_correction (β θ : G → ℝ) (hθ : ∀ γ, θ γ * crossMass Z lab γ = β γ) {κ : ℝ}
    (hκ : ∀ γ, |θ γ| ≤ κ) :
    ∃ L : Sym2 α → ℝ, (∀ e, |L e| ≤ κ * Z e) ∧
      (∀ v, |∑ u, L s(v, u)| ≤ κ * crossDeg Z lab v) ∧
      ∀ γ, ∑ v ∈ univ.filter (fun v => lab v = (γ, false)), σ v * ∑ u, L s(v, u) = β γ ∧
        ∑ v ∈ univ.filter (fun v => lab v = (γ, true)), σ v * ∑ u, L s(v, u) = -β γ := by
  -- `τ` takes the same value at both ends of a crossing edge
  set τ : α → ℝ := fun v => σ v * θ (lab v).1 * (if (lab v).2 = true then -1 else 1) with hτ
  have hsabs : ∀ v, |σ v| = 1 := fun v => by rcases hσ1 v with h | h <;> rw [h] <;> norm_num
  have hs2 : ∀ v, σ v * σ v = 1 := fun v => by rcases hσ1 v with h | h <;> rw [h] <;> norm_num
  have hτabs : ∀ v, |τ v| ≤ κ := fun v => by
    simp only [hτ]
    rw [abs_mul, abs_mul, hsabs, one_mul]
    have : |(if (lab v).2 = true then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [this, mul_one]; exact hκ _
  have hτeq : ∀ u v, s(u, v) ∈ E → lab u ≠ lab v → τ u = τ v := fun u v he hne => by
    have h1 := hlab u v he
    have h2 : (lab u).2 ≠ (lab v).2 := fun h => hne (Prod.ext h1 h)
    simp only [hτ]
    rw [h1, hσ u v he]
    cases hu : (lab u).2 <;> cases hv : (lab v).2 <;> simp [hu, hv] at h2 ⊢
  let L : Sym2 α → ℝ := fun e => Z e * Sym2.lift
    ⟨fun u v => if lab u ≠ lab v then (τ u + τ v) / 2 else 0, fun u v => by
      beta_reduce
      by_cases h : lab u = lab v
      · rw [if_neg (not_not.2 h), if_neg (not_not.2 h.symm)]
      · rw [if_pos h, if_pos (Ne.symm h), add_comm]⟩ e
  have hLmk : ∀ u v, L s(u, v) = Z s(u, v) * if lab u ≠ lab v then (τ u + τ v) / 2 else 0 :=
    fun u v => rfl
  have hLv : ∀ v u, L s(v, u) = if lab u ≠ lab v then τ v * Z s(v, u) else 0 := fun v u => by
    rw [hLmk]
    by_cases hne : lab u ≠ lab v
    · rw [if_pos hne, if_pos hne.symm]
      by_cases he : s(v, u) ∈ E
      · rw [hτeq v u he hne.symm]; ring
      · rw [hZ.off _ he]; ring
    · rw [if_neg hne, if_neg fun h => hne h.symm, mul_zero]
  have hLsum : ∀ v, ∑ u, L s(v, u) = τ v * crossDeg Z lab v := fun v => by
    simp only [hLv]; unfold crossDeg; rw [← sum_filter, mul_sum]
  have hcd0 : ∀ v, 0 ≤ crossDeg Z lab v := fun v => sum_nonneg fun u _ => hZ.nonneg _
  -- the crossing degree of `v` counts the other side of the same graph
  have hcd : ∀ v γ b, lab v = (γ, b) →
      crossDeg Z lab v = ∑ u ∈ univ.filter (fun u => lab u = (γ, !b)), Z s(v, u) := fun v γ b hv => by
    unfold crossDeg
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases he : s(v, u) ∈ E
    · have h1 : (lab u).1 = γ := by rw [← hlab v u he, hv]
      have h2 : lab u ≠ lab v ↔ lab u = (γ, !b) := by
        rw [hv]
        constructor
        · intro h
          refine Prod.ext h1 ?_
          by_contra h3
          refine h (Prod.ext h1 ?_)
          cases hb : (lab u).2 <;> cases b <;> simp_all
        · intro h; rw [h]; simp
      by_cases h3 : lab u ≠ lab v
      · rw [if_pos h3, if_pos (h2.1 h3)]
      · rw [if_neg h3, if_neg fun h => h3 (h2.2 h)]
    · rw [hZ.off _ he]; simp
  refine ⟨L, fun e => ?_, fun v => ?_, fun γ => ⟨?_, ?_⟩⟩
  · induction e using Sym2.ind with
    | h u v =>
      rw [hLmk, abs_mul, abs_of_nonneg (hZ.nonneg _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hZ.nonneg _)
      split_ifs
      · rw [abs_div, abs_two, div_le_iff₀ two_pos]
        linarith [abs_add_le (τ u) (τ v), hτabs u, hτabs v]
      · rw [abs_zero]; exact (abs_nonneg _).trans (hκ (lab u).1)
  · rw [hLsum, abs_mul, abs_of_nonneg (hcd0 v)]
    exact mul_le_mul_of_nonneg_right (hτabs v) (hcd0 v)
  · rw [← hθ γ]
    unfold crossMass
    rw [mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have hv' := (mem_filter.1 hv).2
    rw [hLsum, hcd v γ false hv']
    simp only [hτ, hv', Bool.not_false]
    rw [← mul_assoc]
    congr 1
    calc σ v * (σ v * θ γ * if false = true then (-1 : ℝ) else 1) = (σ v * σ v) * θ γ := by
          simp; ring
      _ = θ γ := by rw [hs2, one_mul]
  · rw [← hθ γ]
    have h1 : crossMass Z lab γ = ∑ v ∈ univ.filter (fun v => lab v = (γ, true)),
        ∑ u ∈ univ.filter (fun u => lab u = (γ, false)), Z s(v, u) := by
      unfold crossMass; rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Sym2.eq_swap]
    rw [h1, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv' := (mem_filter.1 hv).2
    rw [hLsum, hcd v γ true hv']
    simp only [hτ, hv', Bool.not_true]
    rw [← mul_assoc, ← neg_mul]
    congr 1
    calc σ v * (σ v * θ γ * if true = true then (-1 : ℝ) else 1) = -((σ v * σ v) * θ γ) := by
          simp
          ring
      _ = -θ γ := by rw [hs2, one_mul]

/-- **The last correction** of the choice theorem. -/
theorem final_correction {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 ≤ B) {D ρ : α → ℝ}
    (hD0 : ∀ v, 0 ≤ D v) {d₀ : ℝ} (hd₀ : 0 < d₀) (hDlow : ∀ v, D v = 0 ∨ d₀ ≤ D v)
    (hdeg : ∀ v, wdeg Z v ≤ 2 * D v)
    (hhor : ∀ v, D v / 4 ≤ ∑ u ∈ univ.filter (fun u => lab u = lab v), Z s(v, u))
    (hmass : ∑ v, 2 * D v ≤ Real.exp n * (d₀ / 4))
    (hgap : ∀ l, HasGap (restrictTo Z (univ.filter fun v => lab v = l)) ((n : ℝ) ^ (-B)))
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hρ : ∀ v, |ρ v| ≤ r₀) (hρ0 : ∀ v, D v = 0 → ρ v = 0)
    (hbal : ∀ γ, ∑ v ∈ univ.filter (fun v => (lab v).1 = γ), σ v * ρ v = 0)
    (θ : G → ℝ) (hθ : ∀ γ, θ γ * crossMass Z lab γ =
      ∑ v ∈ univ.filter (fun v => lab v = (γ, false)), σ v * ρ v)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ γ, |θ γ| ≤ κ) :
    ∃ L : Sym2 α → ℝ, (∀ v, ∑ u, L s(v, u) = ρ v) ∧
      ∀ e, |L e| ≤ (κ + 8 * (n : ℝ) ^ (B + 1) * (4 * r₀ / d₀ + 8 * κ)) * Z e := by
  classical
  obtain ⟨L₁, hL₁, hL₁d, hL₁b⟩ := cross_correction hZ hσ1 hσ hlab _ θ hθ hκ
  set ρ' : α → ℝ := fun v => ρ v - ∑ u, L₁ s(v, u) with hρ'
  have hcdle : ∀ v, crossDeg Z lab v ≤ 2 * D v := fun v =>
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => hZ.nonneg _).trans (hdeg v)
  have hcd0 : ∀ v, 0 ≤ crossDeg Z lab v := fun v => sum_nonneg fun u _ => hZ.nonneg _
  have hΔ : ∀ v, |∑ u, L₁ s(v, u)| ≤ 2 * κ * D v := fun v =>
    (hL₁d v).trans ((mul_le_mul_of_nonneg_left (hcdle v) hκ0).trans_eq (by ring))
  have hρ'0 : ∀ v, D v = 0 → ρ' v = 0 := fun v hv => by
    have h1 := hΔ v
    rw [hv, mul_zero] at h1
    simp only [hρ']
    rw [hρ0 v hv, abs_nonpos_iff.1 h1, sub_zero]
  -- the new defect is balanced on every class
  have hbal' : ∀ l, ∑ v ∈ univ.filter (fun v => lab v = l), σ v * ρ' v = 0 := by
    rintro ⟨γ, b⟩
    have h1 : ∀ b, ∑ v ∈ univ.filter (fun v => lab v = (γ, b)), σ v * ρ' v =
        ∑ v ∈ univ.filter (fun v => lab v = (γ, b)), σ v * ρ v -
          ∑ v ∈ univ.filter (fun v => lab v = (γ, b)), σ v * ∑ u, L₁ s(v, u) := fun b => by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by simp only [hρ']; ring
    have h2 : ∑ v ∈ univ.filter (fun v => (lab v).1 = γ), σ v * ρ v =
        ∑ v ∈ univ.filter (fun v => lab v = (γ, false)), σ v * ρ v +
          ∑ v ∈ univ.filter (fun v => lab v = (γ, true)), σ v * ρ v := by
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases h3 : (lab v).1 = γ
      · rw [if_pos h3]
        cases hb : (lab v).2
        · rw [if_pos (Prod.ext h3 hb), if_neg fun h => by rw [h] at hb; simp at hb, add_zero]
        · rw [if_neg fun h => by rw [h] at hb; simp at hb, if_pos (Prod.ext h3 hb), zero_add]
      · rw [if_neg h3, if_neg fun h => h3 (by rw [h]), if_neg fun h => h3 (by rw [h]), add_zero]
    cases b
    · rw [h1, (hL₁b γ).1, sub_self]
    · rw [h1, (hL₁b γ).2]
      have := hbal γ
      rw [h2] at this
      linarith
  -- correction inside each class
  set X : G × Bool → Sym2 α → ℝ := fun l => restrictTo Z (univ.filter fun v => lab v = l) with hX
  have hXw : ∀ l, IsWeight E (X l) := fun l => isWeight_restrictTo hZ _
  have hXd : ∀ l v, wdeg (X l) v =
      if lab v = l then ∑ u ∈ univ.filter (fun u => lab u = lab v), Z s(v, u) else 0 := fun l v => by
    unfold wdeg
    simp only [hX, restrictTo_mk, mem_filter, mem_univ, true_and]
    by_cases hv : lab v = l
    · rw [if_pos hv, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : lab u = lab v
      · rw [if_pos hu, if_pos ⟨hv, hu.trans hv⟩]
      · rw [if_neg hu, if_neg fun h => hu (h.2.trans hv.symm)]
    · rw [if_neg hv]; exact sum_eq_zero fun u _ => if_neg fun h => hv h.1
  have hXdle : ∀ l v, wdeg (X l) v ≤ 2 * D v := fun l v => by
    rw [hXd]
    split_ifs
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => hZ.nonneg _).trans (hdeg v)
    · linarith [hD0 v]
  have hXlow : ∀ l v, 0 < wdeg (X l) v → d₀ / 4 ≤ wdeg (X l) v := fun l v hv => by
    have h1 : D v ≠ 0 := fun h => by
      have := hXdle l v; rw [h] at this; linarith
    have h2 := (hDlow v).resolve_left h1
    rw [hXd] at hv ⊢
    split_ifs at hv ⊢ with h3
    · linarith [hhor v]
    · exact absurd hv (lt_irrefl _)
  set m₀ : ℝ := 4 * r₀ / d₀ + 8 * κ with hm₀
  have hm₀0 : 0 ≤ m₀ := by positivity
  have hclass : ∀ l, ∃ L : Sym2 α → ℝ, (∀ v, ∑ u, L s(v, u) = if lab v = l then ρ' v else 0) ∧
      ∀ e, |L e| ≤ 8 * (n : ℝ) ^ (B + 1) * m₀ * X l e := fun l => by
    obtain ⟨L, -, hLd, hLb⟩ := diffusion_core (n := n) (B := B) (C₂ := 1) hn hB zero_le_one (hXw l)
      (σ := σ) (z := fun v => if lab v = l then ρ' v else 0) hσ1 hσ (fun v hv => by
        split_ifs with h1
        · refine hρ'0 v ?_
          rw [hXd, if_pos h1] at hv
          linarith [hhor v, hD0 v]
        · rfl) (hgap l) (fun v hv => by
        rw [one_mul]
        calc ∑ u, wdeg (X l) u ≤ ∑ u, 2 * D u := sum_le_sum fun u _ => hXdle l u
          _ ≤ Real.exp n * (d₀ / 4) := hmass
          _ ≤ _ := mul_le_mul_of_nonneg_left (hXlow l v hv) (Real.exp_pos _).le) (by
        simp only [mul_ite, mul_zero]; rw [← sum_filter]; exact hbal' l) 0
    refine ⟨L, hLd, fun e => ?_⟩
    have h1 := hLb (fun _ => m₀) (fun _ _ => hm₀0) (fun i hi v => by
      obtain rfl : i = 0 := by omega
      change |σ v * (if lab v = l then ρ' v else 0) / wdeg (X l) v| ≤ m₀
      split_ifs with h1
      · by_cases h2 : D v = 0
        · rw [hρ'0 v h2, mul_zero, zero_div, abs_zero]; exact hm₀0
        · have h3 := (hDlow v).resolve_left h2
          have h4 : D v / 4 ≤ wdeg (X l) v := by rw [hXd, if_pos h1]; exact hhor v
          have h5 : |σ v| = 1 := by rcases hσ1 v with h | h <;> rw [h] <;> norm_num
          have h6 : 0 < D v := by linarith
          have h7 : |ρ' v| ≤ r₀ + 2 * κ * D v := by
            simp only [hρ']
            exact (abs_sub _ _).trans (add_le_add (hρ v) (hΔ v))
          rw [abs_div, abs_mul, h5, one_mul, abs_of_pos (show 0 < wdeg (X l) v by linarith),
            div_le_iff₀ (by linarith)]
          calc |ρ' v| ≤ r₀ + 2 * κ * D v := h7
            _ ≤ m₀ * (D v / 4) := by
                have h8 : r₀ ≤ r₀ / d₀ * D v := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hd₀]
                  exact mul_le_mul_of_nonneg_left h3 hr₀
                rw [hm₀]
                calc r₀ + 2 * κ * D v ≤ r₀ / d₀ * D v + 2 * κ * D v := by linarith
                  _ = _ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h4 hm₀0
      · rw [mul_zero, zero_div, abs_zero]; exact hm₀0) e
    refine h1.trans (le_of_eq ?_)
    rw [range_zero, sum_empty]; ring
  choose L₂ hL₂d hL₂ using hclass
  refine ⟨fun e => L₁ e + ∑ l, L₂ l e, fun v => ?_, fun e => ?_⟩
  · rw [sum_add_distrib, sum_comm]
    simp only [hL₂d]
    rw [sum_ite_eq, if_pos (mem_univ _)]
    simp only [hρ']; ring
  · have h1 : ∑ l, X l e ≤ Z e := by
      -- an edge is inside at most one class
      induction e using Sym2.ind with
      | h u v =>
        simp only [hX, restrictTo_mk, mem_filter, mem_univ, true_and]
        by_cases huv : lab u = lab v
        · rw [sum_eq_single (lab u) (fun l _ hl => if_neg fun h => hl h.1.symm)
            fun h => absurd (mem_univ _) h, if_pos ⟨rfl, huv.symm⟩]
        · rw [sum_eq_zero fun l _ => if_neg fun h => huv (h.1.trans h.2.symm)]
          exact hZ.nonneg _
    have h2 : 0 ≤ 8 * (n : ℝ) ^ (B + 1) * m₀ := by positivity
    calc |L₁ e + ∑ l, L₂ l e| ≤ |L₁ e| + ∑ l, |L₂ l e| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
      _ ≤ κ * Z e + ∑ l, 8 * (n : ℝ) ^ (B + 1) * m₀ * X l e :=
          add_le_add (hL₁ e) (sum_le_sum fun l _ => hL₂ l e)
      _ = κ * Z e + 8 * (n : ℝ) ^ (B + 1) * m₀ * ∑ l, X l e := by rw [mul_sum]
      _ ≤ κ * Z e + 8 * (n : ℝ) ^ (B + 1) * m₀ * Z e := by
          have := mul_le_mul_of_nonneg_left h1 h2; linarith
      _ = _ := by ring

end Cross

end Combined.Proofs
