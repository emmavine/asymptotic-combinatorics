module

public import Duplex.Transfer.Room

@[expose] public section

/-!
# The weights at the supplementary letters

On the cells outside the core the weights of a centre are kept, except that the cells of each supplementary letter are multiplied by one
factor, which gives the remaining degree at this letter. The factor is close to one half of this degree.
-/

namespace Duplex.Transfer
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n}

theorem div_order (x : ℝ) : x / n = x * n ^ᵣ (-1) := by rw [Real.rpow_neg_one, div_eq_mul_inv]

/-- The sizes of a patch for the removed letters `X`. -/
structure Hole (L : Square n) (X : Finset (Letter n)) (T : Finset (Cell n)) : Prop where
  deg_le : ∀ v, deg L T v ≤ 2
  deg_X : ∀ v ∈ X, deg L T v = 2
  card : (#T : ℝ) ≤ n ^ᵣ 0.45
  few : (#(full L X T) : ℝ) ≤ n ^ᵣ 0.34

/-- The weights of a centre on the cells outside the core. -/
structure Side (K : Core L) (P : Pop n) (E : Exps) (w : Cell n → ℝ) : Prop where
  ge : ∀ e ∈ side K P, n ^ᵣ (-1 - 7 * E.l - E.u) ≤ w e
  le : ∀ e ∈ side K P, w e ≤ n ^ᵣ (-1 + 20 * E.l + E.u)
  own : ∀ v ∈ extra K P, ∑ e ∈ Plan.single L (side K P) (extra K P) v, w e = 2

variable {K : Core L} {P : Pop n} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {T : Finset (Cell n)} {w : Cell n → ℝ}

/-- A factor which gives the degree `r` is close to `r / 2`. -/
theorem factor_near {r m₀ m₁ : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) (hm : 1 ≤ m₁) (hm' : m₁ ≤ 2) (h3 : 0 ≤ m₀) :
    |(r - m₀) / m₁ - r / 2| ≤ 2 - m₁ + m₀ := by
  have h4 : (r - m₀) / m₁ - r / 2 = (r * (2 - m₁) - 2 * m₀) / (2 * m₁) := by
    field_simp
    ring
  rw [h4, abs_div, abs_of_pos (by linarith : 0 < 2 * m₁), div_le_iff₀ (by linarith), abs_le]
  have h5 : 0 ≤ r * (2 - m₁) := mul_nonneg h0 (by linarith)
  have h6 : r * (2 - m₁) ≤ 2 * (2 - m₁) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h7 : 0 ≤ (2 - m₁ + m₀) * (2 * m₁ - 2) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

theorem single_or_free {S : Finset (Cell n)} {Z : Finset (Letter n)} {e : Cell n} (he : e ∈ S) :
    e ∈ Plan.free L S Z ∨ ∃ v ∈ Z, e ∈ Plan.single L S Z v := by
  by_cases h1 : e ∈ Plan.free L S Z
  · exact Or.inl h1
  · obtain ⟨v, hv⟩ := card_eq_one.mp (not_not.mp fun h9 => h1 (mem_filter.mpr ⟨he, h9⟩))
    exact Or.inr ⟨v, (mem_inter.mp (hv ▸ mem_singleton_self v)).2, Plan.mem_single.mpr ⟨he, hv⟩⟩

/-- **Weights with the remaining degree at each supplementary letter.** -/
theorem exists_extra (hP : Sizes K E P) (H : Setting K E η Q J h) (hT : Hole L P.X T) (hw : Side K P E w) :
    ∃ q : Cell n → ℝ, (∀ e ∈ trim L (side K P) (full L P.X T), n ^ᵣ (-1 - 8 * E.l) ≤ q e ∧ q e ≤ n ^ᵣ (-1 + 21 * E.l)) ∧
      (∀ v ∈ extra K P, v ∉ full L P.X T → ∑ e ∈ trim L (side K P) (full L P.X T) with v ∈ latin L e, q e = cap L T v) ∧
      ∀ e ∈ trim L (side K P) (full L P.X T), Disjoint (latin L e) (touched L P.X T) → |q e - w e| ≤ n ^ᵣ (-1 - 2 * E.b) := by
  have hη := H.margin
  have hL := H.large
  set S := side K P with hS
  set Z := extra K P with hZ
  set A := full L P.X T with hA
  set M := n ^ᵣ (-1 + 20 * E.l + E.u) with hM
  have hM0 : 0 < M := hL.pos _
  have hw0 : ∀ e ∈ S, 0 < w e := fun e he => (hL.pos _).trans_le (hw.ge e he)
  have hsmall : 8 * n ^ᵣ (-3 * E.b) ≤ 1 := by
    have h1 := hL.absorb (C := 8) (a := -3 * E.b) (b := 0) (by linarith [H.Q_large]) (by expo E)
    rwa [Real.rpow_zero] at h1
  let m₀ (v : Letter n) : ℝ := ∑ e ∈ Plan.free L S Z with v ∈ latin L e ∧ Disjoint (latin L e) A, w e
  let m₁ (v : Letter n) : ℝ := ∑ e ∈ Plan.single L S Z v with Disjoint (latin L e) A, w e
  let α (v : Letter n) : ℝ := (cap L T v - m₀ v) / m₁ v
  have hm0 (v) : 0 ≤ m₀ v := sum_nonneg fun e he => (hw0 e (Plan.free_subset (mem_filter.mp he).1)).le
  have hm0' : ∀ v ∈ Z, m₀ v ≤ n ^ᵣ (-3 * E.b) := fun v hv => by
    refine hL.le_sum (a := -1 + 20 * E.l + E.u) (b := 1 - E.σ) ?_ (fun e he => hw.le e (Plan.free_subset (mem_filter.mp he).1))
      (by expo E)
    refine le_trans (Nat.cast_le.mpr (card_le_card fun e he => ?_)) (Sizes.free_degree H S hv)
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩
  have hm1 : ∀ v ∈ Z, v ∉ A → 2 - n ^ᵣ (-3 * E.b) ≤ m₁ v ∧ m₁ v ≤ 2 := fun v hv hvA => by
    have h1 := sum_filter_add_sum_filter_not (Plan.single L S Z v) (fun e => Disjoint (latin L e) A) w
    rw [hw.own v hv] at h1
    have h2 : 0 ≤ ∑ e ∈ Plan.single L S Z v with ¬ Disjoint (latin L e) A, w e :=
      sum_nonneg fun e he => (hw0 e (Plan.single_subset v (mem_filter.mp he).1)).le
    have h3 : ∑ e ∈ Plan.single L S Z v with ¬ Disjoint (latin L e) A, w e ≤ n ^ᵣ (-3 * E.b) := by
      refine hL.le_sum (a := -1 + 20 * E.l + E.u) (b := 0.34) ?_ (fun e he => hw.le e (Plan.single_subset v (mem_filter.mp he).1))
        (by expo E)
      refine le_trans (Nat.cast_le.mpr (card_meet H.square v (fun e he => Plan.single_letter (mem_filter.mp he).1) fun e he => ?_)) hT.few
      obtain ⟨u, h4, h5⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
      exact ⟨u, h4, fun h6 => hvA (h6 ▸ h5), h5⟩
    constructor <;> linarith
  have hα : ∀ v ∈ Z, v ∉ A → |α v - cap L T v / 2| ≤ 2 * n ^ᵣ (-3 * E.b) := fun v hv hvA => by
    obtain ⟨h1, h2⟩ := hm1 v hv hvA
    have h3 := hm0' v hv
    have h4 : (cap L T v : ℝ) ≤ 2 := by exact_mod_cast cap_le v
    exact (factor_near (Nat.cast_nonneg _) h4 (by linarith) h2 (hm0 v)).trans (by linarith)
  have hα' : ∀ v ∈ Z, v ∉ A → 1 / 4 ≤ α v ∧ α v ≤ 5 / 4 := fun v hv hvA => by
    have h1 := abs_le.mp (hα v hv hvA)
    have h4 : (cap L T v : ℝ) ≤ 2 := by exact_mod_cast cap_le v
    have h5 : (1 : ℝ) ≤ cap L T v := by exact_mod_cast cap_pos hT.deg_le (mem_sdiff.mp hv).2 hvA
    constructor <;> linarith
  let q := Plan.glue L S Z w fun v e => α v * w e
  have hq1 {e} (he : e ∈ Plan.free L S Z) : q e = w e := Plan.glue_free _ _ he
  have hq2 {v e} (hv : v ∈ Z) (he : e ∈ Plan.single L S Z v) : q e = α v * w e := Plan.glue_single _ _ hv he
  have hlow : n ^ᵣ (-1 - 8 * E.l) ≤ 1 / 4 * n ^ᵣ (-1 - 7 * E.l - E.u) :=
    hL.ge_const_mul (by norm_num; linarith [H.Q_large]) (by norm_num) le_rfl (by expo E)
  have hhigh : 5 / 4 * M ≤ n ^ᵣ (-1 + 21 * E.l) := hL.absorb (by linarith [H.Q_large]) (by expo E)
  refine ⟨q, fun e he => ?_, fun v hv hvA => ?_, fun e he hd => ?_⟩
  · obtain ⟨he, hd⟩ := mem_trim.mp he
    have h1 := hw.ge e he
    have h2 := hw.le e he
    have h3 := hw0 e he
    have h4 := hL.pos (-1 - 7 * E.l - E.u)
    rcases single_or_free (L := L) (Z := Z) he with h5 | ⟨v, hv, h5⟩
    · rw [hq1 h5]
      constructor <;> linarith
    · obtain ⟨h6, h7⟩ := hα' v hv (disjoint_left.mp hd (Plan.single_letter h5))
      rw [hq2 hv h5]
      constructor <;> nlinarith
  · have h1 : ∑ e ∈ trim L S A with v ∈ latin L e, q e = m₀ v + α v * m₁ v := by
      rw [← sum_filter_add_sum_filter_not _ (· ∈ Plan.free L S Z)]
      congr 1
      · refine sum_congr ?_ fun e he => hq1 (mem_filter.mp he).1
        ext e
        simp only [mem_filter, mem_trim]
        exact ⟨fun ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ => ⟨h4, h3, h2⟩, fun ⟨h4, h3, h2⟩ => ⟨⟨⟨Plan.free_subset h4, h2⟩, h3⟩, h4⟩⟩
      · rw [mul_sum]
        refine sum_congr ?_ fun e he => hq2 hv (mem_filter.mp he).1
        ext e
        simp only [mem_filter, mem_trim]
        refine ⟨fun ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ => ?_, fun ⟨h2, h3⟩ =>
          ⟨⟨⟨Plan.single_subset v h2, h3⟩, Plan.single_letter h2⟩, Plan.not_free h2⟩⟩
        obtain ⟨u, hu, h6⟩ := (single_or_free (L := L) (Z := Z) h2).resolve_left h5
        have h7 : v = u := by
          have h8 := mem_inter.mpr ⟨h4, hv⟩
          rw [(Plan.mem_single.mp h6).2] at h8
          exact mem_singleton.mp h8
        exact ⟨h7 ▸ h6, h3⟩
    have h2 : m₁ v ≠ 0 := by
      obtain ⟨h3, -⟩ := hm1 v hv hvA
      intro h4
      linarith
    rw [h1]
    simp only [α]
    field_simp
    ring
  · obtain ⟨he, hd'⟩ := mem_trim.mp he
    rcases single_or_free (L := L) (Z := Z) he with h5 | ⟨v, hv, h5⟩
    · rw [hq1 h5, sub_self, abs_zero]
      exact (hL.pos _).le
    · have h6 := Plan.single_letter h5
      have h7 := hα v hv (disjoint_left.mp hd' h6)
      rw [cap_untouched (mem_sdiff.mp hv).2 (disjoint_left.mp hd h6), Nat.cast_two, div_self two_ne_zero] at h7
      rw [hq2 hv h5, show α v * w e - w e = (α v - 1) * w e by ring, abs_mul, abs_of_pos (hw0 e he)]
      exact hL.le_mul (h7.trans (hL.absorb (b := -3 * E.b + η) (by linarith [H.Q_large]) le_rfl)) (hw.le e he) (hw0 e he).le
        (by expo E)

end

end Duplex.Transfer
