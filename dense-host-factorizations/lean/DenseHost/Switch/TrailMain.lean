module

public import DenseHost.Switch.TrailCount
public import DenseHost.Switch.Presence

@[expose] public section

/-!
# The number of alternating trails: main term

`trail_count` (see `TrailCount.lean`), then its two instances for a factor `A` of the host: removal sequences
(`removal_count`: `1/N` up to the error) and addition sequences (`addition_count`: `(1/N)(1 - d(x)/k)(1 - d(y)/k)`).
-/

namespace DenseHost.Switch

open Finset OneFactorizations
open scoped Classical

noncomputable section

variable {N n h₀ h₁ : ℕ}

/-- Alternating steps, distinct edges, none of them in `E₀` or `E₁` (the closing step is not looked at). -/
def TV (H₀ H₁ : SimpleGraph (Fin N)) (E₀ E₁ : Finset (Sym2 (Fin N))) (x y : Fin N) (z : Fin n → Fin N) : Prop :=
  (∀ r : Fin (n + 1), (Even r.val → H₀.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
    (¬Even r.val → H₁.Adj (cyc x z y r.castSucc) (cyc x z y r.succ))) ∧
  (∀ r s : Fin (n + 1), r < s → es (cyc x z y) r.castSucc ≠ es (cyc x z y) s.castSucc) ∧
  ∀ r : Fin (n + 1), es (cyc x z y) r.castSucc ∉ E₀ ∧ es (cyc x z y) r.castSucc ∉ E₁

/-- The degree of `x` in a set of edges. -/
def degE (E : Finset (Sym2 (Fin N))) (x : Fin N) : ℕ := (univ.filter fun v => s(x, v) ∈ E).card

/-- The indicator of the pairs outside `E`. -/
def outE (E : Finset (Sym2 (Fin N))) (a b : Fin N) : ℝ := if s(a, b) ∈ E then 0 else 1

lemma outE_nonneg (E : Finset (Sym2 (Fin N))) (a b : Fin N) : 0 ≤ outE E a b := by unfold outE; split_ifs <;> norm_num
lemma outE_le (E : Finset (Sym2 (Fin N))) (a b : Fin N) : outE E a b ≤ 1 := by unfold outE; split_ifs <;> norm_num

lemma sum_out {H : SimpleGraph (Fin N)} {h : ℕ} (hr : IsRegular H h) (h0 : 0 < h) {E : Finset (Sym2 (Fin N))}
    (hE : ∀ e ∈ E, e ∈ H.edgeSet) (x : Fin N) : ∑ v, nadj H h x v * outE E x v = 1 - (degE E x : ℝ) / h := by
  have h0' : (h : ℝ) ≠ 0 := by positivity
  have e : ∀ v, nadj H h x v * outE E x v = nadj H h x v - (if s(x, v) ∈ E then (h : ℝ)⁻¹ else 0) := by
    intro v
    unfold outE
    split_ifs with hv
    · have := hE _ hv
      rw [SimpleGraph.mem_edgeSet] at this
      simp [nadj_apply, adj, this]
    · ring
  rw [sum_congr rfl fun v _ => e v, sum_sub_distrib, (ds_nadj hr h0).row, ← sum_filter, sum_const, nsmul_eq_mul, degE]
  rw [div_eq_mul_inv]

variable {H₀ H₁ : SimpleGraph (Fin N)}

/-- **The number of alternating trails.** -/
theorem trail_count (hr₀ : IsRegular H₀ h₀) (hr₁ : IsRegular H₁ h₁) (h0 : 0 < h₀) (h1 : 0 < h₁)
    (hd : ∀ u v, H₀.Adj u v → ¬H₁.Adj u v) (hn : Even n) (hn4 : 4 ≤ n) {E₀ E₁ : Finset (Sym2 (Fin N))}
    (hE₀ : ∀ e ∈ E₀, e ∈ H₀.edgeSet) (hE₁ : ∀ e ∈ E₁, e ∈ H₁.edgeSet) {x y : Fin N} (hxy : x ≠ y) (hxy0 : ¬H₀.Adj x y)
    {η : ℝ} (hη : ∀ v w, |mprod (nM H₀ H₁ h₀ h₁) 1 (n - 1) v w - 1 / N| ≤ η) :
    |((univ.filter fun z : Fin n → Fin N => TV H₀ H₁ E₀ E₁ x y z).card : ℝ) / dprod h₀ h₁ 0 (n + 1) -
        1 / N * ((1 - (degE E₀ x : ℝ) / h₀) * (1 - (degE E₀ y : ℝ) / h₀))| ≤
      η + (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) * (E₀.card + E₁.card)) *
        (tau h₀ h₁ * ((h₀ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹)) := by
  set X := nM H₀ H₁ h₀ h₁ with hX
  set D := dprod h₀ h₁ 0 (n + 1) with hD
  have hD0 : 0 < D := dprod_pos h0 h1 _ _
  have hds := ds_nM hr₀ hr₁ h0 h1
  set B := tau h₀ h₁ * ((h₀ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹) with hB
  have hB0 : 0 ≤ B := mul_nonneg tau_nonneg (by positivity)
  have hpe : ∀ z, 0 ≤ pe X n 0 x z y := fun z => pe_nonneg (fun i => (hds i).nonneg) n 0 x z y
  set r0 : Fin (n + 1) := 0 with hr0
  set rn : Fin (n + 1) := Fin.last n with hrn
  set g : (Fin n → Fin N) → ℝ := fun z => outE E₀ (cyc x z y r0.castSucc) (cyc x z y r0.succ) *
    outE E₀ (cyc x z y rn.castSucc) (cyc x z y rn.succ) with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg (outE_nonneg _ _ _) (outE_nonneg _ _ _)
  have hg1 : ∀ z, g z ≤ 1 := fun z => mul_le_one₀ (outE_le _ _ _) (outE_nonneg _ _ _) (outE_le _ _ _)
  -- main term
  have hmain : |∑ z, pe X n 0 x z y * g z - 1 / N * ((1 - (degE E₀ x : ℝ) / h₀) * (1 - (degE E₀ y : ℝ) / h₀))| ≤ η := by
    set p : Fin N → ℝ := fun v => X 0 x v * outE E₀ x v with hp
    set q : Fin N → ℝ := fun w => X n w y * outE E₀ w y with hq
    have e1 : ∑ z, pe X n 0 x z y * g z = ∑ w, ∑ v, p v * mprod X 1 (n - 1) v w * q w := by
      have e2 : ∀ z, pe X n 0 x z y * g z = pe (mask (mask X r0.val (outE E₀)) rn.val (outE E₀)) n 0 x z y := by
        intro z; rw [pe_mask, pe_mask, hg]; ring
      simp only [e2]
      rw [sum_pe, mprod_mask _ _ (Nat.zero_le _) (by simp [hrn])]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_eq_single y]
      · have e3 : mprod (mask X r0.val (outE E₀)) (rn.val + 1) (0 + (n + 1) - rn.val - 1) y y = 1 := by
          rw [show 0 + (n + 1) - rn.val - 1 = 0 by simp [hrn], mprod_zero, Matrix.one_apply_eq]
        rw [e3, mul_one, mask_ne _ _ (by simp [hrn, hr0]; omega), show rn.val - 0 = n by simp [hrn], show rn.val = n by simp [hrn],
          mprod_mask _ _ (Nat.zero_le _) (by simp [hr0]; omega), sum_eq_single x]
        · rw [sum_mul]
          refine sum_congr rfl fun v _ => ?_
          rw [show (r0.val - 0 : ℕ) = 0 by simp [hr0], mprod_zero, Matrix.one_apply_eq, one_mul,
            show (r0.val : ℕ) = 0 by simp [hr0], show 0 + n - 0 - 1 = n - 1 by omega]
        · intro b _ hb
          refine sum_eq_zero fun v _ => ?_
          rw [show (r0.val - 0 : ℕ) = 0 by simp [hr0], mprod_zero, Matrix.one_apply_ne (Ne.symm hb)]; ring
        · simp
      · intro b _ hb
        rw [show 0 + (n + 1) - rn.val - 1 = 0 by simp [hrn], mprod_zero, Matrix.one_apply_ne hb, mul_zero]
      · simp
    have hX0 : X 0 = nadj H₀ h₀ := by simp [hX, nM]
    have hXn : X n = nadj H₀ h₀ := by simp [hX, nM, hn]
    have hpsum : ∑ v, p v = 1 - (degE E₀ x : ℝ) / h₀ := by simp only [hp, hX0]; exact sum_out hr₀ h0 hE₀ x
    have hqsum : ∑ w, q w = 1 - (degE E₀ y : ℝ) / h₀ := by
      rw [← sum_out hr₀ h0 hE₀ y]
      refine sum_congr rfl fun w _ => ?_
      simp only [hq, hXn, nadj_apply, outE]
      rw [adj_symm, Sym2.eq_swap]
    have hp0 : ∀ v, 0 ≤ p v := fun v => mul_nonneg ((hds 0).nonneg _ _) (outE_nonneg _ _ _)
    have hq0 : ∀ w, 0 ≤ q w := fun w => mul_nonneg ((hds n).nonneg _ _) (outE_nonneg _ _ _)
    have hp1 : ∑ v, p v ≤ 1 := by
      rw [← (hds 0).row x]
      exact sum_le_sum fun v _ => mul_le_of_le_one_right ((hds 0).nonneg _ _) (outE_le _ _ _)
    have hq1 : ∑ w, q w ≤ 1 := by
      rw [← (hds n).col y]
      exact sum_le_sum fun v _ => mul_le_of_le_one_right ((hds n).nonneg _ _) (outE_le _ _ _)
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη x x)
    have e4 : 1 / N * ((1 - (degE E₀ x : ℝ) / h₀) * (1 - (degE E₀ y : ℝ) / h₀)) = ∑ w, ∑ v, p v * (1 / N) * q w := by
      rw [← hpsum, ← hqsum, mul_sum, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_mul, ← sum_mul]; ring
    rw [e1, e4, ← sum_sub_distrib]
    calc _ ≤ ∑ w, ∑ v, p v * η * q w := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
          rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hp0 v), abs_of_nonneg (hq0 w)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hη v w) (hp0 v)) (hq0 w)
      _ = η * ((∑ v, p v) * ∑ w, q w) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun w _ => ?_
          rw [← sum_mul, ← sum_mul]; ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ hp1 (sum_nonneg fun w _ => hq0 w) hq1) hη0
      _ = η := mul_one _
  -- the bad events
  set bad : (Fin n → Fin N) → ℝ := fun z =>
    (∑ r : Fin (n + 1), ∑ s : Fin (n + 1), if r < s then
      (if es (cyc x z y) r.castSucc = es (cyc x z y) s.castSucc then pe X n 0 x z y else 0) else 0) +
    ∑ r : Fin (n + 1), ∑ e ∈ E₀ ∪ E₁, if 1 ≤ r.val ∧ r.val < n then
      (if es (cyc x z y) r.castSucc = e then pe X n 0 x z y else 0) else 0 with hbad
  have hbad0 : ∀ z, 0 ≤ bad z := fun z => add_nonneg
    (sum_nonneg fun r _ => sum_nonneg fun s _ => by split_ifs <;> first | exact hpe z | exact le_rfl)
    (sum_nonneg fun r _ => sum_nonneg fun s _ => by split_ifs <;> first | exact hpe z | exact le_rfl)
  have hbadsum : ∑ z, bad z ≤ (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) * (E₀.card + E₁.card)) * B := by
    simp only [hbad]
    rw [sum_add_distrib, add_mul]
    refine add_le_add ?_ ?_
    · rw [sum_comm]
      calc _ ≤ ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), 2 * B := by
            refine sum_le_sum fun r _ => ?_
            rw [sum_comm]
            refine sum_le_sum fun s _ => ?_
            by_cases hrs : r < s
            · simp only [hrs, if_true]; exact bad_repeat hr₀ hr₁ h0 h1 hd hxy hxy0 r s hrs
            · simp only [hrs, if_false, sum_const_zero]; positivity
        _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    · rw [sum_comm]
      calc _ ≤ ∑ r : Fin (n + 1), ∑ e ∈ E₀ ∪ E₁, 2 * B := by
            refine sum_le_sum fun r _ => ?_
            rw [sum_comm]
            refine sum_le_sum fun e _ => ?_
            by_cases hr : 1 ≤ r.val ∧ r.val < n
            · simp only [hr, and_self, if_true]
              induction e using Sym2.ind with
              | _ u v =>
                calc _ ≤ ∑ z, (pe X n 0 x z y * dlt u v (cyc x z y r.castSucc) (cyc x z y r.succ) +
                      pe X n 0 x z y * dlt v u (cyc x z y r.castSucc) (cyc x z y r.succ)) := by
                      refine sum_le_sum fun z _ => ?_
                      have h2 := hpe z
                      have t : ∀ a b c d : Fin N, 0 ≤ pe X n 0 x z y * dlt a b c d := fun a b c d =>
                        mul_nonneg h2 (by unfold dlt; split_ifs <;> norm_num)
                      split_ifs with h
                      · unfold es at h
                        rw [Fin.coeSucc_eq_succ] at h
                        rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
                        · have : pe X n 0 x z y * dlt u v (cyc x z y r.castSucc) (cyc x z y r.succ) = pe X n 0 x z y := by
                            simp [dlt, h3, h4]
                          linarith [t v u (cyc x z y r.castSucc) (cyc x z y r.succ)]
                        · have : pe X n 0 x z y * dlt v u (cyc x z y r.castSucc) (cyc x z y r.succ) = pe X n 0 x z y := by
                            simp [dlt, h3, h4]
                          linarith [t u v (cyc x z y r.castSucc) (cyc x z y r.succ)]
                      · exact add_nonneg (t _ _ _ _) (t _ _ _ _)
                  _ ≤ B + B := by
                      rw [sum_add_distrib]
                      exact add_le_add (bad_step hr₀ hr₁ h0 h1 hn4 x y u v r hr.1 hr.2)
                        (bad_step hr₀ hr₁ h0 h1 hn4 x y v u r hr.1 hr.2)
                  _ = 2 * B := by ring
            · simp only [hr, if_false, sum_const_zero]; positivity
        _ = ((n : ℝ) + 1) * ((E₀ ∪ E₁).card * (2 * B)) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ ≤ ((n : ℝ) + 1) * ((E₀.card + E₁.card) * (2 * B)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            exact_mod_cast card_union_le _ _
        _ = _ := by ring
  -- pointwise comparison
  have hscale : ∀ z, (if (∀ r : Fin (n + 1), (Even r.val → H₀.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
      (¬Even r.val → H₁.Adj (cyc x z y r.castSucc) (cyc x z y r.succ))) then (1 : ℝ) else 0) = D * pe X n 0 x z y := by
    intro z; rw [← pe_indicator, pe_scale _ _ h0 h1]
  have hone : ∀ z, (∀ r : Fin (n + 1), (Even r.val → H₀.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
      (¬Even r.val → H₁.Adj (cyc x z y r.castSucc) (cyc x z y r.succ))) → pe X n 0 x z y = D⁻¹ := by
    intro z h
    have := hscale z
    rw [if_pos h] at this
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this.symm)
  have hzero : ∀ z, ¬(∀ r : Fin (n + 1), (Even r.val → H₀.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
      (¬Even r.val → H₁.Adj (cyc x z y r.castSucc) (cyc x z y r.succ))) → pe X n 0 x z y = 0 := by
    intro z h
    have := hscale z
    rw [if_neg h] at this
    rcases mul_eq_zero.1 this.symm with h' | h'
    · exact absurd h' hD0.ne'
    · exact h'
  have hup : ∀ z, (if TV H₀ H₁ E₀ E₁ x y z then D⁻¹ else 0) ≤ pe X n 0 x z y * g z := by
    intro z
    split_ifs with h
    · obtain ⟨h2, h3, h4⟩ := h
      have a1 : outE E₀ (cyc x z y r0.castSucc) (cyc x z y r0.succ) = 1 := by
        have := (h4 r0).1
        unfold es at this; rw [Fin.coeSucc_eq_succ] at this
        unfold outE; rw [if_neg this]
      have a2 : outE E₀ (cyc x z y rn.castSucc) (cyc x z y rn.succ) = 1 := by
        have := (h4 rn).1
        unfold es at this; rw [Fin.coeSucc_eq_succ] at this
        unfold outE; rw [if_neg this]
      rw [hone z h2, hg]; dsimp only; rw [a1, a2]; simp
    · exact mul_nonneg (hpe z) (hg0 z)
  have hlow : ∀ z, pe X n 0 x z y * g z - bad z ≤ if TV H₀ H₁ E₀ E₁ x y z then D⁻¹ else 0 := by
    intro z
    have h2 := hbad0 z
    have h3 : pe X n 0 x z y * g z ≤ pe X n 0 x z y := mul_le_of_le_one_right (hpe z) (hg1 z)
    by_cases hs : ∀ r : Fin (n + 1), (Even r.val → H₀.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
        (¬Even r.val → H₁.Adj (cyc x z y r.castSucc) (cyc x z y r.succ))
    · split_ifs with h
      · rw [hone z hs] at h3 ⊢; linarith
      · -- something is bad
        by_cases hgz : g z = 0
        · rw [hgz, mul_zero]; linarith
        · have hge : pe X n 0 x z y ≤ bad z := by
            have hends : ∀ r : Fin (n + 1), r = r0 ∨ r = rn → es (cyc x z y) r.castSucc ∉ E₀ := by
              intro r hr hmem
              apply hgz
              unfold es at hmem; rw [Fin.coeSucc_eq_succ] at hmem
              simp only [hg]
              rcases hr with rfl | rfl
              · rw [show outE E₀ (cyc x z y r0.castSucc) (cyc x z y r0.succ) = 0 by unfold outE; rw [if_pos hmem], zero_mul]
              · rw [show outE E₀ (cyc x z y rn.castSucc) (cyc x z y rn.succ) = 0 by unfold outE; rw [if_pos hmem], mul_zero]
            have hcase : (∃ r s : Fin (n + 1), r < s ∧ es (cyc x z y) r.castSucc = es (cyc x z y) s.castSucc) ∨
                ∃ r : Fin (n + 1), (1 ≤ r.val ∧ r.val < n) ∧ es (cyc x z y) r.castSucc ∈ E₀ ∪ E₁ := by
              by_contra hcon
              push Not at hcon
              obtain ⟨c1, c2⟩ := hcon
              refine h ⟨hs, fun r s hrs => c1 r s hrs, fun r => ?_⟩
              by_cases hr : 1 ≤ r.val ∧ r.val < n
              · have := c2 r hr
                rw [mem_union, not_or] at this
                exact this
              · have hr' : r = r0 ∨ r = rn := by
                  have := r.isLt
                  rcases Nat.eq_zero_or_pos r.val with h5 | h5
                  · exact Or.inl (Fin.ext (by simp [hr0, h5]))
                  · exact Or.inr (Fin.ext (by simp [hrn]; omega))
                refine ⟨hends r hr', fun hmem => ?_⟩
                have hev : Even r.val := by
                  rcases hr' with rfl | rfl
                  · simp [hr0]
                  · simpa [hrn] using hn
                have h5 := hE₁ _ hmem
                unfold es at h5
                rw [Fin.coeSucc_eq_succ, SimpleGraph.mem_edgeSet] at h5
                exact hd _ _ ((hs r).1 hev) h5
            have nn1 : 0 ≤ ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), (if r < s then
                (if es (cyc x z y) r.castSucc = es (cyc x z y) s.castSucc then pe X n 0 x z y else 0) else 0) :=
              sum_nonneg fun r _ => sum_nonneg fun s _ => by split_ifs <;> first | exact hpe z | exact le_rfl
            have nn2 : 0 ≤ ∑ r : Fin (n + 1), ∑ e ∈ E₀ ∪ E₁, (if 1 ≤ r.val ∧ r.val < n then
                (if es (cyc x z y) r.castSucc = e then pe X n 0 x z y else 0) else 0) :=
              sum_nonneg fun r _ => sum_nonneg fun s _ => by split_ifs <;> first | exact hpe z | exact le_rfl
            simp only [hbad]
            rcases hcase with ⟨r, s, hrs, h5⟩ | ⟨r, hr, h5⟩
            · have a1 := single_le_sum (f := fun r : Fin (n + 1) => ∑ s : Fin (n + 1), if r < s then
                  (if es (cyc x z y) r.castSucc = es (cyc x z y) s.castSucc then pe X n 0 x z y else 0) else 0)
                (fun r _ => sum_nonneg fun s _ => by split_ifs <;> first | exact hpe z | exact le_rfl) (mem_univ r)
              have a2 := single_le_sum (f := fun s : Fin (n + 1) => if r < s then
                  (if es (cyc x z y) r.castSucc = es (cyc x z y) s.castSucc then pe X n 0 x z y else 0) else 0)
                (fun s _ => by split_ifs <;> first | exact hpe z | exact le_rfl) (mem_univ s)
              rw [if_pos hrs, if_pos h5] at a2
              linarith
            · have a1 := single_le_sum (f := fun r : Fin (n + 1) => ∑ e ∈ E₀ ∪ E₁, if 1 ≤ r.val ∧ r.val < n then
                  (if es (cyc x z y) r.castSucc = e then pe X n 0 x z y else 0) else 0)
                (fun r _ => sum_nonneg fun s _ => by split_ifs <;> first | exact hpe z | exact le_rfl) (mem_univ r)
              have a2 := single_le_sum (f := fun e => if 1 ≤ r.val ∧ r.val < n then
                  (if es (cyc x z y) r.castSucc = e then pe X n 0 x z y else 0) else 0)
                (fun s _ => by split_ifs <;> first | exact hpe z | exact le_rfl) h5
              rw [if_pos hr, if_pos rfl] at a2
              linarith
          linarith
    · rw [hzero z hs]
      split_ifs with h
      · exact absurd h.1 hs
      · rw [zero_mul]; linarith
  -- conclusion
  have hcount : ((univ.filter fun z : Fin n → Fin N => TV H₀ H₁ E₀ E₁ x y z).card : ℝ) / D =
      ∑ z : Fin n → Fin N, if TV H₀ H₁ E₀ E₁ x y z then D⁻¹ else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have s1 := sum_le_sum fun z (_ : z ∈ (univ : Finset (Fin n → Fin N))) => hup z
  have s2 := sum_le_sum fun z (_ : z ∈ (univ : Finset (Fin n → Fin N))) => hlow z
  rw [sum_sub_distrib] at s2
  rw [hcount, abs_le]
  obtain ⟨m1, m2⟩ := abs_le.1 hmain
  have hK : 0 ≤ (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) * (E₀.card + E₁.card)) * B := by positivity
  constructor <;> linarith

/-! ## The two instances -/

variable {G A : SimpleGraph (Fin N)} {E : Finset (Sym2 (Fin N))} {x y : Fin N}

lemma valid_true_iff (hn : Even n) (hAG : A ≤ G) (hxy : A.Adj x y) (hxyE : s(x, y) ∉ E) (z : Fin n → Fin N) :
    Valid true G A E x y z ↔ TV (G \ A) A ∅ (insert s(x, y) E) x y z := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun r => ⟨fun he => ⟨?_, fun ha => ?_⟩, fun he => ?_⟩, fun r s hrs h => ?_, fun r => ⟨by simp, ?_⟩⟩
    · have := h1 r.castSucc; rwa [Fin.coeSucc_eq_succ] at this
    · have := h2 r.castSucc
      rw [Fin.coeSucc_eq_succ, Fin.val_castSucc] at this
      exact (Nat.not_odd_iff_even.2 he) ((this.1 ha).2 rfl)
    · have := h2 r.castSucc
      rw [Fin.coeSucc_eq_succ, Fin.val_castSucc] at this
      exact this.2 ⟨fun _ => rfl, fun _ => Nat.not_even_iff_odd.1 he⟩
    · exact hrs.ne (Fin.castSucc_injective _ (h3 h))
    · rw [mem_insert, not_or]
      refine ⟨fun h => ?_, h4 r⟩
      rw [← es_last hn x y z] at h
      exact (Fin.castSucc_lt_last r).ne (h3 h)
  · rintro ⟨h1, h2, h3⟩
    have hG : ∀ i, G.Adj (cyc x z y i) (cyc x z y (i + 1)) := by
      intro i
      induction i using Fin.lastCases with
      | last => rw [(closing_step hn x y z).1, cyc_last]; exact (hAG hxy).symm
      | cast r =>
        rw [Fin.coeSucc_eq_succ]
        by_cases he : Even r.val
        · exact ((h1 r).1 he).1
        · exact hAG ((h1 r).2 he)
    refine ⟨hG, fun i => ?_, fun i j => ?_, fun r h => (h3 r).2 (mem_insert_of_mem h)⟩
    · induction i using Fin.lastCases with
      | last =>
        rw [(closing_step hn x y z).1, cyc_last]
        exact ⟨fun _ => ⟨fun _ => rfl, fun _ => (closing_step hn x y z).2⟩, fun _ => hxy.symm⟩
      | cast r =>
        rw [Fin.coeSucc_eq_succ, Fin.val_castSucc]
        by_cases he : Even r.val
        · refine ⟨fun ha => absurd ha ((h1 r).1 he).2, fun h => absurd (h.2 rfl) (Nat.not_odd_iff_even.2 he)⟩
        · exact ⟨fun _ => ⟨fun _ => rfl, fun _ => Nat.not_even_iff_odd.1 he⟩, fun _ => (h1 r).2 he⟩
    · have key : ∀ r : Fin (n + 1), es (cyc x z y) r.castSucc ≠ es (cyc x z y) (Fin.last (n + 1)) := by
        intro r h; rw [es_last hn] at h; exact (h3 r).2 (h ▸ mem_insert_self _ _)
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact fun _ => rfl
        | cast s => exact fun h => absurd h.symm (key s)
      | cast r =>
        induction j using Fin.lastCases with
        | last => exact fun h => absurd h (key r)
        | cast s =>
          intro h
          rcases lt_trichotomy r s with h5 | h5 | h5
          · exact absurd h (h2 r s h5)
          · rw [h5]
          · exact absurd h.symm (h2 s r h5)

lemma valid_false_iff (hn : Even n) (hAG : A ≤ G) (hxyG : G.Adj x y) (hxy : ¬A.Adj x y) (z : Fin n → Fin N) :
    Valid false G A E x y z ↔ TV A (G \ A) E {s(x, y)} x y z := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun r => ⟨fun he => ?_, fun he => ⟨?_, fun ha => ?_⟩⟩, fun r s hrs h => ?_, fun r => ⟨h4 r, ?_⟩⟩
    · have := h2 r.castSucc
      rw [Fin.coeSucc_eq_succ, Fin.val_castSucc] at this
      exact this.2 ⟨fun ho => absurd ho (Nat.not_odd_iff_even.2 he), fun h => absurd h (by simp)⟩
    · have := h1 r.castSucc; rwa [Fin.coeSucc_eq_succ] at this
    · have := h2 r.castSucc
      rw [Fin.coeSucc_eq_succ, Fin.val_castSucc] at this
      exact absurd ((this.1 ha).1 (Nat.not_even_iff_odd.1 he)) (by simp)
    · exact hrs.ne (Fin.castSucc_injective _ (h3 h))
    · rw [mem_singleton]
      intro h
      rw [← es_last hn x y z] at h
      exact (Fin.castSucc_lt_last r).ne (h3 h)
  · rintro ⟨h1, h2, h3⟩
    have hG : ∀ i, G.Adj (cyc x z y i) (cyc x z y (i + 1)) := by
      intro i
      induction i using Fin.lastCases with
      | last => rw [(closing_step hn x y z).1, cyc_last]; exact hxyG.symm
      | cast r =>
        rw [Fin.coeSucc_eq_succ]
        by_cases he : Even r.val
        · exact hAG ((h1 r).1 he)
        · exact ((h1 r).2 he).1
    refine ⟨hG, fun i => ?_, fun i j => ?_, fun r => (h3 r).1⟩
    · induction i using Fin.lastCases with
      | last =>
        rw [(closing_step hn x y z).1, cyc_last]
        refine ⟨fun ha => absurd ha.symm hxy, fun h => absurd (h.1 (closing_step hn x y z).2) (by simp)⟩
      | cast r =>
        rw [Fin.coeSucc_eq_succ, Fin.val_castSucc]
        by_cases he : Even r.val
        · exact ⟨fun _ => ⟨fun ho => absurd ho (Nat.not_odd_iff_even.2 he), fun h => absurd h (by simp)⟩, fun _ => (h1 r).1 he⟩
        · exact ⟨fun ha => absurd ha ((h1 r).2 he).2, fun h => absurd (h.1 (Nat.not_even_iff_odd.1 he)) (by simp)⟩
    · have key : ∀ r : Fin (n + 1), es (cyc x z y) r.castSucc ≠ es (cyc x z y) (Fin.last (n + 1)) := by
        intro r h; rw [es_last hn] at h; exact (h3 r).2 (mem_singleton.2 h)
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact fun _ => rfl
        | cast s => exact fun h => absurd h.symm (key s)
      | cast r =>
        induction j using Fin.lastCases with
        | last => exact fun h => absurd h (key r)
        | cast s =>
          intro h
          rcases lt_trichotomy r s with h5 | h5 | h5
          · exact absurd h (h2 r s h5)
          · rw [h5]
          · exact absurd h.symm (h2 s r h5)

/-- A valid sequence of the first kind forces `xy ∈ A`, one of the second kind `xy ∉ A`. -/
lemma valid_closing (hn : Even n) {b : Bool} {z : Fin n → Fin N} (h : Valid b G A E x y z) :
    G.Adj x y ∧ (A.Adj x y ↔ b = true) := by
  have h1 := h.1 (Fin.last (n + 1))
  have h2 := h.2.1 (Fin.last (n + 1))
  rw [(closing_step hn x y z).1, cyc_last] at h1 h2
  refine ⟨h1.symm, ?_⟩
  rw [A.adj_comm, h2]
  have := (closing_step hn x y z).2
  tauto

end

end DenseHost.Switch
