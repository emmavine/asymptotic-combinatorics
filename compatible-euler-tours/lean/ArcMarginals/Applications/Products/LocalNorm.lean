module

public import ArcMarginals.Realization.Statement

@[expose] public section

/-!
# Local norm from degeneracy, and degeneracy of the Hamming graph
-/

namespace Applications.Products

open Finset Realization

variable {V : Type} [DecidableEq V]

/-- Quadratic form of the adjacency matrix on a finite set, by peeling vertices of low degree. -/
lemma adj_form_le (A : V → V → Prop) [DecidableRel A] (hsymm : ∀ x y, A x y → A y x) (hirr : ∀ x, ¬ A x x)
    (U : Finset V) (h : V → ℝ) {d l : ℝ} (hl : 0 < l)
    (hd : ∀ T ⊆ U, T.Nonempty → ∃ v ∈ T, ((T.filter fun y => A v y).card : ℝ) ≤ d)
    (hd0 : 0 ≤ d) :
    ∑ x ∈ U, ∑ y ∈ U, (if A x y then h x * h y else 0) ≤
      l * d * ∑ x ∈ U, h x ^ 2 + l⁻¹ * ∑ x ∈ U, ((U.filter fun y => A x y).card : ℝ) * h x ^ 2 := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨v, hv, hvd⟩ := hd U subset_rfl hne
    set T := U.erase v with hT
    have hTU : T ⊆ U := erase_subset _ _
    have hih := ih T (erase_ssubset hv) fun S hS hSne => hd S (hS.trans hTU) hSne
    have hsplit : ∀ F : V → ℝ, ∑ x ∈ U, F x = F v + ∑ x ∈ T, F x := fun F => (add_sum_erase U F hv).symm
    have hNT : (T.filter fun y => A v y) = U.filter fun y => A v y := by
      ext y
      simp only [hT, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun e => hirr v (e ▸ h2), h1⟩, h2⟩
    set N := T.filter fun y => A v y with hN
    have hlhs : ∑ x ∈ U, ∑ y ∈ U, (if A x y then h x * h y else 0) =
        (∑ x ∈ T, ∑ y ∈ T, if A x y then h x * h y else 0) + ∑ y ∈ N, 2 * h v * h y := by
      rw [hsplit]
      simp only [hsplit fun y => if A _ y then h _ * h y else 0]
      rw [if_neg (hirr _), zero_add, sum_add_distrib]
      have h1 : ∑ y ∈ T, (if A v y then h v * h y else 0) = ∑ y ∈ N, h v * h y := by
        rw [hN, sum_filter]
      have h2 : ∑ x ∈ T, (if A x v then h x * h v else 0) = ∑ y ∈ N, h v * h y := by
        rw [hN, sum_filter]
        refine sum_congr rfl fun x _ => ?_
        by_cases ha : A v x
        · rw [if_pos ha, if_pos (hsymm _ _ ha), mul_comm]
        · rw [if_neg ha, if_neg fun h' => ha (hsymm _ _ h')]
      rw [h1, h2]
      have h3 : ∑ y ∈ N, 2 * h v * h y = ∑ y ∈ N, h v * h y + ∑ y ∈ N, h v * h y := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [h3]; ring
    have hpair : ∑ y ∈ N, 2 * h v * h y ≤ l * d * h v ^ 2 + l⁻¹ * ∑ y ∈ N, h y ^ 2 := by
      have h1 : ∀ y ∈ N, 2 * h v * h y ≤ l * h v ^ 2 + l⁻¹ * h y ^ 2 := fun y _ => by
        have h2 : 0 ≤ l⁻¹ * (l * h v - h y) ^ 2 := mul_nonneg (inv_nonneg.2 hl.le) (sq_nonneg _)
        have e : l⁻¹ * (l * h v - h y) ^ 2 = l * h v ^ 2 + l⁻¹ * h y ^ 2 - 2 * h v * h y := by
          field_simp
          ring
        linarith
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      have hNd : (N.card : ℝ) ≤ d := by rw [hNT]; exact hvd
      have := mul_le_mul_of_nonneg_right hNd (mul_nonneg hl.le (sq_nonneg (h v)))
      linarith
    have hdeg : (∑ x ∈ T, ((T.filter fun y => A x y).card : ℝ) * h x ^ 2) + ∑ y ∈ N, h y ^ 2 ≤
        ∑ x ∈ U, ((U.filter fun y => A x y).card : ℝ) * h x ^ 2 := by
      rw [hN, sum_filter, ← sum_add_distrib, hsplit]
      refine le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (sum_le_sum fun x hx => ?_)
      split_ifs with ha
      · have h1 : (T.filter fun y => A x y).card + 1 ≤ (U.filter fun y => A x y).card := by
          have h2 : insert v (T.filter fun y => A x y) ⊆ U.filter fun y => A x y :=
            insert_subset (mem_filter.2 ⟨hv, hsymm _ _ ha⟩) (filter_subset_filter _ hTU)
          have h3 : v ∉ T.filter fun y => A x y := fun hm => (mem_erase.1 (mem_filter.1 hm).1).1 rfl
          have := card_le_card h2
          rwa [card_insert_of_notMem h3] at this
        have h4 : ((T.filter fun y => A x y).card : ℝ) + 1 ≤ ((U.filter fun y => A x y).card : ℝ) := by
          exact_mod_cast h1
        have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (h x))
        linarith
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset_filter _ hTU))
          (sq_nonneg _)
    rw [hlhs, hsplit (fun x => h x ^ 2)]
    have h5 := mul_le_mul_of_nonneg_left hdeg (inv_nonneg.2 hl.le)
    rw [mul_add] at h5
    rw [mul_add]
    linarith

/-- A nonnegative matrix with entries at most `μ`, supported on a graph of degeneracy `d` and degree `Δ`
(on `S ∪ T`), has local norm at most `4 μ √(d Δ)`. -/
lemma localNorm_of_degenerate (A : V → V → Prop) [DecidableRel A] (hsymm : ∀ x y, A x y → A y x)
    (hirr : ∀ x, ¬ A x x) (W : V → V → ℝ) {μ d Δ : ℝ} (hμ : 0 ≤ μ) (hd0 : 0 < d) (hΔ : 0 < Δ)
    (hW0 : ∀ x y, 0 ≤ W x y) (hW : ∀ x y, W x y ≤ μ) (hsupp : ∀ x y, W x y ≠ 0 → A x y)
    (S T : Finset V)
    (hdeg : ∀ R ⊆ S ∪ T, R.Nonempty → ∃ v ∈ R, ((R.filter fun y => A v y).card : ℝ) ≤ d)
    (hmax : ∀ x, (((S ∪ T).filter fun y => A x y).card : ℝ) ≤ Δ) :
    LocalNormLE W S T (4 * μ * Real.sqrt (d * Δ)) := by
  intro f g
  set U := S ∪ T with hU
  set Ac := ∑ x ∈ S, f x ^ 2 with hA
  set Bc := ∑ y ∈ T, g y ^ 2 with hB
  have hA0 : 0 ≤ Ac := sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ Bc := sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ a b : V → ℝ, ∑ x ∈ S, a x ^ 2 ≤ 1 → ∑ y ∈ T, b y ^ 2 ≤ 1 →
      |∑ x ∈ S, ∑ y ∈ T, W x y * a x * b y| ≤ 4 * μ * Real.sqrt (d * Δ) := by
    intro a b ha hb
    set h : V → ℝ := fun v => Real.sqrt ((if v ∈ S then a v ^ 2 else 0) + if v ∈ T then b v ^ 2 else 0)
      with hh
    have hh0 : ∀ v, 0 ≤ h v := fun v => Real.sqrt_nonneg _
    have hin : ∀ v, 0 ≤ ((if v ∈ S then a v ^ 2 else 0) + if v ∈ T then b v ^ 2 else 0) := fun v =>
      add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    have hha : ∀ x ∈ S, |a x| ≤ h x := fun x hx => by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [if_pos hx]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    have hhb : ∀ y ∈ T, |b y| ≤ h y := fun y hy => by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [if_pos hy]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    have hsum : ∑ v ∈ U, h v ^ 2 ≤ 2 := by
      have h1 : ∀ v, h v ^ 2 = (if v ∈ S then a v ^ 2 else 0) + if v ∈ T then b v ^ 2 else 0 := fun v =>
        Real.sq_sqrt (hin v)
      simp only [h1, sum_add_distrib, sum_ite_mem]
      rw [inter_eq_right.2 (by rw [hU]; exact subset_union_left),
        inter_eq_right.2 (by rw [hU]; exact subset_union_right)]
      linarith
    set l : ℝ := Real.sqrt (Δ / d) with hl
    have hl0 : 0 < l := Real.sqrt_pos.2 (div_pos hΔ hd0)
    have hform := adj_form_le A hsymm hirr U h hl0 hdeg hd0.le
    have hdegn : ∑ x ∈ U, ((U.filter fun y => A x y).card : ℝ) * h x ^ 2 ≤ Δ * ∑ x ∈ U, h x ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hmax x) (sq_nonneg _)
    have hlnd : l * d = Real.sqrt (d * Δ) ∧ l⁻¹ * Δ = Real.sqrt (d * Δ) := by
      have h1 : l = Real.sqrt Δ / Real.sqrt d := by rw [hl, Real.sqrt_div hΔ.le]
      have h2 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
      have h3 : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.2 hΔ).ne'
      have h4 := Real.mul_self_sqrt hd0.le
      have h5 := Real.mul_self_sqrt hΔ.le
      rw [Real.sqrt_mul hd0.le, h1]
      constructor
      · rw [div_mul_eq_mul_div, div_eq_iff h2]; linear_combination -Real.sqrt Δ * h4
      · rw [inv_div, div_mul_eq_mul_div, div_eq_iff h3]; linear_combination -Real.sqrt d * h5
    have hQ : ∑ x ∈ U, ∑ y ∈ U, (if A x y then h x * h y else 0) ≤ 4 * Real.sqrt (d * Δ) := by
      refine hform.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hdegn (inv_nonneg.2 hl0.le)
      rw [← mul_assoc, hlnd.2] at h1
      rw [hlnd.1]
      have h2 := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg (d * Δ))
      linarith
    have hb1 : |∑ x ∈ S, ∑ y ∈ T, W x y * a x * b y| ≤
        μ * ∑ x ∈ U, ∑ y ∈ U, (if A x y then h x * h y else 0) := by
      have h1 : ∀ x ∈ S, ∀ y ∈ T, |W x y * a x * b y| ≤ μ * (if A x y then h x * h y else 0) := by
        intro x hx y hy
        rw [abs_mul, abs_mul, abs_of_nonneg (hW0 x y)]
        split_ifs with h2
        · rw [mul_assoc]
          exact mul_le_mul (hW x y) (mul_le_mul (hha x hx) (hhb y hy) (abs_nonneg _) (hh0 _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hμ
        · have : W x y = 0 := by_contra fun c => h2 (hsupp x y c)
          simp [this]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      have h3 : ∀ x y : V, 0 ≤ μ * (if A x y then h x * h y else 0) := fun x y =>
        mul_nonneg hμ (by split_ifs; exacts [mul_nonneg (hh0 _) (hh0 _), le_rfl])
      refine (sum_le_sum fun x hx => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (by rw [hU]; exact subset_union_left) fun x _ _ => ?_)
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [mul_sum]
        exact (sum_le_sum fun y hy => h1 x hx y hy).trans
          (sum_le_sum_of_subset_of_nonneg (by rw [hU]; exact subset_union_right) fun y _ _ => h3 x y)
      · rw [mul_sum]; exact sum_nonneg fun y _ => h3 x y
    refine hb1.trans ((mul_le_mul_of_nonneg_left hQ hμ).trans_eq ?_)
    ring
  -- reduction to the normalized case
  rcases hA0.eq_or_lt with hA1 | hApos
  · have hf : ∀ x ∈ S, f x = 0 := fun x hx => by
      have := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (f x)).1 (hA.symm.trans hA1.symm) x hx
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [sum_eq_zero fun x hx => sum_eq_zero fun y _ => by rw [hf x hx, mul_zero, zero_mul], ← hA1]
    simp
  rcases hB0.eq_or_lt with hB1 | hBpos
  · have hg : ∀ y ∈ T, g y = 0 := fun y hy => by
      have := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (g y)).1 (hB.symm.trans hB1.symm) y hy
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [sum_eq_zero fun x _ => sum_eq_zero fun y hy => by rw [hg y hy, mul_zero], ← hB1]
    simp
  set sa := Real.sqrt Ac with hsa
  set sb := Real.sqrt Bc with hsb
  have hsa0 : 0 < sa := Real.sqrt_pos.2 hApos
  have hsb0 : 0 < sb := Real.sqrt_pos.2 hBpos
  have hk := key (fun x => f x / sa) (fun y => g y / sb)
    (by simp only [div_pow, ← sum_div]; rw [← hA, hsa, Real.sq_sqrt hA0, div_self hApos.ne'])
    (by simp only [div_pow, ← sum_div]; rw [← hB, hsb, Real.sq_sqrt hB0, div_self hBpos.ne'])
  have e : ∑ x ∈ S, ∑ y ∈ T, W x y * (f x / sa) * (g y / sb) =
      (∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y) / (sa * sb) := by
    simp only [sum_div]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e, abs_div, abs_of_pos (mul_pos hsa0 hsb0), div_le_iff₀ (mul_pos hsa0 hsb0)] at hk
  have h5 := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs, mul_pow _ (sa * sb), mul_pow sa, hsa, hsb, Real.sq_sqrt hA0, Real.sq_sqrt hB0] at h5
  exact h5.trans_eq (by ring)

/-! ## The Hamming graph -/

variable {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Two words differ in exactly one coordinate. -/
def Hamming (x y : ∀ i, α i) : Prop := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → y j = x j

instance : DecidableRel (Hamming (α := α)) := fun x y => by unfold Hamming; infer_instance

lemma Hamming.symm {x y : ∀ i, α i} (h : Hamming x y) : Hamming y x := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, h1.symm, fun j hj => (h2 j hj).symm⟩

lemma Hamming.irrefl (x : ∀ i, α i) : ¬ Hamming x x := fun ⟨_, h, _⟩ => h rfl

/-- Degeneracy of the Hamming graph. -/
lemma hamming_degenerate {b : ℕ} (hb1 : 1 ≤ b) (hb : ∀ i, Fintype.card (α i) ≤ b)
    (U : Finset (∀ i, α i)) (hU : U.Nonempty) :
    ∃ v ∈ U, ((U.filter fun y => Hamming v y).card : ℝ) ≤ ((b : ℝ) - 1) * Real.logb 2 U.card := by
  have hbR : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    linarith
  induction U using Finset.strongInduction with
  | _ U ih =>
    by_cases h1 : ∀ x ∈ U, ∀ y ∈ U, x = y
    · obtain ⟨v, hv⟩ := hU
      refine ⟨v, hv, ?_⟩
      have : (U.filter fun y => Hamming v y) = ∅ :=
        filter_eq_empty_iff.2 fun y hy c => Hamming.irrefl v (h1 v hv y hy ▸ c)
      rw [this, card_empty, Nat.cast_zero]
      exact mul_nonneg hbR (Real.logb_nonneg one_lt_two (by exact_mod_cast card_pos.2 ⟨v, hv⟩))
    push Not at h1
    obtain ⟨x, hx, y, hy, hxy⟩ := h1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    set layer : α i → Finset (∀ i, α i) := fun a => U.filter fun z => z i = a with hlayer
    obtain ⟨a, haU, hsmall⟩ : ∃ a, (layer a).Nonempty ∧ 2 * (layer a).card ≤ U.card := by
      have hdisj : Disjoint (layer (x i)) (layer (y i)) := disjoint_left.2 fun z h1 h2 =>
        hi ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
      have hle : (layer (x i)).card + (layer (y i)).card ≤ U.card := by
        rw [← card_union_of_disjoint hdisj]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      rcases le_total (layer (x i)).card (layer (y i)).card with h | h
      · exact ⟨x i, ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩, by omega⟩
      · exact ⟨y i, ⟨y, mem_filter.2 ⟨hy, rfl⟩⟩, by omega⟩
    have hss : layer a ⊂ U := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      have := card_le_card h
      have := card_pos.2 haU
      omega
    obtain ⟨v, hv, hvd⟩ := ih (layer a) hss haU
    have hvU : v ∈ U := (mem_filter.1 hv).1
    have hva : v i = a := (mem_filter.1 hv).2
    refine ⟨v, hvU, ?_⟩
    have hsub : (U.filter fun y => Hamming v y) ⊆
        ((layer a).filter fun y => Hamming v y) ∪ (univ.erase a).image fun c => Function.update v i c := by
      intro z hz
      obtain ⟨hzU, hzv⟩ := mem_filter.1 hz
      rw [mem_union]
      by_cases hza : z i = a
      · exact Or.inl (mem_filter.2 ⟨mem_filter.2 ⟨hzU, hza⟩, hzv⟩)
      refine Or.inr (mem_image.2 ⟨z i, mem_erase.2 ⟨hza, mem_univ _⟩, ?_⟩)
      obtain ⟨j, -, h2⟩ := hzv
      have hij : i = j := by
        by_contra c
        exact hza ((h2 i c).trans hva)
      subst hij
      exact (Function.eq_update_iff.2 ⟨rfl, h2⟩).symm
    have hcard : (U.filter fun y => Hamming v y).card ≤ ((layer a).filter fun y => Hamming v y).card + (b - 1) := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
      refine card_image_le.trans ?_
      rw [card_erase_of_mem (mem_univ _), card_univ]
      exact Nat.sub_le_sub_right (hb i) 1
    have hR : ((U.filter fun y => Hamming v y).card : ℝ) ≤
        (((layer a).filter fun y => Hamming v y).card : ℝ) + ((b : ℝ) - 1) := by
      have := (Nat.cast_le (α := ℝ)).2 hcard
      rwa [Nat.cast_add, Nat.cast_sub hb1, Nat.cast_one] at this
    have hlog : Real.logb 2 (layer a).card + 1 ≤ Real.logb 2 U.card := by
      have h0 : (0 : ℝ) < (layer a).card := by exact_mod_cast card_pos.2 haU
      have h2 : (2 : ℝ) * (layer a).card ≤ U.card := by exact_mod_cast hsmall
      have := Real.logb_le_logb_of_le one_lt_two (mul_pos two_pos h0) h2
      rwa [Real.logb_mul two_ne_zero h0.ne', Real.logb_self_eq_one one_lt_two, add_comm] at this
    have := mul_le_mul_of_nonneg_left hlog hbR
    linarith

end Applications.Products
