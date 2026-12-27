module

public import OneFactorizations.MiddleDegree.Fourier

@[expose] public section

/-!
# The region far from `0` and `π`
-/

namespace OneFactorizations.MiddleDegree

open Finset MeasureTheory Real Filter
open scoped Classical Topology

noncomputable section

variable {N : ℕ}

/-- The cut-off angle. -/
def dl : ℝ := 1 / 2

/-- The proportion of `∑ cos` used in the splitting. -/
def et : ℝ := (1 - Real.cos (dl / 2)) / 4

/-- The bound on a cross factor. -/
def cc : ℝ := Real.cos (dl / 4)

def Cs (θ : Fin N → ℝ) : ℝ := ∑ j, Real.cos (θ j)

/-- The scale of the Gaussian integral. -/
def Zs (N : ℕ) : ℝ := Real.sqrt (8 * π / ((N : ℝ) - 2)) ^ N

lemma et_pos : 0 < et := by
  unfold et dl
  have : Real.cos (1 / 2 / 2) < 1 := by
    refine lt_of_lt_of_eq ?_ Real.cos_zero
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith [Real.pi_gt_three])
      (by norm_num)
  linarith

lemma cc_pos : 0 < cc := by
  unfold cc dl
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

lemma cc_lt_one : cc < 1 := by
  unfold cc dl
  refine lt_of_lt_of_eq ?_ Real.cos_zero
  exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith [Real.pi_gt_three])
    (by norm_num)

lemma abs_cos_half_le_exp_cos (u : ℝ) : |Real.cos (u / 2)| ≤ Real.exp (-(1 - Real.cos u) / 4) := by
  have h : Real.cos (u / 2) ^ 2 = 1 - (1 - Real.cos u) / 2 := by
    rw [Real.cos_sq, show 2 * (u / 2) = u by ring]; ring
  have h1 : Real.cos (u / 2) ^ 2 ≤ Real.exp (-(1 - Real.cos u) / 4) ^ 2 := by
    rw [h, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (-(1 - Real.cos u) / 2)
    rw [show ((2 : ℕ) : ℝ) * (-(1 - Real.cos u) / 4) = -(1 - Real.cos u) / 2 by push_cast; ring]
    linarith
  exact abs_le_of_sq_le_sq h1 (Real.exp_pos _).le

lemma sum_pairs_sym (N : ℕ) (f : Fin N → Fin N → ℝ) (hf : ∀ a b, f a b = f b a) :
    2 * ∑ p ∈ pairs N, f p.1 p.2 = (∑ a, ∑ b, f a b) - ∑ a, f a a := by
  have h0 : (∑ a, ∑ b, f a b) = ∑ p : Fin N × Fin N, f p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin N × Fin N => f p.1 p.2)).symm
  have h1 := sum_filter_add_sum_filter_not (univ : Finset (Fin N × Fin N)) (fun p => p.1 < p.2)
    (fun p => f p.1 p.2)
  have h2 := sum_filter_add_sum_filter_not
    ((univ : Finset (Fin N × Fin N)).filter fun p => ¬ p.1 < p.2) (fun p => p.1 = p.2)
    (fun p => f p.1 p.2)
  have d : ∑ p ∈ ((univ : Finset (Fin N × Fin N)).filter fun p => ¬ p.1 < p.2).filter
      (fun p => p.1 = p.2), f p.1 p.2 = ∑ a, f a a := by
    have e : ((univ : Finset (Fin N × Fin N)).filter fun p => ¬ p.1 < p.2).filter
        (fun p => p.1 = p.2) = univ.image fun a => (a, a) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨_, rfl⟩; exact ⟨a, rfl, rfl⟩
      · rintro ⟨c, rfl, rfl⟩; exact ⟨lt_irrefl _, rfl⟩
    rw [e, sum_image]
    intro a _ b _ h
    exact (Prod.mk.inj h).1
  have g : ∑ p ∈ ((univ : Finset (Fin N × Fin N)).filter fun p => ¬ p.1 < p.2).filter
      (fun p => ¬ p.1 = p.2), f p.1 p.2 = ∑ p ∈ pairs N, f p.1 p.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => Prod.swap_swap _)
      (fun _ _ => Prod.swap_swap _) (fun p _ => hf _ _)
    · rintro ⟨a, b⟩ h
      simp only [pairs, mem_filter, mem_univ, true_and, Prod.swap] at h ⊢
      exact lt_of_le_of_ne (not_lt.1 h.1) (Ne.symm h.2)
    · rintro ⟨a, b⟩ h
      simp only [pairs, mem_filter, mem_univ, true_and, Prod.swap] at h ⊢
      exact ⟨lt_asymm h, h.ne'⟩
  have p : ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2 =
      ∑ p ∈ pairs N, f p.1 p.2 := rfl
  rw [h0]
  linarith

lemma abs_Pc (θ : Fin N → ℝ) : |Pc θ| = ∏ p ∈ pairs N, |Real.cos ((θ p.1 + θ p.2) / 2)| :=
  abs_prod _ _

/-- When `|∑ cos θ|` is not close to `N`, the product is at most `exp(-c N²)`. -/
lemma Pc_far (θ : Fin N → ℝ) (h : |Cs θ| ≤ (1 - et) * N) :
    |Pc θ| ≤ Real.exp (-(et * (N : ℝ) ^ 2 - 2 * N) / 8) := by
  set D : ℝ := ∑ p ∈ pairs N, (1 - Real.cos (θ p.1 + θ p.2)) with hD
  have h1 : |Pc θ| ≤ Real.exp (-D / 4) := by
    rw [abs_Pc, hD, ← sum_neg_distrib, sum_div, Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => abs_cos_half_le_exp_cos _
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have h2 := sum_pairs_sym N (fun a b => 1 - Real.cos (θ a + θ b))
    (fun a b => by rw [add_comm (θ a)])
  set V : ℝ := ∑ j, Real.sin (θ j) with hV
  have h3 : (∑ a : Fin N, ∑ b : Fin N, (1 - Real.cos (θ a + θ b))) =
      (N : ℝ) ^ 2 - (Cs θ ^ 2 - V ^ 2) := by
    have e : Cs θ ^ 2 - V ^ 2 = ∑ a : Fin N, ∑ b : Fin N, Real.cos (θ a + θ b) := by
      unfold Cs
      rw [hV, sq, sq, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun b _ => (Real.cos_add _ _).symm
    rw [e]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have h4 : ∑ a : Fin N, (1 - Real.cos (θ a + θ a)) ≤ 2 * N := by
    refine (sum_le_sum (g := fun _ => (2 : ℝ)) fun a _ => ?_).trans (le_of_eq ?_)
    · have := Real.neg_one_le_cos (θ a + θ a); linarith
    · simp [mul_comm]
  have h5 : Cs θ ^ 2 ≤ ((1 - et) * N) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h6 : et ≤ 1 := by
    unfold et
    have := Real.neg_one_le_cos (dl / 2)
    linarith
  have h7 : et * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 - ((1 - et) * N) ^ 2 := by
    have : 0 ≤ et * (1 - et) * (N : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg et_pos.le (by linarith)) (sq_nonneg _)
    nlinarith
  rw [h3] at h2
  have : et * (N : ℝ) ^ 2 - 2 * N ≤ 2 * D := by
    rw [hD]
    nlinarith [sq_nonneg V]
  linarith

/-- The majorant attached to the set `B` of the angles far from `0`. -/
def hB (B : Finset (Fin N)) (θ : Fin N → ℝ) : ℝ :=
  cc ^ (B.card * (3 * N / 4)) * ∏ j, if j ∈ B then 1 else
    Real.exp (-((((N - B.card : ℕ) : ℝ) - 2) / 8) * θ j ^ 2)

lemma hB_nonneg (B : Finset (Fin N)) (θ : Fin N → ℝ) : 0 ≤ hB B θ := by
  unfold hB
  refine mul_nonneg (pow_nonneg cc_pos.le _) (prod_nonneg fun j _ => ?_)
  split_ifs
  · exact zero_le_one
  · exact (Real.exp_pos _).le

lemma abs_cos_le_of_mem {a t : ℝ} (ha : 0 ≤ a) (h1 : a ≤ t) (h2 : t ≤ π - a) :
    |Real.cos t| ≤ Real.cos a := by
  rw [abs_le]
  refine ⟨?_, Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) h1⟩
  have := Real.cos_le_cos_of_nonneg_of_le_pi (x := t) (y := π - a) (by linarith) (by linarith) h2
  rw [Real.cos_pi_sub] at this
  exact this

lemma abs_cos_half_le_gauss {u : ℝ} (hu : |u| ≤ 1) :
    |Real.cos (u / 2)| ≤ Real.exp (-(u ^ 2) / 8) := by
  set x := u / 2 with hx
  have hx1 : |x| ≤ 1 / 2 := by
    rw [hx, abs_div, abs_two]; linarith
  have e : -(u ^ 2) / 8 = -(x ^ 2 / 2) := by rw [hx]; ring
  rw [e]
  have h0 : 0 ≤ Real.cos x :=
    (Real.cos_pos_of_le_one (hx1.trans (by norm_num))).le
  rw [abs_of_nonneg h0]
  have h1 := Real.cos_bound (x := x) (hx1.trans (by norm_num))
  set y : ℝ := x ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hy1 : |-y| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg hy0, hy]; linarith
  have h2 := Real.exp_bound hy1 (n := 3) (by norm_num)
  rw [abs_neg, abs_of_nonneg hy0] at h2
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_mul, Nat.cast_add, Nat.succ_eq_add_one, pow_zero, pow_one] at h2
  norm_num at h2
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).1
  have h5 : |x| ^ 4 = (x ^ 2) ^ 2 := by rw [← sq_abs x]; ring
  rw [h5] at h3
  have h6 : y = x ^ 2 / 2 := hy
  have hz : 0 ≤ x ^ 2 := sq_nonneg x
  have h7 : (x ^ 2) ^ 3 ≤ (x ^ 2) ^ 2 / 4 := by nlinarith [sq_nonneg (x ^ 2)]
  rw [h6] at h4 ⊢
  nlinarith

/-- The pointwise bound when `∑ cos θ` is close to `N`. -/
lemma Pc_near (hN : 16 ≤ N) (θ : Fin N → ℝ) (hθ : θ ∈ box N) (hC : (1 - et) * N ≤ Cs θ)
    (hA : ¬ ∀ j, |θ j| ≤ dl) :
    ∃ B : Finset (Fin N), B.Nonempty ∧ 4 * B.card ≤ N ∧ |Pc θ| ≤ hB B θ := by
  have hbox : ∀ j, |θ j| ≤ π := by
    intro j
    have := hθ j (Set.mem_univ j)
    exact abs_le.2 ⟨this.1.le, this.2⟩
  set B := univ.filter fun j => dl < |θ j| with hBdef
  set B' := univ.filter fun j => dl / 2 < |θ j| with hB'
  have hsum : ∑ j, (1 - Real.cos (θ j)) ≤ et * N := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    unfold Cs at hC
    linarith
  have hB'card : 4 * B'.card ≤ N := by
    have h1 : (B'.card : ℝ) * (1 - Real.cos (dl / 2)) ≤ et * N := by
      refine le_trans ?_ hsum
      rw [← nsmul_eq_mul, ← sum_const]
      refine le_trans (sum_le_sum fun j hj => ?_)
        (sum_le_sum_of_subset_of_nonneg (subset_univ B') fun j _ _ => ?_)
      · rw [hB', mem_filter] at hj
        have := Real.cos_le_cos_of_nonneg_of_le_pi (x := dl / 2) (y := |θ j|)
          (by unfold dl; norm_num) (hbox j) hj.2.le
        rw [Real.cos_abs] at this
        linarith
      · have := Real.cos_le_one (θ j); linarith
    have h2 : 0 < 1 - Real.cos (dl / 2) := by
      have := et_pos; unfold et at this; linarith
    have h3 : (B'.card : ℝ) * 4 ≤ N := by
      have e : et * N = (N : ℝ) / 4 * (1 - Real.cos (dl / 2)) := by unfold et; ring
      rw [e] at h1
      have := le_of_mul_le_mul_right h1 h2
      linarith
    have : B'.card * 4 ≤ N := by exact_mod_cast h3
    omega
  have hsub : B ⊆ B' := by
    intro j hj
    rw [hBdef, mem_filter] at hj
    rw [hB', mem_filter]
    refine ⟨mem_univ _, lt_of_le_of_lt ?_ hj.2⟩
    unfold dl; norm_num
  have hBcard : 4 * B.card ≤ N := le_trans (Nat.mul_le_mul_left _ (card_le_card hsub)) hB'card
  have hne : B.Nonempty := by
    push Not at hA
    obtain ⟨j, hj⟩ := hA
    exact ⟨j, by rw [hBdef, mem_filter]; exact ⟨mem_univ _, hj⟩⟩
  refine ⟨B, hne, hBcard, ?_⟩
  set G : Finset (Fin N) := univ \ B with hG
  set G0 : Finset (Fin N) := univ \ B' with hG0
  have hGcard : G.card = N - B.card := by
    rw [hG, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hG0card : 3 * N / 4 ≤ G0.card := by
    rw [hG0, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  -- the pairs inside `G` and the pairs between `B` and `G0`
  set P1 := (pairs N).filter fun p => p.1 ∈ G ∧ p.2 ∈ G with hP1
  set Q1 := (B ×ˢ G0).image fun q => if q.1 < q.2 then (q.1, q.2) else (q.2, q.1) with hQ1
  have hdisjBG : ∀ j ∈ G0, j ∉ B := by
    intro j hj h
    rw [hG0, Finset.mem_sdiff] at hj
    exact hj.2 (hsub h)
  have hQsub : Q1 ⊆ pairs N := by
    intro p hp
    rw [hQ1, mem_image] at hp
    obtain ⟨⟨a, b⟩, hq, rfl⟩ := hp
    rw [mem_product] at hq
    have hab : a ≠ b := fun h => hdisjBG b hq.2 (h ▸ hq.1)
    dsimp only
    split_ifs with h
    · simpa [pairs] using h
    · simpa [pairs] using lt_of_le_of_ne (not_lt.1 h) hab.symm
  have hdisj : Disjoint P1 Q1 := by
    rw [disjoint_left]
    intro p hp hq
    rw [hP1, mem_filter] at hp
    rw [hQ1, mem_image] at hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
    rw [mem_product] at hab
    have ha : a ∉ G := by
      rw [hG, Finset.mem_sdiff]; exact fun h => h.2 hab.1
    dsimp only at hp
    split_ifs at hp
    · exact ha hp.2.1
    · exact ha hp.2.2
  have hQcard : Q1.card = B.card * G0.card := by
    rw [hQ1, card_image_of_injOn, card_product]
    rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
    rw [mem_coe, mem_product] at h h'
    dsimp only at e
    split_ifs at e
    · exact e
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact absurd (e1 ▸ h.1) (hdisjBG d h'.2)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact absurd (e2 ▸ h.1) (hdisjBG d h'.2)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [e1, e2]
  set f : Fin N × Fin N → ℝ := fun p => |Real.cos ((θ p.1 + θ p.2) / 2)| with hf
  have step1 : |Pc θ| ≤ (∏ p ∈ P1, f p) * ∏ p ∈ Q1, f p := by
    rw [abs_Pc, ← prod_union hdisj]
    have hu : P1 ∪ Q1 ⊆ pairs N := union_subset (filter_subset _ _) hQsub
    rw [← prod_sdiff hu]
    refine mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) ?_
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _
  have stepQ : ∏ p ∈ Q1, f p ≤ cc ^ (B.card * (3 * N / 4)) := by
    have h1 : ∏ p ∈ Q1, f p ≤ ∏ p ∈ Q1, cc := by
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
      rw [hQ1, mem_image] at hp
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
      rw [mem_product] at hab
      have e : f (if a < b then (a, b) else (b, a)) = |Real.cos ((θ a + θ b) / 2)| := by
        split_ifs
        · rfl
        · simp only [hf, add_comm (θ b)]
      dsimp only
      rw [e]
      have ha : dl < |θ a| := by
        have := hab.1; rw [hBdef, mem_filter] at this; exact this.2
      have hb : |θ b| ≤ dl / 2 := by
        have := hab.2
        rw [hG0, Finset.mem_sdiff, hB', mem_filter, not_and, not_lt] at this
        exact this.2 (mem_univ _)
      have hapi := hbox a
      have h1 := abs_sub_abs_le_abs_add (θ a) (θ b)
      have h2 := abs_add_le (θ a) (θ b)
      have h3 : |Real.cos ((θ a + θ b) / 2)| = |Real.cos (|θ a + θ b| / 2)| := by
        rw [← Real.cos_abs ((θ a + θ b) / 2), abs_div, abs_two]
      rw [h3]
      unfold cc
      have hp := Real.pi_gt_three
      unfold dl at ha hb ⊢
      refine abs_cos_le_of_mem (by norm_num) ?_ ?_
      · linarith
      · linarith
    refine h1.trans ?_
    rw [prod_const, hQcard]
    exact pow_le_pow_of_le_one cc_pos.le cc_lt_one.le (Nat.mul_le_mul_left _ hG0card)
  have hGmem : ∀ j, j ∈ G → |θ j| ≤ dl := by
    intro j hj
    rw [hG, Finset.mem_sdiff, hBdef, mem_filter, not_and, not_lt] at hj
    exact hj.2 (mem_univ _)
  have stepP : ∏ p ∈ P1, f p ≤
      ∏ j, if j ∈ B then 1 else
        Real.exp (-((((N - B.card : ℕ) : ℝ) - 2) / 8) * θ j ^ 2) := by
    have h1 : ∏ p ∈ P1, f p ≤ Real.exp (∑ p ∈ P1, -((θ p.1 + θ p.2) ^ 2) / 8) := by
      rw [Real.exp_sum]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
      rw [hP1, mem_filter] at hp
      refine abs_cos_half_le_gauss ((abs_add_le _ _).trans ?_)
      have h1 := hGmem _ hp.2.1
      have h2 := hGmem _ hp.2.2
      unfold dl at h1 h2
      linarith
    refine h1.trans ?_
    have e : (∏ j, if j ∈ B then (1 : ℝ) else
        Real.exp (-((((N - B.card : ℕ) : ℝ) - 2) / 8) * θ j ^ 2)) =
        Real.exp (∑ j ∈ G, -((((N - B.card : ℕ) : ℝ) - 2) / 8) * θ j ^ 2) := by
      rw [prod_ite, prod_const_one, one_mul, Real.exp_sum]
      refine prod_congr ?_ fun _ _ => rfl
      ext j; simp [hG]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    set g : Fin N → ℝ := fun j => if j ∈ G then 1 else 0 with hg
    have s := sum_pairs_sym N (fun a b => g a * g b * (θ a + θ b) ^ 2)
      (fun a b => by rw [add_comm (θ a)]; ring)
    have s1 : ∑ p ∈ pairs N, g p.1 * g p.2 * (θ p.1 + θ p.2) ^ 2 =
        ∑ p ∈ P1, (θ p.1 + θ p.2) ^ 2 := by
      rw [hP1, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      simp only [hg]
      by_cases h1 : p.1 ∈ G <;> by_cases h2 : p.2 ∈ G <;> simp [h1, h2]
    have gs : ∀ F : Fin N → ℝ, ∑ a, g a * F a = ∑ a ∈ G, F a := by
      intro F
      simp only [hg, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    have s2 : (∑ a, ∑ b, g a * g b * (θ a + θ b) ^ 2) =
        2 * (G.card : ℝ) * (∑ a ∈ G, θ a ^ 2) + 2 * (∑ a ∈ G, θ a) ^ 2 := by
      have e1 : ∀ a, ∑ b, g a * g b * (θ a + θ b) ^ 2 =
          g a * ((G.card : ℝ) * θ a ^ 2 + 2 * θ a * (∑ b ∈ G, θ b) + ∑ b ∈ G, θ b ^ 2) := by
        intro a
        simp only [mul_assoc (g a)]
        rw [← mul_sum, gs]
        congr 1
        simp only [add_sq, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      simp only [e1]
      rw [gs, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_mul,
        ← mul_sum]
      ring
    have s3 : ∑ a, g a * g a * (θ a + θ a) ^ 2 = 4 * ∑ a ∈ G, θ a ^ 2 := by
      rw [mul_sum, ← gs]
      refine sum_congr rfl fun a _ => ?_
      simp only [hg]
      split_ifs <;> ring
    rw [s1, s2, s3] at s
    rw [← sum_div, sum_neg_distrib, ← mul_sum, ← hGcard]
    nlinarith [sq_nonneg (∑ a ∈ G, θ a)]
  refine step1.trans ?_
  rw [mul_comm]
  unfold hB
  exact mul_le_mul stepQ stepP (prod_nonneg fun _ _ => abs_nonneg _) (pow_nonneg cc_pos.le _)

lemma continuous_hB (B : Finset (Fin N)) : Continuous (hB B) := by
  unfold hB
  refine continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)
  split_ifs
  · exact continuous_const
  · fun_prop

/-- The integral of one majorant. -/
lemma integral_hB_le (hN : 16 ≤ N) (B : Finset (Fin N)) (hBc : 4 * B.card ≤ N) :
    ∫ θ in box N, hB B θ ≤
      cc ^ (B.card * (3 * N / 4)) * (2 * π) ^ B.card *
        Real.sqrt (8 * π / (((N - B.card : ℕ) : ℝ) - 2)) ^ (N - B.card) := by
  set g : ℕ := N - B.card with hg
  set b : ℝ := (((g : ℕ) : ℝ) - 2) / 8 with hb
  have hg3 : 3 ≤ g := by omega
  have hb0 : 0 < b := by
    have : (3 : ℝ) ≤ g := by exact_mod_cast hg3
    rw [hb]; linarith
  have hp := pi_pos
  have h1 : ∫ θ in box N, hB B θ = cc ^ (B.card * (3 * N / 4)) *
      ∏ j : Fin N, ∫ x in Set.Ioc (-π) π, if j ∈ B then (1 : ℝ) else Real.exp (-b * x ^ 2) := by
    unfold hB
    rw [integral_const_mul, volume_box_restrict, ← hg, ← hb,
      integral_fintype_prod_eq_prod
        (f := fun j (x : ℝ) => if j ∈ B then (1 : ℝ) else Real.exp (-b * x ^ 2))]
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg cc_pos.le _)
  have h2 : ∀ j : Fin N,
      (∫ x in Set.Ioc (-π) π, if j ∈ B then (1 : ℝ) else Real.exp (-b * x ^ 2)) ≤
        if j ∈ B then 2 * π else Real.sqrt (π / b) := by
    intro j
    split_ifs
    · simp [show (0 : ℝ) ≤ π + π by positivity, two_mul]
    · rw [← integral_gaussian b]
      exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb0)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  refine (prod_le_prod₀ (fun j _ => ?_) fun j _ => h2 j).trans (le_of_eq ?_)
  · refine integral_nonneg fun x => ?_
    simp only [Pi.zero_apply]
    split_ifs
    · exact zero_le_one
    · exact (Real.exp_pos _).le
  · rw [prod_ite, prod_const, prod_const]
    have e1 : (univ.filter fun j => j ∈ B) = B := by ext; simp
    have e2 : (univ.filter fun j => j ∉ B).card = g := by
      rw [filter_not, e1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have e3 : π / b = 8 * π / ((g : ℝ) - 2) := by
      rw [hb, div_div_eq_mul_div, mul_comm]
    rw [e1, e2, e3]

/-- The small parameter of the far region. -/
def qN (N : ℕ) : ℝ := 2 * π * Real.exp 1 * N * cc ^ (3 * N / 4)

lemma Zs_pos (hN : 16 ≤ N) : 0 < Zs N := by
  have : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  unfold Zs
  have := pi_pos
  positivity

lemma integral_hB_Zs (hN : 16 ≤ N) (B : Finset (Fin N)) (hBc : 4 * B.card ≤ N) :
    ∫ θ in box N, hB B θ ≤ Real.exp 2 * Zs N * qN N ^ B.card := by
  refine (integral_hB_le hN B hBc).trans ?_
  set m := B.card with hm
  set g := N - m with hg
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : 4 * (m : ℝ) ≤ N := by exact_mod_cast hBc
  have hgr : (g : ℝ) = N - m := by
    rw [hg, Nat.cast_sub (by omega)]
  have hg2 : (0 : ℝ) < (g : ℝ) - 2 := by rw [hgr]; linarith
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hp := pi_pos
  have hp3 := pi_gt_three
  set s := Real.sqrt (8 * π / ((N : ℝ) - 2)) with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have h1 : Real.sqrt (8 * π / ((g : ℝ) - 2)) ^ g ≤ Real.exp (m + 2) * s ^ g := by
    have e : 8 * π / ((g : ℝ) - 2) = (1 + (m : ℝ) / ((g : ℝ) - 2)) * (8 * π / ((N : ℝ) - 2)) := by
      have : (N : ℝ) - 2 = ((g : ℝ) - 2) + m := by rw [hgr]; ring
      rw [this]
      have : (g : ℝ) - 2 + m ≠ 0 := by positivity
      have := hg2.ne'
      field_simp
    have hx : (0 : ℝ) ≤ (m : ℝ) / ((g : ℝ) - 2) := div_nonneg (by positivity) hg2.le
    rw [e, Real.sqrt_mul (by linarith), mul_pow, ← hs]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs0.le _)
    have h2 : Real.sqrt (1 + (m : ℝ) / ((g : ℝ) - 2)) ≤
        Real.exp ((m : ℝ) / ((g : ℝ) - 2) / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos ((m : ℝ) / ((g : ℝ) - 2) / 2)).le]
      refine Real.sqrt_le_sqrt ?_
      rw [← Real.exp_nat_mul]
      refine le_trans ?_ (le_of_eq (congrArg Real.exp
        (show (m : ℝ) / ((g : ℝ) - 2) = ((2 : ℕ) : ℝ) * ((m : ℝ) / ((g : ℝ) - 2) / 2) by
          push_cast; ring)))
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 g).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h3 : (g : ℝ) * ((m : ℝ) / ((g : ℝ) - 2) / 2) = m * (g / (2 * ((g : ℝ) - 2))) := by
      have : (g : ℝ) - 2 ≠ 0 := hg2.ne'
      field_simp
    have h4 : (g : ℝ) / (2 * ((g : ℝ) - 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      rw [hgr]; linarith
    rw [h3]
    have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have h5 : 1 ≤ (N : ℝ) * s := by
    have h6 : 1 ≤ (N : ℝ) * s ^ 2 := by
      rw [hs, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ hN2]
      nlinarith
    have h7 : 1 ≤ ((N : ℝ) * s) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg s]
    nlinarith [mul_pos (show (0 : ℝ) < N by linarith) hs0]
  have h8 : s ^ g ≤ Zs N * (N : ℝ) ^ m := by
    have e : Zs N = s ^ g * s ^ m := by
      unfold Zs
      rw [← hs, ← pow_add]
      congr 1; omega
    rw [e, mul_assoc, ← mul_pow, mul_comm s]
    exact le_mul_of_one_le_right (pow_nonneg hs0.le _) (one_le_pow₀ h5)
  calc cc ^ (m * (3 * N / 4)) * (2 * π) ^ m * Real.sqrt (8 * π / ((g : ℝ) - 2)) ^ g
      ≤ cc ^ (m * (3 * N / 4)) * (2 * π) ^ m * (Real.exp (m + 2) * (Zs N * (N : ℝ) ^ m)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans
          (mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le)) ?_
        have := cc_pos
        positivity
    _ = Real.exp 2 * Zs N * qN N ^ m := by
        have e : Real.exp (m + 2) = Real.exp 1 ^ m * Real.exp 2 := by
          rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
        unfold qN
        rw [e, mul_comm m, pow_mul]
        simp only [mul_pow]
        ring

/-- The far part of the integral of `|P|` around `0`. -/
def nearSet (N : ℕ) : Set (Fin N → ℝ) := {θ | (1 - et) * N ≤ Cs θ ∧ ¬ ∀ j, |θ j| ≤ dl}

lemma continuous_Cs : Continuous (Cs (N := N)) := by
  unfold Cs; fun_prop

lemma measurableSet_small : MeasurableSet {θ : Fin N → ℝ | ∀ j, |θ j| ≤ dl} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le (continuous_abs.comp (continuous_apply j)).measurable measurable_const

lemma measurableSet_nearSet : MeasurableSet (nearSet N) :=
  (measurableSet_le measurable_const continuous_Cs.measurable).inter measurableSet_small.compl

lemma integral_nearSet_le (hN : 16 ≤ N) :
    ∫ θ in box N, (nearSet N).indicator (fun θ => |Pc θ|) θ ≤
      Real.exp 2 * Zs N * ((1 + qN N) ^ N - 1) := by
  set S : Finset (Finset (Fin N)) :=
    univ.powerset.filter fun B => B.Nonempty ∧ 4 * B.card ≤ N with hS
  have hint : ∀ B : Finset (Fin N), IntegrableOn (hB B) (box N) :=
    fun B => integrable_box (continuous_hB B)
  have h1 : ∫ θ in box N, (nearSet N).indicator (fun θ => |Pc θ|) θ ≤
      ∫ θ in box N, ∑ B ∈ S, hB B θ := by
    refine setIntegral_mono_on ?_ (integrable_finsetSum _ fun B _ => hint B) ?_ ?_
    · exact (integrable_box continuous_Pc.abs).indicator measurableSet_nearSet
    · exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    · intro θ hθ
      by_cases h : θ ∈ nearSet N
      · rw [Set.indicator_of_mem h]
        obtain ⟨B, hne, hc, hle⟩ := Pc_near hN θ hθ h.1 h.2
        refine hle.trans (single_le_sum (f := fun B => hB B θ) (fun _ _ => hB_nonneg _ _) ?_)
        rw [hS, mem_filter]
        exact ⟨mem_powerset.2 (subset_univ _), hne, hc⟩
      · rw [Set.indicator_of_notMem h]
        exact sum_nonneg fun _ _ => hB_nonneg _ _
  refine h1.trans ?_
  rw [integral_finsetSum _ fun B _ => hint B]
  have hq : 0 ≤ qN N := by
    unfold qN
    have := cc_pos
    have := pi_pos
    positivity
  have hZ := (Zs_pos hN).le
  refine (sum_le_sum (g := fun B => Real.exp 2 * Zs N * qN N ^ B.card) fun B hBS =>
    integral_hB_Zs hN B (mem_filter.1 hBS).2.2).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∑ B ∈ (univ : Finset (Fin N)).powerset, qN N ^ B.card = (1 + qN N) ^ N := by
    have := prod_one_add (ι := Fin N) (f := fun _ => qN N) (s := univ)
    simp only [prod_const, card_univ, Fintype.card_fin] at this
    exact this.symm
  have h3 : ∑ B ∈ S, qN N ^ B.card + 1 ≤
      ∑ B ∈ (univ : Finset (Fin N)).powerset, qN N ^ B.card := by
    have h4 : (∅ : Finset (Fin N)) ∉ S := by
      rw [hS, mem_filter]
      exact fun h => not_nonempty_empty h.2.1
    have h5 := sum_le_sum_of_subset_of_nonneg (f := fun B : Finset (Fin N) => qN N ^ B.card)
      (s := insert ∅ S) (t := (univ : Finset (Fin N)).powerset)
      (insert_subset (mem_powerset.2 (empty_subset _)) (filter_subset _ _))
      (fun _ _ _ => pow_nonneg hq _)
    rw [sum_insert h4, card_empty, pow_zero] at h5
    linarith
  linarith

lemma tendsto_natMul_qN : Tendsto (fun N : ℕ => (N : ℝ) * qN N) atTop (𝓝 0) := by
  set r : ℝ := cc ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg cc_pos.le _
  have hr1 : r < 1 := Real.rpow_lt_one cc_pos.le cc_lt_one (by norm_num)
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1).const_mul (2 * π * Real.exp 1)
  rw [mul_zero] at h
  have hc := cc_pos
  have hp := pi_pos
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ h
  · unfold qN; positivity
  · filter_upwards [eventually_ge_atTop 4] with N hN
    have h1 : cc ^ (3 * N / 4) ≤ r ^ N := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      refine Real.rpow_le_rpow_of_exponent_ge hc cc_lt_one.le ?_
      have : (N : ℝ) * (1 / 2) ≤ ((3 * N / 4 : ℕ) : ℝ) := by
        have h2 : 2 * N ≤ 4 * (3 * N / 4) := by omega
        have : (2 : ℝ) * N ≤ 4 * ((3 * N / 4 : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      linarith
    unfold qN
    have := mul_le_mul_of_nonneg_left h1
      (show (0 : ℝ) ≤ 2 * π * Real.exp 1 * (N : ℝ) ^ 2 by positivity)
    nlinarith

lemma tendsto_near_bound : Tendsto (fun N : ℕ => (1 + qN N) ^ N - 1) atTop (𝓝 0) := by
  have h := ((Real.continuous_exp.tendsto 0).comp tendsto_natMul_qN).sub_const 1
  rw [Real.exp_zero, sub_self] at h
  have hq : ∀ N, 0 ≤ qN N := by
    intro N
    unfold qN
    have := cc_pos
    have := pi_pos
    positivity
  refine squeeze_zero (fun N => ?_) (fun N => ?_) h
  · have := one_le_pow₀ (n := N) (show (1 : ℝ) ≤ 1 + qN N by have := hq N; linarith)
    linarith
  · have h1 : (1 + qN N) ^ N ≤ Real.exp (qN N) ^ N :=
      pow_le_pow_left₀ (by have := hq N; linarith)
        (by rw [add_comm]; exact Real.add_one_le_exp _) N
    rw [← Real.exp_nat_mul] at h1
    simp only [Function.comp]
    linarith

/-- The case `|∑ cos θ|` small, relative to the Gaussian scale. -/
lemma tendsto_far1 :
    Tendsto (fun N : ℕ => (2 * π) ^ N * Real.exp (-(et * (N : ℝ) ^ 2 - 2 * N) / 8) / Zs N)
      atTop (𝓝 0) := by
  have hp := pi_pos
  have hp3 := pi_gt_three
  have he := et_pos
  have hbound : ∀ᶠ N : ℕ in atTop,
      (2 * π) ^ N * Real.exp (-(et * (N : ℝ) ^ 2 - 2 * N) / 8) / Zs N ≤ Real.exp (-(N : ℝ)) := by
    have h1 : ∀ᶠ N : ℕ in atTop, Real.log N ≤ et / 16 * N := by
      have h := (Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < et / 16 by positivity))
      have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
      filter_upwards [h', eventually_ge_atTop 1] with N hN hN1
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      rw [Real.norm_of_nonneg (Real.log_nonneg this), id_eq,
        Real.norm_of_nonneg (Nat.cast_nonneg N)] at hN
      exact hN
    have h2 : ∀ᶠ N : ℕ in atTop, (2 * π + 5 / 4) * 16 / et ≤ (N : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
    filter_upwards [h1, h2, eventually_ge_atTop 16] with N hlog hbig hN
    have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hZ := Zs_pos hN
    rw [div_le_iff₀ hZ]
    have h3 : Real.exp (-(N : ℝ) * Real.log N) ≤ Zs N := by
      have h4 : (N : ℝ)⁻¹ ≤ Real.sqrt (8 * π / ((N : ℝ) - 2)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
          le_div_iff₀ (by linarith)]
        nlinarith
      have h5 := pow_le_pow_left₀ (inv_nonneg.2 hN0.le) h4 N
      unfold Zs
      refine le_trans (le_of_eq ?_) h5
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN0, inv_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
    have h6 : (2 * π) ^ N ≤ Real.exp (2 * π * N) := by
      rw [mul_comm (2 * π), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * π)]) N
    refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 : (N : ℝ) * Real.log N ≤ et / 16 * (N : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlog hN0.le
      nlinarith
    rw [div_le_iff₀ he] at hbig
    have h8 := mul_le_mul_of_nonneg_left hbig hN0.le
    nlinarith
  refine squeeze_zero' ?_ hbound ?_
  · filter_upwards [eventually_ge_atTop 16] with N hN
    have := Zs_pos hN
    positivity
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

end

end OneFactorizations.MiddleDegree
