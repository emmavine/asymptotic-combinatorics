module

public import MatchingPositivity.Harmonic

/-! # The decomposition of the matching numbers of the configuration model -/

@[expose] public section


open Finset

namespace MatchingPositivity

/-- half-edges: `d` at each of the `n` vertices of a side -/
abbrev Pt (n d : ℕ) := Fin n × Fin d

variable {n d : ℕ}

/-- a set of half-edges meeting every vertex at most once -/
def Transversal (S : Finset (Pt n d)) : Prop := Set.InjOn Prod.fst (S : Set (Pt n d))

instance (S : Finset (Pt n d)) : Decidable (Transversal S) :=
  decidable_of_iff (∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y)
    ⟨fun h x hx y hy => h x hx y hy, fun h x hx y hy => h hx hy⟩

/-- the number of matchings with `i` edges in the multigraph of the configuration `π` -/
def mc (π : Equiv.Perm (Pt n d)) (i : ℕ) : ℕ :=
  #{S ∈ slice (Pt n d) i | Transversal S ∧ Transversal (S.map π.toEmbedding)}

/-- the indicator of transversal sets -/
def tr (S : Finset (Pt n d)) : ℝ := if Transversal S then 1 else 0

lemma mc_eq (π : Equiv.Perm (Pt n d)) (i : ℕ) :
    (mc π i : ℝ) = ∑ S ∈ slice (Pt n d) i, tr S * tr (S.map π.toEmbedding) := by
  rw [mc, card_filter]; push_cast
  refine sum_congr rfl fun S _ => ?_
  simp only [tr]; split_ifs <;> simp_all

lemma Transversal.mono {S T : Finset (Pt n d)} (h : Transversal T) (hS : S ⊆ T) : Transversal S :=
  Set.InjOn.mono (by exact_mod_cast hS) h

lemma transversal_insert {x : Pt n d} {Q : Finset (Pt n d)} (hx : x ∉ Q) :
    Transversal (insert x Q) ↔ Transversal Q ∧ x.1 ∉ Q.image Prod.fst := by
  unfold Transversal
  rw [coe_insert, Set.injOn_insert (by simpa using hx)]
  simp

lemma down_tr (Q : Finset (Pt n d)) : down tr Q = ((n : ℝ) - #Q) * d * tr Q := by
  by_cases hQ : Transversal Q
  · have h1 : down tr Q = #{x : Pt n d | x.1 ∉ Q.image Prod.fst} := by
      rw [down, card_filter]; push_cast
      rw [← sum_subset (subset_univ (univ \ Q))]
      · refine sum_congr rfl fun x hx => ?_
        have hx : x ∉ Q := (mem_sdiff.1 hx).2
        simp only [tr, transversal_insert hx, hQ, true_and]
      · intro x _ hx
        have hx : x ∈ Q := by simpa using hx
        rw [if_neg]; simp only [not_not]; exact mem_image_of_mem _ hx
    have h2 : ({x : Pt n d | x.1 ∉ Q.image Prod.fst} : Finset (Pt n d)) =
        (univ \ Q.image Prod.fst) ×ˢ (univ : Finset (Fin d)) := by
      ext x; simp
    have h3 : #(Q.image Prod.fst) = #Q := card_image_of_injOn hQ
    have h4 : #Q ≤ n := by rw [← h3]; simpa using card_le_univ (Q.image Prod.fst)
    rw [h1, h2, card_product, card_sdiff_of_subset (subset_univ _), h3, tr, if_pos hQ]
    simp [Nat.cast_sub h4]
  · rw [tr, if_neg hQ, mul_zero, down]
    refine sum_eq_zero fun x _ => if_neg fun h => hQ (h.mono (subset_insert _ _))

/-- the number of transversal `k`-subsets -/
lemma sum_tr (k : ℕ) : ∑ S ∈ slice (Pt n d) k, (tr S : ℝ) = n.choose k * d ^ k := by
  induction k with
  | zero => simp [tr, Transversal]
  | succ k ih =>
    have h1 := supSum_succ k (tr (n := n) (d := d)) ∅
    have h2 : ∀ i (h : Finset (Pt n d) → ℝ), supSum i h ∅ = ∑ S ∈ slice (Pt n d) i, h S := by
      intro i h; simp [supSum]
    rw [h2, h2] at h1
    have h3 : ∑ Q ∈ slice (Pt n d) k, down tr Q = ((n : ℝ) - k) * d * (n.choose k * d ^ k) := by
      rw [← ih, mul_sum]
      exact sum_congr rfl fun Q hQ => by rw [down_tr, (mem_powersetCard.1 hQ).2]
    rw [h3] at h1
    simp only [card_empty, Nat.cast_zero, sub_zero] at h1
    have h4 : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * ((n : ℝ) - k) := by
      rcases Nat.lt_or_ge n k with h | h
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
      · have := Nat.choose_succ_right_eq n k
        rw [← Nat.cast_sub h]; exact_mod_cast this
    have h5 : ((k : ℝ) + 1) ≠ 0 := by positivity
    refine mul_left_cancel₀ h5 (h1.trans ?_)
    rw [pow_succ]; linear_combination (-(d : ℝ) * d ^ k) * h4

/-- coefficients of the harmonic part -/
noncomputable def cf (n d k j : ℕ) : ℝ :=
  ∏ s ∈ Ico j k, (-(((n : ℝ) - s) * d) / ((n : ℝ) * d - k + 1 - s))

/-- the harmonic part of level `k` of the indicator -/
noncomputable def gh (n d k : ℕ) (S : Finset (Pt n d)) : ℝ :=
  ∑ j ∈ range (k + 1), cf n d k j * lift j tr S

lemma card_Pt : Fintype.card (Pt n d) = n * d := by simp

lemma cf_self (k : ℕ) : cf n d k k = 1 := by simp [cf]

lemma cf_step {k j : ℕ} (hjk : j < k) (hk : 2 * k ≤ n * d) :
    cf n d k j * ((n : ℝ) * d - k + 1 - j) + cf n d k (j + 1) * (((n : ℝ) - j) * d) = 0 := by
  have h : (n : ℝ) * d - k + 1 - j ≠ 0 := by
    have h1 : (2 : ℝ) * k ≤ n * d := by exact_mod_cast hk
    have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    have : 0 < (n : ℝ) * d - k + 1 - j := by linarith
    exact this.ne'
  rw [cf, prod_eq_prod_Ico_succ_bot hjk, ← cf]
  field_simp; ring

lemma down_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Pt n d) → ℝ) (Q : Finset (Pt n d)) :
    down (fun S => ∑ a ∈ s, f a S) Q = ∑ a ∈ s, down (f a) Q := by
  unfold down; exact sum_comm

lemma down_smul (a : ℝ) (f : Finset (Pt n d) → ℝ) (Q : Finset (Pt n d)) :
    down (fun S => a * f S) Q = a * down f Q := by
  unfold down; rw [mul_sum]

lemma lift_down_tr (j : ℕ) (Q : Finset (Pt n d)) :
    lift j (down tr) Q = ((n : ℝ) - j) * d * lift j tr Q := by
  unfold lift; rw [mul_sum]
  exact sum_congr rfl fun T hT => by rw [down_tr, (mem_powersetCard.1 hT).2]

theorem gh_harm {k : ℕ} (hk : 2 * k ≤ n * d) : Harm k (gh n d k) := by
  intro Q hQ
  have hQ' : (#Q : ℝ) = k - 1 := by rw [← hQ]; push_cast; ring
  unfold gh
  rw [down_sum]
  simp only [down_smul]
  rw [sum_range_succ']
  have e0 : down (lift 0 tr) Q = ((n : ℝ) * d - k + 1) * lift 0 tr Q := by
    simp only [down, lift_zero, sum_const, nsmul_eq_mul]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _), card_Pt, hQ']
    push_cast; ring
  have e1 : ∀ j ∈ range k, cf n d k (j + 1) * down (lift (j + 1) tr) Q =
      cf n d k (j + 1) * ((n : ℝ) * d - k + 1 - (j + 1 : ℕ)) * lift (j + 1) tr Q -
        cf n d k j * ((n : ℝ) * d - k + 1 - j) * lift j tr Q := by
    intro j hj
    rw [down_lift, lift_down_tr, card_Pt, hQ']
    have := cf_step (mem_range.1 hj) hk
    push_cast
    linear_combination (lift j tr Q) * this
  rw [sum_congr rfl e1, sum_range_sub
    (fun j => cf n d k j * ((n : ℝ) * d - k + 1 - j) * lift j tr Q), e0,
    lift_of_lt tr (show #Q < k by omega)]
  push_cast; ring

/-- a harmonic function which is a sum of lifts from lower levels vanishes -/
lemma harm_zero {i : ℕ} {δ : Finset (Pt n d) → ℝ} (hδ : Harm i δ)
    {φ : ℕ → Finset (Pt n d) → ℝ}
    (h : ∀ S, #S = i → δ S = ∑ j ∈ range i, lift j (φ j) S) (S : Finset (Pt n d)) (hS : #S = i) :
    δ S = 0 := by
  have hlow : ∑ S ∈ slice (Pt n d) i, δ S * δ S = 0 := by
    have h1 : ∀ S ∈ slice (Pt n d) i, δ S * δ S = ∑ j ∈ range i, δ S * lift j (φ j) S := by
      intro S hS
      rw [← mul_sum, ← h S (mem_powersetCard.1 hS).2]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [sum_mul_lift]
    refine sum_eq_zero fun T hT => ?_
    rw [supSum_harm hδ (by rw [(mem_powersetCard.1 hT).2]; exact mem_range.1 hj), mul_zero]
  have := (sum_eq_zero_iff_of_nonneg fun S _ => mul_self_nonneg (δ S)).1 hlow S
    (mem_powersetCard.2 ⟨subset_univ _, hS⟩)
  simpa using this

/-- coefficients of the expansion of the indicator -/
noncomputable def bt (n d i k : ℕ) : ℝ :=
  ∏ s ∈ Ico k i, (((n : ℝ) - s) * d / ((n : ℝ) * d - s - k))

theorem tr_expand {i : ℕ} (hi : 2 * i ≤ n * d) (S : Finset (Pt n d)) (hS : #S = i) :
    tr S = ∑ k ∈ range (i + 1), bt n d i k * lift k (gh n d k) S := by
  induction i generalizing S with
  | zero =>
    have : S = ∅ := card_eq_zero.1 hS
    subst this
    simp [bt, gh, cf, lift, tr, Transversal]
  | succ i ih =>
    set δ : Finset (Pt n d) → ℝ := fun S =>
      tr S - ∑ k ∈ range (i + 1 + 1), bt n d (i + 1) k * lift k (gh n d k) S with hδ
    -- it is harmonic
    have hharm : Harm (i + 1) δ := by
      intro Q hQ
      have hQi : #Q = i := by omega
      have h1 : down δ Q = down tr Q -
          ∑ k ∈ range (i + 1 + 1), bt n d (i + 1) k * down (lift k (gh n d k)) Q := by
        simp only [← down_smul]
        rw [← down_sum]; unfold down; rw [← sum_sub_distrib]
      rw [h1, down_tr, ih (by omega) Q hQi, mul_sum, sum_range_succ _ (i + 1),
        down_lift_harm (gh_harm hi), lift_of_lt _ (show #Q < i + 1 by omega), mul_zero, mul_zero,
        add_zero, sub_eq_zero]
      refine sum_congr rfl fun k hk => ?_
      have hk : k ≤ i := by have := mem_range.1 hk; omega
      rw [down_lift_harm (gh_harm (by omega)), card_Pt, hQi]
      have h2 : (n : ℝ) * d - i - k ≠ 0 := by
        have a1 : (2 : ℝ) * (i + 1) ≤ n * d := by exact_mod_cast hi
        have a2 : (k : ℝ) ≤ i := by exact_mod_cast hk
        have : 0 < (n : ℝ) * d - i - k := by linarith
        exact this.ne'
      have h3 : bt n d (i + 1) k = bt n d i k * (((n : ℝ) - i) * d / ((n : ℝ) * d - i - k)) := by
        rw [bt, prod_Ico_succ_top hk, ← bt]
      rw [h3]; push_cast; field_simp
    -- it is a combination of lifts from lower levels
    have h0 : δ S = 0 := by
      refine harm_zero hharm (φ := fun j T => -(cf n d (i + 1) j * tr T) -
        bt n d (i + 1) j * gh n d j T) (fun S hS => ?_) S hS
      have h2 : δ S = -(∑ j ∈ range (i + 1), cf n d (i + 1) j * lift j tr S) -
          ∑ k ∈ range (i + 1), bt n d (i + 1) k * lift k (gh n d k) S := by
        simp only [hδ]
        rw [sum_range_succ _ (i + 1), lift_self _ hS, gh, sum_range_succ _ (i + 1), cf_self,
          lift_self _ hS]
        simp only [bt, Ico_self, prod_empty]; ring
      rw [h2, ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [lift, sum_sub_distrib, sum_neg_distrib, mul_sum]
    exact sub_eq_zero.1 h0

/-- the matching numbers as a combination of matrix coefficients -/
theorem mc_expand {i : ℕ} (hi : 2 * i ≤ n * d) (π : Equiv.Perm (Pt n d)) :
    (mc π i : ℝ) = ∑ k ∈ range (i + 1), bt n d i k ^ 2 * ((n * d - 2 * k).choose (i - k) : ℝ) *
      coefM k (gh n d k) (gh n d k) π := by
  rw [mc_eq]
  have h1 : ∀ S ∈ slice (Pt n d) i, tr S * tr (S.map π.toEmbedding) =
      ∑ k ∈ range (i + 1), ∑ j ∈ range (i + 1), bt n d i k * bt n d i j *
        (lift k (gh n d k) S * lift j (fun S => gh n d j (S.map π.toEmbedding)) S) := by
    intro S hS
    have hS := (mem_powersetCard.1 hS).2
    rw [tr_expand hi S hS, tr_expand hi _ (by rw [card_map, hS]), sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [lift_map]; ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ i := by have := mem_range.1 hk; omega
  rw [sum_comm, sum_eq_single k]
  · rw [← mul_sum, sum_lift_lift_self (gh_harm (by omega)) hk (by rw [card_Pt]; omega), card_Pt,
      coefM]
    ring
  · intro j hj hjk
    have hj : j ≤ i := by have := mem_range.1 hj; omega
    rw [← mul_sum]
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [sum_lift_lift_of_lt (gh_harm (by omega)) h hk, mul_zero]
    · have := sum_lift_lift_of_lt (i := i) (h := gh n d k)
        ((gh_harm (n := n) (d := d) (k := j) (by omega)).map π) h hj
      rw [sum_congr rfl fun S _ => mul_comm _ _, this, mul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h

/-- squared norm of the harmonic part -/
theorem gh_norm {k : ℕ} (hk : 2 * k ≤ n * d) : ∑ S ∈ slice (Pt n d) k, gh n d k S ^ 2 =
    n.choose k * d ^ k * ∑ j ∈ range (k + 1), cf n d k j * k.choose j := by
  have h1 : ∀ S ∈ slice (Pt n d) k, gh n d k S ^ 2 =
      gh n d k S * tr S + ∑ j ∈ range k, cf n d k j * (gh n d k S * lift j tr S) := by
    intro S hS
    have hS := (mem_powersetCard.1 hS).2
    have : gh n d k S = tr S + ∑ j ∈ range k, cf n d k j * lift j tr S := by
      rw [gh, sum_range_succ, cf_self, lift_self _ hS]; ring
    calc _ = gh n d k S * (tr S + ∑ j ∈ range k, cf n d k j * lift j tr S) := by rw [← this, sq]
      _ = _ := by rw [mul_add, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_comm, sum_eq_zero (s := range k), add_zero]
  · rw [← sum_tr, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    have hS := (mem_powersetCard.1 hS).2
    by_cases hT : Transversal S
    · have : ∀ j, lift j tr S = k.choose j := by
        intro j
        rw [lift, sum_congr rfl (g := fun _ => (1 : ℝ))]
        · simp [hS]
        · intro T hT'; exact if_pos (hT.mono (mem_powersetCard.1 hT').1)
      simp only [gh, this]; ring
    · simp [tr, hT]
  · intro j hj
    rw [← mul_sum, sum_mul_lift, sum_eq_zero, mul_zero]
    intro T hT
    rw [supSum_harm (gh_harm hk) (by rw [(mem_powersetCard.1 hT).2]; exact mem_range.1 hj), mul_zero]

end MatchingPositivity
