module

public import DesignCount.Frame

@[expose] public section

/-!
# Enlarging a set of coordinates

Every set `F` of `t`-sets lies in a set `S` of size at most a constant times `|F|`, such that
for a `t`-set `a` outside `S` only a small proportion of the blocks above `a` meet `S`
(`exists_enlarged`). The set `S` consists of the `t`-sets above a subset which is over-represented
in `F`.
-/

namespace DesignCount

open Finset

noncomputable section

variable {n t q : ℕ}

/-- A block is touched by `S` if it contains a member of `S`. -/
def Touched (S : Finset (Blocks t n)) (B : Blocks q n) : Prop := ∃ s ∈ S, s.1 ⊆ B.1

instance (S : Finset (Blocks t n)) : DecidablePred (Touched (q := q) S) := fun B =>
  inferInstanceAs (Decidable (∃ s ∈ S, s.1 ⊆ B.1))

/-- The number of touched blocks above `a`. -/
def meets (q : ℕ) (S : Finset (Blocks t n)) (a : Blocks t n) : ℕ :=
  ((univ : Finset (Blocks q n)).filter fun B => a.1 ⊆ B.1 ∧ Touched S B).card

theorem card_touched (htq : t ≤ q) (S : Finset (Blocks t n)) :
    ((univ : Finset (Blocks q n)).filter (Touched S)).card ≤ S.card * topIndex t q n := by
  classical
  have : (univ : Finset (Blocks q n)).filter (Touched S) ⊆
      S.biUnion fun s => univ.filter fun B : Blocks q n => s.1 ⊆ B.1 := by
    intro B hB
    obtain ⟨s, hs, hsB⟩ := (mem_filter.mp hB).2
    exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, hsB⟩⟩
  exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun s _ => (card_star htq s).le)

theorem sum_meets (htq : t ≤ q) (S : Finset (Blocks t n)) :
    ∑ a : Blocks t n, (meets q S a : ℝ) ≤ q.choose t * topIndex t q n * S.card := by
  have h₁ : ∑ a : Blocks t n, (meets q S a : ℝ) =
      q.choose t * ((univ : Finset (Blocks q n)).filter (Touched S)).card := by
    have : ∀ a : Blocks t n, (meets q S a : ℝ) =
        ∑ B ∈ (univ : Finset (Blocks q n)).filter (Touched S), if a.1 ⊆ B.1 then (1 : ℝ) else 0 := by
      intro a
      rw [meets, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
      congr 2
      exact filter_congr fun _ _ => and_comm
    rw [sum_congr rfl fun a _ => this a, sum_comm]
    have h₂ : ∀ B : Blocks q n, (∑ a : Blocks t n, if a.1 ⊆ B.1 then (1 : ℝ) else 0) =
        q.choose t := fun B => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_inside]
    rw [sum_congr rfl fun B _ => h₂ B, sum_const, nsmul_eq_mul, mul_comm]
  have h₃ : (((univ : Finset (Blocks q n)).filter (Touched S)).card : ℝ) ≤
      S.card * topIndex t q n := by exact_mod_cast card_touched htq S
  rw [h₁, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h₃.trans (le_of_eq (mul_comm _ _))) (Nat.cast_nonneg _)

/-- The number of members of `F` above `U`. -/
def above' (F : Finset (Blocks t n)) (U : Finset (Fin n)) : ℕ := (F.filter fun a => U ⊆ a.1).card

/-- Over-represented subsets. -/
def Marked (F : Finset (Blocks t n)) (x : ℝ) (U : Finset (Fin n)) : Prop :=
  U.card ≤ t ∧ x ^ (t - U.card) ≤ above' F U

theorem sum_above (F : Finset (Blocks t n)) (U₀ : Finset (Fin n)) :
    ∑ U ∈ univ.filter (fun U => U₀ ⊆ U), (above' F U : ℝ) ≤ 2 ^ t * above' F U₀ := by
  have h : ∀ U : Finset (Fin n), (above' F U : ℝ) = ∑ a ∈ F, if U ⊆ a.1 then (1 : ℝ) else 0 := by
    intro U
    rw [above', ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl fun U _ => h U, sum_comm, h U₀, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  split_ifs with h₀
  · have : (univ.filter fun U : Finset (Fin n) => U₀ ⊆ U ∧ U ⊆ a.1) ⊆ a.1.powerset := fun U hU =>
      mem_powerset.mpr (mem_filter.mp hU).2.2
    have h₁ := card_le_card this
    rw [card_powerset, a.2] at h₁
    rw [mul_one]
    exact_mod_cast h₁
  · have : (univ.filter fun U : Finset (Fin n) => U₀ ⊆ U ∧ U ⊆ a.1) = ∅ :=
      filter_eq_empty_iff.mpr fun U _ hU => h₀ (hU.1.trans hU.2)
    rw [this]; simp

theorem card_above_le (htq : t ≤ q) (hq : q ≤ n) (hn : 0 < n) (W : Finset (Fin n))
    (hW : t ≤ W.card) :
    (((univ : Finset (Blocks q n)).filter fun B => W ⊆ B.1).card : ℝ) * (n : ℝ) ^ (W.card - t) ≤
      (n : ℝ) ^ (q - t) := by
  rw [card_subtype_filter (fun B => W ⊆ B)]
  rcases le_or_gt W.card q with h | h
  · rw [card_between (subset_univ W) h]
    have h₁ := (Nat.choose_le_pow ((univ : Finset (Fin n)).card - W.card) (q - W.card)).trans
      (Nat.pow_le_pow_left (by rw [card_univ, Fintype.card_fin]; omega : _ ≤ n) _)
    have h₂ : (n : ℝ) ^ (q - t) = (n : ℝ) ^ (q - W.card) * (n : ℝ) ^ (W.card - t) := by
      rw [← pow_add]; congr 1; omega
    rw [h₂]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (by positivity)
  · have : ((univ : Finset (Fin n)).powersetCard q).filter (W ⊆ ·) = ∅ :=
      filter_eq_empty_iff.mpr fun B hB hWB => by
        have := card_le_card hWB
        rw [(mem_powersetCard.mp hB).2] at this; omega
    rw [this]; simp

theorem power_lower (htq : t < q) (hn : 4 * q ≤ n) :
    (n : ℝ) ^ (q - t) ≤ 2 ^ (q - t) * (q - t).factorial * topIndex t q n := by
  have h := coeff_lower (i := 0) (Nat.zero_le t) htq hn
  have e : (n - t - 0).choose (n - q - 0) = topIndex t q n := by
    rw [topIndex, Nat.sub_zero, Nat.sub_zero, ← Nat.choose_symm (by omega)]
    congr 1; omega
  rwa [e] at h

/-- **Enlargement.** -/
theorem exists_enlarged (htq : t < q) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≥ 4 * q, ∀ F : Finset (Blocks t n), ∃ S : Finset (Blocks t n),
      F ⊆ S ∧ (S.card : ℝ) ≤ K * F.card ∧
        ∀ a ∉ S, (meets q S a : ℝ) ≤ η * topIndex t q n := by
  classical
  set A : ℝ := 2 ^ (q - t) * (q - t).factorial with hA
  have hA0 : 0 < A := by positivity
  set τ : ℝ := min 1 (η / (4 ^ t * A)) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  refine ⟨2 ^ t / τ ^ t, by positivity, fun n hn F => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set x : ℝ := τ * n with hx
  have hx0 : 0 < x := by positivity
  set S : Finset (Blocks t n) := univ.filter fun a => ∃ U ⊆ a.1, Marked F x U with hS
  have notMarked : ∀ a ∉ S, ∀ U ⊆ a.1, (above' F U : ℝ) < x ^ (t - U.card) := by
    intro a ha U hU
    by_contra hlt
    exact ha (mem_filter.mpr ⟨mem_univ _, U, hU, (card_le_card hU).trans a.2.le, not_lt.mp hlt⟩)
  refine ⟨S, fun a ha => ?_, ?_, fun a ha => ?_⟩
  · refine mem_filter.mpr ⟨mem_univ _, a.1, subset_rfl, a.2.le, ?_⟩
    rw [a.2, Nat.sub_self, pow_zero]
    have : 0 < above' F a.1 := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, subset_rfl⟩⟩
    exact_mod_cast this
  · -- the size
    set M : Finset (Finset (Fin n)) := univ.filter (Marked F x)
    have h₁ : S ⊆ M.biUnion fun U => univ.filter fun a : Blocks t n => U ⊆ a.1 := by
      intro a ha
      obtain ⟨U, hU, hm⟩ := (mem_filter.mp ha).2
      exact mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, hm⟩, mem_filter.mpr ⟨mem_univ _, hU⟩⟩
    have h₂ : (S.card : ℝ) ≤ ∑ U ∈ M, ((univ.filter fun a : Blocks t n => U ⊆ a.1).card : ℝ) := by
      exact_mod_cast (card_le_card h₁).trans card_biUnion_le
    have h₃ : ∀ U ∈ M, ((univ.filter fun a : Blocks t n => U ⊆ a.1).card : ℝ) ≤
        1 / τ ^ t * above' F U := by
      intro U hU
      obtain ⟨hUt, hm⟩ := (mem_filter.mp hU).2
      rw [card_subtype_filter (fun a => U ⊆ a), card_between (subset_univ U) hUt]
      have h₄ := (Nat.choose_le_pow ((univ : Finset (Fin n)).card - U.card) (t - U.card)).trans
        (Nat.pow_le_pow_left (by rw [card_univ, Fintype.card_fin]; omega : _ ≤ n) _)
      have h₅ : ((((univ : Finset (Fin n)).card - U.card).choose (t - U.card) : ℕ) : ℝ) ≤
          (n : ℝ) ^ (t - U.card) := by exact_mod_cast h₄
      refine h₅.trans ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      refine le_trans ?_ hm
      rw [hx, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hτ0.le hτ1 (Nat.sub_le _ _))
        (by positivity)
    calc (S.card : ℝ) ≤ ∑ U ∈ M, 1 / τ ^ t * above' F U := h₂.trans (sum_le_sum h₃)
      _ = 1 / τ ^ t * ∑ U ∈ M, (above' F U : ℝ) := by rw [mul_sum]
      _ ≤ 1 / τ ^ t * ∑ U ∈ univ.filter (fun U => ∅ ⊆ U), (above' F U : ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun U _ =>
            mem_filter.mpr ⟨mem_univ _, empty_subset _⟩) fun _ _ _ => Nat.cast_nonneg _) (by positivity)
      _ ≤ 1 / τ ^ t * (2 ^ t * above' F ∅) :=
          mul_le_mul_of_nonneg_left (sum_above F ∅) (by positivity)
      _ = _ := by simp [above']; ring
  · -- the touched blocks
    set M : Finset (Finset (Fin n)) := univ.filter fun U => Marked F x U ∧ ¬ U ⊆ a.1
    let N : Finset (Fin n) → ℝ := fun U =>
      ((univ : Finset (Blocks q n)).filter fun B => a.1 ∪ U ⊆ B.1).card
    have h₁ : (univ : Finset (Blocks q n)).filter (fun B => a.1 ⊆ B.1 ∧ Touched S B) ⊆
        M.biUnion fun U => univ.filter fun B : Blocks q n => a.1 ∪ U ⊆ B.1 := by
      intro B hB
      obtain ⟨haB, s, hs, hsB⟩ := (mem_filter.mp hB).2
      obtain ⟨U, hU, hm⟩ := (mem_filter.mp hs).2
      refine mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, hm, fun hUa => ?_⟩,
        mem_filter.mpr ⟨mem_univ _, union_subset haB (hU.trans hsB)⟩⟩
      exact ha (mem_filter.mpr ⟨mem_univ _, U, hUa, hm⟩)
    have h₂ : (meets q S a : ℝ) ≤ ∑ U ∈ M, N U := by
      simp only [N]
      exact_mod_cast (card_le_card h₁).trans card_biUnion_le
    have h₃ : ∀ U ∈ M, N U ≤ τ * (n : ℝ) ^ (q - t) / x ^ (t - (U ∩ a.1).card) * above' F U := by
      intro U hU
      obtain ⟨⟨hUt, hm⟩, hUa⟩ := (mem_filter.mp hU).2
      have hlt : (U ∩ a.1).card < U.card := card_lt_card
        ⟨inter_subset_left, fun h => hUa (h.trans inter_subset_right)⟩
      have hW : (a.1 ∪ U).card = t + (U.card - (U ∩ a.1).card) := by
        have := card_union_add_card_inter a.1 U
        rw [a.2, inter_comm] at this
        omega
      have h₄ := card_above_le htq.le (by omega) hn0 (a.1 ∪ U) (by omega)
      rw [hW, Nat.add_sub_cancel_left] at h₄
      set i := (U ∩ a.1).card
      set j := U.card
      have e : x ^ (t - i) = τ ^ (j - i) * ((n : ℝ) ^ (j - i) * x ^ (t - j)) := by
        rw [← mul_assoc, ← mul_pow, ← hx, ← pow_add]; congr 1; omega
      have hN0 : 0 ≤ N U := Nat.cast_nonneg _
      have hτj : τ ^ (j - i) ≤ τ := by
        calc τ ^ (j - i) ≤ τ ^ 1 := pow_le_pow_of_le_one hτ0.le hτ1 (by omega)
          _ = τ := pow_one τ
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), e]
      calc N U * (τ ^ (j - i) * ((n : ℝ) ^ (j - i) * x ^ (t - j)))
          = τ ^ (j - i) * (N U * (n : ℝ) ^ (j - i)) * x ^ (t - j) := by ring
        _ ≤ τ * (n : ℝ) ^ (q - t) * above' F U := by
            have : 0 ≤ N U * (n : ℝ) ^ (j - i) := by positivity
            gcongr
    have h₄ : ∑ U ∈ M, N U ≤ ∑ U₀ ∈ a.1.powerset, τ * (n : ℝ) ^ (q - t) * 2 ^ t := by
      rw [← sum_fiberwise_of_maps_to (s := M) (t := a.1.powerset) (g := fun U => U ∩ a.1)
        fun U _ => mem_powerset.mpr inter_subset_right]
      refine sum_le_sum fun U₀ hU₀ => ?_
      have hU₀' := mem_powerset.mp hU₀
      calc ∑ U ∈ M with U ∩ a.1 = U₀, N U
          ≤ ∑ U ∈ M with U ∩ a.1 = U₀,
              τ * (n : ℝ) ^ (q - t) / x ^ (t - U₀.card) * above' F U := by
            refine sum_le_sum fun U hU => ?_
            obtain ⟨hU, he⟩ := mem_filter.mp hU
            have := h₃ U hU
            rwa [he] at this
        _ ≤ ∑ U ∈ univ.filter (fun U => U₀ ⊆ U),
              τ * (n : ℝ) ^ (q - t) / x ^ (t - U₀.card) * above' F U := by
            refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun _ _ _ => by positivity
            rw [← (mem_filter.mp hU).2]
            exact mem_filter.mpr ⟨mem_univ _, inter_subset_left⟩
        _ ≤ τ * (n : ℝ) ^ (q - t) / x ^ (t - U₀.card) * (2 ^ t * x ^ (t - U₀.card)) := by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ((sum_above F U₀).trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (notMarked a ha U₀ hU₀').le (by positivity)
        _ = _ := by field_simp
    rw [sum_const, card_powerset, a.2, nsmul_eq_mul] at h₄
    have h₅ := power_lower htq hn
    have h₆ : τ * (4 ^ t * A) ≤ η := by
      have := min_le_right 1 (η / (4 ^ t * A))
      rw [← hτ, le_div_iff₀ (by positivity)] at this
      exact this
    have h₇ : (4 : ℝ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
    calc (meets q S a : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) * (τ * (n : ℝ) ^ (q - t) * 2 ^ t) := h₂.trans h₄
      _ ≤ 2 ^ t * (τ * (A * topIndex t q n) * 2 ^ t) := by push_cast; gcongr
      _ = τ * (4 ^ t * A) * topIndex t q n := by rw [h₇]; ring
      _ ≤ _ := by gcongr

end

end DesignCount
