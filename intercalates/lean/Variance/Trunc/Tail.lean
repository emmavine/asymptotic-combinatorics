module

public import Variance.Trunc.Parts
public import Discrepancy.Spread

@[expose] public section

/-!
# The truncation, second part: lemma 5

For every past, an entry of the new row has more than `m` petals with probability at most `3 (3 / 1000)^m`.
-/

namespace Variance.Trunc

open Finset Equiv Intercalates Discrepancy

variable {n : ℕ}

/-- The possible petals of the entry of the new row in the column `c`, if its symbol is `s`. -/
def Qs (D : Finset (Fin n)) (h : List (Perm (Fin n))) (c s : Fin n) : Finset (ℕ × Fin n) :=
  (range h.length ×ˢ D).filter fun p => p.2 ≠ c ∧ row h p.1 p.2 = s

theorem card_Qs (D : Finset (Fin n)) (h : List (Perm (Fin n))) (c s : Fin n) : (Qs D h c s).card ≤ h.length := by
  conv_rhs => rw [← card_range h.length]
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq e => Prod.ext e ?_)
  · exact mem_coe.2 (mem_product.1 (mem_filter.1 (mem_coe.1 hp)).1).1
  · have a := (mem_filter.1 (mem_coe.1 hp)).2.2
    have b := (mem_filter.1 (mem_coe.1 hq)).2.2
    rw [e, ← b] at a
    exact (row h q.1).injective a

theorem petals_snoc (D : Finset (Fin n)) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) (c : Fin n) :
    petals D (h ++ [σ]) h.length c ≤ ((Qs D h c (σ c)).filter fun p => σ p.2 = row h p.1 c).card := by
  refine card_le_card fun p hp => ?_
  obtain ⟨m, h1, h2, h3, h4⟩ := mem_filter.1 hp
  obtain ⟨i, d⟩ := mem_product.1 m
  have il : p.1 < h.length := by
    have := mem_range.1 i
    rw [List.length_append, List.length_singleton] at this
    omega
  rw [row_last, row_append _ il] at h3 h4
  exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 il, d⟩, h2, h4.symm⟩, h3⟩

theorem petals_le (D : Finset (Fin n)) (h : List (Perm (Fin n))) (σ : Perm (Fin n)) (c : Fin n) :
    petals D (h ++ [σ]) h.length c ≤ h.length :=
  (petals_snoc D h σ c).trans ((card_filter_le _ _).trans (card_Qs D h c _))

/-- The edges prescribed by a symbol `s` and a set of petals. -/
def pre (h : List (Perm (Fin n))) (c s : Fin n) (S : Finset (ℕ × Fin n)) : Finset (Fin n × Fin n) :=
  insert (c, s) (S.image fun p => (p.2, row h p.1 c))

theorem card_pre {D : Finset (Fin n)} {h : List (Perm (Fin n))} (rect : Rect h) {c s : Fin n}
    {S : Finset (ℕ × Fin n)} (hS : S ⊆ Qs D h c s) : (pre h c s S).card = S.card + 1 := by
  unfold pre
  rw [card_insert_of_notMem, card_image_of_injOn]
  · intro p hp q hq e
    simp only [Prod.mk.injEq] at e
    obtain ⟨m, -, a⟩ := mem_filter.1 (hS (mem_coe.1 hp))
    obtain ⟨m', -, b⟩ := mem_filter.1 (hS (mem_coe.1 hq))
    refine Prod.ext ?_ e.1
    by_contra ne
    refine row_ne rect (mem_range.1 (mem_product.1 m).1) (mem_range.1 (mem_product.1 m').1) ne q.2 ?_
    rw [b, ← a, e.1]
  · intro q
    obtain ⟨p, hp, e⟩ := mem_image.1 q
    exact (mem_filter.1 (hS hp)).2.1 (congrArg Prod.fst e)

theorem prob_petals_le {h : List (Perm (Fin n))} (rect : Rect h) (hn : 1000 ≤ n) (ht : 1000 * h.length ≤ n)
    (D : Finset (Fin n)) (c : Fin n) {m : ℕ} (hm : 2 * (m + 1) ≤ n) :
    ex (hostG h) (fun σ => if m ≤ petals D (h ++ [σ]) h.length c then (1 : ℝ) else 0) ≤ 3 * (3 / 1000) ^ m := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have point : ∀ σ ∈ matchings (hostG h), (if m ≤ petals D (h ++ [σ]) h.length c then (1 : ℝ) else 0) ≤
      ∑ s : Fin n, ∑ S ∈ powersetCard m (Qs D h c s), has (pre h c s S) σ := by
    intro σ _
    have nn : ∀ s : Fin n, 0 ≤ ∑ S ∈ powersetCard m (Qs D h c s), has (pre h c s S) σ := fun s =>
      sum_nonneg fun S _ => has_nonneg _ _
    split_ifs with q
    swap
    · exact sum_nonneg fun s _ => nn s
    obtain ⟨S, sub, card⟩ := exists_subset_card_eq (q.trans (petals_snoc D h σ c))
    have mem : S ∈ powersetCard m (Qs D h c (σ c)) := mem_powersetCard.2 ⟨sub.trans (filter_subset _ _), card⟩
    have one : has (pre h c (σ c) S) σ = 1 := by
      unfold has
      refine if_pos fun p hp => ?_
      rcases mem_insert.1 hp with rfl | hp
      · rfl
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        exact (mem_filter.1 (sub hx)).2
    calc (1 : ℝ) = has (pre h c (σ c) S) σ := one.symm
      _ ≤ ∑ S ∈ powersetCard m (Qs D h c (σ c)), has (pre h c (σ c) S) σ :=
        single_le_sum (f := fun S => has (pre h c (σ c) S) σ) (fun S _ => has_nonneg _ _) mem
      _ ≤ _ := single_le_sum (f := fun s => ∑ S ∈ powersetCard m (Qs D h c s), has (pre h c s S) σ)
        (fun s _ => nn s) (mem_univ (σ c))
  refine (ex_mono point).trans ?_
  rw [ex_sum]
  have each : ∀ s ∈ (univ : Finset (Fin n)),
      ex (hostG h) (fun σ => ∑ S ∈ powersetCard m (Qs D h c s), has (pre h c s S) σ) ≤
        (h.length : ℝ) ^ m * (3 / n) ^ (m + 1) := by
    intro s _
    rw [ex_sum]
    have le : ∀ S ∈ powersetCard m (Qs D h c s), ex (hostG h) (has (pre h c s S)) ≤ (3 / (n : ℝ)) ^ (m + 1) := by
      intro S hS
      obtain ⟨sub, card⟩ := mem_powersetCard.1 hS
      have cp := card_pre rect sub
      rw [card] at cp
      have r := ex_has_le (isHost_of_rect rect) hn ht (S := pre h c s S) (by omega)
      rwa [cp] at r
    refine (sum_le_sum le).trans ?_
    rw [sum_const, nsmul_eq_mul, card_powersetCard]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_Qs D h c s) m)
  refine (sum_le_sum each).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ratio : (h.length : ℝ) * (3 / n) ≤ 3 / 1000 := by
    have : (1000 : ℝ) * h.length ≤ n := by exact_mod_cast ht
    rw [mul_div_assoc', div_le_div_iff₀ n0 (by norm_num)]
    linarith
  have e : (n : ℝ) * ((h.length : ℝ) ^ m * (3 / n) ^ (m + 1)) = 3 * ((h.length : ℝ) * (3 / n)) ^ m := by
    rw [mul_pow, pow_succ]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratio m) (by norm_num)

/-- **Lemma 5.** -/
theorem ex_excRow_le {h : List (Perm (Fin n))} (rect : Rect h) (hn : 1000 ≤ n) (ht : 1000 * h.length ≤ n)
    (D : Finset (Fin n)) {w : ℝ} (w0 : 0 ≤ w) (hw : 2 * (⌊w⌋₊ + 2) ≤ n) :
    ex (hostG h) (fun σ => excRow w D (h ++ [σ]) h.length) ≤ 3 * (n : ℝ) ^ 2 * Real.exp (-w) := by
  have small : (3 / 1000 : ℝ) ^ (⌊w⌋₊ + 1) ≤ Real.exp (-w) := by
    have a : (3 / 1000 : ℝ) ≤ Real.exp (-1) := by have := Real.exp_neg_one_gt_d9; linarith
    refine (pow_le_pow_left₀ (by norm_num) a _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := (Nat.lt_floor_add_one w).le
    push_cast
    linarith
  have point : ∀ σ ∈ matchings (hostG h), excRow w D (h ++ [σ]) h.length ≤
      ∑ c ∈ D, (n : ℝ) * (if ⌊w⌋₊ + 1 ≤ petals D (h ++ [σ]) h.length c then (1 : ℝ) else 0) := by
    intro σ _
    refine sum_le_sum fun c _ => ?_
    have le : (petals D (h ++ [σ]) h.length c : ℝ) ≤ n := by
      exact_mod_cast (petals_le D h σ c).trans (by omega)
    split_ifs with q q'
    · rw [mul_one]; exact le
    · exact absurd (Nat.succ_le_of_lt ((Nat.floor_lt w0).2 q)) q'
    · positivity
    · rw [mul_zero]
  refine (ex_mono point).trans ?_
  rw [ex_sum]
  have each : ∀ c ∈ D, ex (hostG h) (fun σ => (n : ℝ) *
      (if ⌊w⌋₊ + 1 ≤ petals D (h ++ [σ]) h.length c then (1 : ℝ) else 0)) ≤ n * (3 * Real.exp (-w)) := by
    intro c _
    rw [ex_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (prob_petals_le rect hn ht D c (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_left small (by norm_num)
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have c : (D.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ D).trans (Fintype.card_fin n).le
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
  ring

end Variance.Trunc
