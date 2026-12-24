module

public import GrayFine.Room.Slots

/-!
# The good choices of the edges at `B`

The local lemma gives a lower bound for the probability that no bad event occurs. A choice without bad events is a graph
with the properties of Lemma 5.1.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V FinProd)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Sat

variable {d : ℕ} {B H S : Finset (V d)} {hne : ∀ v, (allow B S v).Nonempty} {K b y : ℝ}

lemma par_nonneg (hy : 0 ≤ y) (e : Ev B H) : 0 ≤ par K y e := by
  match e with
  | .inl q => simp only [par]; positivity
  | .inr _ => exact hy

/-- The sum of the parameters of the events that depend on one slot. -/
lemma slot_sum (hd : 0 < d) (hy : 0 ≤ y) (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) (s : Sl B H) :
    ∑ f ∈ univ.filter (fun f : Ev B H => s ∈ dep f), par K y f ≤ 16 * K ^ 2 * b / d + 3 * d ^ 3 * y := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ q : Sl B H × Sl B H, (if s ∈ dep (.inl q : Ev B H) then par K y (.inl q : Ev B H) else 0) ≤ 16 * K ^ 2 * b / d := by
    have h2 (q : Sl B H × Sl B H) : (if s ∈ dep (.inl q : Ev B H) then par K y (.inl q : Ev B H) else 0) ≤
        (if q.1 = s then 4 * (comm s.v q.2.v : ℝ) * (K / d) ^ 2 else 0) +
        (if q.2 = s then 4 * (comm s.v q.1.v : ℝ) * (K / d) ^ 2 else 0) := by
      have p1 : (0 : ℝ) ≤ if q.1 = s then 4 * (comm s.v q.2.v : ℝ) * (K / d) ^ 2 else 0 := by split <;> positivity
      have p2 : (0 : ℝ) ≤ if q.2 = s then 4 * (comm s.v q.1.v : ℝ) * (K / d) ^ 2 else 0 := by split <;> positivity
      by_cases hs : s ∈ dep (.inl q : Ev B H)
      · rw [ite_eq_left hs]
        have hs' : s = q.1 ∨ s = q.2 := by
          have : s ∈ ({q.1, q.2} : Finset (Sl B H)) := hs
          rwa [mem_insert, mem_singleton] at this
        rcases hs' with h | h
        · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right p2)
          rw [ite_eq_left h.symm]
          simp only [par]
          rw [← h]
        · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left p1)
          rw [ite_eq_left h.symm]
          simp only [par]
          rw [← h, comm_symm]
      · rw [ite_eq_right hs]
        linarith
    refine (sum_le_sum fun q _ => h2 q).trans ?_
    rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    simp only [sum_const_zero, sum_ite_irrel, sum_ite_eq', mem_univ, ite_true]
    have h3 := slots_comm (H := H) hb s.v
    have h4 : ∑ t : Sl B H, 4 * (comm s.v t.v : ℝ) * (K / d) ^ 2 ≤ 4 * (2 * (d * b)) * (K / d) ^ 2 := by
      rw [← sum_mul, ← mul_sum]
      gcongr
    have h5 : 4 * (2 * (d * b)) * (K / d) ^ 2 = 8 * K ^ 2 * b / d := by field_simp; ring
    rw [h5] at h4
    have h6 : 16 * K ^ 2 * b / d = 8 * K ^ 2 * b / d + 8 * K ^ 2 * b / d := by ring
    rw [h6]
    exact add_le_add h4 h4
  have h2 : ∑ x : V d, (if s ∈ dep (.inr (.inl x) : Ev B H) then par K y (.inr (.inl x) : Ev B H) else 0) ≤ d ^ 2 * y := by
    have h3 (x : V d) : (if s ∈ dep (.inr (.inl x) : Ev B H) then par K y (.inr (.inl x) : Ev B H) else 0) ≤ comm s.v x * y := by
      by_cases hs : s ∈ dep (.inr (.inl x) : Ev B H)
      · rw [ite_eq_left hs]
        have hs' : 0 < comm s.v x := (mem_filter.mp hs).2
        exact le_mul_of_one_le_left hy (by exact_mod_cast hs')
      · rw [ite_eq_right hs]
        positivity
    refine (sum_le_sum fun x _ => h3 x).trans_eq ?_
    rw [← sum_mul, ← Nat.cast_sum, sum_comm_univ]
    push_cast
    ring
  have h3 : ∑ x : V d × Fin d, (if s ∈ dep (.inr (.inr x) : Ev B H) then par K y (.inr (.inr x) : Ev B H) else 0) ≤
      2 * d ^ 3 * y := by
    have h4 (x : V d × Fin d) : (if s ∈ dep (.inr (.inr x) : Ev B H) then par K y (.inr (.inr x) : Ev B H) else 0) ≤
        ((comm s.v x.1 : ℝ) + comm (bitFlip x.2 s.v) x.1) * y := by
      by_cases hs : s ∈ dep (.inr (.inr x) : Ev B H)
      · rw [ite_eq_left hs]
        have hs' : nearBy x.1 x.2 s.v := (mem_filter.mp hs).2
        refine le_mul_of_one_le_left hy ?_
        rcases hs' with h | h
        · have : (1 : ℝ) ≤ comm s.v x.1 := by rw [comm_symm]; exact_mod_cast h.2
          linarith [show (0 : ℝ) ≤ comm (bitFlip x.2 s.v) x.1 from Nat.cast_nonneg _]
        · have : (1 : ℝ) ≤ comm (bitFlip x.2 s.v) x.1 := by rw [comm_symm]; exact_mod_cast h.2
          linarith [show (0 : ℝ) ≤ comm s.v x.1 from Nat.cast_nonneg _]
      · rw [ite_eq_right hs]
        positivity
    refine (sum_le_sum fun x _ => h4 x).trans_eq ?_
    rw [← sum_mul, Fintype.sum_prod_type_right]
    congr 1
    have h5 (i : Fin d) : ∑ x : V d, ((comm s.v x : ℝ) + comm (bitFlip i s.v) x) = 2 * d ^ 2 := by
      rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_comm_univ, sum_comm_univ]
      push_cast
      ring
    simp_rw [h5]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h4 : (d : ℝ) ^ 2 * y ≤ d ^ 3 * y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 (by norm_num)) hy
  linarith

/-- The sum of all parameters. -/
lemma total_sum (hd : 0 < d) (hy : 0 ≤ y) (hb0 : 0 ≤ b) (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) :
    ∑ f : Ev B H, par K y f ≤ 16 * K ^ 2 * b / d * B.card + 2 ^ d * (1 + d) * y := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ q : Sl B H × Sl B H, par K y (.inl q : Ev B H) ≤ 16 * K ^ 2 * b / d * B.card := by
    rw [Fintype.sum_prod_type]
    have h2 (s : Sl B H) : ∑ t : Sl B H, par K y (.inl (s, t) : Ev B H) ≤ 8 * K ^ 2 * b / d := by
      simp only [par]
      rw [← sum_mul, ← mul_sum]
      have h3 := slots_comm (H := H) hb s.v
      have h4 : 4 * (2 * (d * b)) * (K / d) ^ 2 = 8 * K ^ 2 * b / d := by field_simp; ring
      rw [← h4]
      gcongr
    refine (sum_le_sum fun s _ => h2 s).trans ?_
    have h3 := slots_sum (B := B) (H := H) (fun _ => (8 * K ^ 2 * b / d : ℝ)) fun _ => by positivity
    refine h3.trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    ring
  have h2 : ∑ x : V d, par K y (.inr (.inl x) : Ev B H) + ∑ x : V d × Fin d, par K y (.inr (.inr x) : Ev B H) =
      2 ^ d * (1 + d) * y := by
    simp only [par]
    rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_prod, Fintype.card_fin]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  linarith

/-- **The local lemma for the choice of the edges at `B`.** -/
theorem good_slots {lam₁ lam₂ Θ : ℝ} (hd : 0 < d) (hK : Wide B S K) (hK1 : 1 ≤ K) (hy : 0 < y) (hy' : y ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) (hΘ : 16 * K ^ 2 * b / d + 3 * d ^ 3 * y ≤ Θ) (hΘ' : Θ ≤ 1 / 4)
    (hKd : 4 * K ^ 2 / d ≤ 1 / 2) (h₁ : Real.exp (-lam₁ + 4 * (K * b)) ≤ y * Real.exp (-(2 * (2 * (d * b) * Θ))))
    (h₂ : Real.exp (-lam₂ + 8 * (K * b)) ≤ y * Real.exp (-(2 * (4 * (d * b) * Θ)))) :
    Real.exp (-(2 * (16 * K ^ 2 * b / d * B.card + 2 ^ d * (1 + d) * y))) ≤
      (slotsP B H S hne).prob fun ω => ∀ e, ¬ bad lam₁ lam₂ e ω := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hK0 : 0 ≤ K := by linarith
  have hΘ0 : 0 ≤ Θ := le_trans (by positivity) hΘ
  refine le_trans (Real.exp_le_exp.mpr ?_) (local_lemma (slotsP B H S hne) (bad lam₁ lam₂) dep (bad_dep lam₁ lam₂)
    (par K y) (par_nonneg hy.le) ?_ (fun s => (slot_sum hd hy.le hb s).trans hΘ) ?_)
  · have := total_sum (H := H) (K := K) hd hy.le hb0 hb
    linarith
  · intro e
    match e with
    | .inl q =>
      simp only [par]
      have h1 : (comm q.1.v q.2.v : ℝ) ≤ d := by exact_mod_cast comm_le _ _
      calc 4 * (comm q.1.v q.2.v : ℝ) * (K / d) ^ 2 ≤ 4 * d * (K / d) ^ 2 := by gcongr
        _ = 4 * K ^ 2 / d := by field_simp
        _ ≤ _ := hKd
    | .inr _ => exact hy'
  · intro e
    match e with
    | .inl q =>
      refine (collision hK hd hK0 q).trans ?_
      have h1 : ((dep (.inl q : Ev B H)).card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
      have h2 : Real.exp (-(2 * ((dep (.inl q : Ev B H)).card * Θ))) ≥ 1 / 4 := by
        have h3 : ((dep (.inl q : Ev B H)).card : ℝ) * Θ ≤ 2 * (1 / 4) := by gcongr
        refine le_trans ?_ (Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ _ by linarith))
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
      simp only [par]
      have h3 : 0 ≤ (comm q.1.v q.2.v : ℝ) * (K / d) ^ 2 := by positivity
      calc _ = 4 * (comm q.1.v q.2.v : ℝ) * (K / d) ^ 2 * (1 / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    | .inr (.inl x) =>
      refine (many_ends hK hd hK0 hb lam₁ x).trans (h₁.trans ?_)
      simp only [par]
      gcongr
      exact dep_card₁ hb x
    | .inr (.inr (x, i)) =>
      refine (many_edges hK hd hK0 hb lam₂ x i).trans (h₂.trans ?_)
      simp only [par]
      gcongr
      exact dep_card₂ hb x i

end GrayFine.Sat
