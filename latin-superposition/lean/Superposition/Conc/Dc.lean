module

public import Superposition.Conc.Zeta
public import Superposition.Conc.Delta

/-!
# The energy of the doubly centred load, and its change under an exchange of two values
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The double centring minimises the distance to the functions `A₁ y + A₂ v`. -/
theorem dc_min {R S : Finset (Fin n)} {N : ℕ} (hR : R.card = N) (hS : S.card = N) (hN : 0 < N)
    (f : Fin n → Fin n → ℝ) (A1 A2 : Fin n → ℝ) :
    ∑ y ∈ R, ∑ v ∈ S, (f y v - (∑ v ∈ S, f y v) / N - (∑ y ∈ R, f y v) / N + (∑ y ∈ R, ∑ v ∈ S, f y v) / (N : ℝ) ^ 2) ^ 2 ≤
      ∑ y ∈ R, ∑ v ∈ S, (f y v - A1 y - A2 v) ^ 2 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hR' : (R.card : ℝ) = N := by rw [hR]
  have hS' : (S.card : ℝ) = N := by rw [hS]
  set r : Fin n → ℝ := fun y => (∑ v ∈ S, f y v) / N with hr
  set c : Fin n → ℝ := fun v => (∑ y ∈ R, f y v) / N with hc
  set m : ℝ := (∑ y ∈ R, ∑ v ∈ S, f y v) / (N : ℝ) ^ 2 with hm
  set D : Fin n → Fin n → ℝ := fun y v => f y v - r y - c v + m with hD
  have sr : ∑ y ∈ R, r y = N * m := by simp only [hr, hm]; rw [← sum_div]; field_simp
  have sc : ∑ v ∈ S, c v = N * m := by simp only [hc, hm]; rw [← sum_div, sum_comm]; field_simp
  have z1 : ∀ y, ∑ v ∈ S, D y v = 0 := by
    intro y
    have : ∑ v ∈ S, f y v = N * r y := by simp only [hr]; field_simp
    simp only [hD, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hS', this, sc]; ring
  have z2 : ∀ v, ∑ y ∈ R, D y v = 0 := by
    intro v
    have : ∑ y ∈ R, f y v = N * c v := by simp only [hc]; field_simp
    simp only [hD, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hR', this, sr]; ring
  set a : Fin n → ℝ := fun y => r y - m - A1 y with ha
  set b : Fin n → ℝ := fun v => c v - A2 v with hb
  have e : ∀ y v, (f y v - A1 y - A2 v) ^ 2 = D y v ^ 2 + 2 * (a y * D y v + b v * D y v) + (a y + b v) ^ 2 := by
    intro y v; simp only [hD, ha, hb]; ring
  have cross : ∑ y ∈ R, ∑ v ∈ S, (a y * D y v + b v * D y v) = 0 := by
    simp only [sum_add_distrib, ← mul_sum, z1, mul_zero, sum_const_zero, zero_add]
    rw [sum_comm]
    simp only [← mul_sum, z2, mul_zero, sum_const_zero]
  change ∑ y ∈ R, ∑ v ∈ S, D y v ^ 2 ≤ _
  simp only [e, sum_add_distrib, ← mul_sum] at cross ⊢
  have : 0 ≤ ∑ y ∈ R, ∑ v ∈ S, (a y + b v) ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

section
variable (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ)

/-- Mean of the load over the free values. -/
noncomputable def rowm (y : Fin n) : ℝ := (∑ v ∈ unused τ t, load a b U σ τ t y v) / ((n - t : ℕ) : ℝ)
noncomputable def colm (v : Fin n) : ℝ := (∑ y ∈ unused σ t, load a b U σ τ t y v) / ((n - t : ℕ) : ℝ)
noncomputable def totm : ℝ := (∑ y ∈ unused σ t, ∑ v ∈ unused τ t, load a b U σ τ t y v) / ((n - t : ℕ) : ℝ) ^ 2

/-- The doubly centred load, zero outside the free cells. -/
noncomputable def dcl (y v : Fin n) : ℝ :=
  if y ∈ unused σ t ∧ v ∈ unused τ t then
    load a b U σ τ t y v - rowm a b U σ τ t y - colm a b U σ τ t v + totm a b U σ τ t else 0

/-- Its energy. -/
noncomputable def en : ℝ := ∑ y, ∑ v, dcl a b U σ τ t y v ^ 2

theorem sum_dcl (F : ℝ → ℝ) (h0 : F 0 = 0) : ∑ y, ∑ v, F (dcl a b U σ τ t y v) = ∑ y ∈ unused σ t, ∑ v ∈ unused τ t,
    F (load a b U σ τ t y v - rowm a b U σ τ t y - colm a b U σ τ t v + totm a b U σ τ t) := by
  have e : ∀ y v, F (dcl a b U σ τ t y v) = if y ∈ unused σ t then (if v ∈ unused τ t then
      F (load a b U σ τ t y v - rowm a b U σ τ t y - colm a b U σ τ t v + totm a b U σ τ t) else 0) else 0 := by
    intro y v
    unfold dcl
    by_cases h1 : y ∈ unused σ t <;> by_cases h2 : v ∈ unused τ t <;> simp [h1, h2, h0]
  simp only [e]
  have : ∀ y, ∑ v, (if y ∈ unused σ t then (if v ∈ unused τ t then
      F (load a b U σ τ t y v - rowm a b U σ τ t y - colm a b U σ τ t v + totm a b U σ τ t) else 0) else 0) =
      if y ∈ unused σ t then ∑ v ∈ unused τ t,
        F (load a b U σ τ t y v - rowm a b U σ τ t y - colm a b U σ τ t v + totm a b U σ τ t) else 0 := by
    intro y
    split_ifs
    · rw [← sum_filter, filter_univ_mem]
    · simp
  simp only [this]
  rw [← sum_filter, filter_univ_mem]
end

variable {a b : Fin n → Perm (Fin n)} {U σ τ : Perm (Fin n)} {t : ℕ}

theorem sum_dcl_zero (ht : t < n) : ∑ y, ∑ v, dcl a b U σ τ t y v = 0 := by
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have h := sum_dcl a b U σ τ t (fun x => x) rfl
  rw [h]
  have cS : ((unused τ t).card : ℝ) = ((n - t : ℕ) : ℝ) := by rw [card_unused]
  have cR : ((unused σ t).card : ℝ) = ((n - t : ℕ) : ℝ) := by rw [card_unused]
  have r : ∑ y ∈ unused σ t, rowm a b U σ τ t y = ((n - t : ℕ) : ℝ) * totm a b U σ τ t := by
    unfold rowm totm; rw [← sum_div]; field_simp
  have c : ∑ v ∈ unused τ t, colm a b U σ τ t v = ((n - t : ℕ) : ℝ) * totm a b U σ τ t := by
    unfold colm totm; rw [← sum_div, sum_comm]; field_simp
  have T : ∑ y ∈ unused σ t, ∑ v ∈ unused τ t, load a b U σ τ t y v = ((n - t : ℕ) : ℝ) ^ 2 * totm a b U σ τ t := by
    unfold totm; field_simp
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, cS, cR, ← mul_sum, r, c, T]; ring

/-- The part of the change which does not come from the cross term. -/
noncomputable def extra (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (i j : Fin n) : ℝ :=
  ∑ y ∈ unused σ t, ∑ v ∈ unused τ t, (load a b U σ (τ * swap i j) t y v - load a b U σ τ t y v) ^ 2 +
    if t ≤ j.val then ∑ y ∈ unused σ t, (load a b U σ (τ * swap i j) t y (τ i) - rowm a b U σ τ t y) ^ 2 else 0

/-- **The change of the energy**: an upper bound is enough, since the exchange is reversible. -/
theorem en_change (ht : t < n) {i j : Fin n} (hi : i.val < t) : en a b U σ (τ * swap i j) t - en a b U σ τ t ≤
    2 * ∑ p, dlt a b U σ τ t i j p * lineSum a b U (dcl a b U σ τ t) p + extra a b U σ τ t i j := by
  classical
  set τ' := τ * swap i j with hτ'
  set R := unused σ t with hR
  set S := unused τ t with hS
  set L := load a b U σ τ t with hL
  set L' := load a b U σ τ' t with hL'
  set d : Fin n → Fin n → ℝ := fun y v => L y v - rowm a b U σ τ t y - colm a b U σ τ t v + totm a b U σ τ t with hd
  have iS : τ i ∉ S := fun h => by
    have := mem_unused.1 h; rw [symm_apply_apply] at this; omega
  -- the minimising property for the new state
  set A2 : Fin n → ℝ := fun v => if v ∈ S then colm a b U σ τ t v - totm a b U σ τ t else 0 with hA2
  have first : en a b U σ τ' t ≤ ∑ y ∈ R, ∑ v ∈ unused τ' t, (L' y v - rowm a b U σ τ t y - A2 v) ^ 2 := by
    unfold en
    rw [sum_dcl a b U σ τ' t (fun x => x ^ 2) (by norm_num)]
    exact dc_min (card_unused σ t) (card_unused τ' t) (Nat.sub_pos_of_lt ht) (load a b U σ τ' t) (rowm a b U σ τ t) A2
  have onS : ∀ y, ∀ v ∈ S, (L' y v - rowm a b U σ τ t y - A2 v) ^ 2 = (d y v + (L' y v - L y v)) ^ 2 := by
    intro y v hv
    simp only [hA2, if_pos hv, hd]; ring
  have second : ∑ y ∈ R, ∑ v ∈ unused τ' t, (L' y v - rowm a b U σ τ t y - A2 v) ^ 2 ≤
      ∑ y ∈ R, ∑ v ∈ S, (d y v + (L' y v - L y v)) ^ 2 +
        if t ≤ j.val then ∑ y ∈ R, (L' y (τ i) - rowm a b U σ τ t y) ^ 2 else 0 := by
    split_ifs with hj
    · have S' : unused τ' t ⊆ insert (τ i) S := by
        intro v hv
        by_cases h1 : v = τ i
        · rw [h1]; exact mem_insert_self _ _
        refine mem_insert_of_mem ?_
        by_cases h2 : v = τ j
        · rw [h2]; exact mem_unused.2 (by rw [symm_apply_apply]; exact hj)
        · exact (unused_swap_sub τ t i j h1 h2).1 hv
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      refine (sum_le_sum_of_subset_of_nonneg S' fun _ _ _ => sq_nonneg _).trans (le_of_eq ?_)
      rw [sum_insert iS, add_comm, sum_congr rfl (onS y)]
      congr 1
      simp only [hA2, if_neg iS, sub_zero]
    · have S' : unused τ' t = S := by
        ext v
        by_cases h1 : v = τ i
        · subst h1
          have : τ'.symm (τ i) = j := by rw [symm_apply_eq, hτ', Perm.mul_apply, swap_apply_right]
          rw [mem_unused, this]
          exact ⟨fun h => absurd h hj, fun h => absurd h iS⟩
        by_cases h2 : v = τ j
        · subst h2
          have : τ'.symm (τ j) = i := by rw [symm_apply_eq, hτ', Perm.mul_apply, swap_apply_left]
          rw [mem_unused, this, hS, mem_unused, symm_apply_apply]
          exact ⟨fun h => absurd h (by omega), fun h => absurd h hj⟩
        · exact unused_swap_sub τ t i j h1 h2
      rw [S', add_zero]
      exact le_of_eq (sum_congr rfl fun y _ => sum_congr rfl (onS y))
  have old : en a b U σ τ t = ∑ y ∈ R, ∑ v ∈ S, d y v ^ 2 := by
    unfold en; exact sum_dcl a b U σ τ t (fun x => x ^ 2) (by norm_num)
  -- the cross term
  have cross : ∑ y ∈ R, ∑ v ∈ S, d y v * (L' y v - L y v) =
      ∑ p, dlt a b U σ τ t i j p * lineSum a b U (dcl a b U σ τ t) p := by
    have ld : ∀ y v, L' y v - L y v = ∑ p, if tg a b U p y = v then dlt a b U σ τ t i j p else 0 := by
      intro y v
      simp only [hL, hL', load]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : tg a b U p y = v
      · rw [if_pos h, if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h, if_neg h, sub_zero]
    have full : ∑ y ∈ R, ∑ v ∈ S, d y v * (L' y v - L y v) = ∑ y, ∑ v, dcl a b U σ τ t y v * (L' y v - L y v) := by
      have e : ∀ y v, dcl a b U σ τ t y v * (L' y v - L y v) =
          if y ∈ R then (if v ∈ S then d y v * (L' y v - L y v) else 0) else 0 := by
        intro y v
        unfold dcl
        by_cases h1 : y ∈ unused σ t <;> by_cases h2 : v ∈ unused τ t <;> simp [hR, hS, h1, h2, hd, hL]
      simp only [e]
      have : ∀ y, ∑ v, (if y ∈ R then (if v ∈ S then d y v * (L' y v - L y v) else 0) else 0) =
          if y ∈ R then ∑ v ∈ S, d y v * (L' y v - L y v) else 0 := by
        intro y
        split_ifs
        · rw [← sum_filter, filter_univ_mem]
        · simp
      simp only [this]
      rw [← sum_filter, filter_univ_mem]
    rw [full]
    simp only [ld, mul_sum]
    unfold lineSum
    have sw : ∀ y, ∑ v, ∑ p, dcl a b U σ τ t y v * (if tg a b U p y = v then dlt a b U σ τ t i j p else 0) =
        ∑ p, dlt a b U σ τ t i j p * dcl a b U σ τ t y (tg a b U p y) := by
      intro y
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      simp only [mul_ite, mul_zero]
      rw [sum_ite_eq, if_pos (mem_univ _), mul_comm]
    simp only [sw]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => (mul_sum _ _ _).symm
  have expand : ∑ y ∈ R, ∑ v ∈ S, (d y v + (L' y v - L y v)) ^ 2 = ∑ y ∈ R, ∑ v ∈ S, d y v ^ 2 +
      2 * ∑ y ∈ R, ∑ v ∈ S, d y v * (L' y v - L y v) + ∑ y ∈ R, ∑ v ∈ S, (L' y v - L y v) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by ring
  rw [expand, cross] at second
  unfold extra
  rw [old]
  have := first.trans second
  linarith

end Superposition
