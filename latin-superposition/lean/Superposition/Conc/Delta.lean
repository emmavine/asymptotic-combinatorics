module

public import Superposition.Conc.Trace

/-!
# The effect of the exchange of two values on the weights of the pairs

`τ' = τ ∘ (i j)`, with `i < t`. The change of the weight of a pair is at most `24 / N`, except if the pair begins or stops
to be alive. For a fixed pair this happens for at most `4 n` couples `(i, j)`, whatever its number of contacts is.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The change of the weight. -/
noncomputable def dlt (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (i j : Fin n) (p : Fin n × Fin n) : ℝ :=
  wgt a b U σ (τ * swap i j) t p - wgt a b U σ τ t p

/-- The pair begins or stops to be alive. -/
def Flip (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (i j : Fin n) (p : Fin n × Fin n) : Prop :=
  ¬(Alive a b U σ (τ * swap i j) t p ↔ Alive a b U σ τ t p)

theorem unused_swap_sub (τ : Perm (Fin n)) (t : ℕ) (i j : Fin n) {v : Fin n} (h1 : v ≠ τ i) (h2 : v ≠ τ j) :
    v ∈ unused (τ * swap i j) t ↔ v ∈ unused τ t := by
  rw [mem_unused, mem_unused]
  have e : (τ * swap i j).symm v = swap i j (τ.symm v) := by
    rw [symm_apply_eq, Perm.mul_apply, swap_apply_self, apply_symm_apply]
  rw [e, swap_apply_of_ne_of_ne (fun q => h1 (by rw [← q, apply_symm_apply])) fun q => h2 (by rw [← q, apply_symm_apply])]

theorem dlt_le (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) (i j : Fin n)
    (p : Fin n × Fin n) [Decidable (Flip a b U σ τ t i j p)] :
    |dlt a b U σ τ t i j p| ≤ 6 * (if Flip a b U σ τ t i j p then 1 else 0) + 24 / ((n - t : ℕ) : ℝ) := by
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have q0 : 0 ≤ 24 / ((n - t : ℕ) : ℝ) := by positivity
  unfold dlt
  split_ifs with f
  · have : |wgt a b U σ (τ * swap i j) t p - wgt a b U σ τ t p| ≤ 6 := by
      unfold wgt
      by_cases al : Alive a b U σ τ t p
      · have al' : ¬Alive a b U σ (τ * swap i j) t p := fun h => f ⟨fun _ => al, fun _ => h⟩
        rw [if_pos al, if_neg al', zero_sub, abs_neg]
        exact psi_le (cells_le a b U σ τ t p) (Nat.sub_pos_of_lt ht)
      · have al' : Alive a b U σ (τ * swap i j) t p := by
          by_contra h; exact f ⟨fun q => absurd q h, fun q => absurd q al⟩
        rw [if_neg al, if_pos al', sub_zero]
        exact psi_le (cells_le a b U σ _ t p) (Nat.sub_pos_of_lt ht)
    linarith
  · have eqv := not_not.1 f
    rw [mul_zero, zero_add]
    unfold wgt
    by_cases al : Alive a b U σ τ t p
    · rw [if_pos al, if_pos (eqv.2 al)]
      refine (psi_lip' (cells_le a b U σ _ t p) (cells_le a b U σ τ t p)).trans ?_
      have d : |(cells a b U σ (τ * swap i j) t p : ℝ) - cells a b U σ τ t p| ≤ 2 := by
        have one : ∀ S S' : Finset (Fin n), (∀ v, v ≠ τ i → v ≠ τ j → (v ∈ S → v ∈ S')) →
            ((unused σ t).filter fun y => tg a b U p y ∈ S).card ≤
              ((unused σ t).filter fun y => tg a b U p y ∈ S').card + 2 := by
          intro S S' h
          have : ((unused σ t).filter fun y => tg a b U p y ∈ S) ⊆
              ((unused σ t).filter fun y => tg a b U p y ∈ S') ∪ {(tg a b U p).symm (τ i), (tg a b U p).symm (τ j)} := by
            intro y hy
            obtain ⟨h1, h2⟩ := mem_filter.1 hy
            by_cases e1 : tg a b U p y = τ i
            · exact mem_union_right _ (mem_insert.2 (Or.inl (by rw [← e1, symm_apply_apply])))
            by_cases e2 : tg a b U p y = τ j
            · exact mem_union_right _ (mem_insert.2 (Or.inr (mem_singleton.2 (by rw [← e2, symm_apply_apply]))))
            exact mem_union_left _ (mem_filter.2 ⟨h1, h _ e1 e2 h2⟩)
          exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))
        have o1 : (cells a b U σ (τ * swap i j) t p : ℝ) ≤ cells a b U σ τ t p + 2 := by
          exact_mod_cast one _ _ fun v h1 h2 => (unused_swap_sub τ t i j h1 h2).1
        have o2 : (cells a b U σ τ t p : ℝ) ≤ cells a b U σ (τ * swap i j) t p + 2 := by
          exact_mod_cast one _ _ fun v h1 h2 => (unused_swap_sub τ t i j h1 h2).2
        rw [abs_le]; constructor <;> linarith
      refine (mul_le_mul_of_nonneg_left d (by positivity)).trans (le_of_eq ?_)
      ring
    · rw [if_neg al, if_neg fun h => al (eqv.1 h), sub_zero, abs_zero]; exact q0

/-- A pair which flips has its target through one of four cells of used columns. -/
theorem flip_cell {a b : Fin n → Perm (Fin n)} {U σ τ : Perm (Fin n)} {t : ℕ} {i j : Fin n} {p : Fin n × Fin n}
    (h : Flip a b U σ τ t i j p) : ∃ k : Fin n, k.val < t ∧ (k = i ∨ k = j) ∧
      (tg a b U p (σ k) = τ k ∨ tg a b U p (σ k) = (τ * swap i j) k) := by
  by_contra no
  push Not at no
  have same : ∀ k : Fin n, ¬(k = i ∨ k = j) → (τ * swap i j) k = τ k := fun k hk => by
    push Not at hk
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hk.1 hk.2]
  refine h ⟨fun al k hk => ?_, fun al k hk => ?_⟩
  · by_cases m : k = i ∨ k = j
    · exact (no k hk m).1
    · rw [← same k m]; exact al k hk
  · by_cases m : k = i ∨ k = j
    · exact (no k hk m).2
    · rw [same k m]; exact al k hk

open scoped Classical in
/-- For a fixed exchange, few pairs flip. -/
theorem sum_dlt_pairs {a b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (U σ τ : Perm (Fin n)) {t : ℕ}
    (ht : t < n) (i j : Fin n) : ∑ p, |dlt a b U σ τ t i j p| ≤ 48 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) := by
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have Nn : ((n - t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
  have few : ((univ.filter fun p => Flip a b U σ τ t i j p).card : ℝ) ≤ 4 * n := by
    have sub : (univ.filter fun p => Flip a b U σ τ t i j p) ⊆
        ((univ.filter fun p => τ i = tg a b U p (σ i)) ∪ univ.filter fun p => (τ * swap i j) i = tg a b U p (σ i)) ∪
        ((univ.filter fun p => τ j = tg a b U p (σ j)) ∪ univ.filter fun p => (τ * swap i j) j = tg a b U p (σ j)) := by
      intro p hp
      obtain ⟨k, _, m, e⟩ := flip_cell (mem_filter.1 hp).2
      rcases m with rfl | rfl
      · refine mem_union_left _ ?_
        rcases e with e | e
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, e.symm⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, e.symm⟩)
      · refine mem_union_right _ ?_
        rcases e with e | e
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, e.symm⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, e.symm⟩)
    have c := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    simp only [tg_fibre hb a U] at c
    exact_mod_cast (show _ ≤ 4 * n by omega)
  refine (sum_le_sum fun p _ => dlt_le a b U σ τ ht i j p).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have x : 24 * (n : ℝ) ≤ 24 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) := by
    rw [le_div_iff₀ N0, sq]
    have := mul_le_mul_of_nonneg_left Nn (show (0 : ℝ) ≤ 24 * n by positivity)
    linarith
  have y : ((n * n : ℕ) : ℝ) * (24 / ((n - t : ℕ) : ℝ)) = 24 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) := by push_cast; ring
  rw [y]
  have z : 48 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) = 24 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) +
      24 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) := by ring
  linarith

open scoped Classical in
/-- For a fixed pair, few exchanges flip it: this uses that the pair is counted only if it has no contact. -/
theorem sum_dlt_swaps (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) (p : Fin n × Fin n) :
    ∑ i, ∑ j, |dlt a b U σ τ t i j p| ≤ 48 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) := by
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have Nn : ((n - t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
  -- one contact, if there is one
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, ¬Alive a b U σ τ t p → k₀.val < t ∧ tg a b U p (σ k₀) = τ k₀ := by
    by_cases al : Alive a b U σ τ t p
    · exact ⟨⟨t, ht⟩, fun h => absurd al h⟩
    · unfold Alive at al
      push Not at al
      obtain ⟨k, h1, h2⟩ := al
      exact ⟨k, fun _ => ⟨h1, h2⟩⟩
  have cases_flip : ∀ i j, Flip a b U σ τ t i j p →
      tg a b U p (σ i) = τ j ∨ tg a b U p (σ j) = τ i ∨ i = k₀ ∨ j = k₀ := by
    intro i j f
    by_cases al : Alive a b U σ τ t p
    · -- a contact appears
      have al' : ¬Alive a b U σ (τ * swap i j) t p := fun h => f ⟨fun _ => al, fun _ => h⟩
      unfold Alive at al'
      push Not at al'
      obtain ⟨k, h1, h2⟩ := al'
      by_cases ki : k = i
      · subst ki; rw [Perm.mul_apply, swap_apply_left] at h2; exact Or.inl h2
      by_cases kj : k = j
      · subst kj; rw [Perm.mul_apply, swap_apply_right] at h2; exact Or.inr (Or.inl h2)
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne ki kj] at h2
      exact absurd h2 (al k h1)
    · -- all the contacts disappear, also `k₀`
      have al' : Alive a b U σ (τ * swap i j) t p := by
        by_contra h; exact f ⟨fun q => absurd q h, fun q => absurd q al⟩
      obtain ⟨h1, h2⟩ := hk₀ al
      by_contra no
      push Not at no
      have := al' k₀ h1
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne no.2.2.1.symm no.2.2.2.symm] at this
      exact this h2
  have few : ∑ i, ∑ j, (if Flip a b U σ τ t i j p then (1 : ℝ) else 0) ≤ 4 * n := by
    have pt : ∀ i j, (if Flip a b U σ τ t i j p then (1 : ℝ) else 0) ≤ (if j = τ.symm (tg a b U p (σ i)) then 1 else 0) +
        (if i = τ.symm (tg a b U p (σ j)) then 1 else 0) + (if i = k₀ then 1 else 0) + if j = k₀ then 1 else 0 := by
      intro i j
      have nn : ∀ q : Prop, ∀ [Decidable q], (0 : ℝ) ≤ if q then 1 else 0 := fun q _ => by split_ifs <;> norm_num
      by_cases f : Flip a b U σ τ t i j p
      swap
      · rw [if_neg f]
        exact add_nonneg (add_nonneg (add_nonneg (nn _) (nn _)) (nn _)) (nn _)
      rw [if_pos f]
      have n1 := nn (j = τ.symm (tg a b U p (σ i)))
      have n2 := nn (i = τ.symm (tg a b U p (σ j)))
      have n3 := nn (i = k₀)
      have n4 := nn (j = k₀)
      rcases cases_flip i j f with e | e | e | e
      · have : j = τ.symm (tg a b U p (σ i)) := by rw [e, symm_apply_apply]
        rw [if_pos this] at n1 ⊢; linarith
      · have : i = τ.symm (tg a b U p (σ j)) := by rw [e, symm_apply_apply]
        rw [if_pos this] at n2 ⊢; linarith
      · rw [if_pos e] at n3 ⊢; linarith
      · rw [if_pos e] at n4 ⊢; linarith
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j).trans ?_
    simp only [sum_add_distrib]
    have a1 : ∑ i, ∑ j, (if j = τ.symm (tg a b U p (σ i)) then (1 : ℝ) else 0) = n := by simp
    have a2 : ∑ i, ∑ j, (if i = τ.symm (tg a b U p (σ j)) then (1 : ℝ) else 0) = n := by rw [sum_comm]; simp
    have a3 : ∑ i : Fin n, ∑ _j : Fin n, (if i = k₀ then (1 : ℝ) else 0) = n := by rw [sum_comm]; simp
    have a4 : ∑ _i : Fin n, ∑ j : Fin n, (if j = k₀ then (1 : ℝ) else 0) = n := by simp
    rw [a1, a2, a3, a4]; linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => dlt_le a b U σ τ ht i j p).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have x : 24 * (n : ℝ) ≤ 24 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) := by
    rw [le_div_iff₀ N0, sq]
    have := mul_le_mul_of_nonneg_left Nn (show (0 : ℝ) ≤ 24 * n by positivity)
    linarith
  have y : (n : ℝ) * ((n : ℝ) * (24 / ((n - t : ℕ) : ℝ))) = 24 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) := by ring
  rw [y]
  have z : 48 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) = 24 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) +
      24 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) := by ring
  linarith

end Superposition
