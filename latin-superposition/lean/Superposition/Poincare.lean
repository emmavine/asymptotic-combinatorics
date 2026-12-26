module

public import Superposition.Static

/-!
# A Poincaré inequality for functions of a uniform permutation

`Var f ≤ ∑_t ∑_{j ≥ t} E (f (σ ∘ (t j)) - f σ)² / (n - t)`. The weights are not uniform; this is enough here.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- Resample the position `t` among the free positions. -/
noncomputable def resample (t : Fin n) (f : Perm (Fin n) → ℝ) (σ : Perm (Fin n)) : ℝ :=
  (∑ j ∈ pos n t, f (sw σ t j)) / ((n - t.val : ℕ) : ℝ)

/-- The energy of the transpositions which contain the position `t` and a later one. -/
noncomputable def energy (t : Fin n) (f : Perm (Fin n) → ℝ) : ℝ :=
  ∑ j ∈ pos n t, av fun σ => (f (sw σ t j) - f σ) ^ 2

/-- Invariance under the exchange of two positions `≥ t`. -/
def InvFrom (t : ℕ) (f : Perm (Fin n) → ℝ) : Prop :=
  ∀ i j : Fin n, t ≤ i.val → t ≤ j.val → ∀ σ, f (σ * swap i j) = f σ

theorem np (t : Fin n) : (0 : ℝ) < ((n - t.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt t.isLt

theorem av_sw (t j : Fin n) (f : Perm (Fin n) → ℝ) : av (fun σ => f (sw σ t j)) = av f := by
  have := av_comp 1 (swap t j) f
  simpa only [one_mul, sw] using this

theorem av_resample (t : Fin n) (f : Perm (Fin n) → ℝ) : av (resample t f) = av f := by
  have e : av (resample t f) = (∑ j ∈ pos n t, av fun σ => f (sw σ t j)) / ((n - t.val : ℕ) : ℝ) := by
    unfold resample; simp only [div_eq_inv_mul, av_mul, av_sum]
  rw [e]
  simp only [av_sw, sum_const, card_pos, nsmul_eq_mul]
  have := np t
  field_simp

theorem inv_resample {t : Fin n} {f : Perm (Fin n) → ℝ} (h : InvFrom (t.val + 1) f) : InvFrom t.val (resample t f) := by
  -- exchange of the position `t` with a later one
  have first : ∀ i : Fin n, t < i → ∀ σ, resample t f (σ * swap t i) = resample t f σ := by
    intro i hi σ
    unfold resample sw
    congr 1
    have stay : ∀ j ∈ pos n t, swap t i j ∈ pos n t := fun j hj => by
      refine mem_pos.2 ?_
      rw [swap_apply_def]; split_ifs
      · exact hi.le
      · exact le_rfl
      · exact mem_pos.1 hj
    refine sum_bij' (fun j _ => swap t i j) (fun j _ => swap t i j) stay stay (fun j _ => swap_apply_self _ _ _)
      (fun j _ => swap_apply_self _ _ _) ?_
    intro j hj
    by_cases h1 : j = t
    · subst h1; rw [swap_self, swap_apply_left]; rfl
    by_cases h2 : j = i
    · subst h2; rw [swap_apply_right, swap_self, mul_assoc, swap_mul_self]; rfl
    rw [swap_apply_of_ne_of_ne h1 h2]
    have jt : t.val + 1 ≤ j.val := by
      have := mem_pos.1 hj
      have : t.val ≠ j.val := fun e => h1 (Fin.ext e.symm)
      omega
    have e : σ * swap t i * swap t j = σ * swap t j * swap j i := by
      rw [mul_assoc, mul_assoc]
      congr 1
      have q := Equiv.mul_swap_eq_swap_mul (swap t j) j i
      rw [swap_apply_right, swap_apply_of_ne_of_ne hi.ne' (Ne.symm h2)] at q
      exact q.symm
    rw [e]
    exact h j i jt hi _
  intro i j hi hj σ
  rcases eq_or_lt_of_le hi with e | e
  · have it : t = i := Fin.ext e
    subst it
    rcases eq_or_lt_of_le hj with e' | e'
    · have jt : t = j := Fin.ext e'
      subst jt; rw [swap_self]; rfl
    · exact first j e' σ
  rcases eq_or_lt_of_le hj with e' | e'
  · have jt : t = j := Fin.ext e'
    subst jt
    rw [swap_comm]; exact first i e σ
  -- both are later
  unfold resample sw
  congr 1
  have ti : t ≠ i := fun q => by rw [q] at e; exact lt_irrefl _ e
  have tj : t ≠ j := fun q => by rw [q] at e'; exact lt_irrefl _ e'
  have stay : ∀ k ∈ pos n t, swap i j k ∈ pos n t := fun k hk => by
    refine mem_pos.2 ?_
    rw [swap_apply_def]; split_ifs
    · exact hj
    · exact hi
    · exact mem_pos.1 hk
  refine sum_bij' (fun k _ => swap i j k) (fun k _ => swap i j k) stay stay ?_ ?_ ?_
  · intro k _; exact swap_apply_self _ _ _
  · intro k _; exact swap_apply_self _ _ _
  · intro k _
    have q := Equiv.mul_swap_eq_swap_mul (swap i j) t k
    rw [swap_apply_of_ne_of_ne ti tj] at q
    rw [mul_assoc, q, ← mul_assoc]
    exact h i j e e' _

theorem energy_resample {t u : Fin n} (tu : t < u) (f : Perm (Fin n) → ℝ) : energy t (resample u f) ≤ energy t f := by
  have N0 := np u
  have key : ∀ j ∈ pos n t, av (fun σ => (resample u f (sw σ t j) - resample u f σ) ^ 2) ≤
      (∑ k ∈ pos n u, av fun σ => (f (sw σ t (swap u k j)) - f σ) ^ 2) / ((n - u.val : ℕ) : ℝ) := by
    intro j _
    have e : ∀ σ, (resample u f (sw σ t j) - resample u f σ) ^ 2 ≤
        (∑ k ∈ pos n u, (f (sw (sw σ t j) u k) - f (sw σ u k)) ^ 2) / ((n - u.val : ℕ) : ℝ) := by
      intro σ
      unfold resample
      rw [← sub_div, ← sum_sub_distrib, div_pow, div_le_div_iff₀ (by positivity) N0]
      have := sq_sum_le_card_mul_sum_sq (s := pos n u) (f := fun k => f (sw (sw σ t j) u k) - f (sw σ u k))
      rw [card_pos] at this
      have := mul_le_mul_of_nonneg_right this N0.le
      linarith
    refine (av_mono e).trans (le_of_eq ?_)
    simp only [div_eq_inv_mul, av_mul, av_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [← av_sw u k fun σ => (f (sw σ t (swap u k j)) - f σ) ^ 2]
    congr 1; funext σ
    have tk : t ≠ k := fun q => absurd (mem_pos.1 hk) (not_le.2 (q ▸ tu))
    have r : sw (sw σ t j) u k = sw (sw σ u k) t (swap u k j) := by
      unfold sw
      rw [mul_assoc, mul_assoc]
      congr 1
      have q' := Equiv.mul_swap_eq_swap_mul (swap u k) t (swap u k j)
      rw [swap_apply_of_ne_of_ne tu.ne tk, swap_apply_self] at q'
      exact q'.symm
    rw [r]
  unfold energy
  refine (sum_le_sum key).trans ?_
  rw [← sum_div, sum_comm, div_le_iff₀ N0]
  have each : ∀ k ∈ pos n u, ∑ j ∈ pos n t, av (fun σ => (f (sw σ t (swap u k j)) - f σ) ^ 2) =
      ∑ j ∈ pos n t, av fun σ => (f (sw σ t j) - f σ) ^ 2 := by
    intro k hk
    have stay : ∀ j ∈ pos n t, swap u k j ∈ pos n t := fun j hj => by
      refine mem_pos.2 ?_
      have a : t.val ≤ u.val := tu.le
      have b : u.val ≤ k.val := mem_pos.1 hk
      rw [swap_apply_def]; split_ifs
      · exact a.trans b
      · exact a
      · exact mem_pos.1 hj
    exact sum_bij' (fun j _ => swap u k j) (fun j _ => swap u k j) stay stay (fun j _ => swap_apply_self _ _ _)
      (fun j _ => swap_apply_self _ _ _) fun _ _ => rfl
  rw [sum_congr rfl each, sum_const, card_pos, nsmul_eq_mul, mul_comm]

/-- `proj f k`: the last `k` positions are resampled. -/
noncomputable def proj (f : Perm (Fin n) → ℝ) : ℕ → Perm (Fin n) → ℝ
  | 0 => f
  | k + 1 => if h : n - (k + 1) < n then resample ⟨n - (k + 1), h⟩ (proj f k) else proj f k

theorem proj_spec (f : Perm (Fin n) → ℝ) : ∀ k ≤ n, InvFrom (n - k) (proj f k) ∧ av (proj f k) = av f ∧
    (∀ t : Fin n, t.val + k < n → energy t (proj f k) ≤ energy t f) ∧
      av (fun σ => f σ ^ 2) - av (fun σ => proj f k σ ^ 2) ≤
        ∑ t ∈ univ.filter (fun t : Fin n => n - k ≤ t.val), energy t f / ((n - t.val : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i _ hi => absurd i.isLt (by omega), rfl, fun _ _ => le_rfl, ?_⟩
    have : univ.filter (fun t : Fin n => n - 0 ≤ t.val) = ∅ :=
      filter_eq_empty_iff.2 fun t _ => by have := t.isLt; omega
    rw [this, sum_empty]
    exact le_of_eq (sub_self _)
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
    have hlt : n - (k + 1) < n := by omega
    set t : Fin n := ⟨n - (k + 1), hlt⟩ with ht
    set g := proj f k with hg
    have e : proj f (k + 1) = resample t g := by
      change (if h : n - (k + 1) < n then resample ⟨n - (k + 1), h⟩ (proj f k) else proj f k) = _
      rw [dif_pos hlt]
    have tv : t.val + 1 = n - k := by simp only [ht]; omega
    have inv := inv_resample (t := t) (f := g) (by rw [tv]; exact i1)
    rw [e]
    refine ⟨inv, (av_resample t g).trans i2, fun s hs => ?_, ?_⟩
    · refine (energy_resample (t := s) (u := t) ?_ g).trans (i3 s (by omega))
      exact Fin.lt_def.2 (by simp only [ht]; omega)
    · have N0 := np t
      -- one more step
      have one : av (fun σ => g σ ^ 2) - av (fun σ => resample t g σ ^ 2) ≤ energy t g / ((n - t.val : ℕ) : ℝ) := by
        set r := resample t g with hr
        have a1 : av (fun σ => (g σ - r σ) ^ 2) = av (fun σ => g σ ^ 2) - av (fun σ => r σ ^ 2) := by
          have cross : av (fun σ => r σ * g σ) = av fun σ => r σ ^ 2 := by
            rw [← av_resample t fun σ => r σ * g σ]
            congr 1; funext σ
            unfold resample
            have : ∀ j ∈ pos n t, r (sw σ t j) * g (sw σ t j) = r σ * g (sw σ t j) := fun j hj => by
              rw [show r (sw σ t j) = r σ from inv t j le_rfl (mem_pos.1 hj) σ]
            rw [sum_congr rfl this, ← mul_sum, mul_div_assoc, sq]
            rfl
          have x : (fun σ => (g σ - r σ) ^ 2) = fun σ => g σ ^ 2 - (2 * (r σ * g σ) - r σ ^ 2) := by funext σ; ring
          rw [x, av_sub, av_sub, av_mul, cross]; ring
        rw [← a1]
        have a2 : ∀ σ, (g σ - r σ) ^ 2 ≤ (∑ j ∈ pos n t, (g (sw σ t j) - g σ) ^ 2) / ((n - t.val : ℕ) : ℝ) := by
          intro σ
          have y : g σ - r σ = -((∑ j ∈ pos n t, (g (sw σ t j) - g σ)) / ((n - t.val : ℕ) : ℝ)) := by
            rw [hr]; unfold resample
            rw [sum_sub_distrib, sum_const, card_pos, nsmul_eq_mul]
            field_simp; ring
          rw [y, neg_sq, div_pow, div_le_div_iff₀ (by positivity) N0]
          have := sq_sum_le_card_mul_sum_sq (s := pos n t) (f := fun j => g (sw σ t j) - g σ)
          rw [card_pos] at this
          have := mul_le_mul_of_nonneg_right this N0.le
          linarith
        refine (av_mono a2).trans (le_of_eq ?_)
        unfold energy
        simp only [div_eq_inv_mul, av_mul, av_sum]
      have bound := i3 t (by simp only [ht]; omega)
      have add : univ.filter (fun s : Fin n => n - (k + 1) ≤ s.val) =
          insert t (univ.filter fun s : Fin n => n - k ≤ s.val) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, ht]
        omega
      have nt : t ∉ univ.filter fun s : Fin n => n - k ≤ s.val := by
        simp only [mem_filter, mem_univ, true_and, ht]; omega
      rw [add, sum_insert nt]
      have := div_le_div_of_nonneg_right bound N0.le
      linarith

/-- **Poincaré inequality.** -/
theorem poincare (f : Perm (Fin n) → ℝ) :
    av (fun σ => (f σ - av f) ^ 2) ≤ ∑ t : Fin n, energy t f / ((n - t.val : ℕ) : ℝ) := by
  obtain ⟨i1, i2, -, i4⟩ := proj_spec f n le_rfl
  rw [Nat.sub_self] at i1
  have const : ∀ σ, proj f n σ = proj f n 1 := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on' with
    | one => rfl
    | mul_swap τ x y _ ih => rw [i1 x y (Nat.zero_le _) (Nat.zero_le _), ih]
  have val : ∀ σ, proj f n σ = av f := by
    intro σ
    rw [← i2, const σ]
    have : proj f n = fun _ => proj f n 1 := funext const
    rw [this, av_const]
  have x : (fun σ => (f σ - av f) ^ 2) = fun σ => f σ ^ 2 - (2 * av f * f σ - av f ^ 2) := by funext σ; ring
  have y : av (fun σ => proj f n σ ^ 2) = av f ^ 2 := by simp only [val, av_const]
  rw [x, av_sub, av_sub, av_mul, av_const]
  rw [y] at i4
  have all : univ.filter (fun t : Fin n => n - n ≤ t.val) = univ := filter_true_of_mem fun t _ => by omega
  rw [all] at i4
  linarith [i4, show 2 * av f * av f = 2 * av f ^ 2 by ring]

/-- If each transposition moves `f` by at most `D` in mean square, then the variance is at most `n D`. -/
theorem poincare_unif {f : Perm (Fin n) → ℝ} {D : ℝ}
    (h : ∀ t j : Fin n, av (fun σ => (f (σ * swap t j) - f σ) ^ 2) ≤ D) :
    av (fun σ => (f σ - av f) ^ 2) ≤ n * D := by
  refine (poincare f).trans ?_
  have : ∀ t : Fin n, energy t f / ((n - t.val : ℕ) : ℝ) ≤ D := by
    intro t
    rw [div_le_iff₀ (np t)]
    unfold energy
    refine (sum_le_sum fun j _ => h t j).trans (le_of_eq ?_)
    rw [sum_const, card_pos, nsmul_eq_mul, mul_comm]
  refine (sum_le_sum fun t _ => this t).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Superposition
