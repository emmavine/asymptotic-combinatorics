module

public import Resolutions.Steps

/-!
# The upper bound for packings (`UpperPacking`), recursion of `Groups/Upper`
-/

@[expose] public section

namespace Resolutions.UpperP

open Finset
open scoped Classical

theorem logfact (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ Icc 1 m, Real.log k ≤ m * Real.log m - m + Real.log m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    have key : (1 : ℝ) ≤ ((m : ℝ) + 1) * (Real.log (m + 1) - Real.log m) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / m by positivity)
      rw [Real.log_div (by positivity) m0.ne', inv_div] at h
      have e : ((m : ℝ) + 1) * (1 - m / (m + 1)) = 1 := by field_simp; ring
      have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
      rwa [e] at h'
    push_cast
    nlinarith

theorem harm (m : ℕ) : ∑ k ∈ Icc 1 m, (1 : ℝ) / k ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

/-! ## The recursion -/

variable (Y : ℕ → ℝ) (A0 : ℝ)

noncomputable def Bs : ℕ → ℝ
  | 0 => 0
  | k + 1 => Bs k + (Real.log (Y (k + 1)) - 1 + A0 / Y (k + 1))

noncomputable def As : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 / (((k : ℝ) + 1) * Y (k + 1)) + As k * (((k : ℝ) + 1 - 4) / ((k : ℝ) + 1))

theorem Bs_eq (k : ℕ) : Bs Y A0 k = ∑ i ∈ Icc 1 k, (Real.log (Y i) - 1 + A0 / Y i) := by
  induction k with
  | zero => simp [Bs]
  | succ k ih => rw [Bs, sum_Icc_succ_top (by omega), ih]

/-- `k (k-1) (k-2) (k-3)`. -/
def ff (x : ℝ) : ℝ := x * (x - 1) * (x - 2) * (x - 3)

theorem As_eq (Yp' : ∀ k, 0 < Y k) (k : ℕ) : As Y k * ff k = ∑ i ∈ Icc 1 k, ((i : ℝ) - 1) * (i - 2) * (i - 3) / Y i := by
  induction k with
  | zero => simp [As, ff]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ← ih, As]
    have Yp := (Yp' (k + 1)).ne'
    have k1 : (k : ℝ) + 1 ≠ 0 := by positivity
    unfold ff
    push_cast
    field_simp
    ring

/-! ## The entropy inequality -/

section Entropy

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
variable (Φ : Finset (X → J)) (N : (X → J) → Finset X → X → ℕ) (H : (X → J) → Finset X → ℝ)

theorem entropy (bnd : ∀ T : Finset X, ∀ e ∈ T, ∀ P ⊆ Φ, (∀ f ∈ P, ∀ g ∈ P, ∀ x ∉ T, f x = g x) →
      ∀ f ∈ P, (P.image fun g => g e).card ≤ N f T e)
    (sumN : ∀ f ∈ Φ, ∀ T : Finset X, ∑ e ∈ T, (N f T e : ℝ) ≤ A0 * T.card + H f T) (Yp : ∀ k, 0 < Y k)
    (sumH : ∀ f ∈ Φ, ∀ T : Finset X, ∑ e ∈ T, H f (T.erase e) = H f T * ((T.card : ℝ) - 4)) :
    ∀ (k : ℕ) (T : Finset X), T.card = k → ∀ P ⊆ Φ, (∀ f ∈ P, ∀ g ∈ P, ∀ x ∉ T, f x = g x) →
      (P.card : ℝ) * Real.log P.card ≤ ∑ f ∈ P, (Bs Y A0 k + As Y k * H f T) := by
  intro k
  induction k with
  | zero =>
    intro T hT P _ ag
    have e := card_eq_zero.1 hT
    have one : P.card ≤ 1 := card_le_one.2 fun f hf g hg => funext fun x => ag f hf g hg x (by rw [e]; simp)
    have l : Real.log P.card = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 one with q | q <;> rw [q] <;> simp
    rw [l, mul_zero]
    simp [Bs, As]
  | succ k ih =>
    intro T hT P PΦ ag
    set y := Y (k + 1) with hy
    have y0 : 0 < y := Yp (k + 1)
    have each : ∀ e ∈ T, (P.card : ℝ) * Real.log P.card ≤
        ∑ f ∈ P, ((Real.log y - 1 + Bs Y A0 k) + (N f T e : ℝ) / y + As Y k * H f (T.erase e)) := by
      intro e he
      rcases P.eq_empty_or_nonempty with rfl | ⟨f0, hf0⟩
      · simp
      set V := P.image fun g => g e with hV
      set Pj : J → Finset (X → J) := fun j => P.filter fun f => f e = j with hPj
      have maps : ∀ f ∈ P, f e ∈ V := fun f hf => mem_image_of_mem _ hf
      have sumP : ∀ g : (X → J) → ℝ, ∑ j ∈ V, ∑ f ∈ Pj j, g f = ∑ f ∈ P, g f := fun g =>
        sum_fiberwise_of_maps_to maps g
      have card : (P.card : ℝ) = ∑ j ∈ V, ((Pj j).card : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise maps
      have pos : ∀ j ∈ V, (0 : ℝ) < (Pj j).card := by
        intro j hj
        obtain ⟨f, hf, q⟩ := mem_image.1 hj
        exact_mod_cast card_pos.2 ⟨f, mem_filter.2 ⟨hf, q⟩⟩
      have P0 : (0 : ℝ) < P.card := by exact_mod_cast card_pos.2 ⟨f0, hf0⟩
      have IH : ∀ j ∈ V, ((Pj j).card : ℝ) * Real.log (Pj j).card ≤
          ∑ f ∈ Pj j, (Bs Y A0 k + As Y k * H f (T.erase e)) := by
        intro j _
        refine ih (T.erase e) (by rw [card_erase_of_mem he, hT]; omega) (Pj j) ((filter_subset _ _).trans PΦ)
          fun f hf g hg x hx => ?_
        obtain ⟨fP, fe⟩ := mem_filter.1 hf
        obtain ⟨gP, ge⟩ := mem_filter.1 hg
        by_cases q : x = e
        · rw [q, fe, ge]
        · exact ag f fP g gP x fun h => hx (mem_erase.2 ⟨q, h⟩)
      have gibbs : ∀ j ∈ V, ((Pj j).card : ℝ) * Real.log P.card ≤
          (Pj j).card * Real.log (Pj j).card + ((Pj j).card * (Real.log y - 1) + P.card / y) := by
        intro j hj
        have c := pos j hj
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (P.card : ℝ) / ((Pj j).card * y) by positivity)
        rw [Real.log_div P0.ne' (by positivity), Real.log_mul c.ne' y0.ne'] at h
        have h' := mul_le_mul_of_nonneg_left h c.le
        have e1 : ((Pj j).card : ℝ) * ((P.card : ℝ) / ((Pj j).card * y) - 1) = P.card / y - (Pj j).card := by
          have := c.ne'
          have := y0.ne'
          field_simp
        rw [e1] at h'
        nlinarith
      have total := sum_le_sum gibbs
      rw [← sum_mul, ← card, sum_add_distrib, sum_add_distrib, ← sum_mul, ← card, sum_const, nsmul_eq_mul] at total
      have ih' := sum_le_sum IH
      rw [sumP] at ih'
      have J : (V.card : ℝ) * ((P.card : ℝ) / y) ≤ ∑ f ∈ P, (N f T e : ℝ) / y := by
        have c : (V.card : ℝ) * ((P.card : ℝ) / y) = ∑ _f ∈ P, (V.card : ℝ) / y := by
          rw [sum_const, nsmul_eq_mul]; ring
        rw [c]
        refine sum_le_sum fun f hf => div_le_div_of_nonneg_right ?_ y0.le
        exact_mod_cast bnd T e he P PΦ ag f hf
      have rhs : ∑ f ∈ P, ((Real.log y - 1 + Bs Y A0 k) + (N f T e : ℝ) / y + As Y k * H f (T.erase e)) =
          ∑ f ∈ P, (Bs Y A0 k + As Y k * H f (T.erase e)) + (P.card * (Real.log y - 1) +
            ∑ f ∈ P, (N f T e : ℝ) / y) := by
        have c : (P.card : ℝ) * (Real.log y - 1) = ∑ _f ∈ P, (Real.log y - 1) := by
          rw [sum_const, nsmul_eq_mul]
        rw [c, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun f _ => by ring
      rw [rhs]
      linarith
    have all := sum_le_sum each
    rw [sum_const, hT, nsmul_eq_mul, sum_comm] at all
    have k0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have right : ∑ f ∈ P, ∑ e ∈ T, ((Real.log y - 1 + Bs Y A0 k) + (N f T e : ℝ) / y + As Y k * H f (T.erase e)) ≤
        ((k : ℝ) + 1) * ∑ f ∈ P, (Bs Y A0 (k + 1) + As Y (k + 1) * H f T) := by
      rw [mul_sum]
      refine sum_le_sum fun f hf => ?_
      rw [sum_add_distrib, sum_add_distrib, sum_const, hT, nsmul_eq_mul, ← sum_div, ← mul_sum, sumH f (PΦ hf), hT]
      have a := div_le_div_of_nonneg_right (sumN f (PΦ hf) T) y0.le
      rw [hT] at a
      have e : ((k : ℝ) + 1) * (Bs Y A0 (k + 1) + As Y (k + 1) * H f T) =
          ((k : ℝ) + 1) * (Real.log y - 1 + Bs Y A0 k) + (A0 * ((k + 1 : ℕ) : ℝ) + H f T) / y +
            As Y k * (H f T * (((k + 1 : ℕ) : ℝ) - 4)) := by
        rw [Bs, As, ← hy]
        have := y0.ne'
        have := k0.ne'
        push_cast
        field_simp
        ring
      rw [e]
      push_cast at a ⊢
      linarith
    have := all.trans right
    push_cast at this
    exact le_of_mul_le_mul_left this k0

end Entropy

end Resolutions.UpperP
