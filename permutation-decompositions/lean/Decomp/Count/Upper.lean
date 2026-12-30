module

public import Decomp.Count.Basic
public import Decomp.Count.Bregman
public import Decomp.Count.Numbers
public import Decomp.Reserve.Orient

@[expose] public section

/-!
# The upper bound

`upperBound : UpperBound`, for every regular graph. A Hamilton cycle of a `u`-regular graph is the graph of a permutation supported by the graph, so by Brégman's
inequality there are at most `(u!) ^ (N / u)` of them. The cycles are removed one after the other.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Count

open Finset Filter Topology Decomp Decomp.Reserve

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {H C : SimpleGraph V}

/-- A graph regular of degree two is the graph of a permutation. -/
lemma exists_perm (hC : IsRegular C 2) : ∃ σ : Equiv.Perm V, ∀ x y, C.Adj x y ↔ σ x = y ∨ σ y = x := by
  obtain ⟨Q, hQ⟩ := exists_balanced (q := 1) hC
  have h1 : ∀ x, ∃ y, {y | Q x y} = {y} := fun x => Set.ncard_eq_one.1 (hQ.out x)
  choose f hf using h1
  have hf' : ∀ x y, Q x y ↔ y = f x := fun x y => Set.ext_iff.1 (hf x) y
  have inj : Function.Injective f := by
    intro x x' h
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 (hQ.inn (f x))
    have a := (Set.ext_iff.1 hz x).1 ((hf' _ _).2 rfl)
    have b := (Set.ext_iff.1 hz x').1 ((hf' _ _).2 h)
    exact (Set.mem_singleton_iff.1 a).trans (Set.mem_singleton_iff.1 b).symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), fun x y => ?_⟩
  have hu : C.neighborSet x = {y | Q x y} ∪ {y | Q y x} := by
    refine (Set.eq_of_subset_of_ncard_le (s := {y | Q x y} ∪ {y | Q y x}) (fun z hz => ?_) ?_ (Set.toFinite _)).symm
    · exact hz.elim (fun h => hQ.sub _ _ h) fun h => (hQ.sub _ _ h).symm
    · rw [Set.ncard_union_eq (Set.disjoint_left.2 fun z h h' => hQ.anti _ _ h h') (Set.toFinite _) (Set.toFinite _), hQ.out, hQ.inn, hC x]
  have h2 := Set.ext_iff.1 hu y
  simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Set.mem_setOf_eq, hf'] at h2
  rw [h2, Equiv.ofBijective_apply, Equiv.ofBijective_apply, eq_comm (a := y), eq_comm (a := x)]

/-- **The number of Hamilton cycles**, by Brégman's inequality. -/
lemma cycSet_le {u : ℕ} (hH : IsRegular H u) : ((cycSet H).ncard : ℝ) ≤ Real.exp (Nat.card V * (Real.log u.factorial / u)) := by
  classical
  rcases Nat.eq_zero_or_pos (cycSet H).ncard with h0 | hp
  · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
  have h : ∀ C : SimpleGraph V, ∃ σ : Equiv.Perm V, IsRegular C 2 → ∀ x y, C.Adj x y ↔ σ x = y ∨ σ y = x := fun C => by
    by_cases c : IsRegular C 2
    · obtain ⟨σ, hσ⟩ := exists_perm c; exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h c⟩
  choose σ hσ using h
  have h1 : (cycSet H).ncard ≤ (Bregman.good H.Adj).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn σ (fun C hC => ?_) (fun C hC C' hC' e => ?_) (Set.toFinite _)
    · exact mem_coe.2 ((Bregman.mem_good _ _).2 fun x => hC.1 ((hσ C hC.2.two_neighbours x _).2 (.inl rfl)))
    · ext x y
      rw [hσ C hC.2.two_neighbours, hσ C' hC'.2.two_neighbours, e]
  have hp' : 0 < (Bregman.good H.Adj).card := hp.trans_le h1
  have h2 := Bregman.log_card_perm_le H.Adj (u := u) (fun x => by
    rw [Bregman.deg, ← Set.ncard_coe_finset, ← hH x]; congr 1; ext y; simp) hp'
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hp'), ← Nat.card_eq_fintype_card] at h2
  exact (by exact_mod_cast h1 : ((cycSet H).ncard : ℝ) ≤ (Bregman.good H.Adj).card).trans h2

/-- The sum of the exponents. -/
def upSum : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | u + 2 => upSum u + Real.log (u + 2).factorial / (u + 2 : ℕ)

lemma upSum_nonneg : ∀ u, 0 ≤ upSum u
  | 0 => le_rfl
  | 1 => le_rfl
  | u + 2 => add_nonneg (upSum_nonneg u) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))

lemma sdiff_regular {u : ℕ} (hH : IsRegular H (u + 2)) (hC : IsRegular C 2) (hle : C ≤ H) : IsRegular (H \ C) u := by
  intro x
  have e : (H \ C).neighborSet x = H.neighborSet x \ C.neighborSet x := by ext y; simp
  rw [e, Set.ncard_diff (fun y hy => hle hy) (Set.toFinite _), hH, hC]; omega

/-- **The upper bound with the exact sum.** -/
theorem numDec_le : ∀ (u : ℕ) (H : SimpleGraph V), IsRegular H u → (numDec H u : ℝ) ≤ Real.exp (Nat.card V * upSum u)
  | 0, H, _ => by rw [upSum, mul_zero, Real.exp_zero]; exact_mod_cast numDec_le_one (G := H) (d := 0) rfl
  | 1, H, _ => by rw [upSum, mul_zero, Real.exp_zero]; exact_mod_cast numDec_le_one (G := H) (d := 1) rfl
  | u + 2, H, hH => by
    have h1 := numDec_step_le (H := H) (m := u) (K := ⌊Real.exp (Nat.card V * upSum u)⌋₊) fun C hC =>
      Nat.le_floor (numDec_le u (H \ C) (sdiff_regular hH hC.2.two_neighbours hC.1))
    have h2 := cycSet_le hH
    have h3 := Nat.floor_le (Real.exp_pos (Nat.card V * upSum u)).le
    rw [upSum, mul_add, Real.exp_add, mul_comm (Real.exp _)]
    refine le_trans ?_ (mul_le_mul h2 h3 (Nat.cast_nonneg _) (Real.exp_pos _).le)
    exact_mod_cast h1

/-! ## The sum -/

lemma log_factorial_le (u : ℕ) : Real.log (u + 1).factorial ≤ (u + 1) * Real.log (u + 1) - (u + 1) + Real.log (u + 1) + 1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    have p : (0 : ℝ) < u + 1 := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < ((u : ℝ) + 1 + 1) / (u + 1) by positivity)
    rw [Real.log_div (by positivity) p.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ u + 1 + 1 by positivity)
    have e : ((u : ℝ) + 1 + 1) * (1 - (((u : ℝ) + 1 + 1) / (u + 1))⁻¹) = 1 := by field_simp; ring
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    rw [e] at h2
    linarith

lemma upSum_step {u : ℕ} (hu : 0 < u) :
    upSum (u + 2) ≤ upSum u + (prof (u + 2 : ℕ) - prof u) + (Real.log (u + 2 : ℕ) + 3) / (u + 2 : ℕ) := by
  have p : (0 : ℝ) < u := by exact_mod_cast hu
  have h1 := log_factorial_le (u + 1)
  have h2 := le_prof_step p
  have p2 : (0 : ℝ) < (u : ℝ) + 2 := by positivity
  have h3 : Real.log (u + 2).factorial / (u + 2 : ℕ) ≤ Real.log (u + 2 : ℕ) - 1 + (Real.log (u + 2 : ℕ) + 1) / (u + 2 : ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at h1 ⊢
    rw [show (u : ℝ) + 1 + 1 = u + 2 by ring] at h1
    have e : (Real.log ((u : ℝ) + 2) - 1 + (Real.log ((u : ℝ) + 2) + 1) / (u + 2)) * (u + 2) =
        (Real.log ((u : ℝ) + 2) - 1) * (u + 2) + (Real.log ((u : ℝ) + 2) + 1) := by field_simp
    rw [e]; linarith
  have e : upSum (u + 2) = upSum u + Real.log (u + 2).factorial / (u + 2 : ℕ) := rfl
  rw [e]
  have e3 : (Real.log (u + 2 : ℕ) + 3) / (u + 2 : ℕ) = (Real.log (u + 2 : ℕ) + 1) / (u + 2 : ℕ) + 2 / (u + 2 : ℕ) := by rw [← add_div]; congr 1; ring
  rw [e3]
  push_cast at h2 h3 ⊢
  linarith

lemma upSum_le {ε : ℝ} (hε : 0 < ε) : ∃ d₀ : ℕ, ∀ d ≥ d₀, upSum d ≤ prof d + ε * d := by
  have t : ∀ᶠ u : ℕ in atTop, (Real.log u + 3) / u ≤ ε / 2 := by
    have h := ((isLittleO_log_rpow_atTop one_pos).bound (show 0 < ε / 4 by positivity)).natCast_atTop
    filter_upwards [h, eventually_ge_atTop (max 1 ⌈12 / ε⌉₊)] with u h1 h2
    have p : (0 : ℝ) < u := by exact_mod_cast (le_max_left _ _).trans h2
    have h3 : 12 / ε ≤ u := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans h2)
    rw [div_le_iff₀ hε] at h3
    rw [Real.rpow_one, Real.norm_of_nonneg p.le] at h1
    rw [div_le_iff₀ p]
    linarith [(le_abs_self _).trans h1]
  obtain ⟨u₀, h0⟩ := eventually_atTop.1 t
  -- a constant for the small degrees
  set K : ℝ := ∑ i ∈ range (u₀ + 3), |upSum i - prof i| with hK
  have small : ∀ i < u₀ + 3, upSum i ≤ prof i + K := fun i hi => by
    have h1 := single_le_sum (f := fun i : ℕ => |upSum i - prof i|) (fun _ _ => abs_nonneg _) (mem_range.2 hi)
    have h2 := le_abs_self (upSum i - prof i)
    linarith
  have key : ∀ d : ℕ, upSum d ≤ prof d + ε / 2 * d + K := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases lt_or_ge d (u₀ + 3) with h | h
      · have := small d h
        have : 0 ≤ ε / 2 * d := by positivity
        linarith
      · obtain ⟨u, rfl⟩ : ∃ u, d = u + 2 := ⟨d - 2, by omega⟩
        have h1 := ih u (by omega)
        have h2 := upSum_step (u := u) (by omega)
        have h3 := h0 (u + 2) (by omega)
        push_cast at h1 h2 h3 ⊢
        linarith
  refine ⟨⌈2 * K / ε⌉₊, fun d hd => ?_⟩
  have h1 : 2 * K / ε ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  rw [div_le_iff₀ hε] at h1
  linarith [key d]

/-- **The upper bound**, for every regular graph. -/
theorem upperBound : UpperBound := by
  intro ε hε
  obtain ⟨d₀, h⟩ := upSum_le hε
  refine ⟨d₀, fun V _ G d hd hG => ?_⟩
  classical
  have h1 := numDec_le d G hG
  have h2 := mul_le_mul_of_nonneg_left (h d hd) (Nat.cast_nonneg (α := ℝ) (Nat.card V))
  have e : (Nat.card V : ℝ) * d / 2 * (Real.log d - 2) + ε * (Nat.card V * d) = Nat.card V * (prof d + ε * d) := by unfold prof; ring
  rw [e]
  refine le_trans ?_ h2
  rcases Nat.eq_zero_or_pos (numDec G d) with h0 | hp
  · rw [h0, Nat.cast_zero, Real.log_zero]
    refine mul_nonneg (Nat.cast_nonneg _) (upSum_nonneg d)
  · exact (Real.log_le_iff_le_exp (by exact_mod_cast hp)).2 h1

end

end Decomp.Count
