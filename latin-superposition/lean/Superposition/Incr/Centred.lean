module

public import Superposition.Static

/-!
# The increments are centred in each free line and each free column
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

theorem gg_zero (N : ℕ) : gg N 0 = 1 := by unfold gg; rfl
theorem gg_succ (N w : ℕ) : gg N (w + 1) = gg N w - gg (N - 1) w / N := by rw [gg]

/-- Expansion along a line without cell. -/
theorem gg_line : ∀ (w N : ℕ), w < N →
    (N : ℝ) * gg N w = w * gg (N - 1) (w - 1) + ((N : ℝ) - w) * gg (N - 1) w := by
  intro w
  induction w with
  | zero => intro N _; rw [gg_zero, gg_zero]; simp
  | succ w ih =>
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    have h1 := ih (M + 2) (by omega)
    have h2 := ih (M + 1) (by omega)
    simp only [Nat.add_sub_cancel, show M + 2 - 1 = M + 1 by omega, show w + 1 - 1 = w by omega] at h1 h2 ⊢
    have M0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have M2 : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have r1 : ((M + 2 : ℕ) : ℝ) * gg (M + 2) (w + 1) = ((M + 2 : ℕ) : ℝ) * gg (M + 2) w - gg (M + 1) w := by
      rw [gg_succ, show M + 2 - 1 = M + 1 by omega]; field_simp
    have r2 : ((M + 1 : ℕ) : ℝ) * gg (M + 1) (w + 1) = ((M + 1 : ℕ) : ℝ) * gg (M + 1) w - gg M w := by
      rw [gg_succ, show M + 1 - 1 = M by omega]; field_simp
    have r3 : (w : ℝ) * (((M + 1 : ℕ) : ℝ) * gg (M + 1) w) =
        w * (((M + 1 : ℕ) : ℝ) * gg (M + 1) (w - 1) - gg M (w - 1)) := by
      rcases Nat.eq_zero_or_pos w with z | z
      · rw [z]; simp
      · obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
        rw [show v + 1 - 1 = v by omega, gg_succ (M + 1) v, show M + 1 - 1 = M by omega]; field_simp
    rw [r1, h1]
    refine mul_left_cancel₀ M0.ne' ?_
    push_cast at *
    linear_combination ((M : ℝ) + 1 - w) * (-r2) - r3 - h2

/-- Expansion along a line with a cell. -/
theorem gg_cell {w N : ℕ} (h0 : 0 < w) (h : w ≤ N) :
    (N : ℝ) * gg N w = ((w : ℝ) - 1) * gg (N - 1) (w - 2) + ((N : ℝ) - w) * gg (N - 1) (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have a := gg_line v N (by omega)
  have b : (N : ℝ) * gg N (v + 1) = N * gg N v - gg (N - 1) v := by rw [gg_succ]; field_simp
  rw [b, a, show v + 1 - 2 = v - 1 by omega, show v + 1 - 1 = v by omega]
  push_cast; ring

/-- The number of free cells after the edge `(y, v)`. -/
theorem next_card (P : Perm (Fin n)) (R S : Finset (Fin n)) (y v : Fin n) :
    ((R.erase y).filter fun z => P z ∈ S.erase v) = ((R.filter fun z => P z ∈ S).erase y).erase (P.symm v) := by
  ext z
  simp only [mem_filter, mem_erase]
  have : P z ≠ v ↔ z ≠ P.symm v := by rw [ne_eq, ne_eq, eq_symm_apply]
  rw [this]; tauto

/-- The sum over a free value `v` fixed, for one permutation. -/
theorem sum_line (P : Perm (Fin n)) {R S : Finset (Fin n)} {N : ℕ} (hR : R.card = N) (hS : S.card = N) (hN : 0 < N)
    {v : Fin n} (hv : v ∈ S) : ∑ y ∈ R, (if P y ≠ v then
      gg (N - 1) ((R.erase y).filter fun z => P z ∈ S.erase v).card else 0) =
        N * gg N (R.filter fun z => P z ∈ S).card := by
  set C := R.filter fun z => P z ∈ S with hC
  set w := C.card with hw
  have CR : C ⊆ R := filter_subset _ _
  have sp : ∀ f : Fin n → ℝ, ∑ y ∈ R, f y = ∑ y ∈ C, f y + ∑ y ∈ R \ C, f y := fun f => by
    rw [add_comm]; exact (sum_sdiff CR).symm
  have cRC : ((R \ C).card : ℝ) = (N : ℝ) - w := by
    rw [card_sdiff_of_subset CR, Nat.cast_sub (card_le_card CR), hR]
  have wS : C.map P.toEmbedding ⊆ S := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hu
    exact (mem_filter.1 hz).2
  by_cases ex : P.symm v ∈ R
  · -- the value `v` is taken by a cell
    have yC : P.symm v ∈ C := mem_filter.2 ⟨ex, by rw [apply_symm_apply]; exact hv⟩
    have w0 : 0 < w := Finset.card_pos.2 ⟨_, yC⟩
    have wN : w ≤ N := hR ▸ card_le_card CR
    have t1 : ∀ y ∈ C.erase (P.symm v), (if P y ≠ v then
        gg (N - 1) ((R.erase y).filter fun z => P z ∈ S.erase v).card else 0) = gg (N - 1) (w - 2) := by
      intro y hy
      obtain ⟨ne, hyC⟩ := mem_erase.1 hy
      rw [if_pos fun e => ne (by rw [eq_symm_apply]; exact e), next_card, ← hC,
        card_erase_of_mem (mem_erase.2 ⟨ne.symm, yC⟩), card_erase_of_mem hyC, Nat.sub_sub]
    have t2 : ∀ y ∈ R \ C, (if P y ≠ v then
        gg (N - 1) ((R.erase y).filter fun z => P z ∈ S.erase v).card else 0) = gg (N - 1) (w - 1) := by
      intro y hy
      obtain ⟨_, hyC⟩ := mem_sdiff.1 hy
      have ne : y ≠ P.symm v := fun e => hyC (e ▸ yC)
      rw [if_pos fun e => ne (by rw [eq_symm_apply]; exact e), next_card, ← hC, erase_eq_of_notMem hyC,
        card_erase_of_mem yC]
    have t0 : (if P (P.symm v) ≠ v then
        gg (N - 1) ((R.erase (P.symm v)).filter fun z => P z ∈ S.erase v).card else 0) = 0 :=
      if_neg (not_not.2 (apply_symm_apply _ _))
    rw [sp, ← sum_erase_add _ _ yC, t0, add_zero, sum_congr rfl t1, sum_congr rfl t2, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, cRC, card_erase_of_mem yC, Nat.cast_sub w0, gg_cell w0 wN, Nat.cast_one]
  · -- no cell has the value `v`
    have nC : P.symm v ∉ C := fun h => ex (CR h)
    have wN : w < N := by
      have : C.map P.toEmbedding ⊆ S.erase v := fun u hu => mem_erase.2 ⟨fun e => by
        obtain ⟨z, hz, q⟩ := mem_map.1 hu
        exact nC (by rw [← e, ← q]; simpa using hz), wS hu⟩
      have := card_le_card this
      rw [card_map, card_erase_of_mem hv, hS] at this
      omega
    have ne : ∀ y ∈ R, P y ≠ v := fun y hy e => ex (by rw [← e, symm_apply_apply]; exact hy)
    have t1 : ∀ y ∈ C, (if P y ≠ v then
        gg (N - 1) ((R.erase y).filter fun z => P z ∈ S.erase v).card else 0) = gg (N - 1) (w - 1) := by
      intro y hy
      rw [if_pos (ne y (CR hy)), next_card, ← hC, erase_eq_of_notMem fun h => nC (mem_erase.1 h).2,
        card_erase_of_mem hy]
    have t2 : ∀ y ∈ R \ C, (if P y ≠ v then
        gg (N - 1) ((R.erase y).filter fun z => P z ∈ S.erase v).card else 0) = gg (N - 1) w := by
      intro y hy
      obtain ⟨hyR, hyC⟩ := mem_sdiff.1 hy
      rw [if_pos (ne y hyR), next_card, ← hC, erase_eq_of_notMem hyC, erase_eq_of_notMem nC]
    rw [sp, sum_congr rfl t1, sum_congr rfl t2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, cRC,
      gg_line w N wN]

/-- Counting the cells by their values. -/
theorem card_symm (P : Perm (Fin n)) (R S : Finset (Fin n)) :
    (R.filter fun z => P z ∈ S).card = (S.filter fun u => P.symm u ∈ R).card := by
  refine card_bij' (fun z _ => P z) (fun u _ => P.symm u) ?_ ?_ (fun _ _ => symm_apply_apply _ _)
    fun _ _ => apply_symm_apply _ _
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨h2, by rw [symm_apply_apply]; exact h1⟩
  · intro u hu
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨h2, by rw [apply_symm_apply]; exact h1⟩

theorem centred : Centred := by
  intro n a b U σ τ t ht
  have N0 : 0 < n - t := Nat.sub_pos_of_lt ht
  have cR := card_unused σ t
  have cS := card_unused τ t
  constructor
  · intro v hv
    unfold incr
    rw [sum_sub_distrib, sum_const, cR, nsmul_eq_mul, sub_eq_zero]
    unfold martNext mart
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases al : Alive a b U σ τ t p
    · simp only [al, true_and, if_true]
      exact sum_line _ cR cS N0 hv
    · simp [al]
  · intro y hy
    unfold incr
    rw [sum_sub_distrib, sum_const, cS, nsmul_eq_mul, sub_eq_zero]
    unfold martNext mart
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases al : Alive a b U σ τ t p
    · simp only [al, true_and, if_true]
      have h := sum_line (tg a b U p).symm cS cR N0 hy
      unfold cells
      rw [card_symm, ← h]
      refine sum_congr rfl fun v _ => ?_
      rw [card_symm]
      refine if_congr ?_ rfl rfl
      rw [ne_eq, ne_eq, symm_apply_eq, eq_comm]
    · simp [al]

end Superposition
