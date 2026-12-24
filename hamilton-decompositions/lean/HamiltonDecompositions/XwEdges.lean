module

public import HamiltonDecompositions.SmallDegrees

/-!
# The probability that a uniform Hamilton cycle contains a given set of edges

`#{F ⊇ S} ≤ m₂ (A / N)^|S|` with an absolute constant `A`, for every set `S` of at most `N` edges. The switch of
`SmallDegrees.lean` gives the factors `2 / (N - 8 - i)`; the last eight edges are dropped.
-/

@[expose] public section

namespace HamiltonDecompositions.XwB

open Finset
open OneFactorizations (regs)
open OneFactorizations.Entropy (prod_sub_lower)
open HamiltonDecompositions.SmallDeg
open TwoFactorizations.SmallDeg (LN card_nbr card_darts card_darts' card_sym_pairs)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The switch, iterated over the edges of `S`. -/
lemma contain_mul (S : Finset (Sym2 (Fin N))) : (∀ e ∈ S, ¬e.IsDiag) → S.card + 8 ≤ N →
    ((X ∅ S).card : ℝ) * ∏ i ∈ range S.card, (((N - 8 : ℕ) : ℝ) - i) ≤ 2 ^ S.card * (hams N).card := by
  induction S using Finset.induction with
  | empty =>
    intro _ _
    have : X (∅ : Finset (Sym2 (Fin N))) ∅ = hams N := by ext; simp [mem_X]
    simp [this]
  | insert e S heS ih =>
    intro hd hc
    rw [card_insert_of_notMem heS] at hc
    have h1 := ih (fun e he => hd e (mem_insert_of_mem he)) (by omega)
    rw [card_insert_of_notMem heS]
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun h => hd _ (mem_insert_self _ _) h
      have h2 := edge_upper (L := ∅) (l := 0) (fun v => by simp [LN]) hxy heS
      have e1 : 2 * N - (4 * 0 + 16 + 2 * S.card) = 2 * (N - 8 - S.card) := by omega
      rw [e1] at h2
      have h3 : (X ∅ (insert s(x, y) S)).card * (N - 8 - S.card) ≤ 2 * (X ∅ S).card := by
        have : 2 * ((X ∅ (insert s(x, y) S)).card * (N - 8 - S.card)) ≤ 2 * (2 * (X ∅ S).card) := by
          calc _ = (X ∅ (insert s(x, y) S)).card * (2 * (N - 8 - S.card)) := by ring
            _ ≤ _ := h2
            _ = _ := by ring
        omega
      have h4 : ((X ∅ (insert s(x, y) S)).card : ℝ) * (((N - 8 : ℕ) : ℝ) - S.card) ≤ 2 * (X ∅ S).card := by
        rw [← Nat.cast_sub (by omega)]; exact_mod_cast h3
      have hP : 0 ≤ ∏ i ∈ range S.card, (((N - 8 : ℕ) : ℝ) - i) := prod_nonneg fun i hi => by
        have : i ≤ N - 8 := by have := mem_range.1 hi; omega
        have : (i : ℝ) ≤ ((N - 8 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [prod_range_succ]
      calc _ = ((X ∅ (insert s(x, y) S)).card : ℝ) * (((N - 8 : ℕ) : ℝ) - S.card) *
            ∏ i ∈ range S.card, (((N - 8 : ℕ) : ℝ) - i) := by ring
        _ ≤ 2 * (X ∅ S).card * ∏ i ∈ range S.card, (((N - 8 : ℕ) : ℝ) - i) := mul_le_mul_of_nonneg_right h4 hP
        _ = 2 * ((X ∅ S).card * ∏ i ∈ range S.card, (((N - 8 : ℕ) : ℝ) - i)) := by ring
        _ ≤ 2 * (2 ^ S.card * (hams N).card) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = _ := by ring

lemma contain_small {S : Finset (Sym2 (Fin N))} (hd : ∀ e ∈ S, ¬e.IsDiag) (hN : 16 ≤ N) (hc : S.card + 8 ≤ N) :
    ((X ∅ S).card : ℝ) ≤ (hams N).card * (4 * Real.exp 1 / N) ^ S.card := by
  have h1 := contain_mul S hd hc
  have h2 := prod_sub_lower (n := N - 8) (e := S.card) (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h3 : ((N : ℝ) / (2 * Real.exp 1)) ^ S.card ≤ (((N - 8 : ℕ) : ℝ) / Real.exp 1) ^ S.card := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : N ≤ 2 * (N - 8) := by omega
    have h : (N : ℝ) ≤ 2 * ((N - 8 : ℕ) : ℝ) := by exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) he]
    nlinarith
  have h4 := (mul_le_mul_of_nonneg_left (h3.trans h2) (Nat.cast_nonneg (X ∅ S).card)).trans h1
  have hx : (0 : ℝ) < (N : ℝ) / (2 * Real.exp 1) := by positivity
  rw [← le_div_iff₀ (pow_pos hx _)] at h4
  refine h4.trans (le_of_eq ?_)
  rw [mul_comm (2 ^ S.card : ℝ), mul_div_assoc, ← div_pow]
  congr 2
  field_simp
  ring

/-- The absolute constant. -/
def Ac : ℝ := 4 * Real.exp 1 * 2 ^ 16

lemma Ac_pos : 0 < Ac := by unfold Ac; positivity

/-- **Containing a set of edges**, for every size up to `N`. -/
theorem contain_le {S : Finset (Sym2 (Fin N))} (hd : ∀ e ∈ S, ¬e.IsDiag) (hN : 16 ≤ N) (hc : S.card ≤ N) :
    ((X ∅ S).card : ℝ) ≤ (hams N).card * (Ac / N) ^ S.card := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hA : (0 : ℝ) ≤ (hams N).card := Nat.cast_nonneg _
  have e0 : Ac / N = 4 * Real.exp 1 / N * 2 ^ 16 := by unfold Ac; ring
  set u : ℝ := 4 * Real.exp 1 / N with hu
  have hu0 : 0 < u := by positivity
  rcases le_or_gt (S.card + 8) N with h | h
  · refine (contain_small hd hN h).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [e0, mul_pow]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (s := S) (n := N - 8) (by omega)
    have h1 := contain_small (S := T) (fun e he => hd e (hTS he)) hN (by omega)
    have h2 : (X ∅ S).card ≤ (X ∅ T).card := card_le_card fun F hF => by
      rw [mem_X] at hF ⊢
      exact ⟨hF.1, hF.2.1, fun e he => hF.2.2 e (hTS he)⟩
    refine (Nat.cast_le.2 h2).trans (h1.trans (mul_le_mul_of_nonneg_left ?_ hA))
    rw [hT, e0, ← hu, mul_pow]
    obtain ⟨d, hd8, hd⟩ : ∃ d, d ≤ 8 ∧ S.card = N - 8 + d := ⟨S.card - (N - 8), by omega, by omega⟩
    have h3 : 1 ≤ u ^ d * (2 ^ 16) ^ S.card := by
      have a1 : (1 / (N : ℝ)) ^ 8 ≤ u ^ d := by
        have b1 : 1 / (N : ℝ) ≤ u := div_le_div_of_nonneg_right (by linarith) hN0.le
        have b2 : 1 / (N : ℝ) ≤ 1 := by
          rw [div_le_one hN0]; exact_mod_cast (by omega : 1 ≤ N)
        exact (pow_le_pow_of_le_one (by positivity) b2 hd8).trans (pow_le_pow_left₀ (by positivity) b1 d)
      have a2 : (N : ℝ) ^ 8 ≤ (2 ^ 16) ^ S.card := by
        have b1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
        calc (N : ℝ) ^ 8 ≤ (2 ^ N) ^ 8 := pow_le_pow_left₀ hN0.le b1 8
          _ = 2 ^ (N * 8) := by rw [pow_mul]
          _ ≤ 2 ^ (16 * S.card) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = _ := by rw [pow_mul]
      calc (1 : ℝ) = (1 / (N : ℝ)) ^ 8 * (N : ℝ) ^ 8 := by rw [← mul_pow]; field_simp
        _ ≤ _ := mul_le_mul a1 a2 (by positivity) (by positivity)
    rw [hd, pow_add] at *
    calc u ^ (N - 8) = u ^ (N - 8) * 1 := by ring
      _ ≤ u ^ (N - 8) * (u ^ d * ((2 ^ 16) ^ (N - 8) * (2 ^ 16) ^ d)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring

end

end HamiltonDecompositions.XwB
