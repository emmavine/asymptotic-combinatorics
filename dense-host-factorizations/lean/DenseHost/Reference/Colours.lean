module

public import DenseHost.Inclusion.Rooted

@[expose] public section

/-!
# Lemma 9.2: the union of `j` random colours of a fixed factorization of the host

This is the second of the three statements of `Section9`, for every exponent `ρ ≤ min δ (1/3)`. It is the argument of
`OneFactorizations.stepNormColours`, with `g` colours instead of `2n - 1`.
-/

namespace DenseHost.Reference

open Finset Matrix Filter Equiv OneFactorizations DenseHost.Switch
open scoped Classical Topology

noncomputable section

theorem colours_norm (c₀ : ℝ) (hc : 0 < c₀) (δ : ℝ) (hδ : 0 < δ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρδ : ρ ≤ δ)
    (hρ3 : ρ ≤ 1 / 3) (K : ℕ) : ∃ C' : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))),
      IsHost c₀ δ G g → ∀ F : Fin g → Perm (Fin (2 * n)), IsPartial F → colourGraph F = G → ∀ j, blk δ n ≤ j →
        j ≤ g → avgSub j F (fun H => if opNorm (DenseHost.centred H j) ≤ 2 * (j : ℝ) ^ (-ρ) then 0 else 1) ≤
          C' * (((2 * n : ℕ) : ℝ) ^ K)⁻¹ := by
  have hκ : 0 < kap δ := by unfold kap; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈((K : ℝ) + 2) / kap δ⌉₊ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.ceil_pos.2 (by positivity)
  have hqκ : (K : ℝ) + 2 ≤ kap δ * q := by
    have h := Nat.le_ceil (((K : ℝ) + 2) / kap δ)
    rw [← hq, div_le_iff₀ hκ, mul_comm] at h
    exact h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 3 * q := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  refine ⟨2 * ((m + 1) * (m : ℝ) ^ (2 * m)), 1, fun n hn g G hG F hF hFG j hj hjg => ?_⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNr : (0 : ℝ) < N := by linarith
  have hb : (N : ℝ) ^ kap δ ≤ j := by
    refine le_trans (Nat.le_ceil _) ?_
    have : blk δ n = ⌈(N : ℝ) ^ kap δ⌉₊ := by unfold blk; rw [hNdef]
    exact_mod_cast this ▸ hj
  have hj0 : (0 : ℝ) < j := lt_of_lt_of_le (Real.rpow_pos_of_pos hNr _) hb
  have hj1 : 1 ≤ j := by exact_mod_cast hj0
  have hjr1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hg1 : 1 ≤ g := hj1.trans hjg
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg1
  have hgN : g ≤ N := by
    have h1 := hG.regular ⟨0, by omega⟩
    rw [hNdef, ← h1]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hjg.trans hgN
  have hR : opNorm (DenseHost.centred G g) ≤ (N : ℝ) ^ (-δ) := by
    rw [hNdef]
    exact hG.norm_le
  revert hF hFG hG hR
  clear hn
  revert G F
  rw [← hNdef]
  intro G F hG hF hFG hR
  set p : ℝ := (j : ℝ) / g with hp
  set T : Finset (Fin g) → ℝ :=
    fun S => ∑ u, ∑ v, (colourMatrix F (OneFactorizations.centred p S) ^ m) u v ^ 2 with hT
  have hT0 : ∀ S, 0 ≤ T S := fun S => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  set τ : ℝ := (j : ℝ) ^ ((2 : ℝ) / 3) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hj0 _
  have hτm : (τ ^ 2) ^ m = (j : ℝ) ^ m * (j : ℝ) ^ q := by
    rw [← pow_mul, hτ, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le, ← pow_add,
      ← Real.rpow_natCast (j : ℝ) (m + q)]
    congr 1
    rw [hm]; push_cast; ring
  have hτm0 : 0 < (τ ^ 2) ^ m := by positivity
  -- the colour matrix is `A_H - p A_G`
  have hmat : ∀ S : Finset (Fin g), ∀ u v, colourMatrix F (OneFactorizations.centred p S) u v =
      adj (colourGraphOn F S) u v - p * adj G u v := by
    intro S u v
    unfold colourMatrix adj
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
    have hG' : G.Adj u v ↔ ∃ i, F i u = v := by
      rw [← hFG, colourGraph, colourGraphOn_adj hF]
      simp
    by_cases h : ∃ i, F i u = v
    · obtain ⟨i, hi⟩ := h
      have huv : u ≠ v := fun e => (hF.1 i).1 u (hi.trans e.symm)
      have huniq : ∀ i', F i' u = v → i' = i := by
        intro i' hi'
        by_contra hne
        exact hF.2 hne u (hi'.trans hi.symm)
      rw [sum_eq_single i (fun c _ hc => if_neg fun e => hc (huniq c e)) (fun h => absurd (mem_univ _) h), if_pos hi,
        if_pos (hG'.2 ⟨i, hi⟩), mul_one]
      have e : (colourGraphOn F S).Adj u v ↔ i ∈ S := by
        rw [colourGraphOn_adj hF]
        constructor
        · rintro ⟨i', h1, h2⟩; rwa [huniq i' h2] at h1
        · exact fun h => ⟨i, h, hi⟩
      unfold OneFactorizations.centred
      rw [if_congr e rfl rfl]
    · have h1 : ¬(colourGraphOn F S).Adj u v := fun c => by
        obtain ⟨i, -, hi⟩ := (colourGraphOn_adj hF S u v).1 c
        exact h ⟨i, hi⟩
      rw [sum_eq_zero fun c _ => if_neg fun e => h ⟨c, e⟩, if_neg h1, if_neg (mt hG'.1 h), mul_zero, sub_zero]
  have hsym : ∀ S : Finset (Fin g), (colourMatrix F (OneFactorizations.centred p S))ᵀ =
      colourMatrix F (OneFactorizations.centred p S) := by
    intro S
    ext u v
    rw [transpose_apply, hmat, hmat]
    unfold adj
    simp only [Matrix.of_apply, SimpleGraph.adj_comm]
  have good : ∀ S : Finset (Fin g), T S ≤ (τ ^ 2) ^ m →
      opNorm (DenseHost.centred (colourGraphOn F S) j) ≤ 2 * (j : ℝ) ^ (-ρ) := by
    intro S hS
    set M := colourMatrix F (OneFactorizations.centred p S) with hM
    have h1 : opNorm M ≤ τ := (opNorm_le_iff M hτ0.le).2 fun x => sq_norm_mulVec_le M (hsym S) m hm1 τ hS x
    have e : DenseHost.centred (colourGraphOn F S) j = ((j : ℝ)⁻¹) • M + DenseHost.centred G g := by
      ext u v
      rw [Matrix.add_apply, Matrix.smul_apply, hM, hmat]
      simp only [DenseHost.centred, Matrix.of_apply, smul_eq_mul, hp]
      field_simp
      ring
    rw [e]
    refine (opNorm_add_le _ _).trans ?_
    rw [opNorm_smul, abs_of_pos (inv_pos.2 hj0), two_mul]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hj0).le).trans ?_
      have e1 : (j : ℝ)⁻¹ * τ = (j : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [hτ, ← Real.rpow_neg_one, ← Real.rpow_add hj0]; norm_num
      rw [e1]
      exact Real.rpow_le_rpow_of_exponent_le hjr1 (neg_le_neg hρ3)
    · refine hR.trans ((Real.rpow_le_rpow_of_nonpos hj0 hjN (by linarith)).trans ?_)
      exact Real.rpow_le_rpow_of_exponent_le hjr1 (neg_le_neg hρδ)
  have ind : ∀ S : Finset (Fin g),
      (if opNorm (DenseHost.centred (colourGraphOn F S) j) ≤ 2 * (j : ℝ) ^ (-ρ) then (0 : ℝ) else 1) ≤
        T S / (τ ^ 2) ^ m := by
    intro S
    split_ifs with h
    · exact div_nonneg (hT0 S) hτm0.le
    · rw [one_le_div hτm0]
      exact (not_le.1 fun hle => h (good S hle)).le
  have htr := sum_trace_le F j m hj1 hjg
  have hC : (0 : ℝ) < g.choose j := by exact_mod_cast Nat.choose_pos hjg
  unfold avgSub
  rw [card_powersetCard, card_univ, Fintype.card_fin, div_le_iff₀ hC]
  refine (sum_le_sum fun S _ => ind S).trans ?_
  rw [← sum_div, div_le_iff₀ hτm0]
  refine htr.trans ?_
  have hNj : (N : ℝ) ^ (K + 2) ≤ (j : ℝ) ^ q := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hNr.le _) hb q
    refine le_trans ?_ h1
    rw [← Real.rpow_natCast ((N : ℝ) ^ kap δ) q, ← Real.rpow_mul hNr.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hNr1 ?_
    push_cast; exact hqκ
  have hg2 : (g : ℝ) + 1 ≤ 2 * N := by
    have : (g : ℝ) ≤ N := by exact_mod_cast hgN
    linarith
  rw [hτm]
  set A : ℝ := (m + 1) * (m : ℝ) ^ (2 * m) with hA
  have hA0 : 0 ≤ A := by positivity
  have hJ : 0 ≤ (j : ℝ) ^ m := by positivity
  generalize (j : ℝ) ^ m = J at *
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg2 (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hA0 hJ))).trans ?_
  have e : 2 * A * ((N : ℝ) ^ K)⁻¹ * (g.choose j : ℝ) * (J * (j : ℝ) ^ q) =
      2 * N * (g.choose j : ℝ) * (N * (A * J)) * ((j : ℝ) ^ q / (N : ℝ) ^ (K + 2)) := by
    rw [pow_add]
    field_simp
  rw [e]
  refine le_mul_of_one_le_right (by positivity) ?_
  rwa [one_le_div (by positivity)]

end

end DenseHost.Reference
