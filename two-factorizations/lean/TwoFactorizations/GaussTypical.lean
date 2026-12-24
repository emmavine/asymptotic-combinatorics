module

public import TwoFactorizations.GaussRatio

/-!
# Atypical degree profiles

A degree profile is the type of a tuple of permutations of `2k` indices. If the counts of the tuple (`cell` of the
library) are within a relative error `N^(-1/10)` of their means, so are the counts of the profile. The deviations are
bounded by Chernoff's inequality at every matrix of a good ball.
-/

@[expose] public section

namespace TwoFactorizations.Gauss

open Finset Equiv
open OneFactorizations.GaussEstimate
open OneFactorizations (cell)
open scoped Nat Classical

set_option maxRecDepth 20000

noncomputable section

variable {k N : ℕ} {a : ℝ}

/-! ## The counts of a type -/

/-- The two indices of the block `i`. -/
def ix (i : Fin k) (ε : Fin 2) : Fin (k * 2) := finProdFinEquiv (i, ε)

lemma ix_inj {i i' : Fin k} {ε ε' : Fin 2} : ix i ε = ix i' ε' ↔ i = i' ∧ ε = ε' := by
  unfold ix
  rw [EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff]

lemma hb_ix (i : Fin k) (ε : Fin 2) : hb (ix i ε) = i := by simp [hb, ix]

lemma exists_ix (s : Fin (k * 2)) : ∃ i ε, s = ix i ε :=
  ⟨(finProdFinEquiv.symm s).1, (finProdFinEquiv.symm s).2, (finProdFinEquiv.apply_symm_apply s).symm⟩

/-- Indicator of `σ r = s`. -/
def ind (σ : Perm (Fin (k * 2))) (r s : Fin (k * 2)) : ℝ := if σ r = s then 1 else 0

lemma block_ind (σ : Perm (Fin (k * 2))) (r : Fin (k * 2)) (j : Fin k) :
    (if hb (σ r) = j then (1 : ℝ) else 0) = ∑ δ, ind σ r (ix j δ) := by
  obtain ⟨j', δ', h⟩ := exists_ix (σ r)
  unfold ind
  rw [h, hb_ix]
  simp only [ix_inj, Fin.sum_univ_two]
  by_cases c : j' = j
  · fin_cases δ' <;> simp [c]
  · simp [c]

lemma cnt_eq (σ : Perm (Fin (k * 2))) (i j : Fin k) :
    (cnt σ i j : ℝ) = ∑ ε, ∑ δ, ind σ (ix i ε) (ix j δ) := by
  unfold cnt
  rw [card_filter]
  push_cast
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, sum_eq_single i]
  · refine sum_congr rfl fun ε _ => ?_
    rw [← block_ind]
    have := hb_ix i ε
    unfold ix at this ⊢
    simp only [this, true_and]
  · intro b _ hbi
    refine sum_eq_zero fun ε _ => ?_
    have := hb_ix b ε
    unfold ix at this
    simp only [this, hbi, false_and, if_false]
  · intro h; exact absurd (mem_univ _) h

lemma card_cell (P : Fin N → Perm (Fin (k * 2))) (r s : Fin (k * 2)) :
    ((cell P r s).card : ℝ) = ∑ v, ind (P v) r s := by
  unfold cell ind
  rw [card_filter]; push_cast; rfl

lemma card_cell2 (P : Fin N → Perm (Fin (k * 2))) (r r' s s' : Fin (k * 2)) :
    ((cell P r s ∩ cell P r' s').card : ℝ) = ∑ v, ind (P v) r s * ind (P v) r' s' := by
  unfold cell ind
  rw [← filter_and, card_filter]; push_cast
  refine sum_congr rfl fun v _ => ?_
  by_cases h : P v r = s <;> by_cases h' : P v r' = s' <;> simp [h, h']

lemma cellM_eq (P : Fin N → Perm (Fin (k * 2))) (i j : Fin k) :
    (cellM (fun v => ty (P v)) i j : ℝ) = ∑ ε, ∑ δ, ((cell P (ix i ε) (ix j δ)).card : ℝ) := by
  unfold cellM
  push_cast
  simp only [ty_val, cnt_eq, card_cell]
  rw [sum_comm]
  exact sum_congr rfl fun ε _ => sum_comm

lemma cross_eq (P : Fin N → Perm (Fin (k * 2))) (i i' j j' : Fin k) :
    (∑ v, ((ty (P v) i j).val * (ty (P v) i' j').val : ℕ) : ℝ) =
      ∑ ε, ∑ δ, ∑ ε', ∑ δ', ((cell P (ix i ε) (ix j δ) ∩ cell P (ix i' ε') (ix j' δ')).card : ℝ) := by
  push_cast
  simp only [ty_val, cnt_eq, card_cell2, Fin.sum_univ_two, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by ring

lemma ind4 (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] (h1 : ¬(A ∧ B)) (h2 : ¬(C ∧ D)) (h3 : ¬(A ∧ C)) (h4 : ¬(B ∧ D)) :
    (if ((if A then (1 : ℝ) else 0) + (if B then 1 else 0)) + ((if C then 1 else 0) + (if D then 1 else 0)) = 2
      then (1 : ℝ) else 0) =
      (if A then 1 else 0) * (if D then 1 else 0) + (if B then 1 else 0) * (if C then 1 else 0) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
    simp only [a, b, c, d, true_and, and_true, not_true, not_false_iff, if_true, if_false] at h1 h2 h3 h4 ⊢ <;>
    norm_num

lemma two_eq (P : Fin N → Perm (Fin (k * 2))) (i j : Fin k) :
    ((univ.filter fun v => ty (P v) i j = 2).card : ℝ) =
      ((cell P (ix i 0) (ix j 0) ∩ cell P (ix i 1) (ix j 1)).card : ℝ) +
        ((cell P (ix i 0) (ix j 1) ∩ cell P (ix i 1) (ix j 0)).card : ℝ) := by
  rw [card_filter, card_cell2, card_cell2, ← sum_add_distrib]
  push_cast
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = P v := ⟨_, rfl⟩
  rw [← hσ]
  have h : ty σ i j = 2 ↔ (cnt σ i j : ℝ) = 2 := by
    rw [Fin.ext_iff, ty_val]
    change cnt σ i j = 2 ↔ _
    norm_cast
  have j01 : ix j 0 ≠ ix j 1 := fun e => by simpa using (ix_inj.1 e).2
  have i01 : ix i 0 ≠ ix i 1 := fun e => by simpa using (ix_inj.1 e).2
  have a1 : ∀ r, ¬(σ r = ix j 0 ∧ σ r = ix j 1) := fun r h => j01 (h.1.symm.trans h.2)
  have a2 : ∀ s, ¬(σ (ix i 0) = s ∧ σ (ix i 1) = s) := fun s h => i01 (σ.injective (h.1.trans h.2.symm))
  have b1 := a1 (ix i 0)
  have b2 := a1 (ix i 1)
  have b3 := a2 (ix j 0)
  have b4 := a2 (ix j 1)
  rw [if_congr h rfl rfl, cnt_eq]
  simp only [Fin.sum_univ_two, ind]
  exact ind4 _ _ _ _ b1 b2 b3 b4

/-- An atypical profile comes from atypical tuples of permutations. -/
lemma atypical_lift (hk : 3 ≤ k) {C : ℝ} (P : Fin N → Perm (Fin (k * 2)))
    (h : Atypical C fun v => ty (P v)) : OneFactorizations.Atypical C P := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  by_contra hn
  unfold OneFactorizations.Atypical at hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = C * (N : ℝ) ^ (-(1 / 10 : ℝ)) := ⟨_, rfl⟩
  rw [← hτ] at h1 h2
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (N : ℝ) / ((k * 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (N : ℝ) / (((k * 2 : ℕ) : ℝ) * (((k * 2 : ℕ) : ℝ) - 1)) := ⟨_, rfl⟩
  rw [← hp] at h1
  rw [← hq] at h2
  have k2 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  have k3 : (k : ℝ) * 2 - 1 ≠ 0 := by linarith
  have p4 : 2 * (N : ℝ) / k = 4 * p := by rw [hp, cast2]; field_simp; ring
  have q2 : (N : ℝ) / (k * (2 * k - 1)) = 2 * q := by rw [hq, cast2]; field_simp
  have q8 : 4 * (N : ℝ) / (k * (2 * k - 1)) = 8 * q := by rw [hq, cast2]; field_simp; ring
  have q16 : 8 * (N : ℝ) / (k * (2 * k - 1)) = 16 * q := by rw [hq, cast2]; field_simp; ring
  have z1 : ∀ r s s', s ≠ s' → ((cell P r s ∩ cell P r s').card : ℝ) = 0 := by
    intro r s s' hs
    rw [card_cell2]
    refine sum_eq_zero fun v _ => ?_
    unfold ind
    by_cases e : P v r = s
    · rw [if_neg (show ¬P v r = s' from fun e' => hs (e.symm.trans e')), mul_zero]
    · rw [if_neg e, zero_mul]
  have z2 : ∀ r r' s, r ≠ r' → ((cell P r s ∩ cell P r' s).card : ℝ) = 0 := by
    intro r r' s hr
    rw [card_cell2]
    refine sum_eq_zero fun v _ => ?_
    unfold ind
    by_cases e : P v r = s
    · rw [if_neg (show ¬P v r' = s from fun e' => hr ((P v).injective (e.trans e'.symm))), mul_zero]
    · rw [if_neg e, zero_mul]
  have ne1 : ∀ i : Fin k, ix i 0 ≠ ix i 1 := fun i e => by simpa using (ix_inj.1 e).2
  have ne2 : ∀ {i i' : Fin k} (ε ε' : Fin 2), i ≠ i' → ix i ε ≠ ix i' ε' := fun ε ε' hi e => hi (ix_inj.1 e).1
  rcases h with ⟨i, j, h⟩ | ⟨i, j, h⟩ | ⟨i, i', j, j', hij, h⟩ | ⟨i, i', j, j', hi, hj, h⟩ <;> rw [← hτ] at h
  · rw [cellM_eq, p4] at h
    simp only [Fin.sum_univ_two] at h
    have c1 := abs_le.1 (h1 (ix i 0) (ix j 0))
    have c2 := abs_le.1 (h1 (ix i 0) (ix j 1))
    have c3 := abs_le.1 (h1 (ix i 1) (ix j 0))
    have c4 := abs_le.1 (h1 (ix i 1) (ix j 1))
    refine absurd h (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;>
      linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]
  · rw [two_eq, q2] at h
    have c1 := abs_le.1 (h2 (ix i 0) (ix i 1) (ix j 0) (ix j 1) (ne1 i) (ne1 j))
    have c2 := abs_le.1 (h2 (ix i 0) (ix i 1) (ix j 1) (ix j 0) (ne1 i) (ne1 j).symm)
    refine absurd h (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [c1.1, c1.2, c2.1, c2.2]
  · rw [cross_eq, q8] at h
    simp only [Fin.sum_univ_two] at h
    rcases hij with ⟨rfl, hj⟩ | ⟨hi, rfl⟩
    · have z : ∀ ε δ δ', ((cell P (ix i ε) (ix j δ) ∩ cell P (ix i ε) (ix j' δ')).card : ℝ) = 0 :=
        fun ε δ δ' => z1 _ _ _ (ne2 δ δ' hj)
      simp only [z] at h
      have c := fun ε ε' δ δ' (e : ix i ε ≠ ix i ε') => abs_le.1 (h2 (ix i ε) (ix i ε') (ix j δ) (ix j' δ') e (ne2 δ δ' hj))
      have c1 := c 0 1 0 0 (ne1 i)
      have c2 := c 0 1 0 1 (ne1 i)
      have c3 := c 0 1 1 0 (ne1 i)
      have c4 := c 0 1 1 1 (ne1 i)
      have d1 := c 1 0 0 0 (ne1 i).symm
      have d2 := c 1 0 0 1 (ne1 i).symm
      have d3 := c 1 0 1 0 (ne1 i).symm
      have d4 := c 1 0 1 1 (ne1 i).symm
      refine absurd h (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;>
        linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2]
    · have z : ∀ ε ε' δ, ((cell P (ix i ε) (ix j δ) ∩ cell P (ix i' ε') (ix j δ)).card : ℝ) = 0 :=
        fun ε ε' δ => z2 _ _ _ (ne2 ε ε' hi)
      simp only [z] at h
      have c := fun ε ε' δ δ' (e : ix j δ ≠ ix j δ') => abs_le.1 (h2 (ix i ε) (ix i' ε') (ix j δ) (ix j δ') (ne2 ε ε' hi) e)
      have c1 := c 0 0 0 1 (ne1 j)
      have c2 := c 0 1 0 1 (ne1 j)
      have c3 := c 1 0 0 1 (ne1 j)
      have c4 := c 1 1 0 1 (ne1 j)
      have d1 := c 0 0 1 0 (ne1 j).symm
      have d2 := c 0 1 1 0 (ne1 j).symm
      have d3 := c 1 0 1 0 (ne1 j).symm
      have d4 := c 1 1 1 0 (ne1 j).symm
      refine absurd h (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;>
        linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2]
  · rw [cross_eq, q16] at h
    have c := fun ε ε' δ δ' => abs_le.1 (h2 (ix i ε) (ix i' ε') (ix j δ) (ix j' δ') (ne2 ε ε' hi) (ne2 δ δ' hj))
    have s1 := sum_le_sum (s := univ) fun ε _ => sum_le_sum (s := univ) fun δ _ => sum_le_sum (s := univ)
      fun ε' _ => sum_le_sum (s := univ) fun δ' _ => (c ε ε' δ δ').1
    have s2 := sum_le_sum (s := univ) fun ε _ => sum_le_sum (s := univ) fun δ _ => sum_le_sum (s := univ)
      fun ε' _ => sum_le_sum (s := univ) fun δ' _ => (c ε ε' δ δ').2
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2
    push_cast at s1 s2
    refine absurd h (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith

end

end TwoFactorizations.Gauss
