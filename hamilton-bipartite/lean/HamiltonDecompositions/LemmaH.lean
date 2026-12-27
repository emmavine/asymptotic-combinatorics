module

public import HamiltonDecompositions.LemmaHBound

/-!
# Lemma H: normalization, and the statement of `Steps.lean` (section 6 of the first written proof)
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem card_mOn card_mOn_edge mOn_eq_iff)
open scoped Classical

noncomputable section

variable {t ρ σ : Multiset ℕ} {a b c j m : ℕ}

/-- All the types without part one have almost the same `R` as one cycle. -/
theorem exists_big_bound : ∃ K C₁ C₃ : ℝ, 1 ≤ K ∧ 0 ≤ C₁ ∧ 0 ≤ C₃ ∧ (∀ j, 1 ≤ j → rT {j} ≤ K) ∧
    (∀ j, 1 ≤ j → |rT {j + 1} - rT {j}| ≤ C₁ / (j + 1 : ℕ)) ∧
    ∀ t, Big t → t ≠ 0 → |rT t - rT {t.sum}| ≤ C₃ / t.sum := by
  obtain ⟨K, hK1, hK⟩ := rT_bounded
  obtain ⟨A, hA, hD⟩ := exists_DD hK1 hK
  have hA0 : 0 ≤ A := by linarith
  have single_big : ∀ j, 2 ≤ j → Big {j} := by
    intro j hj c hc; rw [Multiset.mem_singleton] at hc; omega
  have hsing : ∀ j, 1 ≤ j → rT {j} ≤ K := by
    intro j hj
    rcases Nat.lt_or_ge j 2 with h | h
    · have : j = 1 := by omega
      subst this; rw [rT_one]; exact hK1
    · exact hK _ (single_big j h) (Multiset.singleton_ne_zero _)
  set C₁ : ℝ := 3 * A + 30 * K with hC₁
  have hC0 : 0 ≤ C₁ := by rw [hC₁]; linarith
  have hC := single_diff hK1 hK hA0 hD
  set H : ℝ := K + C₁ + A with hH
  have hH0 : 0 ≤ H := by rw [hH]; linarith
  have hbase := base_bound hK1 hK hA0 hD hC0 hC (H := H) le_rfl
  set P : ℝ := 2 * H * 8 ^ 42 + 6 * K with hP
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  refine ⟨K, C₁, 2 * (8 * (H + 16 * P)) + 8 * K, hK1, hC0, by positivity, hsing, hC, fun t ht h0 => ?_⟩
  have hs := ht.val.sum_pos h0
  have hsR : (1 : ℝ) ≤ t.sum := by exact_mod_cast hs
  rcases Nat.lt_or_ge t.sum 8 with h | h
  · refine (abs_sub_le_of_nonneg (rT_nonneg _) (rT_nonneg _) (hK t ht h0) (hsing _ hs)).trans ?_
    have h8 : (t.sum : ℝ) ≤ 8 := by exact_mod_cast h.le
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  -- the bound with the size `m = k / 4`
  obtain ⟨k, hk⟩ : ∃ k, k = t.sum := ⟨_, rfl⟩
  rw [← hk] at hsR h ⊢
  set m := k / 4 with hm
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have key : ∀ s, Big s → s ≠ 0 → s.sum = k → |rT s - rT {m}| ≤ 8 * (H + 16 * P) / k := by
    intro s hs hs0 hsk
    have h1 := majorant hK1 hH0 (le_of_eq hP.symm) hm1 (rT_nonneg _) (hsing m hm1) (fun t ht hts => by
      have := hbase _ t rfl ht (ne_zero_of_sum (by omega))
      rwa [hts] at this) (k - m) s hs.val (by omega)
    rw [ones_big hs, Nat.cast_zero, mul_zero, add_zero, show m + (k - m) = k by omega] at h1
    refine h1.trans ?_
    have hcard : 2 * Multiset.card s ≤ k := by
      have := Multiset.card_nsmul_le_sum (s := s) (a := 2) hs
      rw [smul_eq_mul, hsk] at this
      omega
    have e1 : (8 : ℝ) ^ (Multiset.card s) ≤ 4 ^ (k - m) := by
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : H * 8 ^ (Multiset.card s) / 4 ^ (k - m) ≤ H := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left e1 hH0
    have e3 : (k : ℝ) / m ≤ 8 := by
      rw [div_le_iff₀ (by linarith)]
      have : k ≤ 8 * m := by omega
      exact_mod_cast this
    have e4 : P * (2 - 1 / 4 ^ (k - m)) ≤ P * 2 :=
      mul_le_mul_of_nonneg_left (by have : (0 : ℝ) < 1 / 4 ^ (k - m) := by positivity
                                    linarith) hP0
    have e5 : (k : ℝ) / m * (P * (2 - 1 / 4 ^ (k - m))) ≤ 8 * (P * 2) :=
      (mul_le_mul_of_nonneg_left e4 (by positivity)).trans (mul_le_mul_of_nonneg_right e3 (by positivity))
    have e6 : (H * 8 ^ (Multiset.card s) / 4 ^ (k - m) + (k : ℝ) / m * (P * (2 - 1 / 4 ^ (k - m)))) / m ≤
        (H + 16 * P) / m := div_le_div_of_nonneg_right (by linarith) (by linarith)
    refine e6.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    rw [div_le_iff₀ (by linarith)] at e3
    have : 0 ≤ H + 16 * P := by positivity
    nlinarith
  have k1 := key t ht h0 hk.symm
  have k2 := key {k} (single_big k (by omega)) (Multiset.singleton_ne_zero _) (Multiset.sum_singleton _)
  have e : rT t - rT {k} = (rT t - rT {m}) - (rT {k} - rT {m}) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith

/-- The same bound for all the types, with the square of the number of parts equal to one. -/
theorem exists_sq_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, Val t → t ≠ 0 → |rT t - rT {t.sum}| ≤ B * (1 + ones t) ^ 2 / t.sum := by
  obtain ⟨K, C₁, C₃, hK1, hC0, hC3, hsing, hC, hbig⟩ := exists_big_bound
  set B : ℝ := 6 * (32 + K) + C₃ + K + C₁ with hB
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  refine ⟨B, hB0, fun t => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, o = ones t := ⟨_, rfl⟩
  induction o generalizing t with
  | zero =>
    intro ht h0
    refine (hbig t (big_of_ones ht ho.symm) h0).trans ?_
    rw [← ho]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [hB]; push_cast; linarith
  | succ o ih =>
    intro ht h0
    obtain ⟨σ, rfl⟩ := exists_one (by omega : ones t ≠ 0)
    obtain ⟨_, hσ⟩ := val_cons.1 ht
    rw [ones_cons_one] at ho ⊢
    have ho' : o = ones σ := by omega
    by_cases h0' : σ = 0
    · subst h0'
      have : (1 ::ₘ (0 : Multiset ℕ)).sum = 1 := by simp
      rw [this]
      change |rT {1} - rT {1}| ≤ _
      rw [sub_self, abs_zero]
      positivity
    have hσs := hσ.sum_pos h0'
    have hsum : (1 ::ₘ σ).sum = σ.sum + 1 := by rw [Multiset.sum_cons, add_comm]
    rw [hsum]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = σ.sum := ⟨_, rfl⟩
    have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hσs
    have hx2 : ((σ.sum + 1 : ℕ) : ℝ) = x + 1 := by rw [Nat.cast_add, Nat.cast_one, hx]
    rw [hx2, ← ho']
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = o := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    push_cast
    rw [← hy]
    rcases Nat.lt_or_ge σ.sum 5 with h5 | h5
    · have h1 := rT_crude σ.sum _ ht hsum
      have h2 : (2 : ℝ) ^ σ.sum ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) h5.le
      refine (abs_sub_le_of_nonneg (B := 32 + K) (rT_nonneg _) (rT_nonneg _) (by norm_num at h2; linarith)
        (by have := hsing (σ.sum + 1) (by omega); linarith)).trans ?_
      have hx5 : x ≤ 5 := by rw [hx]; exact_mod_cast h5.le
      rw [le_div_iff₀ (by linarith)]
      have : B ≤ B * (1 + (y + 1)) ^ 2 := le_mul_of_one_le_right hB0 (by nlinarith)
      nlinarith
    · have hx5 : 5 ≤ x := by rw [hx]; exact_mod_cast h5
      have e2 := ih σ ho' hσ h0'
      rw [← ho', ← hx, ← hy] at e2
      have e1 := hC σ.sum hσs
      rw [hx2] at e1
      have hr := hsing σ.sum hσs
      have hyx : y + 1 ≤ x + 1 := by
        have := ones_le_sum hσ
        rw [hy, ho', hx]
        have : (ones σ : ℝ) ≤ σ.sum := by exact_mod_cast this
        linarith
      rw [rT_ones hσ h0', ← hx]
      have hw : 0 < 1 + 1 / (2 * x) := by positivity
      have e3 : (1 + 1 / (2 * x)) * rT σ - rT {σ.sum + 1} = (1 + 1 / (2 * x)) * (rT σ - rT {σ.sum}) +
          rT {σ.sum} / (2 * x) + -(rT {σ.sum + 1} - rT {σ.sum}) := by ring
      rw [e3]
      have t1 : |(1 + 1 / (2 * x)) * (rT σ - rT {σ.sum})| ≤ (1 + 1 / (2 * x)) * (B * (1 + y) ^ 2 / x) := by
        rw [abs_mul, abs_of_pos hw]; exact mul_le_mul_of_nonneg_left e2 hw.le
      have t2 : |rT {σ.sum} / (2 * x)| ≤ K / (x + 1) := by
        rw [abs_of_nonneg (div_nonneg (rT_nonneg _) (by linarith))]
        exact div_le_div₀ (by linarith) hr (by linarith) (by linarith)
      refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) ((abs_neg _).le.trans e1)).trans ?_)
      obtain ⟨z, hz⟩ : ∃ z, z = 1 + y := ⟨_, rfl⟩
      rw [show 1 + (y + 1) = z + 1 by rw [hz]; ring, ← hz]
      have hz0 : 1 ≤ z := by linarith
      have hzx : z ≤ x + 1 := by linarith
      have q : (1 + 1 / (2 * x)) * (B * z ^ 2 / x) ≤ B * (z ^ 2 + 2 * z) / (x + 1) := by
        rw [show (1 + 1 / (2 * x)) * (B * z ^ 2 / x) = B * z ^ 2 * (2 * x + 1) / (2 * x ^ 2) by field_simp,
          div_le_div_iff₀ (by positivity) (by linarith)]
        have h1 : z ^ 2 * (2 * x + 1) * (x + 1) ≤ (z ^ 2 + 2 * z) * (2 * x ^ 2) := by
          have h2 : z * ((2 * x + 1) * (x + 1) - 2 * x ^ 2) ≤ 4 * x ^ 2 := by
            have : (2 * x + 1) * (x + 1) - 2 * x ^ 2 = 3 * x + 1 := by ring
            rw [this]
            nlinarith
          nlinarith
        nlinarith
      calc _ ≤ B * (z ^ 2 + 2 * z) / (x + 1) + K / (x + 1) + C₁ / (x + 1) := by linarith
        _ = (B * (z ^ 2 + 2 * z) + K + C₁) / (x + 1) := by ring
        _ ≤ B * (z + 1) ^ 2 / (x + 1) := by
            refine div_le_div_of_nonneg_right ?_ (by linarith)
            have : K + C₁ ≤ B := by rw [hB]; linarith
            nlinarith

/-! ## Normalization -/

section model

variable {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M M₁ M₂ G : Perm α} {v : α}

theorem one_symm : One S M G ↔ One S G M :=
  ⟨fun h T hT hne c1 c2 => h T hT hne c2 c1, fun h T hT hne c1 c2 => h T hT hne c2 c1⟩

/-- The number of `G` such that `M ∪ G` is one cycle, divided by the number of matchings, is `p_j`. -/
theorem card_one : ∀ (j : ℕ) {S : Finset α} {M : Perm α}, M ∈ mOn S → S.card = 2 * (j + 1) →
    (((mOn S).filter fun G => One S M G).card : ℝ) = pH (j + 1) * (mOn S).card := by
  intro j S M hM hS
  -- `Rn S M M` is `1 / p`: the recursion with `M₁ = M₂`
  have hQ : ∀ {S : Finset α} {M : Perm α}, Q S M M = ((mOn S).filter fun G => One S M G).card := by
    intro S M; unfold Q; simp only [and_self]
  rw [← hQ]
  induction j generalizing S M with
  | zero =>
    have h1 := Rn_two hM hM hS
    unfold Rn at h1
    rw [hS, show 2 * (0 + 1) / 2 = 1 from rfl, pH_one] at h1
    have hm : (mOn S).card = 1 := by rw [card_mOn, hS]; rfl
    rw [hm] at h1 ⊢
    rw [pH_one]
    norm_num at h1 ⊢
    exact h1
  | succ j ih =>
    obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < S.card)
    have hne := ne_of_mem hM hv
    have hset : S \ {v, M v, M v} = S \ {v, M v} := by congr 1; ext; simp
    rw [Q_rec hM hM hv (by omega), hset]
    have hterm : ∀ u ∈ S \ {v, M v}, (Q (S \ {v, u}) (del M v u) (del M v u) : ℝ) =
        pH (j + 1) * ((2 * j + 1).doubleFactorial : ℝ) := by
      intro u hu
      rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hu
      have hc := card_child hS hv hu.1 (Ne.symm hu.2.1)
      rw [ih (del_mem hM hv hu.1 (Ne.symm hu.2.1) (Ne.symm hu.2.2)) hc, card_mOn, hc, if_pos (even_two_mul _),
        show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    push_cast
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_sdiff_of_subset (by
      intro z hz; rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [hv, mOn_apply_mem hM hv]), card_pair hne.symm, hS, pH_succ (j := j + 1) (by omega), card_mOn, hS,
      if_pos (even_two_mul _), show 2 * (j + 1 + 1) - 1 = (2 * j + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (j + 1 + 1) - 2 = 2 * (j + 1) by omega]
    push_cast
    have : (2 * ((j : ℝ) + 1) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- `E_{M₂} R(M₁, M₂) = 1`. -/
theorem sum_Rn {j : ℕ} (hM : M₁ ∈ mOn S) (hS : S.card = 2 * (j + 1)) :
    ∑ M₂ ∈ mOn S, Rn S M₁ M₂ = (mOn S).card := by
  have hN : (0 : ℝ) < (mOn S).card := by exact_mod_cast card_pos.2 ⟨_, hM⟩
  have hp := pH_pos (j + 1)
  have h1 : ∑ M₂ ∈ mOn S, Q S M₁ M₂ = ∑ G ∈ (mOn S).filter (fun G => One S M₁ G),
      ((mOn S).filter fun M₂ => One S G M₂).card := by
    unfold Q
    simp only [card_filter]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun G _ => ?_
    by_cases h : One S M₁ G
    · simp only [h, true_and, if_true]
      exact sum_congr rfl fun M₂ _ => by rw [one_symm]
    · simp [h]
  have h2 : ∑ M₂ ∈ mOn S, (Q S M₁ M₂ : ℝ) = (pH (j + 1) * (mOn S).card) * (pH (j + 1) * (mOn S).card) := by
    rw [← Nat.cast_sum, h1, Nat.cast_sum, sum_congr rfl fun G hG => card_one j (mem_filter.1 hG).1 hS, sum_const,
      nsmul_eq_mul, card_one j hM hS]
  unfold Rn
  rw [← sum_div, h2, hS, Nat.mul_div_cancel_left _ (by norm_num)]
  field_simp

/-- Twice the number of parts equal to one is at most the number of points where `M₁` and `M₂` agree. -/
theorem ones_typ (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) :
    2 * ones (typ S M₁ M₂) ≤ (S.filter fun x => M₁ x = M₂ x).card := by
  set P := (comps S M₁ M₂).filter fun T => T.card / 2 = 1 with hP
  have h1 : ones (typ S M₁ M₂) = P.card := by
    unfold ones typ
    rw [Multiset.count_map, hP, card_def, filter_val]
    congr 1
    exact Multiset.filter_congr fun T _ => eq_comm
  have hd : ((P : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
    intro R hR R' hR' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    exact hne ((mem_comps.1 (mem_filter.1 hR).1).2.eq (mem_comps.1 (mem_filter.1 hR').1).2 hz hz')
  have h2 : (P.biUnion id).card = 2 * P.card := by
    rw [card_biUnion hd, sum_const_nat (m := 2), mul_comm]
    intro T hT
    obtain ⟨hT, hT1⟩ := mem_filter.1 hT
    obtain ⟨c, _, hc⟩ := comp_card h₁ h₂ hT
    rw [id]; omega
  rw [h1, ← h2]
  refine card_le_card fun x hx => ?_
  obtain ⟨T, hT, hxT⟩ := mem_biUnion.1 hx
  obtain ⟨hT, hT1⟩ := mem_filter.1 hT
  obtain ⟨c, _, hc⟩ := comp_card h₁ h₂ hT
  obtain ⟨hTS, hTm⟩ := mem_comps.1 hT
  have hxT' : x ∈ T := hxT
  refine mem_filter.2 ⟨hTS hxT', ?_⟩
  have hc2 : T.card = 2 := by omega
  have hpair : ({x, M₁ x} : Finset α) = T := by
    refine eq_of_subset_of_card_le ?_ (by rw [hc2, card_pair (ne_of_mem h₁ (hTS hxT')).symm])
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hxT', hTm.2.1 _ hxT']
  have := hTm.2.2.1 _ hxT'
  rw [← hpair, mem_insert, mem_singleton] at this
  rcases this with e | e
  · exact absurd e (ne_of_mem h₂ (hTS hxT'))
  · exact e.symm

/-- The second moment of the number of common points. -/
theorem second_moment {j : ℕ} (h₁ : M₁ ∈ mOn S) (hS : S.card = 2 * (j + 2)) :
    ∑ M₂ ∈ mOn S, ((S.filter fun x => M₁ x = M₂ x).card : ℝ) ^ 2 ≤ 8 * (mOn S).card := by
  set f : ℕ := (2 * j + 1).doubleFactorial with hf
  have hfpos : (0 : ℝ) < f := by rw [hf]; exact_mod_cast Nat.doubleFactorial_pos _
  have hN : ((mOn S).card : ℝ) = (2 * j + 3) * f := by
    rw [card_mOn, hS, if_pos (even_two_mul _), show 2 * (j + 2) - 1 = (2 * j + 1) + 2 by omega,
      Nat.doubleFactorial_add_two, hf]
    push_cast; ring
  have hone : ∀ x ∈ S, (((mOn S).filter fun M₂ => M₂ x = M₁ x).card : ℝ) = f := by
    intro x hx
    rw [card_mOn_edge (ne_of_mem h₁ hx).symm hx (mOn_apply_mem h₁ hx), card_mOn,
      card_child (j := j + 1) hS hx (mOn_apply_mem h₁ hx) (ne_of_mem h₁ hx).symm, if_pos (even_two_mul _),
      show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  have htwo : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → y ≠ M₁ x →
      (((mOn S).filter fun M₂ => M₂ x = M₁ x ∧ M₂ y = M₁ y).card : ℝ) * (2 * j + 1) = f := by
    intro x hx y hy hyx hyM
    have hxM := (ne_of_mem h₁ hx).symm
    have hMx := mOn_apply_mem h₁ hx
    have hyM' := (ne_of_mem h₁ hy).symm
    have hMy := mOn_apply_mem h₁ hy
    have hinv := inv_of_mem h₁
    have e1 : M₁ y ≠ x := fun e => hyM (by rw [← e, hinv])
    have e2 : M₁ y ≠ M₁ x := fun e => hyx (M₁.injective e)
    have hy' : y ∈ S \ {x, M₁ x} := by rw [mem_sdiff]; exact ⟨hy, by simp [hyx, hyM]⟩
    have hMy' : M₁ y ∈ S \ {x, M₁ x} := by rw [mem_sdiff]; exact ⟨hMy, by simp [e1, e2]⟩
    have hbij : ((mOn S).filter fun M₂ => M₂ x = M₁ x ∧ M₂ y = M₁ y).card =
        ((mOn (S \ {x, M₁ x})).filter fun τ => τ y = M₁ y).card := by
      refine card_bij' (fun σ _ => swap x (M₁ x) * σ) (fun τ _ => swap x (M₁ x) * τ) (fun σ hσ => ?_)
        (fun τ hτ => ?_) (fun σ _ => swap_mul_self_mul _ _ σ) (fun τ _ => swap_mul_self_mul _ _ τ)
      · obtain ⟨hσ, s1, s2⟩ := mem_filter.1 hσ
        refine mem_filter.2 ⟨OneFactorizations.Common.swap_mul_mem hσ hxM hx s1, ?_⟩
        rw [Perm.mul_apply, s2, swap_apply_of_ne_of_ne e1 e2]
      · obtain ⟨hτ, s2⟩ := mem_filter.1 hτ
        obtain ⟨g1, g2⟩ := OneFactorizations.Common.swap_mul_mem' hxM hx hMx hτ
        refine mem_filter.2 ⟨g1, g2, ?_⟩
        rw [Perm.mul_apply, s2, swap_apply_of_ne_of_ne e1 e2]
    have hc := card_child (j := j + 1) hS hx hMx hxM
    rw [hbij, card_mOn_edge hyM' hy' hMy', card_mOn, card_child (j := j) hc hy' hMy' hyM', if_pos (even_two_mul _), hf]
    rcases j with _ | j
    · norm_num
    · rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
        Nat.doubleFactorial_add_two]
      push_cast; ring
  have hsq : ∀ M₂ : Perm α, ((S.filter fun x => M₁ x = M₂ x).card : ℝ) ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, if M₂ x = M₁ x ∧ M₂ y = M₁ y then (1 : ℝ) else 0 := by
    intro M₂
    rw [sq, card_filter]
    push_cast
    rw [sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : M₁ x = M₂ x <;> by_cases h2 : M₁ y = M₂ y <;> simp [h1, h2, eq_comm]
  simp only [hsq]
  rw [sum_comm]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hx : ∀ x ∈ S, ∑ M₂ ∈ mOn S, ∑ y ∈ S, (if M₂ x = M₁ x ∧ M₂ y = M₁ y then (1 : ℝ) else 0) ≤
      2 * f + (2 * j + 2) * (f / (2 * j + 1)) := by
    intro x hx
    have hMx := mOn_apply_mem h₁ hx
    rw [sum_comm]
    have hcount : ∀ y, ∑ M₂ ∈ mOn S, (if M₂ x = M₁ x ∧ M₂ y = M₁ y then (1 : ℝ) else 0) =
        ((mOn S).filter fun M₂ => M₂ x = M₁ x ∧ M₂ y = M₁ y).card := by
      intro y; rw [card_filter]; push_cast; rfl
    simp only [hcount]
    have hsub : ({x, M₁ x} : Finset α) ⊆ S := by
      intro z hz; rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [hx, hMx]
    rw [← sum_sdiff hsub, add_comm]
    refine add_le_add ?_ ?_
    · refine (sum_le_card_nsmul _ _ (f : ℝ) fun y _ => ?_).trans ?_
      · rw [← hone x hx]
        have : ((mOn S).filter fun M₂ => M₂ x = M₁ x ∧ M₂ y = M₁ y).card ≤ ((mOn S).filter fun M₂ => M₂ x = M₁ x).card :=
          card_le_card fun σ hσ => by rw [mem_filter] at hσ ⊢; exact ⟨hσ.1, hσ.2.1⟩
        exact_mod_cast this
      · rw [card_pair (ne_of_mem h₁ hx).symm, nsmul_eq_mul]; norm_num
    · have hrest : ∀ y ∈ S \ {x, M₁ x}, (((mOn S).filter fun M₂ => M₂ x = M₁ x ∧ M₂ y = M₁ y).card : ℝ) =
          f / (2 * j + 1) := by
        intro y hy
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hy
        exact eq_div_of_mul_eq (by positivity) (htwo x hx y hy.1 hy.2.1 hy.2.2)
      rw [sum_congr rfl hrest, sum_const, nsmul_eq_mul, card_child (j := j + 1) hS hx hMx (ne_of_mem h₁ hx).symm]
      push_cast
      rw [show 2 * ((j : ℝ) + 1) = 2 * j + 2 by ring]
  refine (sum_le_card_nsmul _ _ _ hx).trans ?_
  rw [hS, hN, nsmul_eq_mul]
  push_cast
  have h1 : (2 * (j : ℝ) + 2) * (f / (2 * j + 1)) ≤ 2 * f := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

end model

/-- `ρ_k = 1 + O(1/k)`. -/
theorem exists_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → |rT {k} - 1| ≤ C / k := by
  obtain ⟨B, hB0, hB⟩ := exists_sq_bound
  refine ⟨6 * B, by positivity, fun k hk => ?_⟩
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.lt_or_ge k 2 with h | h
  · have : k = 1 := by omega
    subst this
    rw [rT_one, sub_self, abs_zero]; positivity
  obtain ⟨α, _, _, S, M₁, M₂, _, h₁, h₂, ht⟩ := isTyp_single (by omega : 0 < k)
  have hS := typ_sum h₁ h₂
  rw [ht, Multiset.sum_singleton] at hS
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hN : (0 : ℝ) < (mOn S).card := by exact_mod_cast card_pos.2 ⟨_, h₁⟩
  have hsum := sum_Rn (j := j + 1) h₁ hS
  have hterm : ∀ M ∈ mOn S, |rT {j + 2} - Rn S M₁ M| ≤
      B / (j + 2 : ℕ) * (2 + 1 / 2 * ((S.filter fun x => M₁ x = M x).card : ℝ) ^ 2) := by
    intro M hM
    have hs : (typ S M₁ M).sum = j + 2 := by have := typ_sum h₁ hM; omega
    rw [Rn_eq_rT (j + 1) h₁ hM hS, abs_sub_comm]
    have := hB (typ S M₁ M) (typ_pos h₁ hM) (ne_zero_of_sum (by omega))
    rw [hs] at this
    refine this.trans ?_
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 2 * (ones (typ S M₁ M) : ℝ) ≤ (S.filter fun x => M₁ x = M x).card := by exact_mod_cast ones_typ h₁ hM
    have h0 : (0 : ℝ) ≤ ones (typ S M₁ M) := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((ones (typ S M₁ M) : ℝ) - 1)]
  have e : ((mOn S).card : ℝ) * (rT {j + 2} - 1) = ∑ M ∈ mOn S, (rT {j + 2} - Rn S M₁ M) := by
    rw [sum_sub_distrib, hsum, sum_const, nsmul_eq_mul]; ring
  have h2 : ((mOn S).card : ℝ) * |rT {j + 2} - 1| ≤ (mOn S).card * (6 * B / (j + 2 : ℕ)) := by
    calc ((mOn S).card : ℝ) * |rT {j + 2} - 1| = |((mOn S).card : ℝ) * (rT {j + 2} - 1)| := by
          rw [abs_mul, abs_of_pos hN]
      _ ≤ ∑ M ∈ mOn S, |rT {j + 2} - Rn S M₁ M| := by rw [e]; exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ M ∈ mOn S, B / (j + 2 : ℕ) * (2 + 1 / 2 * ((S.filter fun x => M₁ x = M x).card : ℝ) ^ 2) :=
          sum_le_sum hterm
      _ = B / (j + 2 : ℕ) * (2 * (mOn S).card + 1 / 2 * ∑ M ∈ mOn S, ((S.filter fun x => M₁ x = M x).card : ℝ) ^ 2) := by
          rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
      _ ≤ B / (j + 2 : ℕ) * (2 * (mOn S).card + 1 / 2 * (8 * (mOn S).card)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := second_moment h₁ hS
          linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 hN

/-- **Theorem H and its corollary**, for the types. -/
theorem exists_final : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Val t → 2 ≤ t.sum → 2 * ones t ≤ t.sum →
    |rT t - 1| ≤ C * (1 + ones t) / t.sum := by
  obtain ⟨B, hB0, hB⟩ := exists_sq_bound
  obtain ⟨C, hC0, hC⟩ := exists_norm
  set D : ℝ := B + C + 22 * 2 ^ 23 with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have main : ∀ o : ℕ, ∀ t, ones t = o → Val t → 1 ≤ t.sum → 2 * o ≤ t.sum →
      |rT t - 1| ≤ D * (1 + 10 * o) / t.sum := by
    intro o
    induction o with
    | zero =>
      intro t ho ht hs _
      have hsR : (1 : ℝ) ≤ t.sum := by exact_mod_cast hs
      have h1 := hB t ht (ne_zero_of_sum hs)
      have h2 := hC t.sum hs
      rw [ho] at h1
      have e : rT t - 1 = (rT t - rT {t.sum}) + (rT {t.sum} - 1) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [hD]; norm_num
    | succ o ih =>
      intro t ho ht hs h2o
      obtain ⟨σ, rfl⟩ := exists_one (by omega : ones t ≠ 0)
      obtain ⟨_, hσ⟩ := val_cons.1 ht
      rw [ones_cons_one] at ho
      rw [Multiset.sum_cons] at h2o
      have hsum : (1 ::ₘ σ).sum = σ.sum + 1 := by rw [Multiset.sum_cons, add_comm]
      have hσs : 1 ≤ σ.sum := by omega
      rw [hsum]
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = σ.sum := ⟨_, rfl⟩
      have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hσs
      have hx2 : ((σ.sum + 1 : ℕ) : ℝ) = x + 1 := by rw [Nat.cast_add, Nat.cast_one, hx]
      rw [hx2]
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = o := ⟨_, rfl⟩
      have hy0 : 0 ≤ y := by rw [hy]; positivity
      push_cast
      rw [← hy]
      rcases Nat.lt_or_ge σ.sum 21 with h | h
      · have h1 := rT_crude σ.sum _ ht hsum
        have h2 : (2 : ℝ) ^ σ.sum ≤ 2 ^ 21 := pow_le_pow_right₀ (by norm_num) h.le
        refine (abs_sub_le_of_nonneg (B := 2 ^ 21) (rT_nonneg _) (by norm_num) (h1.trans h2) (by norm_num)).trans ?_
        have hx5 : x ≤ 21 := by rw [hx]; exact_mod_cast h.le
        rw [le_div_iff₀ (by linarith)]
        have h3 : D ≤ D * (1 + 10 * (y + 1)) := le_mul_of_one_le_right hD0 (by linarith)
        have h4 : (22 : ℝ) * 2 ^ 23 ≤ D := by rw [hD]; linarith
        nlinarith
      · have hx21 : 21 ≤ x := by rw [hx]; exact_mod_cast h
        have e2 := ih σ (by omega) hσ hσs (by omega)
        rw [← hx, ← hy] at e2
        have hyx : 2 * (y + 1) ≤ x + 1 := by
          rw [hy, hx]; have : 2 * (o + 1) ≤ σ.sum + 1 := by omega
          exact_mod_cast this
        rw [rT_ones hσ (ne_zero_of_sum hσs), ← hx]
        have hw : 0 < 1 + 1 / (2 * x) := by positivity
        have e3 : (1 + 1 / (2 * x)) * rT σ - 1 = (1 + 1 / (2 * x)) * (rT σ - 1) + 1 / (2 * x) := by ring
        rw [e3]
        have t1 : |(1 + 1 / (2 * x)) * (rT σ - 1)| ≤ (1 + 1 / (2 * x)) * (D * (1 + 10 * y) / x) := by
          rw [abs_mul, abs_of_pos hw]; exact mul_le_mul_of_nonneg_left e2 hw.le
        have t2 : |1 / (2 * x)| ≤ 1 / (x + 1) := by
          rw [abs_of_pos (by positivity)]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
        have q : (1 + 1 / (2 * x)) * (D * (1 + 10 * y) / x) ≤ D * (1 + 10 * y + 9) / (x + 1) := by
          rw [show (1 + 1 / (2 * x)) * (D * (1 + 10 * y) / x) = D * ((1 + 10 * y) * (2 * x + 1)) / (2 * x ^ 2) by field_simp,
            div_le_div_iff₀ (by positivity) (by linarith)]
          have h1 : (1 + 10 * y) * (2 * x + 1) * (x + 1) ≤ (1 + 10 * y + 9) * (2 * x ^ 2) := by
            have h2 : (1 + 10 * y) * (3 * x + 1) ≤ 18 * x ^ 2 := by nlinarith
            nlinarith
          nlinarith
        have h1D : 1 ≤ D := by rw [hD]; linarith
        calc _ ≤ D * (1 + 10 * y + 9) / (x + 1) + 1 / (x + 1) := by linarith
          _ = (D * (1 + 10 * y + 9) + 1) / (x + 1) := by ring
          _ ≤ D * (1 + 10 * (y + 1)) / (x + 1) := div_le_div_of_nonneg_right (by linarith) (by linarith)
  refine ⟨10 * D, by positivity, fun t ht hs h2 => ?_⟩
  refine (main _ t rfl ht (by omega) h2).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have : (0 : ℝ) ≤ ones t := Nat.cast_nonneg _
  nlinarith

/-- `1 / p_k ≤ 2 √k`. -/
theorem inv_pH_le : ∀ k, 1 ≤ k → 1 / pH k ≤ 2 * √k := by
  have h : ∀ j : ℕ, 1 / (4 * (j : ℝ) + 1) ≤ pH (j + 1) ^ 2 := by
    intro j
    induction j with
    | zero => rw [pH_one]; norm_num
    | succ j ih =>
      rw [pH_succ (by omega), mul_pow]
      push_cast
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hj hj, mul_nonneg (mul_nonneg hj hj) hj]
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp := pH_pos (j + 1)
  rw [div_le_iff₀ hp]
  have h1 : 1 ≤ (2 * √((j + 1 : ℕ) : ℝ) * pH (j + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have := h j
    rw [div_le_iff₀ (by positivity)] at this
    push_cast
    nlinarith [sq_nonneg (pH (j + 1))]
  exact (one_le_sq_iff₀ (by positivity)).1 h1

/-! ## The statement of `Steps.lean` -/

section fin

variable {k : ℕ} {M M₁ M₂ G : Perm (Fin (2 * k))}

theorem pms_eq (k : ℕ) : pms k = mOn (univ : Finset (Fin (2 * k))) := by
  ext σ; rw [pms, mem_filter, mem_mOn]; simp

theorem oneCycle_iff (hM : M ∈ mOn (univ : Finset (Fin (2 * k)))) (hG : G ∈ mOn (univ : Finset (Fin (2 * k))))
    (hk : 0 < k) : OneCycle M G ↔ One univ M G := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  unfold OneCycle
  constructor
  · intro h T _ hne c1 c2
    obtain ⟨x, hx⟩ := hne
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨p⟩ := h.preconnected x y
    induction p with
    | nil => exact hx
    | cons hxy _ ih =>
      refine ih ?_
      rw [SimpleGraph.fromRel_adj] at hxy
      rcases hxy.2 with (e | e) | (e | e)
      · rw [← e]; exact c1 _ hx
      · rw [← e]; exact c2 _ hx
      · have := c1 _ hx; rw [← e, inv_of_mem hM] at this; exact this
      · have := c2 _ hx; rw [← e, inv_of_mem hG] at this; exact this
  · intro h
    refine ⟨fun x y => ?_⟩
    set T := univ.filter fun y => (SimpleGraph.fromRel fun x y => M x = y ∨ G x = y).Reachable x y with hT
    have hne : T.Nonempty := ⟨x, mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
    have := h T (subset_univ _) hne (fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.trans
        (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨(ne_of_mem hM (mem_univ z)).symm, Or.inl (Or.inl rfl)⟩))⟩)
      (fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.trans
        (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨(ne_of_mem hG (mem_univ z)).symm, Or.inl (Or.inr rfl)⟩))⟩)
    have hy : y ∈ T := by rw [this]; exact mem_univ y
    exact (mem_filter.1 hy).2

theorem RH_eq (h₁ : M₁ ∈ pms k) (h₂ : M₂ ∈ pms k) (hk : 0 < k) : RH M₁ M₂ = Rn univ M₁ M₂ := by
  rw [pms_eq] at h₁ h₂
  have h : ((pms k).filter fun G => OneCycle M₁ G ∧ OneCycle M₂ G) =
      (mOn (univ : Finset (Fin (2 * k)))).filter fun G => One univ M₁ G ∧ One univ M₂ G := by
    rw [pms_eq]
    exact filter_congr fun G hG => by rw [oneCycle_iff h₁ hG hk, oneCycle_iff h₂ hG hk]
  unfold RH Rn Q
  rw [h, pms_eq, card_univ, Fintype.card_fin, Nat.mul_div_cancel_left _ (by norm_num), div_div]

end fin

end

end HamiltonDecompositions.LH

namespace HamiltonDecompositions

open Finset HamiltonDecompositions.LH
open OneFactorizations.Common (mOn)
open scoped Classical

/-- **Lemma H**, proved. -/
theorem lemmaH : LemmaH := by
  obtain ⟨C, hC0, hC⟩ := exists_final
  refine ⟨C, fun k hk M₁ h₁ M₂ h₂ => ?_⟩
  have hR := RH_eq h₁ h₂ (by omega)
  have g₁ := h₁
  have g₂ := h₂
  rw [pms_eq] at g₁ g₂
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hcard : (univ : Finset (Fin (2 * (j + 1)))).card = 2 * (j + 1) := by rw [card_univ, Fintype.card_fin]
  have hsum := typ_sum g₁ g₂
  rw [hcard] at hsum
  have hs : (typ univ M₁ M₂).sum = j + 1 := by omega
  have hones : ones (typ univ M₁ M₂) ≤ common M₁ M₂ := by
    have := ones_typ g₁ g₂
    unfold common
    omega
  have honesR : (ones (typ univ M₁ M₂) : ℝ) ≤ common M₁ M₂ := by exact_mod_cast hones
  rw [hR, Rn_eq_rT j g₁ g₂ hcard]
  have second : 2 * common M₁ M₂ ≤ j + 1 → |rT (typ univ M₁ M₂) - 1| ≤ C * (1 + common M₁ M₂) / (j + 1 : ℕ) := by
    intro h
    have := hC _ (typ_pos g₁ g₂) (by omega) (by omega)
    rw [hs] at this
    refine this.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith) hC0
  refine ⟨fun h => ?_, second, ?_⟩
  · have := second (by omega)
    rw [h] at this
    simpa using this
  · rw [← Rn_eq_rT j g₁ g₂ hcard]
    refine le_trans ?_ (inv_pH_le (j + 1) (by omega))
    have hp := pH_pos (j + 1)
    have hN : (0 : ℝ) < (mOn (univ : Finset (Fin (2 * (j + 1))))).card := by exact_mod_cast card_pos.2 ⟨_, g₁⟩
    unfold Rn
    rw [hcard, Nat.mul_div_cancel_left _ (by norm_num), div_le_div_iff₀ (by positivity) hp]
    have h1 : (Q univ M₁ M₂ : ℝ) ≤ pH (j + 1) * (mOn (univ : Finset (Fin (2 * (j + 1))))).card := by
      rw [← card_one j g₁ hcard]
      unfold Q
      have : ((mOn univ).filter fun G => One univ M₁ G ∧ One univ M₂ G).card ≤ ((mOn univ).filter fun G => One univ M₁ G).card :=
        card_le_card fun G hG => by rw [mem_filter] at hG ⊢; exact ⟨hG.1, hG.2.1⟩
      exact_mod_cast this
    nlinarith

end HamiltonDecompositions
