module

public import OneFactorizations.ClusterExpansion.RookDisc

@[expose] public section

/-!
# `StepOne`, part 5: `E_Γ ∏ φ(ξ_a) = 1 + o(1)` by Gaussian domination on every support (no cluster expansion)
-/

namespace DenseHost.Blocks

open Finset OneFactorizations OneFactorizations.Common
open OneFactorizations.ClusterExpansion
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The support of an exponent vector. -/
def spt (n : Fin N → ℕ) : Finset (Fin N) := univ.filter fun a => n a ≠ 0

/-- Sum over the supports: if the term of `n` is at most `∏_{a ∈ supp n} h_t (n a)` with `t = |supp n|`, and
`∑_{m ≥ 1} h_t m ≤ b_t`, then the finite sums over `n ≠ 0` are at most `∑_{J ≠ ∅} b_{|J|}^{|J|}`. -/
lemma sum_le_supports (F : (Fin N → ℕ) → ℝ) (h : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (h0 : ∀ t m, 0 ≤ h t m) (hF : ∀ n, F n ≤ ∏ a ∈ spt n, h (spt n).card (n a))
    (hb : ∀ t, 1 ≤ t → t ≤ N → ∀ M, ∑ m ∈ Ico 1 M, h t m ≤ b t) (s : Finset (Fin N → ℕ))
    (hs : (0 : Fin N → ℕ) ∉ s) :
    ∑ n ∈ s, F n ≤ ∑ J ∈ (univ : Finset (Fin N)).powerset.erase ∅, b J.card ^ J.card := by
  have hm : ∀ n ∈ s, spt n ∈ (univ : Finset (Fin N)).powerset.erase ∅ := by
    intro n hn
    refine mem_erase.2 ⟨fun he => hs ?_, mem_powerset.2 (subset_univ _)⟩
    have : n = 0 := by
      funext a
      by_contra ha
      have : a ∈ spt n := mem_filter.2 ⟨mem_univ _, ha⟩
      rw [he] at this
      exact absurd this (notMem_empty _)
    exact this ▸ hn
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun J hJ => ?_
  obtain ⟨M, hM⟩ : ∃ M, ∀ n ∈ s, ∀ a, n a < M :=
    ⟨(s.sup fun n => univ.sup n) + 1, fun n hn a => Nat.lt_succ_of_le
      ((le_sup (f := n) (mem_univ a)).trans (le_sup (f := fun n => univ.sup n) hn))⟩
  have hJ1 : 1 ≤ J.card := card_pos.2 (nonempty_iff_ne_empty.2 (mem_erase.1 hJ).1)
  have hJN : J.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
  set H : Fin N → ℕ → ℝ := fun a m => if a ∈ J then h J.card m else 1 with hH
  set T : Fin N → Finset ℕ := fun a => if a ∈ J then Ico 1 M else {0} with hT
  have hsub : s.filter (fun n => spt n = J) ⊆ Fintype.piFinset T := by
    intro n hn
    rw [mem_filter] at hn
    refine Fintype.mem_piFinset.2 fun a => ?_
    have hiff : a ∈ J ↔ n a ≠ 0 := by rw [← hn.2]; simp [spt]
    simp only [hT]
    split_ifs with ha
    · exact mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 (hiff.1 ha), hM n hn.1 a⟩
    · rw [mem_singleton]
      by_contra h
      exact ha (hiff.2 h)
  have hH0 : ∀ a m, 0 ≤ H a m := fun a m => by
    simp only [hH]; split_ifs
    exacts [h0 _ _, zero_le_one]
  have h1 : ∀ n ∈ s.filter (fun n => spt n = J), F n ≤ ∏ a, H a (n a) := by
    intro n hn
    have e := (mem_filter.1 hn).2
    refine (hF n).trans_eq ?_
    rw [e, hH, prod_ite_mem, univ_inter]
  refine (sum_le_sum h1).trans ((sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
    prod_nonneg fun a _ => hH0 _ _).trans ?_)
  rw [← prod_univ_sum T H]
  have h2 : ∀ a, ∑ m ∈ T a, H a m ≤ if a ∈ J then b J.card else 1 := by
    intro a
    simp only [hT, hH]
    split_ifs
    · exact hb _ hJ1 hJN M
    · simp
  refine (prod_le_prod₀ (fun a _ => sum_nonneg fun m _ => hH0 a m) fun a _ => h2 a).trans_eq ?_
  rw [prod_ite_mem, univ_inter, prod_const]

/-- The sum over all supports. -/
lemma supports_le {b : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1 / 2) (hb0 : ∀ t, 0 ≤ b t)
    (hb : ∀ t, 1 ≤ t → t ≤ N → Real.exp 1 * N * b t / t ≤ q) :
    ∑ J ∈ (univ : Finset (Fin N)).powerset.erase ∅, b J.card ^ J.card ≤ 2 * q := by
  have e : ∑ J ∈ (univ : Finset (Fin N)).powerset.erase ∅, b J.card ^ J.card =
      ∑ t ∈ range N, (N.choose (t + 1) : ℝ) * b (t + 1) ^ (t + 1) := by
    have h := sum_powerset_apply_card (fun t => if t = 0 then (0 : ℝ) else b t ^ t) (x := (univ : Finset (Fin N)))
    rw [card_univ, Fintype.card_fin, sum_range_succ'] at h
    simp only [Nat.succ_ne_zero, if_false, if_true, smul_zero, add_zero, nsmul_eq_mul] at h
    rw [← h, ← sum_erase (univ : Finset (Fin N)).powerset (a := ∅) (by simp)]
    refine sum_congr rfl fun J hJ => ?_
    rw [if_neg (card_ne_zero.2 (nonempty_iff_ne_empty.2 (mem_erase.1 hJ).1))]
  rw [e]
  have h1 : ∀ t ∈ range N, (N.choose (t + 1) : ℝ) * b (t + 1) ^ (t + 1) ≤ q ^ (t + 1) := by
    intro t ht
    have htN : t + 1 ≤ N := Nat.succ_le_of_lt (mem_range.1 ht)
    set s := t + 1 with hs
    have s0 : (0 : ℝ) < s := by exact_mod_cast Nat.succ_pos t
    have c1 : (N.choose s : ℝ) ≤ (Real.exp 1 * N / s) ^ s := by
      have h2 : (N.choose s : ℝ) ≤ (N : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s N
      have h3 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _
      refine h2.trans ?_
      have f0 : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
      have h4 : (N : ℝ) ^ s / s.factorial = (N / s : ℝ) ^ s * ((s : ℝ) ^ s / s.factorial) := by
        rw [div_pow]; field_simp
      rw [h4]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      rw [← Real.exp_one_pow, ← mul_pow]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_right c1 (pow_nonneg (hb0 _) _)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (hb0 _)) ?_ s
    refine le_of_eq_of_le ?_ (hb s (Nat.succ_le_succ (Nat.zero_le _)) htN)
    ring
  refine (sum_le_sum h1).trans ?_
  have h2 : ∑ t ∈ range N, q ^ (t + 1) = q * ∑ t ∈ range N, q ^ t := by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  have h3 : ∑ t ∈ range N, q ^ t ≤ 2 := by
    refine (sum_le_sum fun t _ => pow_le_pow_left₀ hq hq1 t).trans ?_
    exact sum_geometric_two_le N
  rw [h2, mul_comm 2 q]
  exact mul_le_mul_of_nonneg_left h3 hq

/-- **The cluster estimate.** `Γ` restricted to `t` sites has norm at most `μ t`. -/
lemma E_near_one (Γ : Fin N → Fin N → ℂ) (hΓ : ∀ a b, Γ a b = Γ b a) (φ : ℕ → ℂ) (hφ : φ 0 = 1)
    (μ : ℕ → ℝ) (hμ : ∀ t, 1 ≤ t → t ≤ N → 0 < μ t)
    (hbd : ∀ J : Finset (Fin N), J.Nonempty →
      Bd (fun a b => if a ∈ J ∧ b ∈ J then Γ a b else 0) (μ J.card))
    (b : ℕ → ℝ) (hb0 : ∀ t, 0 ≤ b t)
    (hb : ∀ t, 1 ≤ t → t ≤ N → ∀ M, ∑ m ∈ Ico 1 M, ‖φ m‖ * beta (Real.sqrt (Real.exp 1 * μ t)) m ≤ b t)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (hbq : ∀ t, 1 ≤ t → t ≤ N → Real.exp 1 * N * b t / t ≤ q)
    (hsum : Summable fun n : Fin N → ℕ => (∏ a, φ (n a)) * haf Γ n) :
    ‖E Γ (fun _ => φ) - 1‖ ≤ 2 * q := by
  set F : (Fin N → ℕ) → ℂ := fun n => (∏ a, φ (n a)) * haf Γ n with hF
  have F0 : F 0 = 1 := by simp [hF, hφ, haf_zero]
  have hE : E Γ (fun _ => φ) - 1 = ∑' n, if n = 0 then 0 else F n := by
    have : E Γ (fun _ => φ) = ∑' n, F n := rfl
    rw [this, hsum.tsum_eq_add_tsum_ite 0, F0, add_sub_cancel_left]
  set h : ℕ → ℕ → ℝ := fun t m => ‖φ m‖ * beta (Real.sqrt (Real.exp 1 * μ t)) m with hh
  have hterm : ∀ n, ‖F n‖ ≤ ∏ a ∈ spt n, h (spt n).card (n a) := by
    intro n
    rcases (spt n).eq_empty_or_nonempty with he | hne
    · have : n = 0 := by
        funext a
        by_contra ha
        have : a ∈ spt n := mem_filter.2 ⟨mem_univ _, ha⟩
        rw [he] at this
        exact absurd this (notMem_empty _)
      rw [he, this, F0, prod_empty, norm_one]
    set J := spt n with hJ
    have hJ1 : 1 ≤ J.card := card_pos.2 hne
    have hJN : J.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
    set ΓJ : Fin N → Fin N → ℂ := fun a b => if a ∈ J ∧ b ∈ J then Γ a b else 0 with hΓJ
    have hsymJ : ∀ a b, ΓJ a b = ΓJ b a := fun a b => by
      simp only [hΓJ, and_comm, hΓ a b]
    have hn0 : ∀ a ∉ J, n a = 0 := fun a ha => by
      by_contra h
      exact ha (mem_filter.2 ⟨mem_univ _, h⟩)
    have hhaf : haf Γ n = haf ΓJ n :=
      haf_congr Γ ΓJ hΓ hsymJ J (fun a ha c hc => by simp [hΓJ, ha, hc]) n hn0
    have h1 := haf_bound (W := ΓJ) (hμ _ hJ1 hJN) (hbd J hne) le_rfl n
    have h2 : ∏ a, φ (n a) = ∏ a ∈ J, φ (n a) :=
      (prod_subset (subset_univ J) fun a _ ha => by rw [hn0 a ha, hφ]).symm
    have h3 : ∏ a, beta (Real.sqrt (Real.exp 1 * μ J.card)) (n a) =
        ∏ a ∈ J, beta (Real.sqrt (Real.exp 1 * μ J.card)) (n a) :=
      (prod_subset (subset_univ J) fun a _ ha => by rw [hn0 a ha, beta_zero]).symm
    simp only [hF, norm_mul, hhaf, h2, norm_prod]
    rw [h3] at h1
    refine (mul_le_mul_of_nonneg_left h1 (prod_nonneg fun a _ => norm_nonneg _)).trans_eq ?_
    rw [← prod_mul_distrib]
  set C := ∑ J ∈ (univ : Finset (Fin N)).powerset.erase ∅, b J.card ^ J.card with hC
  have hfin : ∀ s : Finset (Fin N → ℕ), ∑ n ∈ s, ‖if n = 0 then 0 else F n‖ ≤ C := by
    intro s
    have e : ∑ n ∈ s, ‖if n = 0 then 0 else F n‖ = ∑ n ∈ s.erase 0, ‖F n‖ := by
      rw [← sum_erase s (a := 0) (by simp)]
      exact sum_congr rfl fun n hn => by rw [if_neg (ne_of_mem_erase hn)]
    rw [e]
    exact sum_le_supports (fun n => ‖F n‖) h b (fun t m => mul_nonneg (norm_nonneg _)
      (beta_nonneg (Real.sqrt_nonneg _) _)) hterm hb (s.erase 0) (notMem_erase _ _)
  have hs2 : Summable fun n => ‖if n = 0 then 0 else F n‖ :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin
  rw [hE]
  refine (norm_tsum_le_tsum_norm hs2).trans ?_
  exact (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfin).trans (supports_le hq hq1 hb0 hbq)

end

end DenseHost.Blocks
