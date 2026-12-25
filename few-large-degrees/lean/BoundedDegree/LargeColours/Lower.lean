module

public import BoundedDegree.Upper

@[expose] public section

/-!
# Lower bound with two kept sets of colours (for Theorem B)

Copy of `lower_bound` of `Lower.lean`, where the two blocks of equal total degree are replaced by two disjoint sets
`E1`, `E2` of colours of arbitrary total degrees `≥ b`, which may contain large colours.
-/

namespace BoundedDegree

open Finset
open scoped Classical

noncomputable section

variable {N r Δ : ℕ} {d : Fin r → ℕ} {C ω : ℝ}

/-- The degree list and the estimates used at every degree (no bound on the degrees). -/
structure Data (N Δ r : ℕ) (d : Fin r → ℕ) (C ω : ℝ) : Prop where
  pos : ∀ i, 0 < d i
  sum : ∑ i, d i = N - 1
  even : ∀ i, Even (N * d i)
  regs_ne : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) → (regs N s).Nonempty
  est : ∀ j a, bN N ≤ j → j ≤ N - 1 → 1 ≤ a → a ≤ Δ → Even (N * j) → Even (N * a) →
    avg (regs N j) (fun G => |Xv j a G - 1|) ≤ C * (j : ℝ) ^ (-(1 + ω))
  C_nonneg : 0 ≤ C
  small : ∀ j, bN N ≤ j → C * (j : ℝ) ^ (-(1 + ω)) ≤ 1 / 2

lemma even_sdegD (I : Data N Δ r d C ω) (J : Finset (Fin r)) : Even (N * sdeg d J) := by
  unfold sdeg
  rw [mul_sum]
  exact Finset.even_sum _ fun i _ => I.even i

lemma even_sub_sdegD (I : Data N Δ r d C ω) (J : Finset (Fin r)) : Even (N * (N - 1 - sdeg d J)) := by
  have h := even_sdegD I (univ : Finset (Fin r))
  rw [show sdeg d univ = N - 1 from I.sum] at h
  rw [Nat.mul_sub]
  by_cases hle : N * sdeg d J ≤ N * (N - 1)
  · exact (Nat.even_sub hle).2 (iff_of_true h (even_sdegD I J))
  · rw [Nat.sub_eq_zero_of_le (by omega)]; exact Even.zero

lemma telescope_kept (d : Fin r → ℕ) (E1 E2 : Finset (Fin r)) (hdis : Disjoint E1 E2)
    (h1 : E1.Nonempty) (h2 : E2.Nonempty) (hsum : ∑ i, d i = N - 1) :
    Bf N (N - 1) (sdeg d E1) * phiJ N d E1 * (psi N d (univ \ E2) / psi N d E1) * phiJ N d E2
      = Phi N d := by
  have hJs : sdeg d (univ \ E2) + sdeg d E2 = N - 1 := by
    rw [← hsum]; exact sum_sdiff (subset_univ E2)
  have e1 : N - 1 - sdeg d (univ \ E2) = sdeg d E2 := by omega
  have hsub : E1 ⊆ univ \ E2 := fun i hi =>
    mem_sdiff.2 ⟨mem_univ _, fun h => disjoint_left.1 hdis hi h⟩
  have hprod : (∏ i ∈ (univ \ E2) \ E1, W N (d i)) * (∏ i ∈ E1, W N (d i)) * (∏ i ∈ E2, W N (d i))
      = ∏ i, W N (d i) := by
    rw [prod_sdiff hsub, prod_sdiff (subset_univ E2)]
  have hprod' : ∏ i ∈ univ \ E2, W N (d i) = (∏ i ∈ (univ \ E2) \ E1, W N (d i)) * ∏ i ∈ E1, W N (d i) :=
    (prod_sdiff hsub).symm
  have hcard : (univ \ E2).card + E2.card = r := by
    have := card_sdiff_add_card_eq_card (subset_univ E2)
    simpa using this
  have hcard1 : E1.card ≤ (univ \ E2).card := card_le_card hsub
  have hk1 : 1 ≤ E1.card := h1.card_pos
  have hk2 : 1 ≤ E2.card := h2.card_pos
  unfold Phi Bf phiJ psi
  rw [e1, hprod', ← hprod]
  have := W_ne N (sdeg d E2)
  have := W_ne N (sdeg d E1)
  have := W_ne N (N - 1 - sdeg d E1)
  have : ∏ i ∈ (univ \ E2) \ E1, W N (d i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => W_ne N (d i)
  have : ∏ i ∈ E1, W N (d i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => W_ne N (d i)
  have : ∏ i ∈ E2, W N (d i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => W_ne N (d i)
  have hcc := cc_pos.ne'
  have hexp : cc * cc ^ (E1.card - 1) * cc ^ (univ \ E2).card * cc ^ (E2.card - 1)
      = cc ^ (r - 1) * cc ^ E1.card := by
    rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  field_simp
  linear_combination (W N (N - 1)) * hexp

/-- **Lower bound**, with two kept sets of colours `E1`, `E2` of arbitrary total degrees. -/
theorem lower_kept (I : Data N Δ r d C ω) (E1 E2 : Finset (Fin r)) (hdis : Disjoint E1 E2)
    (ne1 : E1.Nonempty) (ne2 : E2.Nonempty) (hle : ∀ i, i ∉ E1 → i ∉ E2 → d i ≤ Δ)
    (b1 : bN N ≤ sdeg d E1) (b2 : bN N ≤ sdeg d E2) {η₀ ηr : ℝ}
    (hf1 : avg (regs N (sdeg d E1)) (fun H => |fJ d E1 H - 1|) ≤ η₀)
    (hf2 : avg (regs N (sdeg d E2)) (fun H => |fJ d E2 H - 1|) ≤ η₀) (hη0 : η₀ ≤ 1 / 2)
    (hr : (1 - ηr) * Bf N (N - 1) (sdeg d E1) ≤ ((regs N (sdeg d E1)).card : ℝ)) (hηr : ηr ≤ 1) :
    (1 - ηr) * (1 - η₀) * mainTerm N d * (1 - 5 * η₀ - 10 * C * tailSum N ω) ≤ (numFact N d : ℝ) := by
  have h12 : sdeg d E1 + sdeg d E2 ≤ N - 1 := by
    rw [← I.sum, sdeg, sdeg, ← sum_union hdis]
    exact sum_le_sum_of_subset (subset_univ _)
  have hpos1 : ∀ E : Finset (Fin r), E.Nonempty → 1 ≤ sdeg d E := by
    rintro E ⟨i, hi⟩
    exact le_trans (I.pos i) (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)
  have hs1 := hpos1 E1 ne1
  have hs2 := hpos1 E2 ne2
  have hβreg : (regs N (sdeg d E1)).Nonempty :=
    I.regs_ne _ hs1 (by omega) (even_sdegD I _)
  obtain ⟨hne, ⟨S0⟩⟩ := State.base (N := N) (d := d) (E := E1) hβreg (by omega) hf1 hη0
  set n0 : ℝ := ((lists N d E1).card : ℝ) with hn0
  have hn0pos : 0 < n0 := by rw [hn0]; exact_mod_cast hne.card_pos
  set Cf : Finset (Fin r) → ℝ := fun J =>
    n0 * (psi N d J / psi N d E1) * Real.exp ((∑ i ∈ J, uu (d i) - ∑ i ∈ E1, uu (d i)) / N) with hCf
  have hCfpos : ∀ J, 0 < Cf J := fun J =>
    mul_pos (mul_pos hn0pos (div_pos (psi_pos _ _ _) (psi_pos _ _ _))) (Real.exp_pos _)
  set T1 : Finset (Fin r) → ℝ := fun J => ∑ k ∈ Ioc (N - 1 - sdeg d J) (N - 1), hterm N ω k with hT1
  set T2 : Finset (Fin r) → ℝ := fun J => ∑ k ∈ Icc 1 (sdeg d J), hterm N ω k with hT2
  -- the chain
  have hchain : ∀ S : Finset (Fin r), Disjoint S E1 → Disjoint S E2 →
      Nonempty (State N d (E1 ∪ S) (Cf (E1 ∪ S))
        (1 - 4 * η₀ - 5 * C * T1 (E1 ∪ S) - 4 * C * T2 (E1 ∪ S)) (C * T1 (E1 ∪ S))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      rw [union_empty]
      have hC0 : Cf E1 = n0 := by
        simp only [hCf, sub_self, zero_div, Real.exp_zero, mul_one, div_self (psi_pos N d E1).ne']
      have hT10 : 0 ≤ T1 E1 := sum_nonneg fun k _ => hterm_nonneg _ _ _
      have hT20 : 0 ≤ T2 E1 := sum_nonneg fun k _ => hterm_nonneg _ _ _
      have hCT1 := mul_nonneg I.C_nonneg hT10
      have hCT2 := mul_nonneg I.C_nonneg hT20
      exact ⟨{ S0 with
        Pi_ge := fun F hF => by rw [hC0]; exact S0.Pi_ge F hF
        mass_ge := le_trans (by linarith) S0.mass_ge
        err_le := S0.err_le.trans hCT1 }⟩
    | insert i S hiS ih =>
      intro h1 h2
      rw [disjoint_insert_left] at h1 h2
      obtain ⟨St⟩ := ih h1.2 h2.2
      set J := E1 ∪ S with hJ
      have hiJ : i ∉ J := by rw [hJ, mem_union, not_or]; exact ⟨h1.1, hiS⟩
      have hJ' : E1 ∪ insert i S = insert i J := by rw [hJ, union_insert]
      rw [hJ']
      have hs' : sdeg d (insert i J) = d i + sdeg d J := sum_insert hiJ
      -- the degrees at this step
      have hdisJ : Disjoint (insert i J) E2 := by
        rw [disjoint_insert_left, hJ, disjoint_union_left]
        exact ⟨h2.1, hdis, h2.2⟩
      have hroom : sdeg d (insert i J) + sdeg d E2 ≤ N - 1 := by
        rw [← I.sum, sdeg, sdeg, ← sum_union hdisJ]
        exact sum_le_sum_of_subset (subset_univ _)
      have hlow : sdeg d E1 ≤ sdeg d J := by
        exact sum_le_sum_of_subset (by rw [hJ]; exact subset_union_left)
      have hdi := I.pos i
      set j := N - 1 - sdeg d J with hjdef
      have hbj : bN N ≤ j := le_trans b2 (by omega)
      have hjN : j ≤ N - 1 := Nat.sub_le _ _
      have hdj : d i ≤ j := by omega
      have hjd : j - d i = N - 1 - sdeg d (insert i J) := by omega
      set j₂ := N - 1 - (j - d i) with hj₂
      have hj₂s : j₂ = sdeg d (insert i J) := by omega
      have hbj₂ : bN N ≤ j₂ := le_trans b1 (by omega)
      have hevj : Even (N * j) := even_sub_sdegD I J
      have hevj₂ : Even (N * j₂) := hj₂s ▸ even_sdegD I _
      have hX1 := I.est j (d i) hbj hjN hdi (hle i h1.1 h2.1) hevj (I.even i)
      have hX2 := I.est j₂ (d i) hbj₂ (Nat.sub_le _ _) hdi (hle i h1.1 h2.1) hevj₂ (I.even i)
      have hr1 : (regs N j).Nonempty := I.regs_ne j (by omega) (by omega) hevj
      have hr2 : (regs N (j - d i)).Nonempty :=
        I.regs_ne _ (by omega) (by omega) (hjd ▸ even_sub_sdegD I _)
      obtain ⟨S'⟩ := State.step St (hCfpos J).le i hiJ hjdef hdj hr1 hr2 hX1 (I.small j hbj) hX2
        (I.small j₂ hbj₂)
      -- the constants
      have hT1' : T1 J + (j : ℝ) ^ (-(1 + ω)) ≤ T1 (insert i J) := by
        have e : (j : ℝ) ^ (-(1 + ω)) = hterm N ω j := by rw [hterm, if_pos hbj]
        have hnm : j ∉ Ioc j (N - 1) := by simp
        rw [e]
        simp only [hT1, ← hjdef, ← hjd]
        rw [add_comm, ← sum_insert hnm]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hterm_nonneg _ _ _)
        intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · exact mem_Ioc.2 ⟨by omega, hjN⟩
        · rw [mem_Ioc] at hk ⊢; omega
      have hT2' : T2 J + (j₂ : ℝ) ^ (-(1 + ω)) ≤ T2 (insert i J) := by
        have e : (j₂ : ℝ) ^ (-(1 + ω)) = hterm N ω j₂ := by rw [hterm, if_pos hbj₂]
        have hnm : j₂ ∉ Icc 1 (sdeg d J) := by rw [mem_Icc]; omega
        rw [e]
        simp only [hT2]
        rw [add_comm, ← sum_insert hnm]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hterm_nonneg _ _ _)
        intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · rw [mem_Icc]; omega
        · rw [mem_Icc] at hk ⊢; omega
      have hC' : Cf J * (Bf N j (d i) * Real.exp (uu (d i) / N)) = Cf (insert i J) := by
        have hexp : Real.exp ((∑ i ∈ J, uu (d i) - ∑ i ∈ E1, uu (d i)) / N) * Real.exp (uu (d i) / N)
            = Real.exp ((∑ k ∈ insert i J, uu (d k) - ∑ i ∈ E1, uu (d i)) / N) := by
          rw [← Real.exp_add]; congr 1; rw [sum_insert hiJ]; ring
        simp only [hCf]
        rw [← hexp, ← psi_step (N := N) d J i hiJ, ← hjdef]
        ring
      have hmul1 := mul_le_mul_of_nonneg_left hT1' I.C_nonneg
      have hmul2 := mul_le_mul_of_nonneg_left hT2' I.C_nonneg
      rw [mul_add] at hmul1 hmul2
      exact ⟨{ S' with
        Pi_ge := fun F hF => by rw [← hC']; exact S'.Pi_ge F hF
        mass_ge := le_trans (by linarith) S'.mass_ge
        err_le := S'.err_le.trans hmul1 }⟩
  -- the end of the chain
  have hE1sub : E1 ⊆ univ \ E2 := fun i hi =>
    mem_sdiff.2 ⟨mem_univ _, fun h => disjoint_left.1 hdis hi h⟩
  have hS := hchain ((univ \ E2) \ E1) sdiff_disjoint
    (disjoint_left.2 fun i hi => (mem_sdiff.1 (mem_sdiff.1 hi).1).2)
  rw [union_sdiff_of_subset hE1sub] at hS
  obtain ⟨St⟩ := hS
  have hJs : sdeg d (univ \ E2) + sdeg d E2 = N - 1 := by
    rw [← I.sum]; exact sum_sdiff (subset_univ _)
  have hdeg : N - 1 - sdeg d (univ \ E2) = sdeg d E2 := by omega
  have hfin := State.final St (hCfpos _).le hdeg (η := η₀) hf2
  have hT1le : T1 (univ \ E2) ≤ tailSum N ω := sum_hterm_le_tail fun k hk => by
    rw [mem_Ioc] at hk; rw [mem_range]; omega
  have hT2le : T2 (univ \ E2) ≤ tailSum N ω := sum_hterm_le_tail fun k hk => by
    rw [mem_Icc] at hk; rw [mem_range]; omega
  -- the first count
  have hn0low : (1 - ηr) * (1 - η₀) * (Bf N (N - 1) (sdeg d E1) * phiJ N d E1) ≤ n0 := by
    have hnb : (0 : ℝ) < (regs N (sdeg d E1)).card := by exact_mod_cast hβreg.card_pos
    have hm := (abs_le.1 ((abs_avg_sub_one_le hβreg (fJ d E1)).trans hf1)).1
    have hsum : n0 = ((regs N (sdeg d E1)).card : ℝ) * (phiJ N d E1 * avg (regs N (sdeg d E1)) (fJ d E1)) := by
      have h2 : n0 = ∑ H ∈ regs N (sdeg d E1), (Tn d E1 H : ℝ) := by
        rw [hn0, card_lists_eq_sum_Tn]; push_cast; rfl
      rw [h2, sum_congr rfl fun H _ => Tn_eq_mul_fJ d E1 H, ← mul_sum]
      unfold avg
      field_simp
    have hphi := phiJ_pos N d E1
    have hB := Bf_pos N (N - 1) (sdeg d E1)
    have hmge : 1 - η₀ ≤ avg (regs N (sdeg d E1)) (fJ d E1) := by linarith
    rw [hsum]
    calc (1 - ηr) * (1 - η₀) * (Bf N (N - 1) (sdeg d E1) * phiJ N d E1)
        = ((1 - ηr) * Bf N (N - 1) (sdeg d E1)) * (phiJ N d E1 * (1 - η₀)) := by ring
      _ ≤ ((regs N (sdeg d E1)).card : ℝ) * (phiJ N d E1 * avg (regs N (sdeg d E1)) (fJ d E1)) := by
          refine mul_le_mul hr (mul_le_mul_of_nonneg_left hmge hphi.le) ?_ hnb.le
          exact mul_nonneg hphi.le (by linarith)
  have htel := telescope_kept (N := N) d E1 E2 hdis ne1 ne2 I.sum
  have hu : ∀ i, uu (d i) ≤ 0 := by
    intro i
    have h1 : (1 : ℝ) ≤ d i := by exact_mod_cast I.pos i
    unfold uu
    have : 1 / (12 * (d i : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hmain : (1 - ηr) * (1 - η₀) * mainTerm N d ≤ Cf (univ \ E2) * phiJ N d E2 := by
    have hexp : Real.exp ((∑ i, uu (d i)) / N)
        ≤ Real.exp ((∑ i ∈ univ \ E2, uu (d i) - ∑ i ∈ E1, uu (d i)) / N) := by
      apply Real.exp_le_exp.2
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h := sum_sdiff (f := fun i => uu (d i)) (subset_univ E2)
      have h1 : ∑ i ∈ E1, uu (d i) ≤ 0 := sum_nonpos fun i _ => hu i
      have h2 : ∑ i ∈ E2, uu (d i) ≤ 0 := sum_nonpos fun i _ => hu i
      linarith
    have h0 : 0 ≤ (1 - ηr) * (1 - η₀) := mul_nonneg (by linarith) (by linarith)
    have hq : 0 ≤ psi N d (univ \ E2) / psi N d E1 * phiJ N d E2 :=
      mul_nonneg (div_nonneg (psi_pos _ _ _).le (psi_pos _ _ _).le) (phiJ_pos _ _ _).le
    unfold mainTerm
    rw [← htel]
    calc (1 - ηr) * (1 - η₀) * (Bf N (N - 1) (sdeg d E1) * phiJ N d E1 * (psi N d (univ \ E2) / psi N d E1)
            * phiJ N d E2 * Real.exp ((∑ i, uu (d i)) / N))
        = ((1 - ηr) * (1 - η₀) * (Bf N (N - 1) (sdeg d E1) * phiJ N d E1))
            * (psi N d (univ \ E2) / psi N d E1 * phiJ N d E2) * Real.exp ((∑ i, uu (d i)) / N) := by
          ring
      _ ≤ n0 * (psi N d (univ \ E2) / psi N d E1 * phiJ N d E2)
            * Real.exp ((∑ i ∈ univ \ E2, uu (d i) - ∑ i ∈ E1, uu (d i)) / N) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn0low hq) hexp (Real.exp_pos _).le
            (mul_nonneg hn0pos.le hq)
      _ = Cf (univ \ E2) * phiJ N d E2 := by simp only [hCf]; ring
  rcases le_or_gt (1 - 5 * η₀ - 10 * C * tailSum N ω) 0 with h | h
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos ?_ h) (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mainTerm_pos _ _).le
  · refine le_trans ?_ hfin
    refine mul_le_mul hmain ?_ h.le (mul_nonneg (hCfpos _).le (phiJ_pos _ _ _).le)
    have h1 := mul_le_mul_of_nonneg_left hT1le I.C_nonneg
    have h2 := mul_le_mul_of_nonneg_left hT2le I.C_nonneg
    linarith


end

end BoundedDegree
