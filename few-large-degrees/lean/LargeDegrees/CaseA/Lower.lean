module

public import BoundedDegree.LargeColours.Upper

@[expose] public section

/-!
# Lower bound with two kept sets, where large colours are removed too

`lower_gen` : `lower_kept` of 55 with, in addition, a set `G` of colours of any degree, removed with an `L¹` error `τ`
at each step. The order of the removals plays no role.
-/

namespace LargeDegrees.CaseA

open Finset BoundedDegree
open scoped Classical

noncomputable section

variable {N r Δ : ℕ} {d : Fin r → ℕ} {C w : ℝ}

theorem lower_gen (I : Data N Δ r d C w) (E1 E2 G : Finset (Fin r)) (hdis : Disjoint E1 E2)
    (ne1 : E1.Nonempty) (ne2 : E2.Nonempty) (hle : ∀ i, i ∉ E1 → i ∉ E2 → i ∉ G → d i ≤ Δ)
    (b1 : bN N ≤ sdeg d E1) (b2 : bN N ≤ sdeg d E2) {η₀ ηr τ : ℝ}
    (hf1 : avg (regs N (sdeg d E1)) (fun H => |fJ d E1 H - 1|) ≤ η₀)
    (hf2 : avg (regs N (sdeg d E2)) (fun H => |fJ d E2 H - 1|) ≤ η₀) (hη0 : η₀ ≤ 1 / 2)
    (hr : (1 - ηr) * Bf N (N - 1) (sdeg d E1) ≤ ((regs N (sdeg d E1)).card : ℝ)) (hηr : ηr ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2)
    (hbig : ∀ i ∈ G, ∀ J : Finset (Fin r), E1 ⊆ J → i ∉ J → Disjoint (insert i J) E2 →
      avg (regs N (N - 1 - sdeg d J)) (fun H => |Xv (N - 1 - sdeg d J) (d i) H - 1|) ≤ τ ∧
        avg (regs N (sdeg d (insert i J))) (fun H => |Xv (sdeg d (insert i J)) (d i) H - 1|) ≤ τ) :
    (1 - ηr) * (1 - η₀) * mainTerm N d * (1 - 5 * η₀ - 10 * C * tailSum N w - 10 * (τ * G.card))
      ≤ (numFact N d : ℝ) := by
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
  set T1 : Finset (Fin r) → ℝ := fun J => ∑ k ∈ Ioc (N - 1 - sdeg d J) (N - 1), hterm N w k with hT1
  set T2 : Finset (Fin r) → ℝ := fun J => ∑ k ∈ Icc 1 (sdeg d J), hterm N w k with hT2
  set g : Fin r → ℝ := fun i => if i ∈ G then 1 else 0 with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => by simp only [hg]; split_ifs <;> norm_num
  -- the chain
  have hchain : ∀ S : Finset (Fin r), Disjoint S E1 → Disjoint S E2 →
      Nonempty (State N d (E1 ∪ S) (Cf (E1 ∪ S))
        (1 - 4 * η₀ - 5 * C * T1 (E1 ∪ S) - 4 * C * T2 (E1 ∪ S) - 9 * (τ * ∑ i ∈ S, g i))
        (C * T1 (E1 ∪ S) + τ * ∑ i ∈ S, g i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      rw [union_empty, sum_empty, mul_zero, mul_zero, sub_zero, add_zero]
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
      -- the two errors of this step
      have hX : ∃ η₁ η₂ : ℝ, avg (regs N j) (fun H => |Xv j (d i) H - 1|) ≤ η₁ ∧ η₁ ≤ 1 / 2 ∧
          η₁ ≤ C * (j : ℝ) ^ (-(1 + w)) + τ * g i ∧
          avg (regs N j₂) (fun H => |Xv j₂ (d i) H - 1|) ≤ η₂ ∧ η₂ ≤ 1 / 2 ∧
          η₂ ≤ C * (j₂ : ℝ) ^ (-(1 + w)) + τ * g i := by
        have p1 : 0 ≤ C * (j : ℝ) ^ (-(1 + w)) := mul_nonneg I.C_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have p2 : 0 ≤ C * (j₂ : ℝ) ^ (-(1 + w)) := mul_nonneg I.C_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        by_cases hiG : i ∈ G
        · obtain ⟨x1, x2⟩ := hbig i hiG J (by rw [hJ]; exact subset_union_left) hiJ hdisJ
          have hgi : g i = 1 := if_pos hiG
          rw [hgi, mul_one]
          exact ⟨τ, τ, x1, hτ, by linarith, hj₂s ▸ x2, hτ, by linarith⟩
        · have hgi : g i = 0 := if_neg hiG
          rw [hgi, mul_zero, add_zero, add_zero]
          exact ⟨_, _, I.est j (d i) hbj hjN hdi (hle i h1.1 h2.1 hiG) hevj (I.even i), I.small j hbj, le_rfl,
            I.est j₂ (d i) hbj₂ (Nat.sub_le _ _) hdi (hle i h1.1 h2.1 hiG) hevj₂ (I.even i), I.small j₂ hbj₂, le_rfl⟩
      obtain ⟨η₁, η₂, hX1, hη1, he1, hX2, hη2, he2⟩ := hX
      have hr1 : (regs N j).Nonempty := I.regs_ne j (by omega) (by omega) hevj
      have hr2 : (regs N (j - d i)).Nonempty :=
        I.regs_ne _ (by omega) (by omega) (hjd ▸ even_sub_sdegD I _)
      obtain ⟨S'⟩ := State.step St (hCfpos J).le i hiJ hjdef hdj hr1 hr2 hX1 hη1 hX2 hη2
      -- the constants
      have hT1' : T1 J + (j : ℝ) ^ (-(1 + w)) ≤ T1 (insert i J) := by
        have e : (j : ℝ) ^ (-(1 + w)) = hterm N w j := by rw [hterm, if_pos hbj]
        have hnm : j ∉ Ioc j (N - 1) := by simp
        rw [e]
        simp only [hT1, ← hjdef, ← hjd]
        rw [add_comm, ← sum_insert hnm]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hterm_nonneg _ _ _)
        intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · exact mem_Ioc.2 ⟨by omega, hjN⟩
        · rw [mem_Ioc] at hk ⊢; omega
      have hT2' : T2 J + (j₂ : ℝ) ^ (-(1 + w)) ≤ T2 (insert i J) := by
        have e : (j₂ : ℝ) ^ (-(1 + w)) = hterm N w j₂ := by rw [hterm, if_pos hbj₂]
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
      rw [sum_insert hiS, mul_add]
      exact ⟨{ S' with
        Pi_ge := fun F hF => by rw [← hC']; exact S'.Pi_ge F hF
        mass_ge := le_trans (by linarith) S'.mass_ge
        err_le := S'.err_le.trans (by linarith) }⟩
  -- the end of the chain
  have hE1sub : E1 ⊆ univ \ E2 := fun i hi =>
    mem_sdiff.2 ⟨mem_univ _, fun h => disjoint_left.1 hdis hi h⟩
  have hS := hchain ((univ \ E2) \ E1) sdiff_disjoint
    (disjoint_left.2 fun i hi => (mem_sdiff.1 (mem_sdiff.1 hi).1).2)
  rw [union_sdiff_of_subset hE1sub] at hS
  obtain ⟨St⟩ := hS
  have hgG : τ * ∑ i ∈ (univ \ E2) \ E1, g i ≤ τ * G.card := by
    refine mul_le_mul_of_nonneg_left ?_ hτ0
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg0 i).trans (le_of_eq ?_)
    simp only [hg]
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  have hJs : sdeg d (univ \ E2) + sdeg d E2 = N - 1 := by
    rw [← I.sum]; exact sum_sdiff (subset_univ _)
  have hdeg : N - 1 - sdeg d (univ \ E2) = sdeg d E2 := by omega
  have hfin := State.final St (hCfpos _).le hdeg (η := η₀) hf2
  have hT1le : T1 (univ \ E2) ≤ tailSum N w := sum_hterm_le_tail fun k hk => by
    rw [mem_Ioc] at hk; rw [mem_range]; omega
  have hT2le : T2 (univ \ E2) ≤ tailSum N w := sum_hterm_le_tail fun k hk => by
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
  rcases le_or_gt (1 - 5 * η₀ - 10 * C * tailSum N w - 10 * (τ * G.card)) 0 with h | h
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos ?_ h) (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mainTerm_pos _ _).le
  · refine le_trans ?_ hfin
    refine mul_le_mul hmain ?_ h.le (mul_nonneg (hCfpos _).le (phiJ_pos _ _ _).le)
    have h1 := mul_le_mul_of_nonneg_left hT1le I.C_nonneg
    have h2 := mul_le_mul_of_nonneg_left hT2le I.C_nonneg
    linarith

end

end LargeDegrees.CaseA
