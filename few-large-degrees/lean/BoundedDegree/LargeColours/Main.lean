module

public import BoundedDegree.Defs
public import BoundedDegree.LargeColours.Upper
public import BoundedDegree.Count.RegularCount
public import BoundedDegree.Blocks.Conclusion

@[expose] public section

/-!
# Theorem B from the local estimate

Section 3.6 of the article: two large colours (no block), one large colour with many small colours (one block,
`BlockEstimate`), one large colour with few small colours (configuration count of section 4).
-/

namespace BoundedDegree

open Finset Filter Topology
open scoped Classical

noncomputable section

variable {N r Δ : ℕ} {d : Fin r → ℕ} {C ω : ℝ}

lemma Tn_single (i : Fin r) {H : SimpleGraph (Fin N)} (hH : IsRegular H (d i)) : Tn d {i} H = 1 := by
  unfold Tn
  rw [card_eq_one]
  refine ⟨Function.update (fun _ => ⊥) i H, ?_⟩
  ext F
  rw [decs, mem_filter, mem_lists, mem_singleton]
  have hu : ∀ G : Fin r → SimpleGraph (Fin N), unionG {i} G = G i := fun G => by
    unfold unionG; rw [sup_singleton]
  rw [hu]
  constructor
  · rintro ⟨⟨_, h0, _⟩, h⟩
    funext k
    by_cases hk : k = i
    · rw [hk, Function.update_self]; exact h
    · rw [Function.update_of_ne hk]; exact h0 k (by simpa using hk)
  · rintro rfl
    refine ⟨⟨fun k hk => ?_, fun k hk => ?_, fun a ha b hb hab => ?_⟩, Function.update_self _ _ _⟩
    · rw [mem_singleton.1 hk, Function.update_self]; exact hH
    · exact Function.update_of_ne (by simpa using hk) _ _
    · exact absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) hab

lemma fJ_single (i : Fin r) {H : SimpleGraph (Fin N)} (hH : IsRegular H (d i)) : fJ d {i} H = 1 := by
  have h1 : phiJ N d {i} = 1 := by
    unfold phiJ sdeg
    simp [(W_pos N (d i)).ne']
  rw [fJ, Tn_single i hH, h1]; simp

lemma sdeg_single (i : Fin r) : sdeg d {i} = d i := by simp [sdeg]

lemma avg_fJ_single {η : ℝ} (hη : 0 ≤ η) (i : Fin r) :
    avg (regs N (d i)) (fun H => |fJ d {i} H - 1|) ≤ η := by
  have h : ∑ H ∈ regs N (d i), |fJ d {i} H - 1| = 0 :=
    sum_eq_zero fun H hH => by rw [fJ_single i (mem_regs.1 hH), sub_self, abs_zero]
  unfold avg
  rw [h, zero_div]; exact hη

lemma fJ_single_facts (i : Fin r) : ∀ x ∈ facts N d, fJ d {i} (unionG {i} x) = 1 := by
  intro x hx
  have h : unionG {i} x = x i := by unfold unionG; rw [sup_singleton]
  rw [h]
  exact fJ_single i ((mem_lists.1 (mem_facts_lists hx)).1 i (mem_univ _))

/-- Lower and upper bounds together. -/
lemma kept_conclude {e : ℝ} (hM : Moments N Δ C ω e) (I : Data N Δ r d C ω) {η ε : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / 400) (hηε : 200 * η ≤ ε)
    (E1 E2 : Finset (Fin r)) (hdis : Disjoint E1 E2) (ne1 : E1.Nonempty) (ne2 : E2.Nonempty)
    (hle : ∀ i, i ∉ E1 → i ∉ E2 → d i ≤ Δ) (b1 : bN N ≤ sdeg d E1) (b2 : bN N ≤ sdeg d E2)
    (hf1 : avg (regs N (sdeg d E1)) (fun H => |fJ d E1 H - 1|) ≤ η)
    (hf2 : avg (regs N (sdeg d E2)) (fun H => |fJ d E2 H - 1|) ≤ η)
    (hreg : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) →
      |((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) s - 1| ≤ η)
    (𝒜 ℬ : Finset (Finset (Fin r))) (k : ℕ)
    (hA : ∀ E ∈ 𝒜, E.Nonempty ∧ bN N ≤ sdeg d E ∧ E.card ≤ k)
    (hB : ∀ E ∈ ℬ, E.Nonempty ∧ bN N ≤ sdeg d E ∧ E.card ≤ k)
    (hle' : ∀ F1 ∈ 𝒜, ∀ F2 ∈ ℬ, ∀ i, i ∉ F1 → i ∉ F2 → d i ≤ Δ)
    (hone : ∃ F1 ∈ 𝒜, ∃ F2 ∈ ℬ, Disjoint F1 F2)
    (hfA : ∀ E ∈ 𝒜, ∀ x ∈ facts N d, fJ d E (unionG E x) = 1)
    (hfB : ∀ E ∈ ℬ, (∀ x ∈ facts N d, fJ d E (unionG E x) = 1) ∨
      (avg (regs N (sdeg d E)) (fun H => fJ d E H ^ 2) ≤ 1 + η ∧ ∃ F1 ∈ 𝒜, Disjoint F1 E))
    (hte : tailSum N e ≤ η) (htω : C * tailSum N ω ≤ η) (hsmk : (2 * k : ℝ) / 4 / N ≤ η) :
    |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε := by
  have hregabs : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) →
      (1 - η) * Bf N (N - 1) s ≤ ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) ∧
        ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) ≤ (1 + η) * Bf N (N - 1) s := by
    intro s s1 s2 s3
    have h := abs_le.1 (hreg s s1 s2 s3)
    have hB := Bf_pos N (N - 1) s
    constructor
    · exact (le_div_iff₀ hB).1 (by linarith [h.1])
    · exact (div_le_iff₀ hB).1 (by linarith [h.2])
  have h12 : sdeg d E1 + sdeg d E2 ≤ N - 1 := by
    rw [← I.sum, sdeg, sdeg, ← sum_union hdis]
    exact sum_le_sum_of_subset (subset_univ _)
  have hpos1 : ∀ E : Finset (Fin r), E.Nonempty → 1 ≤ sdeg d E := by
    rintro E ⟨i, hi⟩
    exact le_trans (I.pos i) (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)
  have hs1 := hpos1 E1 ne1
  have hs2 := hpos1 E2 ne2
  have hM0 := mainTerm_pos N d
  have hlow := lower_kept (N := N) I E1 E2 hdis ne1 ne2 hle b1 b2 (η₀ := η) (ηr := η) hf1 hf2
    (by linarith) (hregabs _ hs1 (by omega) (even_sdegD I _)).1 (by linarith)
  have hlow' : (1 - 17 * η) * mainTerm N d ≤ (numFact N d : ℝ) := by
    refine le_trans ?_ hlow
    have h1 : 1 - 15 * η ≤ 1 - 5 * η - 10 * C * tailSum N ω := by
      have : 10 * C * tailSum N ω = 10 * (C * tailSum N ω) := by ring
      linarith
    have h2 : 1 - 17 * η ≤ (1 - η) * (1 - η) * (1 - 15 * η) := by
      have e : (1 - η) * (1 - η) * (1 - 15 * η) = 1 - 17 * η + η ^ 2 * (31 - 15 * η) := by ring
      have : 0 ≤ η ^ 2 * (31 - 15 * η) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    calc (1 - 17 * η) * mainTerm N d ≤ ((1 - η) * (1 - η) * (1 - 15 * η)) * mainTerm N d :=
          mul_le_mul_of_nonneg_right h2 hM0.le
      _ = (1 - η) * (1 - η) * mainTerm N d * (1 - 15 * η) := by ring
      _ ≤ (1 - η) * (1 - η) * mainTerm N d * (1 - 5 * η - 10 * C * tailSum N ω) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM0.le)
  have hRpos : (0 : ℝ) < numFact N d :=
    lt_of_lt_of_le (mul_pos (by linarith) hM0) hlow'
  have hfacts : ((facts N d).card : ℝ) = numFact N d := by rw [numFact_eq_Tn]; rfl
  have hU : (facts N d).Nonempty := card_pos.1 (by exact_mod_cast hfacts ▸ hRpos)
  have hlog : Real.log (mainTerm N d) - 34 * η ≤ Real.log (facts N d).card := by
    have h := Real.log_le_log (mul_pos (by linarith) hM0) hlow'
    rw [Real.log_mul (by linarith : (1 - 17 * η) ≠ 0) hM0.ne', ← hfacts] at h
    have h17 : -(34 * η) ≤ Real.log (1 - 17 * η) := by
      have hx : 0 < 1 - 17 * η := by linarith
      have h1 := Real.one_sub_inv_le_log_of_pos hx
      have h2 : -(34 * η) ≤ 1 - (1 - 17 * η)⁻¹ := by
        have : (1 - 17 * η)⁻¹ ≤ 1 + 34 * η := by
          rw [inv_eq_one_div, div_le_iff₀ hx]
          have e : (1 + 34 * η) * (1 - 17 * η) = 1 + 17 * η * (1 - 34 * η) := by ring
          have : 0 ≤ 17 * η * (1 - 34 * η) := mul_nonneg (by linarith) (by linarith)
          linarith
        linarith
      linarith
    linarith
  have hup := upper_kept (N := N) hM I 𝒜 ℬ k hA hB hle' hone hU hη0.le hη hlog
    (fun s s1 s2 s3 => (hregabs s s1 s2 s3).2) hfA hfB hte htω hsmk
  have hup' : (numFact N d : ℝ) ≤ (1 + 200 * η) * mainTerm N d := by
    have h := Real.exp_le_exp.2 hup
    rw [Real.exp_add, Real.exp_log hM0, hfacts, Real.exp_log hRpos] at h
    have h2 : Real.exp (100 * η) ≤ 1 + 200 * η := by
      have h3 : |100 * η| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
      have := (abs_le.1 (Real.abs_exp_sub_one_le h3)).2
      rw [abs_of_nonneg (by positivity)] at this
      linarith
    calc (numFact N d : ℝ) ≤ mainTerm N d * Real.exp (100 * η) := h
      _ ≤ mainTerm N d * (1 + 200 * η) := mul_le_mul_of_nonneg_left h2 hM0.le
      _ = (1 + 200 * η) * mainTerm N d := mul_comm _ _
  rw [abs_le]
  have a := (le_div_iff₀ hM0).2 hlow'
  have c := (div_le_iff₀ hM0).2 hup'
  constructor <;> linarith

/-- One large colour and few small ones: the factorizations are lists of factors of small total degree. -/
lemma few_small (hd : Admissible N d) (r0 : Fin r) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 8)
    {T : ℕ} (hT : sdeg d (univ.erase r0) ≤ T) (hbig : 168 * T ^ 2 ≤ N) (hN4 : 4 ≤ N)
    (herr : 100 * (T : ℝ) ^ 4 / N ≤ η) (hcorr : ((T : ℝ) + 1) / 4 / N ≤ η) :
    |(numFact N d : ℝ) / mainTerm N d - 1| ≤ 4 * η := by
  set J := univ.erase r0 with hJ
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum : sdeg d J + d r0 = N - 1 := by
    rw [← hd.sum]; exact sum_erase_add univ d (mem_univ r0)
  have hJcard : J.card + 1 = r := by
    have := card_erase_add_one (mem_univ r0)
    simpa [hJ] using this
  have hJs : J.card ≤ sdeg d J := by
    have := sum_le_sum (s := J) (f := fun _ => 1) (g := d) fun i _ => hd.pos i
    simpa [sdeg] using this
  have hcount : numFact N d = (lists N d J).card := by
    have h := Tn_union (N := N) d J {r0} (by rw [hJ]; simp) ⊤
    have hu : J ∪ {r0} = univ := by
      rw [hJ, union_comm, ← insert_eq, insert_erase (mem_univ _)]
    rw [hu, ← numFact_eq_Tn, filter_true_of_mem fun F _ => le_top] at h
    rw [h, card_eq_sum_ones]
    refine sum_congr rfl fun F hF => Tn_single r0 ?_
    have h1 := mem_regs.1 (unionG_mem_regs hF)
    have h2 := h1.compl
    rw [show N - 1 - sdeg d J = d r0 by omega] at h2
    rwa [top_sdiff]
  have hmain : 0 < (numFact N d : ℝ) ∧ |Real.log (numFact N d) - Real.log (Phi N d)| ≤ η := by
    rcases J.eq_empty_or_nonempty with h0 | hne
    · have h1 : numFact N d = 1 := by
        rw [hcount, h0, card_eq_one]
        refine ⟨fun _ => ⊥, ?_⟩
        ext F
        rw [mem_lists, mem_singleton]
        constructor
        · rintro ⟨_, h, _⟩
          funext i
          exact h i (notMem_empty _)
        · rintro rfl
          simp
      have hr1 : r = 1 := by rw [← hJcard, h0]; rfl
      have hPhi : Phi N d = 1 := by
        have hu : (univ : Finset (Fin r)) = {r0} := by
          have e : insert r0 J = univ := insert_erase (mem_univ _)
          rw [← e, h0]; rfl
        have hd0 : d r0 = N - 1 := by
          rw [h0] at hsum; simpa [sdeg] using hsum
        have hprod : ∏ i, W N (d i) = W N (N - 1) := by rw [hu, prod_singleton, hd0]
        have he : r - 1 = 0 := by omega
        unfold Phi
        rw [hprod, he, pow_zero, one_mul, div_self (W_pos N (N - 1)).ne']
      rw [h1, hPhi]
      refine ⟨by norm_num, ?_⟩
      simp [hη0.le]
    · obtain ⟨em, hem⟩ := exists_emb J rfl
      have hs : ∑ i, (d ∘ em) i = sdeg d J := by
        conv_rhs => rw [← hem]
        rw [sdeg, sum_map]; rfl
      have hl := Small.lists_estimate (N := N) (a := d ∘ em) (fun i => hd.pos _) hne.card_pos
        (fun i => hd.even _)
        (by rw [hs]; exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT 2)) hbig) hN4
      have hcl : (lists N d J).card = (lists N (d ∘ em) univ).card := by
        conv_lhs => rw [← hem]
        exact card_lists_map d em
      have hph : phiJ N (d ∘ em) univ = phiJ N d J := by
        conv_rhs => rw [← hem]
        exact (phiJ_map d em univ).symm
      rw [hs, hph, ← hcl, ← hcount] at hl
      obtain ⟨hpos, hlog⟩ := hl
      have hPhi : Bf N (N - 1) (sdeg d J) * phiJ N d J = Phi N d := by
        have hprod : (∏ i ∈ J, W N (d i)) * W N (d r0) = ∏ i, W N (d i) :=
          prod_erase_mul univ (fun i => W N (d i)) (mem_univ r0)
        have hk : J.card - 1 + 1 = r - 1 := by
          have := hne.card_pos
          omega
        unfold Bf phiJ Phi
        rw [show N - 1 - sdeg d J = d r0 by omega, ← hprod, ← hk, pow_succ]
        have := W_ne N (sdeg d J)
        have := W_ne N (d r0)
        have : ∏ i ∈ J, W N (d i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => W_ne N (d i)
        field_simp
      rw [hPhi] at hlog
      refine ⟨by exact_mod_cast hpos, hlog.trans (le_trans ?_ herr)⟩
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 4) (by norm_num)) hNR.le
  obtain ⟨hpos, hlog⟩ := hmain
  have hu : |(∑ i, uu (d i)) / N| ≤ η := by
    have h : ∀ i, |uu (d i)| ≤ 1 / 4 := by
      intro i
      have h1 : (1 : ℝ) ≤ d i := by exact_mod_cast hd.pos i
      have h2 : 1 / (12 * (d i : ℝ)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h3 : 0 ≤ 1 / (12 * (d i : ℝ)) := by positivity
      unfold uu
      rw [abs_le]; constructor <;> linarith
    have h1 : |∑ i, uu (d i)| ≤ r / 4 := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
      simp; ring
    have h2 : (r : ℝ) ≤ T + 1 := by
      have : r ≤ T + 1 := by omega
      exact_mod_cast this
    rw [abs_div, abs_of_pos hNR]
    refine le_trans (div_le_div_of_nonneg_right (h1.trans ?_) hNR.le) hcorr
    linarith
  have hM0 := mainTerm_pos N d
  have hl : |Real.log ((numFact N d : ℝ) / mainTerm N d)| ≤ 2 * η := by
    rw [Real.log_div hpos.ne' hM0.ne', log_mainTerm, ← sub_sub]
    refine (abs_sub _ _).trans ?_
    linarith
  have h1 : |Real.log ((numFact N d : ℝ) / mainTerm N d)| ≤ 1 := by linarith
  have h5 := Real.abs_exp_sub_one_le h1
  rw [Real.exp_log (div_pos hpos hM0)] at h5
  linarith

lemma tendsto_bN_pow : Tendsto (fun N : ℕ => ((bN N : ℝ) + 1) ^ 4 / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 16 * (N : ℝ) ^ (-(49 / 50 : ℝ))) atTop (𝓝 (16 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul 16
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [eventually_gt_atTop 0, tendsto_bN.eventually_ge_atTop 1] with N hN hb
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hb1 : (1 : ℝ) ≤ bN N := by exact_mod_cast hb
    have hb' : (bN N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (Real.rpow_nonneg hN'.le _)
    have h2 : ((bN N : ℝ) + 1) ^ 4 ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 200)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have e : (2 * (N : ℝ) ^ ((1 : ℝ) / 200)) ^ 4 = 16 * (N : ℝ) ^ (-(49 / 50 : ℝ)) * N := by
      have e1 : ((N : ℝ) ^ ((1 : ℝ) / 200)) ^ 4 = (N : ℝ) ^ (-(49 / 50 : ℝ)) * N := by
        conv_rhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN', ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
        norm_num
      rw [mul_pow, e1]; ring
    rw [div_le_iff₀ hN', ← e]
    exact h2

set_option maxHeartbeats 1000000 in
/-- **Theorem B** (current version of the article), conditional on the local estimate only. -/
theorem theoremB_of_local (hloc : LocalEstimate) : TheoremB := by
  intro Δ ε hε
  have hR := regularCount_of_local hloc
  obtain ⟨NA, hThA⟩ := theoremA_of_two hR hloc Δ ε hε
  obtain ⟨C, ω, e, N1, hC, he, heω, hest⟩ := hloc Δ
  set η : ℝ := min ε 1 / 400 with hηdef
  have hηpos : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have hη : η ≤ 1 / 400 := by
    have := min_le_right ε 1
    rw [hηdef]; linarith
  have hηε : 200 * η ≤ ε := by
    have := min_le_left ε 1
    rw [hηdef]; linarith
  clear hηdef
  clear_value η
  obtain ⟨N2, h2⟩ := hR η hηpos
  obtain ⟨N4, h4⟩ := blockEstimate Δ η hηpos
  have hω : 0 < ω := he.trans heω
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = Δ ^ 2 := ⟨_, rfl⟩
  have ev : ∀ᶠ N : ℕ in atTop,
      (N1 ≤ N ∧ N2 ≤ N ∧ N4 ≤ N ∧ NA ≤ N ∧ 4 ≤ N) ∧
      (C * tailSum N ω ≤ η ∧ tailSum N e ≤ η) ∧
      C * (bN N : ℝ) ^ (-(1 + ω)) ≤ 1 / 2 ∧
      (Δ + 1 ≤ bN N ∧ 1 ≤ bN N) ∧
      (((bN N : ℝ) + 1) / N ≤ η ∧
        ((bN N : ℝ) + 1) ^ 4 / N ≤ min (η / (100 * ((K : ℝ) + 1) ^ 4)) (1 / (168 * ((K : ℝ) + 1) ^ 2))) := by
    have a1 : ∀ᶠ N : ℕ in atTop, C * tailSum N ω ≤ η := by
      have h := (tendsto_tailSum hω).const_mul C
      rw [mul_zero] at h
      exact h.eventually (ge_mem_nhds hηpos)
    have a2 : ∀ᶠ N : ℕ in atTop, tailSum N e ≤ η := (tendsto_tailSum he).eventually (ge_mem_nhds hηpos)
    have a3 : ∀ᶠ N : ℕ in atTop, C * (bN N : ℝ) ^ (-(1 + ω)) ≤ 1 / 2 := by
      have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 + ω by linarith)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_bN)).const_mul C
      rw [mul_zero] at h
      exact h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have a4 : ∀ᶠ N : ℕ in atTop, Δ + 1 ≤ bN N ∧ 1 ≤ bN N :=
      (tendsto_bN.eventually_ge_atTop (Δ + 1)).and (tendsto_bN.eventually_ge_atTop 1)
    have a6 : ∀ᶠ N : ℕ in atTop, ((bN N : ℝ) + 1) / N ≤ η := tendsto_bN_div.eventually (ge_mem_nhds hηpos)
    have a7 : ∀ᶠ N : ℕ in atTop, ((bN N : ℝ) + 1) ^ 4 / N
        ≤ min (η / (100 * ((K : ℝ) + 1) ^ 4)) (1 / (168 * ((K : ℝ) + 1) ^ 2)) :=
      tendsto_bN_pow.eventually (ge_mem_nhds (lt_min (by positivity) (by positivity)))
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, eventually_ge_atTop N4,
      eventually_ge_atTop NA, eventually_ge_atTop 4, a1, a2, a3, a4, a6, a7]
      with N b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6
    exact ⟨⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, c3, c4, ⟨c5, c6⟩⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨N₀, fun N hN r d hd L hL hlarge hsmalld => ?_⟩
  obtain ⟨⟨hN1, hN2, hN4, hNA, hN44⟩, ⟨htω, hte⟩, hsmall2, ⟨hΔb, hb1⟩, ⟨hdiv, hpow⟩⟩ := hN₀ N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨b, hbdef⟩ : ∃ b, b = bN N := ⟨_, rfl⟩
  rw [← hbdef] at hsmall2 hΔb hb1 hdiv hpow
  have hLb : ∀ i ∈ L, b ≤ d i := by
    intro i hi
    have h1 : (bN N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (Real.rpow_nonneg hNR.le _)
    rw [← hbdef] at h1
    exact_mod_cast h1.trans (hlarge i hi)
  -- no large colour: theorem A
  rcases L.eq_empty_or_nonempty with h0 | hLne
  · exact hThA N hNA r d hd fun i => hsmalld i (by rw [h0]; exact notMem_empty _)
  -- common data
  have hsmk : (2 * (b : ℝ)) / 4 / N ≤ η := by
    refine le_trans ?_ hdiv
    refine div_le_div_of_nonneg_right ?_ hNR.le
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  have hregsne : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) →
      (regs N s : Finset (SimpleGraph (Fin N))).Nonempty := by
    intro s s1 s2 s3
    have h := (abs_le.1 (h2 N hN2 s s1 s2 s3)).1
    have hB := Bf_pos N (N - 1) s
    have h' : (0 : ℝ) < ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) s := by
      linarith
    have h'' := mul_pos h' hB
    rw [div_mul_cancel₀ _ hB.ne'] at h''
    exact card_pos.1 (by exact_mod_cast h'')
  have I : Data N Δ r d C ω :=
    { pos := hd.pos
      sum := hd.sum
      even := hd.even
      regs_ne := hregsne
      est := fun j a j1 j2 a1 a2 ej ea => (hest N hN1 j a j1 j2 a1 a2 ej ea).1
      C_nonneg := hC.le
      small := fun j hj => by
        rw [← hbdef] at hj
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hsmall2
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < b by omega))
          (by exact_mod_cast hj) (by linarith) }
  have hM : Moments N Δ C ω e :=
    { b_pos := hbdef ▸ hb1
      e_pos := he
      C_nonneg := hC.le
      est := fun j a j1 j2 a1 a2 ej ea => (hest N hN1 j a j1 j2 a1 a2 ej ea).2 }
  have hreg := h2 N hN2
  have hcard : L.card = 1 ∨ L.card = 2 := by
    have := hLne.card_pos
    omega
  rcases hcard with h1 | h2c
  swap
  -- two large colours
  · obtain ⟨p, q, hpq, hLpq⟩ := card_eq_two.1 h2c
    have hp : p ∈ L := by rw [hLpq]; simp
    have hq : q ∈ L := by rw [hLpq]; simp
    have hrest : ∀ i, i ∉ ({p} : Finset (Fin r)) → i ∉ ({q} : Finset (Fin r)) → d i ≤ Δ := by
      intro i hi hj
      refine hsmalld i fun h => ?_
      rw [hLpq, mem_insert] at h
      exact h.elim (fun h => hi (mem_singleton.2 (by rw [h]))) (fun h => hj h)
    have hdis : Disjoint ({p} : Finset (Fin r)) {q} := by simpa using hpq
    refine kept_conclude (N := N) hM I hηpos hη hηε {p} {q} hdis (singleton_nonempty _)
      (singleton_nonempty _) hrest (by rw [sdeg_single, ← hbdef]; exact hLb p hp)
      (by rw [sdeg_single, ← hbdef]; exact hLb q hq)
      (by rw [sdeg_single]; exact avg_fJ_single hηpos.le p)
      (by rw [sdeg_single]; exact avg_fJ_single hηpos.le q) hreg {{p}} {{q}} b ?_ ?_ ?_ ?_ ?_ ?_ hte htω hsmk
    · intro E hE
      rw [mem_singleton.1 hE, sdeg_single, ← hbdef]
      exact ⟨singleton_nonempty _, hLb p hp, by simpa using hb1⟩
    · intro E hE
      rw [mem_singleton.1 hE, sdeg_single, ← hbdef]
      exact ⟨singleton_nonempty _, hLb q hq, by simpa using hb1⟩
    · intro F1 hF1 F2 hF2
      rw [mem_singleton.1 hF1, mem_singleton.1 hF2]
      exact hrest
    · exact ⟨{p}, mem_singleton_self _, {q}, mem_singleton_self _, hdis⟩
    · intro E hE
      rw [mem_singleton.1 hE]
      exact fJ_single_facts p
    · intro E hE
      rw [mem_singleton.1 hE]
      exact Or.inl (fJ_single_facts q)
  -- one large colour
  obtain ⟨r0, hLr⟩ := card_eq_one.1 h1
  have hr0 : r0 ∈ L := by rw [hLr]; simp
  have hsm : ∀ i, i ≠ r0 → d i ≤ Δ := fun i hi => hsmalld i (by rw [hLr]; simpa using hi)
  by_cases hfew : sdeg d (univ.erase r0) ≤ K * (b + 1)
  · obtain ⟨T, hTdef⟩ : ∃ T, T = (K + 1) * (b + 1) := ⟨_, rfl⟩
    have hfewT : sdeg d (univ.erase r0) ≤ T := by
      rw [hTdef]; exact hfew.trans (Nat.mul_le_mul_right _ (by omega))
    have hT1 : 1 ≤ T := by rw [hTdef]; exact Nat.mul_pos (by omega) (by omega)
    have hTR : (T : ℝ) = ((K : ℝ) + 1) * ((b : ℝ) + 1) := by rw [hTdef]; push_cast; ring
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hbig : 168 * T ^ 2 ≤ N := by
      have h := hpow.trans (min_le_right _ _)
      rw [div_le_div_iff₀ hNR (by positivity), one_mul] at h
      have h' : 168 * (T : ℝ) ^ 2 ≤ N := by
        refine le_trans ?_ h
        have h2 : ((b : ℝ) + 1) ^ 2 ≤ ((b : ℝ) + 1) ^ 4 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ((K : ℝ) + 1))
        rw [hTR, mul_pow]
        nlinarith
      exact_mod_cast h'
    have herr : 100 * (T : ℝ) ^ 4 / N ≤ η := by
      have h := hpow.trans (min_le_left _ _)
      rw [div_le_div_iff₀ hNR (by positivity)] at h
      rw [div_le_iff₀ hNR, hTR, mul_pow]
      nlinarith
    have hcorr : ((T : ℝ) + 1) / 4 / N ≤ η := by
      refine le_trans ?_ herr
      rw [div_div, div_le_div_iff₀ (by positivity) hNR]
      have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      have h2 : (T : ℝ) ≤ (T : ℝ) ^ 4 := le_self_pow₀ h1 (by norm_num)
      have h3 : (T : ℝ) + 1 ≤ 100 * (T : ℝ) ^ 4 * 4 := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hNR.le
      linarith
    exact (few_small hd r0 hηpos (by linarith) hfewT hbig hN44 herr hcorr).trans (by linarith)
  -- many small colours: one block
  push Not at hfew
  have hsmem : ∀ i ∈ univ.erase r0, d i ≤ Δ := fun i hi => hsm i (mem_erase.1 hi).1
  have hΔ : 1 ≤ Δ := by
    have hpos : 0 < sdeg d (univ.erase r0) := lt_of_le_of_lt (Nat.zero_le _) hfew
    obtain ⟨i, hi⟩ : (univ.erase r0).Nonempty := by
      rcases (univ.erase r0).eq_empty_or_nonempty with h | h
      · rw [h] at hpos; simp [sdeg] at hpos
      · exact h
    exact le_trans (hd.pos i) (hsmem i hi)
  have hsig : ∃ σ ∈ Icc 1 Δ, sdeg d (univ.erase r0)
      ≤ Δ * (σ * ((univ.erase r0).filter fun i => d i = σ).card) := by
    by_contra hcon
    push Not at hcon
    have hsum : sdeg d (univ.erase r0)
        = ∑ σ ∈ Icc 1 Δ, σ * ((univ.erase r0).filter fun i => d i = σ).card := by
      rw [sdeg, ← sum_fiberwise_of_maps_to (t := Icc 1 Δ) (g := d)
        (fun i hi => mem_Icc.2 ⟨hd.pos i, hsmem i hi⟩) d]
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_congr rfl fun i hi => (mem_filter.1 hi).2, sum_const, smul_eq_mul, mul_comm]
    have h : ∑ σ ∈ Icc 1 Δ, Δ * (σ * ((univ.erase r0).filter fun i => d i = σ).card)
        < ∑ _σ ∈ Icc 1 Δ, sdeg d (univ.erase r0) :=
      sum_lt_sum_of_nonempty ⟨1, mem_Icc.2 ⟨le_rfl, hΔ⟩⟩ hcon
    rw [← mul_sum, ← hsum, sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at h
    exact lt_irrefl _ h
  obtain ⟨σ, hσ, hcount⟩ := hsig
  rw [mem_Icc] at hσ
  obtain ⟨S, hSdef⟩ : ∃ S, S = (univ.erase r0).filter fun i => d i = σ := ⟨_, rfl⟩
  rw [← hSdef] at hcount
  have hS : ∀ i ∈ S, d i = σ := fun i hi => by rw [hSdef] at hi; exact (mem_filter.1 hi).2
  have hSr0 : r0 ∉ S := fun h => by
    rw [hSdef] at h; exact (mem_erase.1 (mem_filter.1 h).1).1 rfl
  obtain ⟨k, hkdef⟩ : ∃ k, k = (b + σ - 1) / σ := ⟨_, rfl⟩
  have hσpos : 0 < σ := hσ.1
  have hkσ1 : b ≤ k * σ := by
    have h1 := Nat.div_add_mod (b + σ - 1) σ
    have h2 := Nat.mod_lt (b + σ - 1) hσpos
    rw [← hkdef, mul_comm] at h1
    omega
  have hkσ2 : k * σ ≤ b + σ - 1 := hkdef ▸ Nat.div_mul_le_self _ _
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hkσ1; omega
    · exact h
  have hkb : k ≤ b := by
    rw [hkdef]
    refine Nat.div_le_of_le_mul ?_
    obtain ⟨s', hs'⟩ : ∃ s', σ = s' + 1 := ⟨σ - 1, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have : (s' + 1) * (b' + 1) = s' * b' + s' + b' + 1 := by ring
    rw [hs', hb', this]
    omega
  have hkS : k ≤ S.card := by
    have h1 : K * (b + 1) < K * S.card := by
      refine lt_of_lt_of_le hfew (hcount.trans ?_)
      rw [hK, pow_two, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hσ.2)
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hβev : Even (N * σ) := by
    obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
    rw [← hS i hi]; exact hd.even i
  have hsdegS : ∀ E : Finset (Fin r), E ⊆ S → E.card = k → sdeg d E = k * σ := by
    intro E h1 h2
    rw [sdeg, sum_congr rfl fun i hi => hS i (h1 hi), sum_const, h2, smul_eq_mul]
  have hblk : ∀ E : Finset (Fin r), E ⊆ S → E.card = k →
      avg (regs N (k * σ)) (fun H => |fJ d E H - 1|) ≤ η ∧ avg (regs N (k * σ)) (fun H => fJ d E H ^ 2) ≤ 1 + η := by
    intro E h1 h2
    obtain ⟨em, hem⟩ := exists_emb E h2
    have hdσ : ∀ a, d (em a) = σ := fun a => hS _ (h1 (hem ▸ Finset.mem_map_of_mem _ (mem_univ _)))
    have h := (h4 N hN4 k σ hσ.1 hσ.2 hβev (by omega) (by omega)).1
    have e : ∀ H : SimpleGraph (Fin N), fJ d E H = fJ (cst k σ) univ H := fun H => by
      rw [← hem]; exact fJ_block em hdσ H
    simp only [e]
    exact h
  obtain ⟨A, hAS, hAk⟩ := exists_subset_card_eq hkS
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hdisA : ∀ E ⊆ S, Disjoint ({r0} : Finset (Fin r)) E := fun E hE =>
    disjoint_singleton_left.2 fun h => hSr0 (hE h)
  have hrest : ∀ E : Finset (Fin r), ∀ i, i ∉ E → i ∉ ({r0} : Finset (Fin r)) → d i ≤ Δ :=
    fun E i _ hi => hsm i (by simpa using hi)
  refine kept_conclude (N := N) hM I hηpos hη hηε A {r0} (hdisA A hAS).symm hAne (singleton_nonempty _)
    (hrest A) (by rw [hsdegS A hAS hAk, ← hbdef]; exact hkσ1)
    (by rw [sdeg_single, ← hbdef]; exact hLb r0 hr0)
    (by rw [hsdegS A hAS hAk]; exact (hblk A hAS hAk).1)
    (by rw [sdeg_single]; exact avg_fJ_single hηpos.le r0) hreg {{r0}} (S.powersetCard k) b ?_ ?_ ?_ ?_ ?_ ?_
    hte htω hsmk
  · intro E hE
    rw [mem_singleton.1 hE, sdeg_single, ← hbdef]
    exact ⟨singleton_nonempty _, hLb r0 hr0, by simpa using hb1⟩
  · intro E hE
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hE
    rw [hsdegS E h1 h2, ← hbdef]
    exact ⟨card_pos.1 (by omega), hkσ1, by omega⟩
  · intro F1 hF1 F2 _ i hi1 hi2
    rw [mem_singleton.1 hF1] at hi1
    exact hrest F2 i hi2 hi1
  · exact ⟨{r0}, mem_singleton_self _, A, mem_powersetCard.2 ⟨hAS, hAk⟩, hdisA A hAS⟩
  · intro E hE
    rw [mem_singleton.1 hE]
    exact fJ_single_facts r0
  · intro E hE
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hE
    refine Or.inr ⟨?_, {r0}, mem_singleton_self _, hdisA E h1⟩
    rw [hsdegS E h1 h2]; exact (hblk E h1 h2).2


end

end BoundedDegree
