module

public import LargeDegrees.Hosts

@[expose] public section

/-!
# § 8.2: one or two large colours, few other colours

`few_core`: if every host of degree `s_Γ` splits into the colours of `Γ` in `(1 ± η) Φ(Γ)` ways and the other colours have a
small total degree, the asymptotic formula holds. The lists of the other colours are counted by `Small.lists_estimate` (55).
One large colour: exactly one way. Two large colours `a`, `b`: `Z_{d_b}(H)` ways (`Tn_pair`), estimated by
`DenseHostEstimate`.
-/

namespace LargeDegrees

open Finset Filter Topology BoundedDegree
open scoped Classical

noncomputable section

variable {N r : ℕ} {d : Fin r → ℕ}

/-- The splittings of a host into two colours are the factors of one of them. -/
lemma Tn_pair {a b : Fin r} (hab : a ≠ b) {H : SimpleGraph (Fin N)} (hH : IsRegular H (d a + d b)) :
    Tn d {a, b} H = Zf H (d b) := by
  have hu : ∀ F : Fin r → SimpleGraph (Fin N), unionG {b} F = F b := fun F => by unfold unionG; rw [sup_singleton]
  have h := Tn_union (N := N) d {b} {a} (by rw [disjoint_singleton]; exact hab.symm) H
  rw [show ({b} ∪ {a} : Finset (Fin r)) = {a, b} by rw [union_comm]; rfl] at h
  simp only [hu] at h
  have h1 : ∀ F ∈ (lists N d {b}).filter (fun F => F b ≤ H), Tn d {a} (H \ F b) = 1 := by
    intro F hF
    obtain ⟨hF1, hF2⟩ := mem_filter.1 hF
    refine Tn_single a ?_
    have h2 := hH.sdiff ((mem_lists.1 hF1).1 b (mem_singleton_self _)) hF2
    rwa [Nat.add_sub_cancel] at h2
  rw [h, sum_congr rfl h1, ← card_eq_sum_ones, Zf]
  refine card_bij' (fun F _ => F b) (fun K _ => Function.update (fun _ => ⊥) b K) ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hF1, hF2⟩ := mem_filter.1 hF
    exact mem_factorsOf.2 ⟨hF2, (mem_lists.1 hF1).1 b (mem_singleton_self _)⟩
  · intro K hK
    obtain ⟨hK1, hK2⟩ := mem_factorsOf.1 hK
    refine mem_filter.2 ⟨mem_lists.2 ⟨fun k hk => ?_, fun k hk => ?_, fun i hi k hk hik => ?_⟩, ?_⟩
    · rw [mem_singleton.1 hk, Function.update_self]; exact hK2
    · exact Function.update_of_ne (by simpa using hk) _ _
    · exact absurd ((mem_singleton.1 hi).trans (mem_singleton.1 hk).symm) hik
    · rw [Function.update_self]; exact hK1
  · intro F hF
    obtain ⟨hF1, _⟩ := mem_filter.1 hF
    funext k
    by_cases hk : k = b
    · rw [hk, Function.update_self]
    · rw [Function.update_of_ne hk]
      exact ((mem_lists.1 hF1).2.1 k (by simpa using hk)).symm
  · intro K _
    exact Function.update_self _ _ _

lemma phiJ_pair {a b : Fin r} (hab : a ≠ b) : phiJ N d {a, b} = Bf N (d a + d b) (d b) := by
  unfold phiJ Bf sdeg
  rw [card_pair hab, sum_pair hab, prod_pair hab, Nat.add_sub_cancel, mul_comm (W N (d a)), show 2 - 1 = 1 from rfl,
    pow_one]

/-- The factorizations of `K_N`: first the colours outside `Γ`, then a splitting of the rest. -/
lemma numFact_split (hd : Admissible N d) (G : Finset (Fin r)) {η : ℝ}
    (hT : ∀ H ∈ regs N (sdeg d G), |(Tn d G H : ℝ) / phiJ N d G - 1| ≤ η) :
    |(numFact N d : ℝ) - (lists N d (univ \ G)).card * phiJ N d G| ≤ η * ((lists N d (univ \ G)).card * phiJ N d G) := by
  have hsum : sdeg d (univ \ G) + sdeg d G = N - 1 := by rw [← hd.sum]; exact sum_sdiff (subset_univ G)
  have hP := phiJ_pos N d G
  have h := Tn_union (N := N) d (univ \ G) G sdiff_disjoint ⊤
  rw [sdiff_union_of_subset (subset_univ G), ← numFact_eq_Tn, filter_true_of_mem fun F _ => le_top] at h
  rw [h, Nat.cast_sum]
  have e : ((lists N d (univ \ G)).card : ℝ) * phiJ N d G = ∑ _F ∈ lists N d (univ \ G), phiJ N d G := by
    rw [sum_const, nsmul_eq_mul]
  rw [e, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun F hF => ?_)
  have h1 := (mem_regs.1 (unionG_mem_regs hF)).compl
  rw [show N - 1 - sdeg d (univ \ G) = sdeg d G by omega, ← top_sdiff] at h1
  have h2 := hT _ (mem_regs.2 h1)
  have e2 : (Tn d G (⊤ \ unionG (univ \ G) F) : ℝ) - phiJ N d G
      = ((Tn d G (⊤ \ unionG (univ \ G) F) : ℝ) / phiJ N d G - 1) * phiJ N d G := by
    field_simp
  rw [e2, abs_mul, abs_of_pos hP]
  exact mul_le_mul_of_nonneg_right h2 hP.le

lemma few_core (hd : Admissible N d) (G : Finset (Fin r)) (hG : G.Nonempty) (hG2 : G.card ≤ 2) (hJ : (univ \ G).Nonempty)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 8) {T : ℕ} (hsT : sdeg d (univ \ G) ≤ T) (hbig : 168 * T ^ 2 ≤ N) (hN4 : 4 ≤ N)
    (herr : 100 * (T : ℝ) ^ 4 / N ≤ η) (hcorr : ((T : ℝ) + 2) / 4 / N ≤ η)
    (hT : ∀ H ∈ regs N (sdeg d G), |(Tn d G H : ℝ) / phiJ N d G - 1| ≤ η) :
    |(numFact N d : ℝ) / mainTerm N d - 1| ≤ 6 * η := by
  set J := univ \ G with hJdef
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hJcard : J.card + G.card = r := by
    have := card_sdiff_add_card_eq_card (subset_univ G)
    simpa [hJdef] using this
  have hJs : J.card ≤ sdeg d J := by
    have := sum_le_sum (s := J) (f := fun _ => 1) (g := d) fun i _ => hd.pos i
    simpa [sdeg] using this
  -- the lists of the colours outside `G`
  have hlist : 0 < (lists N d J).card ∧
      |Real.log (lists N d J).card - Real.log (Bf N (N - 1) (sdeg d J) * phiJ N d J)| ≤ η := by
    obtain ⟨em, hem⟩ := exists_emb J rfl
    have hs : ∑ i, (d ∘ em) i = sdeg d J := by
      conv_rhs => rw [← hem]
      rw [sdeg, sum_map]; rfl
    have hl := Small.lists_estimate (N := N) (a := d ∘ em) (fun i => hd.pos _) hJ.card_pos
      (fun i => hd.even _)
      (by rw [hs]; exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsT 2)) hbig) hN4
    have hcl : (lists N d J).card = (lists N (d ∘ em) univ).card := by
      conv_lhs => rw [← hem]
      exact card_lists_map d em
    have hph : phiJ N (d ∘ em) univ = phiJ N d J := by
      conv_rhs => rw [← hem]
      exact (phiJ_map d em univ).symm
    rw [hs, hph, ← hcl] at hl
    refine ⟨hl.1, hl.2.trans (le_trans ?_ herr)⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsT) 4) (by norm_num)) hNR.le
  obtain ⟨hpos, hlog⟩ := hlist
  have hL : (0 : ℝ) < (lists N d J).card := by exact_mod_cast hpos
  have hPG := phiJ_pos N d G
  have hPJ := phiJ_pos N d J
  have hB := Bf_pos N (N - 1) (sdeg d J)
  have hM0 := mainTerm_pos N d
  -- the correction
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
    have h2 : (r : ℝ) ≤ T + 2 := by
      have : r ≤ T + 2 := by omega
      exact_mod_cast this
    rw [abs_div, abs_of_pos hNR]
    refine le_trans (div_le_div_of_nonneg_right (h1.trans ?_) hNR.le) hcorr
    linarith
  -- the count of the lists against the main term
  set Q : ℝ := (lists N d J).card * phiJ N d G / mainTerm N d with hQ
  have hQ0 : 0 < Q := by positivity
  have hlogQ : |Real.log Q| ≤ 2 * η := by
    have hJ' : (univ \ J).Nonempty := by rw [hJdef, sdiff_sdiff_right_self, inf_eq_inter, univ_inter]; exact hG
    have ht := telescope_compl (N := N) d J hJ hJ' hd.sum
    rw [show univ \ J = G by rw [hJdef, sdiff_sdiff_right_self, inf_eq_inter, univ_inter]] at ht
    rw [hQ, Real.log_div (mul_pos hL hPG).ne' hM0.ne', Real.log_mul hL.ne' hPG.ne', log_mainTerm, ← ht]
    rw [Real.log_mul hB.ne' hPJ.ne'] at hlog
    have a1 := abs_le.1 hlog
    have a2 := abs_le.1 hu
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hQ1 : |Q - 1| ≤ 4 * η := by
    have h := Real.abs_exp_sub_one_le (x := Real.log Q) (by linarith)
    rw [Real.exp_log hQ0] at h
    linarith
  have hsplit := numFact_split hd G hT
  rw [← hJdef] at hsplit
  have h1 : |(numFact N d : ℝ) / mainTerm N d - Q| ≤ η * Q := by
    rw [hQ, ← sub_div, abs_div, abs_of_pos hM0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsplit hM0.le
  have h2 : Q ≤ 2 := by linarith [(abs_le.1 hQ1).2]
  have h3 : η * Q ≤ η * 2 := mul_le_mul_of_nonneg_left h2 hη0.le
  have h4 := abs_add_le ((numFact N d : ℝ) / mainTerm N d - Q) (Q - 1)
  rw [sub_add_sub_cancel] at h4
  linarith

/-- **§ 8.2.** -/
theorem fewB : FewB := by
  intro hdense Δ ω hω ε hε
  set η : ℝ := min ε 1 / 8 with hηdef
  have hη0 : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have hη : η ≤ 1 / 8 := by
    have := min_le_right ε 1
    rw [hηdef]; linarith
  have hηε : 6 * η ≤ ε := by
    have := min_le_left ε 1
    have := lt_min hε one_pos
    rw [hηdef]; linarith
  obtain ⟨N₁, h1⟩ := hdense ω hω η hη0
  have t1 : ∀ᶠ N : ℕ in atTop, 168 * (N : ℝ) ^ (-(4 / 5) : ℝ) ≤ 1 :=
    MixedDegree.eventually_neg_rpow (4 / 5) 168 1 (by norm_num) one_pos
  have t2 : ∀ᶠ N : ℕ in atTop, 100 * (N : ℝ) ^ (-(3 / 5) : ℝ) ≤ η :=
    MixedDegree.eventually_neg_rpow (3 / 5) 100 η (by norm_num) hη0
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop N₁, t1, t2, eventually_ge_atTop 4] with N n1 t1 t2 hN4
  intro r d hd hc
  obtain ⟨⟨⟨hcard, _⟩, hinter⟩, hGne, hrest⟩ := hc
  set G := large N ω d with hG
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have w1 := hω.one_le N
  have hsum : sdeg d (univ \ G) + sdeg d G = N - 1 := by rw [← hd.sum]; exact sum_sdiff (subset_univ G)
  have hrest' : rest N ω d = sdeg d (univ \ G) := by
    have : rest N ω d = N - 1 - sdeg d G := rfl
    omega
  rw [hrest'] at hrest
  have hJ : (univ \ G).Nonempty := by
    obtain ⟨i, hi⟩ := hinter
    refine ⟨i, mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩⟩
    exact absurd (mem_filter.1 h).2 (not_le.2 (mem_filter.1 hi).2.2)
  -- the threshold
  set T : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ with hT
  have hTle : (T : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (Real.rpow_nonneg hNR.le _)
  have hsT : sdeg d (univ \ G) ≤ T := Nat.le_floor hrest
  have hT1 : 1 ≤ T := by
    refine le_trans ?_ hsT
    obtain ⟨i, hi⟩ := hJ
    exact le_trans (hd.pos i) (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)
  have pw : ∀ (n : ℕ) (q : ℝ), (n : ℝ) / 10 = q + 1 → (T : ℝ) ^ n ≤ (N : ℝ) ^ q * N := by
    intro n q hq
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hTle n).trans_eq ?_
    rw [← Real.rpow_mul_natCast hNR.le]
    nth_rewrite 3 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNR, ← hq]; congr 1; ring
  have hbig : 168 * T ^ 2 ≤ N := by
    have h : 168 * (T : ℝ) ^ 2 ≤ N := by
      have a := pw 2 (-(4 / 5)) (by norm_num)
      have b := mul_le_mul_of_nonneg_right t1 hNR.le
      linarith
    exact_mod_cast h
  have herr : 100 * (T : ℝ) ^ 4 / N ≤ η := by
    refine le_trans ?_ t2
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_iff₀ hNR]
    exact pw 4 (-(3 / 5)) (by norm_num)
  have hcorr : ((T : ℝ) + 2) / 4 / N ≤ η := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hNR.le) herr
    have a1 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    have a2 : (T : ℝ) ≤ (T : ℝ) ^ 4 := le_self_pow₀ a1 (by norm_num)
    linarith
  refine (few_core hd G hGne hcard hJ hη0 hη hsT hbig hN4 herr hcorr fun H hH => ?_).trans hηε
  -- the splittings of the host
  have hcases : G.card = 1 ∨ G.card = 2 := by
    have := hGne.card_pos
    omega
  rcases hcases with h | h
  · obtain ⟨a, ha⟩ := card_eq_one.1 h
    rw [ha] at hH ⊢
    rw [sdeg_single] at hH
    have := fJ_single (N := N) (d := d) a (mem_regs.1 hH)
    rw [fJ] at this
    rw [this, sub_self, abs_zero]; exact hη0.le
  · obtain ⟨a, b, hab, he⟩ := card_eq_two.1 h
    have haG : a ∈ G := by rw [he]; exact mem_insert_self _ _
    have hbG : b ∈ G := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
    have hs : sdeg d G = d a + d b := by rw [he, sdeg, sum_pair hab]
    rw [hs] at hH hsum
    have hR := mem_regs.1 hH
    rw [he, Tn_pair hab hR, phiJ_pair hab]
    have da : (N : ℝ) / ω N ≤ d a := (mem_filter.1 haG).2
    have db : (N : ℝ) / ω N ≤ d b := (mem_filter.1 hbG).2
    refine (h1 N n1 (d a + d b) (d b) (by omega) ?_ (hd.even b) db (by push_cast; linarith) H hH ?_).trans ?_
    · rw [mul_add]; exact (hd.even a).add (hd.even b)
    · rw [show N - 1 - (d a + d b) = sdeg d (univ \ G) by omega]; exact hrest
    · exact div_le_self hη0.le w1

end

end LargeDegrees
