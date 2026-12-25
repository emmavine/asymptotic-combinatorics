module

public import MixedDegree.FirstMoment

@[expose] public section

/-!
# Upper bound when there is no big colour

The colours of `E` (degrees larger than `Δ`, of negligible total) are never removed one at a time. The family `𝓕`
consists of the sets `J` such that there are two disjoint blocks `A₁, A₂` of the small colours `S` with
`E ∪ A₁` on one side of `J` and `A₂` on the other one.

* first chain (from `G_I`, `I` maximising the relative entropy): `v + M ≤ E log f_{E∪A₁} + E log f_{A₂} + …`;
* entropy of the list of `E ∪ A₁ ∪ A₂` (two-list moment): `E log f_{E∪A₁} + E log f_{A₂} ≤ K + η`;
* second chain (from that list, with a third block `A₃`): `v + K ≤ E log f_{A₃} + … ≤ M/2 + …`.
-/

namespace MixedDegree

open Finset BoundedDegree
open scoped Classical

noncomputable section

variable {N r Δ : ℕ} {d : Fin r → ℕ} {C ω : ℝ}

set_option maxHeartbeats 2000000 in
theorem upper_mixed {e : ℝ} (hM : Moments N Δ C ω e) (I : Data N Δ r d C ω)
    (E S : Finset (Fin r)) (hES : Disjoint E S) (hsmallS : ∀ i, i ∉ E → d i ≤ Δ)
    (σ k t : ℕ) (hS : ∀ i ∈ S, d i = σ) (hk : 1 ≤ k) (h3k : 3 * k ≤ S.card) (hkσ : bN N ≤ k * σ)
    (hEt : E.card ≤ t)
    (hU : (facts N d).Nonempty) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 400)
    (hlow : Real.log (mainTerm N d) - 34 * η ≤ Real.log (facts N d).card)
    (hreg : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) →
      ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) ≤ (1 + η) * Bf N (N - 1) s)
    (hsmall : ∀ A1 A2 : Finset (Fin r), A1 ⊆ S → A1.card = k → A2 ⊆ S → A2.card = k → Disjoint A1 A2 →
      ((lists N d ((E ∪ A1) ∪ A2)).card : ℝ)
        ≤ (1 + η) * (Bf N (N - 1) (sdeg d ((E ∪ A1) ∪ A2)) * phiJ N d ((E ∪ A1) ∪ A2)))
    (hsq : ∀ A : Finset (Fin r), A ⊆ S → A.card = k →
      avg (regs N (sdeg d A)) (fun H => fJ d A H ^ 2) ≤ 1 + η)
    (htwo : ∀ A1 A2 : Finset (Fin r), A1 ⊆ S → A1.card = k → A2 ⊆ S → A2.card = k → Disjoint A1 A2 →
      avg (lists N d ((E ∪ A1) ∪ A2))
        (fun F => fJ d (E ∪ A1) (unionG (E ∪ A1) F) * fJ d A2 (unionG A2 F)) ≤ 1 + η)
    (hte : tailSum N e ≤ η) (htω : C * tailSum N ω ≤ η) (hsmk : ((t + 3 * k : ℕ) : ℝ) / 4 / N ≤ η) :
    Real.log (facts N d).card ≤ Real.log (mainTerm N d) + 100 * η := by
  set U := facts N d with hUdef
  set 𝓕 : Finset (Finset (Fin r)) := univ.filter fun J => ∃ A1 A2 : Finset (Fin r),
    A1 ⊆ S ∧ A1.card = k ∧ A2 ⊆ S ∧ A2.card = k ∧ Disjoint A1 A2 ∧
      ((E ∪ A1 ⊆ J ∧ A2 ⊆ univ \ J) ∨ (A2 ⊆ J ∧ E ∪ A1 ⊆ univ \ J)) with h𝓕
  have hsubc : ∀ A F : Finset (Fin r), Disjoint A F → A ⊆ univ \ F := fun A F h i hi =>
    mem_sdiff.2 ⟨mem_univ _, fun h' => disjoint_left.1 h hi h'⟩
  have hdisE : ∀ A1 A2 : Finset (Fin r), A2 ⊆ S → Disjoint A1 A2 → Disjoint (E ∪ A1) A2 :=
    fun A1 A2 h2 h => disjoint_union_left.2 ⟨disjoint_of_subset_right h2 hES, h⟩
  have hthree : ∀ A1 A2 : Finset (Fin r), A1.card = k → A2.card = k →
      ∃ A3 ⊆ S, A3.card = k ∧ Disjoint A3 A1 ∧ Disjoint A3 A2 := by
    intro A1 A2 h1 h2
    have h : k ≤ (S \ (A1 ∪ A2)).card := by
      have h4 := le_card_sdiff (A1 ∪ A2) S
      have h5 := card_union_le A1 A2
      omega
    obtain ⟨A3, h3, hc⟩ := exists_subset_card_eq h
    refine ⟨A3, h3.trans sdiff_subset, hc, ?_, ?_⟩
    · exact disjoint_left.2 fun i hi hi1 => (mem_sdiff.1 (h3 hi)).2 (mem_union_left _ hi1)
    · exact disjoint_left.2 fun i hi hi2 => (mem_sdiff.1 (h3 hi)).2 (mem_union_right _ hi2)
  have hblockdeg : ∀ A : Finset (Fin r), A ⊆ S → A.card = k → sdeg d A = k * σ := by
    intro A h1 h2
    rw [sdeg, sum_congr rfl fun i hi => hS i (h1 hi), sum_const, h2, smul_eq_mul]
  have hb : ∀ A : Finset (Fin r), A ⊆ S → A.card = k → bN N ≤ sdeg d A := fun A h1 h2 => by
    rw [hblockdeg A h1 h2]; exact hkσ
  have hbE : ∀ A : Finset (Fin r), A ⊆ S → A.card = k → bN N ≤ sdeg d (E ∪ A) := fun A h1 h2 =>
    (hb A h1 h2).trans (sum_le_sum_of_subset subset_union_right)
  have hne : ∀ A : Finset (Fin r), A.card = k → A.Nonempty := fun A h => card_pos.1 (by omega)
  obtain ⟨B1, hB1S, hB1⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
  obtain ⟨B2, hB2S', hB2⟩ := exists_subset_card_eq (show k ≤ (S \ B1).card by
    have := le_card_sdiff B1 S; omega)
  have hB2S : B2 ⊆ S := hB2S'.trans sdiff_subset
  have hB12 : Disjoint B1 B2 := (disjoint_of_subset_left hB2S' sdiff_disjoint).symm
  have h𝓕ne : E ∪ B1 ∈ 𝓕 :=
    mem_filter.2 ⟨mem_univ _, B1, B2, hB1S, hB1, hB2S, hB2, hB12,
      Or.inl ⟨subset_rfl, hsubc _ _ (hdisE B1 B2 hB2S hB12).symm⟩⟩
  obtain ⟨Is, hIs, hmax⟩ := exists_max_image 𝓕 (DJ N d) ⟨_, h𝓕ne⟩
  set Mm := DJ N d Is with hMm
  have hsdeg : ∀ J : Finset (Fin r), J.Nonempty → 1 ≤ sdeg d J := by
    intro J ⟨i, hi⟩
    exact le_trans (I.pos i) (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)
  have hregs_ne : ∀ J : Finset (Fin r), (regs N (sdeg d J) : Finset (SimpleGraph (Fin N))).Nonempty := by
    intro J
    obtain ⟨x, hx⟩ := hU
    have h := unionG_mem_regs (restr_mem_lists (mem_facts_lists hx) (subset_univ J))
    exact ⟨_, h⟩
  have hunion : ∀ J, ∀ x ∈ U, unionG J x ∈ regs N (sdeg d J) := by
    intro J x hx
    have h := unionG_mem_regs (restr_mem_lists (mem_facts_lists hx) (subset_univ J))
    rwa [unionG_congr (F' := x) (fun k hk => by simp [restr, hk])] at h
  have hD0 : ∀ J, 0 ≤ DJ N d J := fun J =>
    kl_nonneg hU (unionG J) (regs N (sdeg d J)) (hunion J)
  have hMm0 : 0 ≤ Mm := hD0 _
  have hTpos : ∀ E : Finset (Fin r), ∀ x ∈ U, (0 : ℝ) < Tn d E (unionG E x) := by
    intro E x hx
    have : restr E x ∈ decs d E (unionG E x) := by
      rw [decs, mem_filter]
      exact ⟨restr_mem_lists (mem_facts_lists hx) (subset_univ E),
        unionG_congr fun k hk => by simp [restr, hk]⟩
    exact_mod_cast card_pos.2 ⟨_, this⟩
  have hfpos : ∀ E : Finset (Fin r), ∀ x ∈ U, 0 < fJ d E (unionG E x) := fun E x hx =>
    div_pos (hTpos E x hx) (phiJ_pos _ _ _)
  have hlogT : ∀ E : Finset (Fin r), avg U (fun x => Real.log (Tn d E (unionG E x)))
      = Real.log (phiJ N d E) + avg U (fun x => Real.log (fJ d E (unionG E x))) := by
    intro E
    have h : ∀ x ∈ U, Real.log (Tn d E (unionG E x))
        = Real.log (phiJ N d E) + Real.log (fJ d E (unionG E x)) := by
      intro x hx
      rw [Tn_eq_mul_fJ, Real.log_mul (phiJ_pos _ _ _).ne' (hfpos E x hx).ne']
    rw [avg_congr h, avg_add, avg_const hU]
  have htail : ∀ (c : ℝ) (lo hi : ℕ), hi ≤ N - 1 → ∑ k ∈ Ioc lo hi, hterm N c k ≤ tailSum N c := by
    intro c lo hi h
    refine sum_hterm_le_tail fun k hk => ?_
    rw [mem_Ioc] at hk; rw [mem_range]; omega
  have hsN : ∀ J : Finset (Fin r), sdeg d J ≤ N - 1 := fun J => by
    rw [← I.sum]; exact sum_le_sum_of_subset (subset_univ _)
  have hchainTail : ∀ (lo hi : ℕ), hi ≤ N - 1 →
      Mm * (∑ k ∈ Ioc lo hi, hterm N e k) + C * (∑ k ∈ Ioc lo hi, hterm N ω k) ≤ Mm * η + η := by
    intro lo hi h
    exact add_le_add (mul_le_mul_of_nonneg_left ((htail e lo hi h).trans hte) hMm0)
      ((mul_le_mul_of_nonneg_left (htail ω lo hi h) I.C_nonneg).trans htω)
  have hzeroA : ∀ E : Finset (Fin r), (∀ x ∈ U, fJ d E (unionG E x) = 1) →
      avg U (fun x => Real.log (fJ d E (unionG E x))) = 0 := by
    intro E h
    rw [avg_congr (g := fun _ => (0 : ℝ)) (fun x hx => by rw [h x hx, Real.log_one]), avg_const hU]
  set v := Real.log (U.card : ℝ) - Real.log (mainTerm N d) with hv
  -- the chain from the union of `Is`
  have hcore : ∀ F1 F2 : Finset (Fin r), F1.Nonempty → F2.Nonempty → bN N ≤ sdeg d F1 → bN N ≤ sdeg d F2 →
      F1 ⊆ Is → F2 ⊆ univ \ Is →
      (∀ i, i ∉ F1 → i ∉ F2 → d i ≤ Δ) → F1.card + F2.card ≤ t + 3 * k →
      (∀ J, F1 ⊆ J → J ⊆ Is → J ∈ 𝓕) → (∀ J, F2 ⊆ J → J ⊆ univ \ Is → J ∈ 𝓕) →
      v + Mm ≤ avg U (fun x => Real.log (fJ d F1 (unionG F1 x)))
        + avg U (fun x => Real.log (fJ d F2 (unionG F2 x))) + 5 * η + 2 * η * Mm := by
    intro F1 F2 ne1 ne2 hb1 hb2 hF1sub hF2sub hsm hk12 hm1 hm2
    have hIsne : Is.Nonempty := ne1.mono hF1sub
    have hIcne : (univ \ Is).Nonempty := ne2.mono hF2sub
    have hu1 : (Is \ F1) ∪ F1 = Is := sdiff_union_of_subset hF1sub
    have hu2 : ((univ \ Is) \ F2) ∪ F2 = univ \ Is := sdiff_union_of_subset hF2sub
    have c1 := chainD hM I hU hMm0 F1 hb1 (Is \ F1) sdiff_disjoint (fun J h1 h2 => by
      rw [hu1] at h2
      exact hmax J (hm1 J h1 h2)) (fun i hi => by
      obtain ⟨hiI, hiF⟩ := mem_sdiff.1 hi
      exact hsm i hiF (fun h => (mem_sdiff.1 (hF2sub h)).2 hiI))
      (unionG Is) (fun x _ y _ h => by rw [hu1]; exact h)
    rw [hu1] at c1
    have c2 := chainD hM I hU hMm0 F2 hb2 ((univ \ Is) \ F2) sdiff_disjoint (fun J h1 h2 => by
      rw [hu2] at h2
      exact hmax J (hm2 J h1 h2)) (fun i hi => by
      obtain ⟨hiI, hiF⟩ := mem_sdiff.1 hi
      exact hsm i (fun h => (mem_sdiff.1 hiI).2 (hF1sub h)) hiF)
      (fun x => (unionG Is x, restr Is x)) (fun x hx y hy h => by
        have h1 : unionG Is y = unionG Is x := (Prod.ext_iff.1 h).1
        rw [hu2, unionG_compl hy, unionG_compl hx, h1])
    rw [hu2] at c2
    have hzero : cent U (fun x => ((unionG Is x, restr Is x), restr (univ \ Is) x)) = 0 := by
      refine cent_of_injOn fun x hx y hy h => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have h3 := (Prod.ext_iff.1 h1).2
      funext i
      by_cases hi : i ∈ Is
      · exact (restr_eq_iff.1 h3) i hi
      · exact (restr_eq_iff.1 h2) i (mem_sdiff.2 ⟨mem_univ _, hi⟩)
    rw [hzero, add_zero] at c2
    have hn : (0 : ℝ) < (regs N (sdeg d Is) : Finset (SimpleGraph (Fin N))).card := by
      exact_mod_cast (hregs_ne Is).card_pos
    have h0 := log_card_eq hU (unionG Is) hn
    have hDIs : kl U (unionG Is)
        (fun _ => ((regs N (sdeg d Is) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹) = Mm := rfl
    rw [hDIs] at h0
    have hsIs1 : 1 ≤ sdeg d Is := hsdeg _ hIsne
    have hsIs2 : sdeg d Is ≤ N - 2 := by
      have h : sdeg d (univ \ Is) + sdeg d Is = N - 1 := by
        rw [← I.sum]; exact sum_sdiff (subset_univ _)
      have := hsdeg _ hIcne
      omega
    have hNr : Real.log (regs N (sdeg d Is) : Finset (SimpleGraph (Fin N))).card
        ≤ Real.log (Bf N (N - 1) (sdeg d Is)) + η := by
      have h := Real.log_le_log hn (hreg _ hsIs1 hsIs2 (even_sdegD I _))
      rw [Real.log_mul (by linarith) (Bf_pos _ _ _).ne'] at h
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + η by linarith)
      linarith
    have hT1 := hlogT F1
    have hT2 := hlogT F2
    have htel := telescope_compl (N := N) d Is hIsne hIcne I.sum
    have hL1 := log_phiJ (N := N) (d := d) ne1
    have hL2 := log_phiJ (N := N) (d := d) ne2
    have hL3 := log_phiJ (N := N) (d := d) hIsne
    have hL4 := log_phiJ (N := N) (d := d) hIcne
    have hu : (∑ i ∈ Is \ F1, uu (d i)) / N + (∑ i ∈ (univ \ Is) \ F2, uu (d i)) / N
        ≤ (∑ i, uu (d i)) / N + ((t + 3 * k : ℕ) : ℝ) / 4 / N := by
      rw [← add_div, ← sum_union]
      · refine sum_uu_stepsD (d := d) (S := (Is \ F1) ∪ ((univ \ Is) \ F2)) (A := F1 ∪ F2) ?_ ?_ ?_
        · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hF2sub
            disjoint_sdiff)⟩, ⟨disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hF1sub
            sdiff_disjoint), sdiff_disjoint⟩⟩
        · rw [union_union_union_comm, hu1, hu2, union_sdiff_of_subset (subset_univ _)]
        · exact (card_union_le F1 F2).trans hk12
      · exact disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset disjoint_sdiff)
    have hk4 : ((t + 3 * k : ℕ) : ℝ) / 4 / N ≤ η := hsmk
    have ht1 := hchainTail (sdeg d F1) (sdeg d Is) (hsN _)
    have ht2 := hchainTail (sdeg d F2) (sdeg d (univ \ Is)) (hsN _)
    rw [hv, log_mainTerm]
    linarith
  -- the two blocks of `Is`
  obtain ⟨A1, A2, hA1S, hA1, hA2S, hA2, hA12, hcase⟩ := (mem_filter.1 hIs).2
  set F1 := E ∪ A1 with hF1
  have hF12 : Disjoint F1 A2 := hdisE A1 A2 hA2S hA12
  have ne1 : F1.Nonempty := (hne _ hA1).mono subset_union_right
  have ne2 : A2.Nonempty := hne _ hA2
  have b1 : bN N ≤ sdeg d F1 := hbE A1 hA1S hA1
  have b2 : bN N ≤ sdeg d A2 := hb A2 hA2S hA2
  have hcard1 : F1.card ≤ t + k := (card_union_le _ _).trans (by omega)
  have hrem : ∀ i, i ∉ F1 → d i ≤ Δ := fun i h => hsmallS i fun h' => h (mem_union_left _ h')
  have mem1 : ∀ J, F1 ⊆ J → A2 ⊆ univ \ J → J ∈ 𝓕 := fun J h1 h2 =>
    mem_filter.2 ⟨mem_univ _, A1, A2, hA1S, hA1, hA2S, hA2, hA12, Or.inl ⟨h1, h2⟩⟩
  have mem2 : ∀ J, A2 ⊆ J → F1 ⊆ univ \ J → J ∈ 𝓕 := fun J h1 h2 =>
    mem_filter.2 ⟨mem_univ _, A1, A2, hA1S, hA1, hA2S, hA2, hA12, Or.inr ⟨h1, h2⟩⟩
  have hc : ∀ (F J K : Finset (Fin r)), F ⊆ univ \ K → J ⊆ K → F ⊆ univ \ J := fun F J K h1 h2 =>
    h1.trans (sdiff_subset_sdiff subset_rfl h2)
  have hcc' : ∀ (F J K : Finset (Fin r)), F ⊆ K → J ⊆ univ \ K → F ⊆ univ \ J := fun F J K h1 h2 =>
    hsubc _ _ (disjoint_of_subset_left h1 (disjoint_of_subset_right h2 disjoint_sdiff))
  have hmain : v + Mm ≤ avg U (fun x => Real.log (fJ d F1 (unionG F1 x)))
      + avg U (fun x => Real.log (fJ d A2 (unionG A2 x))) + 5 * η + 2 * η * Mm := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcore F1 A2 ne1 ne2 b1 b2 h1 h2 (fun i a _ => hrem i a) (by omega)
        (fun J a b => mem1 J a (hc _ _ _ h2 b)) (fun J a b => mem2 J a (hcc' _ _ _ h1 b))
    · have := hcore A2 F1 ne2 ne1 b2 b1 h1 h2 (fun i _ a => hrem i a) (by omega)
        (fun J a b => mem2 J a (hc _ _ _ h2 b)) (fun J a b => mem1 J a (hcc' _ _ _ h1 b))
      linarith
  -- the list of the two lists
  set F12 := F1 ∪ A2 with hF12def
  have hF12ne : F12.Nonempty := ne1.mono subset_union_left
  have hlistT : ∀ x ∈ U, restr F12 x ∈ lists N d F12 := fun x hx =>
    restr_mem_lists (mem_facts_lists hx) (subset_univ F12)
  have hlistne : (lists N d F12).Nonempty := by
    obtain ⟨x, hx⟩ := hU
    exact ⟨_, hlistT x hx⟩
  have hlistpos : (0 : ℝ) < (lists N d F12).card := by exact_mod_cast hlistne.card_pos
  set K := kl U (restr F12) (fun _ => ((lists N d F12).card : ℝ)⁻¹) with hK
  have htwoU : avg U (fun x => Real.log (fJ d F1 (unionG F1 x)))
      + avg U (fun x => Real.log (fJ d A2 (unionG A2 x))) ≤ K + η := by
    set g : (Fin r → SimpleGraph (Fin N)) → ℝ :=
      fun F => fJ d F1 (unionG F1 F) * fJ d A2 (unionG A2 F) with hg
    have h1 : ∀ x : Fin r → SimpleGraph (Fin N), unionG F1 (restr F12 x) = unionG F1 x := fun x =>
      unionG_congr fun k hk => by simp [restr, hF12def, hk]
    have h2 : ∀ x : Fin r → SimpleGraph (Fin N), unionG A2 (restr F12 x) = unionG A2 x := fun x =>
      unionG_congr fun k hk => by simp [restr, hF12def, hk]
    have hgx : ∀ x ∈ U, 0 < g (restr F12 x) := by
      intro x hx
      simp only [hg, h1, h2]
      exact mul_pos (hfpos _ x hx) (hfpos _ x hx)
    have h := gibbs hU (restr F12) (fun _ => ((lists N d F12).card : ℝ)⁻¹) g (lists N d F12) hlistT
      (fun _ _ => inv_pos.2 hlistpos) (fun F _ => mul_nonneg (fJ_nonneg _ _ _) (fJ_nonneg _ _ _)) hgx
    have e1 : avg U (fun x => Real.log (g (restr F12 x)))
        = avg U (fun x => Real.log (fJ d F1 (unionG F1 x)))
          + avg U (fun x => Real.log (fJ d A2 (unionG A2 x))) := by
      rw [← avg_add]
      refine avg_congr fun x hx => ?_
      simp only [hg, h1, h2]
      rw [Real.log_mul (hfpos _ x hx).ne' (hfpos _ x hx).ne']
    have e2 : ∑ F ∈ lists N d F12, ((lists N d F12).card : ℝ)⁻¹ * g F = avg (lists N d F12) g := by
      unfold avg; rw [← mul_sum, inv_mul_eq_div]
    have hpos : 0 < avg (lists N d F12) g := by
      rw [← e2]
      obtain ⟨x, hx⟩ := hU
      exact lt_of_lt_of_le (mul_pos (inv_pos.2 hlistpos) (hgx x hx))
        (single_le_sum (f := fun F => ((lists N d F12).card : ℝ)⁻¹ * g F)
          (fun F _ => mul_nonneg (inv_nonneg.2 hlistpos.le)
            (mul_nonneg (fJ_nonneg _ _ _) (fJ_nonneg _ _ _))) (hlistT x hx))
    have hl : Real.log (avg (lists N d F12) g) ≤ η := by
      have := Real.log_le_sub_one_of_pos hpos
      have h' : avg (lists N d F12) g ≤ 1 + η := htwo A1 A2 hA1S hA1 hA2S hA2 hA12
      linarith
    rw [e1, e2] at h
    linarith
  -- the third block
  obtain ⟨A3, hA3S, hA3, h31, h32⟩ := hthree A1 A2 hA1 hA2
  have ne3 : A3.Nonempty := hne _ hA3
  have b3 := hb A3 hA3S hA3
  have h3F : Disjoint F1 A3 := hdisE A1 A3 hA3S h31.symm
  have h3F12 : Disjoint A3 F12 := disjoint_union_right.2 ⟨h3F.symm, h32⟩
  have h3U : avg U (fun x => Real.log (fJ d A3 (unionG A3 x))) ≤ (Mm + η) / 2 := by
    have hA3𝓕 : A3 ∈ 𝓕 := mem_filter.2
      ⟨mem_univ _, A1, A3, hA1S, hA1, hA3S, hA3, h31.symm, Or.inr ⟨subset_rfl, hsubc _ _ h3F⟩⟩
    have hn : (0 : ℝ) < (regs N (sdeg d A3) : Finset (SimpleGraph (Fin N))).card := by
      exact_mod_cast (hregs_ne A3).card_pos
    have h := gibbs hU (unionG A3)
      (fun _ => ((regs N (sdeg d A3) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹)
      (fun H => fJ d A3 H ^ 2) (regs N (sdeg d A3)) (hunion A3) (fun _ _ => inv_pos.2 hn)
      (fun _ _ => sq_nonneg _) (fun x hx => pow_pos (hfpos _ x hx) 2)
    have e1 : avg U (fun x => Real.log (fJ d A3 (unionG A3 x) ^ 2))
        = 2 * avg U (fun x => Real.log (fJ d A3 (unionG A3 x))) := by
      unfold avg
      rw [← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun x _ => by simp only [Real.log_pow, Nat.cast_ofNat]
    have e2 : ∑ H ∈ regs N (sdeg d A3),
          ((regs N (sdeg d A3) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹ * fJ d A3 H ^ 2
        = avg (regs N (sdeg d A3)) (fun H => fJ d A3 H ^ 2) := by
      unfold avg; rw [← mul_sum, inv_mul_eq_div]
    have hpos : 0 < avg (regs N (sdeg d A3)) (fun H => fJ d A3 H ^ 2) := by
      rw [← e2]
      obtain ⟨x, hx⟩ := hU
      exact lt_of_lt_of_le (mul_pos (inv_pos.2 hn) (pow_pos (hfpos _ x hx) 2))
        (single_le_sum (f := fun H => ((regs N (sdeg d A3) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹
          * fJ d A3 H ^ 2) (fun _ _ => mul_nonneg (inv_nonneg.2 hn.le) (sq_nonneg _)) (hunion A3 x hx))
    have hl : Real.log (avg (regs N (sdeg d A3)) (fun H => fJ d A3 H ^ 2)) ≤ η := by
      have := Real.log_le_sub_one_of_pos hpos
      have h' := hsq A3 hA3S hA3
      linarith
    rw [e1, e2] at h
    have hD : DJ N d A3 ≤ Mm := hmax _ hA3𝓕
    have h' : 2 * avg U (fun x => Real.log (fJ d A3 (unionG A3 x))) ≤ DJ N d A3 + η :=
      h.trans (add_le_add le_rfl hl)
    linarith
  -- second chain: from the list of `F1` and `A2`
  have hB : v + K ≤ Mm / 2 + 4 * η + η * Mm := by
    set W3 := univ \ F12 with hW3
    have hE3W : A3 ⊆ W3 := hsubc _ _ h3F12
    have hu1 : (W3 \ A3) ∪ A3 = W3 := sdiff_union_of_subset hE3W
    have c := chainD hM I hU hMm0 A3 b3 (W3 \ A3) sdiff_disjoint (fun J h1 h2 => by
      rw [hu1] at h2
      refine hmax J (mem_filter.2 ⟨mem_univ _, A1, A3, hA1S, hA1, hA3S, hA3, h31.symm, Or.inr ⟨h1, ?_⟩⟩)
      exact hsubc _ _ (disjoint_of_subset_left (hF12def ▸ subset_union_left)
        (disjoint_of_subset_right h2 (hW3 ▸ disjoint_sdiff))))
      (fun i hi => hrem i fun h =>
        (mem_sdiff.1 (mem_sdiff.1 hi).1).2 (mem_union_left _ h))
      (restr F12) (fun x hx y hy h => by
        rw [hu1, hW3, unionG_compl hy, unionG_compl hx]
        have : unionG F12 y = unionG F12 x := unionG_congr (restr_eq_iff.1 h)
        rw [this])
    rw [hu1] at c
    have hzero : cent U (fun x => (restr F12 x, restr W3 x)) = 0 := by
      refine cent_of_injOn fun x hx y hy h => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      funext i
      by_cases hi : i ∈ F12
      · exact (restr_eq_iff.1 h1) i hi
      · exact (restr_eq_iff.1 h2) i (mem_sdiff.2 ⟨mem_univ _, hi⟩)
    rw [hzero, add_zero] at c
    have h0 := log_card_eq hU (restr F12) hlistpos
    rw [← hK] at h0
    have hW3ne : W3.Nonempty := ne3.mono hE3W
    have htel := telescope_compl (N := N) d F12 hF12ne (hW3 ▸ hW3ne) I.sum
    rw [← hW3] at htel
    have hNl : Real.log (lists N d F12).card
        ≤ Real.log (Bf N (N - 1) (sdeg d F12)) + Real.log (phiJ N d F12) + η := by
      have h := Real.log_le_log hlistpos (hsmall A1 A2 hA1S hA1 hA2S hA2 hA12)
      rw [Real.log_mul (by linarith) (mul_pos (Bf_pos _ _ _) (phiJ_pos _ _ _)).ne',
        Real.log_mul (Bf_pos _ _ _).ne' (phiJ_pos _ _ _).ne'] at h
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + η by linarith)
      linarith
    have hT3 := hlogT A3
    have hL3 := log_phiJ (N := N) (d := d) ne3
    have hLW := log_phiJ (N := N) (d := d) hW3ne
    have hu : (∑ i ∈ W3 \ A3, uu (d i)) / N ≤ (∑ i, uu (d i)) / N + ((t + 3 * k : ℕ) : ℝ) / 4 / N := by
      refine sum_uu_stepsD (d := d) (S := W3 \ A3) (A := F12 ∪ A3) ?_ ?_ ?_
      · rw [disjoint_union_right]
        exact ⟨disjoint_of_subset_left sdiff_subset (hW3 ▸ sdiff_disjoint), sdiff_disjoint⟩
      · rw [union_comm F12, ← union_assoc, hu1, hW3, sdiff_union_of_subset (subset_univ _)]
      · refine (card_union_le _ _).trans ?_
        have := card_union_le F1 A2
        rw [← hF12def] at this
        omega
    have ht := hchainTail (sdeg d A3) (sdeg d W3) (hsN _)
    rw [hv, log_mainTerm]
    linarith
  -- conclusion
  have hvlow : -(34 * η) ≤ v := by rw [hv]; linarith
  have hK0 : 0 ≤ K := kl_nonneg hU (restr F12) (lists N d F12) hlistT
  have hA : v + Mm ≤ K + 6 * η + 2 * η * Mm := by linarith
  have hsum : Mm * (1 / 2 - 3 * η) ≤ 78 * η := by
    have : Mm * (1 / 2 - 3 * η) = Mm / 2 - 3 * (η * Mm) := by ring
    rw [this]; nlinarith
  have hMsmall : Mm ≤ 170 * η := by
    have h1 : (47 : ℝ) / 100 ≤ 1 / 2 - 3 * η := by linarith
    have h2 := (mul_le_mul_of_nonneg_left h1 hMm0).trans hsum
    linarith
  have hηM : η * Mm ≤ Mm / 400 := by
    have := mul_le_mul_of_nonneg_right hη hMm0
    linarith
  have : v ≤ 100 * η := by linarith
  rw [hv] at this
  linarith

end

end MixedDegree
