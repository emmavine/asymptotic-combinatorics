module

public import LargeDegrees.Hypotheses
public import MixedDegree.Final

@[expose] public section

/-!
# § 8.4: no large colour

`none_core`: the asymptotic formula for the lists whose degrees larger than `Δ` add up to at most `N^(1/100)/2`. The proof is
the case "no big colour" of `MixedDegree.theoremC_wide_of`, where the bound was `2 N^(1/150)`: its ingredients (`MixedData`,
from `mixedSecondMoment` and the first moment, and `upper_mixed`) hold for all the lists of total degree at most `N^(1/100)`, so
that only the numerical conditions change. The text of 59 is copied, with these conditions replaced.
-/

namespace LargeDegrees

open Finset Filter Topology BoundedDegree MixedDegree
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000 in
theorem none_core : ∀ Δ : ℕ, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d →
    ((∑ i ∈ univ.filter fun i => Δ < d i, d i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) / 2 →
      |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε := by
  intro Δ ε hε
  have hR := regularCount_of_local localEstimate
  obtain ⟨C, ω, e, N1, hC, he, heω, hest⟩ := localEstimate Δ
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
  obtain ⟨N3, h3⟩ := blockEstimate Δ η hηpos
  have hω : 0 < ω := he.trans heω
  have ev : ∀ᶠ N : ℕ in atTop,
      (N1 ≤ N ∧ N2 ≤ N ∧ N3 ≤ N ∧ 4 ≤ N) ∧
      (C * tailSum N ω ≤ η ∧ tailSum N e ≤ η ∧ C * (bN N : ℝ) ^ (-(1 + ω)) ≤ 1 / 2) ∧
      (Δ ≤ bN N ∧ 1 ≤ bN N) ∧
      (8 * (N : ℝ) ^ ((1 : ℝ) / 200) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) ∧
        8 * (Δ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) ∧
        (3 * (Δ : ℝ) ^ 2 + 4) * (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ (1 : ℝ)) ∧
      1 * (N : ℝ) ^ (-(99 / 100) : ℝ) ≤ η ∧
      (∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → MixedData N d η) := by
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
    have a4 : ∀ᶠ N : ℕ in atTop, Δ ≤ bN N ∧ 1 ≤ bN N :=
      (tendsto_bN.eventually_ge_atTop Δ).and (tendsto_bN.eventually_ge_atTop 1)
    have a5 : ∀ᶠ N : ℕ in atTop, 8 * (Δ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, eventually_ge_atTop N3,
      eventually_ge_atTop 4, a1, a2, a3, a4, a5,
      eventually_rpow_le (1 / 200) (1 / 100) 8 (by norm_num),
      eventually_rpow_le (1 / 100) 1 (3 * (Δ : ℝ) ^ 2 + 4) (by norm_num),
      eventually_neg_rpow (99 / 100) 1 η (by norm_num) hηpos,
      eventually_mixed mixedSecondMoment η hηpos hη]
      with N b1 b2 b3 b4 c1 c2 c3 c4 c5 c6 c7 c8 c11
    exact ⟨⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, c4, ⟨c6, c5, c7⟩, c8, c11⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨N₀, fun N hN r d hd hsumE => ?_⟩
  obtain ⟨⟨hN1, hN2, hN3, hN4⟩, ⟨htω, hte, hsmall2⟩, ⟨hΔb, hb1⟩, ⟨hx1, hxΔ, hx2⟩, hz3, hmd⟩ := hN₀ N hN
  have MD := hmd r d hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨b, hbdef⟩ : ∃ b, b = bN N := ⟨_, rfl⟩
  rw [← hbdef] at hsmall2 hΔb hb1
  obtain ⟨y, hydef⟩ : ∃ y, y = (N : ℝ) ^ ((1 : ℝ) / 100) := ⟨_, rfl⟩
  rw [← hydef] at hsumE hx1 hxΔ hx2
  rw [Real.rpow_one] at hx2
  have hy1 : (1 : ℝ) ≤ y := by
    rw [hydef]; exact Real.one_le_rpow hN1R (by norm_num)
  have hby : 8 * (b : ℝ) ≤ y := by
    have h1 : (bN N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (Real.rpow_nonneg hNR.le _)
    rw [← hbdef] at h1
    linarith
  -- the intermediate colours
  obtain ⟨E, hEdef⟩ : ∃ E, E = univ.filter fun i => Δ < d i := ⟨_, rfl⟩
  have hsm' : ∀ i, i ∉ E → d i ≤ Δ := fun i hE => by
    by_contra h
    exact hE (hEdef ▸ mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)
  obtain ⟨t, htdef⟩ : ∃ t, t = sdeg d E := ⟨_, rfl⟩
  have hty : (t : ℝ) ≤ y / 2 := by rw [htdef, sdeg, hEdef]; exact hsumE
  have hEcard : E.card ≤ t := by
    rw [htdef, sdeg, card_eq_sum_ones]
    exact sum_le_sum fun i _ => hd.pos i
  -- common data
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
  have hsmk : ∀ n : ℕ, (n : ℝ) ≤ y → (n : ℝ) / 4 / N ≤ η := by
    intro n hn
    refine le_trans ?_ hz3
    have e1 : (N : ℝ) ^ (-(99 / 100) : ℝ) = y / N := by
      rw [hydef, eq_div_iff hNR.ne']
      nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNR]; norm_num
    rw [e1, one_mul]
    refine div_le_div_of_nonneg_right ?_ hNR.le
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  -- blocks, for a set of small colours of large total degree
  have blocks : ∀ Sm : Finset (Fin r), Disjoint E Sm → (∀ i ∈ Sm, d i ≤ Δ) → 3 * b * Δ ^ 2 < sdeg d Sm →
      ∃ σ k : ℕ, ∃ S : Finset (Fin r), Disjoint E S ∧ S ⊆ Sm ∧ (∀ i ∈ S, d i = σ) ∧ 1 ≤ k ∧ k ≤ b ∧
        3 * k ≤ S.card ∧ b ≤ k * σ ∧ k * σ ≤ b + Δ ∧
        ∀ A ⊆ S, A.card = k → sdeg d A = k * σ ∧ A.Nonempty ∧
          avg (regs N (sdeg d A)) (fun H => |fJ d A H - 1|) ≤ η ∧
          avg (regs N (sdeg d A)) (fun H => fJ d A H ^ 2) ≤ 1 + η := by
    intro Sm hdis hle hbig
    obtain ⟨σ, k, S, hσ, hσΔ, hSsub, hS, hk1, hkb, hkS, hkσ1, hkσ2⟩ := block_exists hb1 hd.pos Sm hle hbig
    refine ⟨σ, k, S, disjoint_of_subset_right hSsub hdis, hSsub, hS, hk1, hkb, hkS, hkσ1, hkσ2,
      fun A hA hAk => ?_⟩
    have hsA : sdeg d A = k * σ := by
      rw [sdeg, sum_congr rfl fun i hi => hS i (hA hi), sum_const, hAk, smul_eq_mul]
    have hev : Even (N * σ) := by
      obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
      rw [← hS i hi]; exact hd.even i
    obtain ⟨em, hem⟩ := exists_emb A hAk
    have hdσ : ∀ a, d (em a) = σ := fun a => hS _ (hA (hem ▸ Finset.mem_map_of_mem _ (mem_univ _)))
    have h := (h3 N hN3 k σ hσ hσΔ hev (by omega) (by omega)).1
    have ee : ∀ H : SimpleGraph (Fin N), fJ d A H = fJ (cst k σ) univ H := fun H => by
      rw [← hem]; exact fJ_block em hdσ H
    refine ⟨hsA, card_pos.1 (by omega), ?_⟩
    rw [hsA]
    simp only [ee]
    exact h
  -- sizes of the mixed lists
  have hsize : ∀ n : ℕ, n ≤ t + 2 * (b + Δ) → (n : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
    intro n hn
    have h : (n : ℝ) ≤ t + 2 * ((b : ℝ) + Δ) := by exact_mod_cast hn
    rw [← hydef]; linarith
  have hsdeg_univ : sdeg d univ = N - 1 := hd.sum
  have hSm : 3 * b * Δ ^ 2 < sdeg d (univ \ E) := by
    have h : sdeg d (univ \ E) + sdeg d E = N - 1 := by rw [← hsdeg_univ]; exact sum_sdiff (subset_univ _)
    have h1 : 3 * (b : ℝ) * (Δ : ℝ) ^ 2 ≤ 3 * y * (Δ : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) b]) (sq_nonneg _)
    have h2 : ((3 * b * Δ ^ 2 + t + 2 : ℕ) : ℝ) ≤ N := by
      refine le_trans ?_ hx2
      push_cast
      nlinarith
    have h3 : 3 * b * Δ ^ 2 + t + 2 ≤ N := by exact_mod_cast h2
    omega
  obtain ⟨σ, k, S, hES, _, hS, hk1, hkb, h3k, hkσ1, hkσ2, hblk⟩ := blocks (univ \ E) disjoint_sdiff
    (fun i hi => hsm' i (mem_sdiff.1 hi).2) hSm
  have hbk : bN N ≤ k * σ := hbdef ▸ hkσ1
  -- the sets `E ∪ A`
  have hmixed : ∀ A ⊆ S, A.card = k → sdeg d (E ∪ A) = t + k * σ ∧ (E ∪ A).Nonempty ∧
      bN N ≤ sdeg d (E ∪ A) := by
    intro A hA hAk
    have hsA := (hblk A hA hAk).1
    have h : sdeg d (E ∪ A) = t + k * σ := by
      rw [htdef, ← hsA]; exact sum_union (disjoint_of_subset_right hA hES)
    exact ⟨h, (hblk A hA hAk).2.1.mono subset_union_right, by omega⟩
  have htwoAll : ∀ A1 A2 : Finset (Fin r), A1 ⊆ S → A1.card = k → A2 ⊆ S → A2.card = k → Disjoint A1 A2 →
      ((lists N d ((E ∪ A1) ∪ A2)).card : ℝ)
          ≤ (1 + η) * (Bf N (N - 1) (sdeg d ((E ∪ A1) ∪ A2)) * phiJ N d ((E ∪ A1) ∪ A2)) ∧
        avg (lists N d ((E ∪ A1) ∪ A2))
          (fun F => fJ d (E ∪ A1) (unionG (E ∪ A1) F) * fJ d A2 (unionG A2 F)) ≤ 1 + η := by
    intro A1 A2 s1 c1 s2 c2 h12
    have hdisF : Disjoint (E ∪ A1) A2 := disjoint_union_left.2 ⟨disjoint_of_subset_right s2 hES, h12⟩
    obtain ⟨e1, n1, b1⟩ := hmixed A1 s1 c1
    have e2 := (hblk A2 s2 c2).1
    refine MD.two (E ∪ A1) A2 hdisF n1 (hblk A2 s2 c2).2.1 b1 (by omega) (hsize _ ?_)
    have : sdeg d ((E ∪ A1) ∪ A2) = sdeg d (E ∪ A1) + sdeg d A2 := sum_union hdisF
    omega
  obtain ⟨A1, hA1S, hA1⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
  obtain ⟨A2, hA2S', hA2⟩ := exists_subset_card_eq (show k ≤ (S \ A1).card by
    have := le_card_sdiff A1 S; omega)
  have hA2S : A2 ⊆ S := hA2S'.trans sdiff_subset
  have h12 : Disjoint A1 A2 := (disjoint_of_subset_left hA2S' sdiff_disjoint).symm
  obtain ⟨e1, n1, b1⟩ := hmixed A1 hA1S hA1
  obtain ⟨e2, n2, hf2, _⟩ := hblk A2 hA2S hA2
  have hdisF : Disjoint (E ∪ A1) A2 := disjoint_union_left.2 ⟨disjoint_of_subset_right hA2S hES, h12⟩
  have hf1 := (MD.one (E ∪ A1) n1 b1 (hsize _ (by omega))).1
  have hβ12 : sdeg d (E ∪ A1) + sdeg d A2 ≤ N - 1 := by
    rw [← hsdeg_univ, sdeg, sdeg, ← sum_union hdisF]
    exact sum_le_sum_of_subset (subset_univ _)
  have hb0 : 1 ≤ bN N := hbdef ▸ hb1
  have hr : (1 - η) * Bf N (N - 1) (sdeg d (E ∪ A1)) ≤ ((regs N (sdeg d (E ∪ A1))).card : ℝ) := by
    have h := (abs_le.1 (hreg _ (show 1 ≤ sdeg d (E ∪ A1) by omega) (by omega) (even_sdegD I _))).1
    exact (le_div_iff₀ (Bf_pos _ _ _)).1 (by linarith)
  have hlow := lower_kept (N := N) I (E ∪ A1) A2 hdisF n1 n2 (fun i hi _ => hsm' i fun h =>
    hi (mem_union_left _ h)) b1 (by omega) (η₀ := η) (ηr := η) hf1 hf2 (by linarith) hr (by linarith)
  refine conclude hηpos hη hηε htω hlow fun hU hlog => ?_
  refine upper_mixed (N := N) hM I E S hES hsm' σ k t hS hk1 h3k hbk hEcard hU hηpos.le hη hlog
    (fun s s1 s2 s3 => ?_) (fun A1 A2 s1 c1 s2 c2 h => (htwoAll A1 A2 s1 c1 s2 c2 h).1)
    (fun A hA hAk => (hblk A hA hAk).2.2.2) (fun A1 A2 s1 c1 s2 c2 h => (htwoAll A1 A2 s1 c1 s2 c2 h).2)
    hte htω (hsmk _ ?_)
  · have h := (abs_le.1 (hreg s s1 s2 s3)).2
    exact (div_le_iff₀ (Bf_pos _ _ _)).1 (by linarith)
  · have : (k : ℝ) ≤ b := by exact_mod_cast hkb
    push_cast
    linarith

/-- **§ 8.4.** -/
theorem noneB : NoneB := by
  intro Δ ω _ ε hε
  obtain ⟨N₀, h⟩ := none_core Δ ε hε
  refine ⟨N₀, fun N hN r d hd hc => h N hN r d hd ?_⟩
  obtain ⟨⟨⟨_, hs⟩, _⟩, hl⟩ := hc
  have e : (univ.filter fun i => Δ < d i) = inter N Δ ω d := by
    ext i
    simp only [inter, mem_filter, mem_univ, true_and]
    refine ⟨fun hi => ⟨hi, ?_⟩, fun hi => hi.1⟩
    by_contra hcon
    have : i ∈ large N ω d := mem_filter.2 ⟨mem_univ _, not_lt.1 hcon⟩
    rw [hl] at this
    exact notMem_empty _ this
  rw [e]
  exact hs

end

end LargeDegrees
