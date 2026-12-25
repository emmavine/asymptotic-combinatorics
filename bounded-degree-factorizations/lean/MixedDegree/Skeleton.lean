module

public import MixedDegree.Upper

@[expose] public section

/-!
# The bound on the other degrees, from Lemma M and the local estimate

`theoremC_wide_of`: with at most one exceptional degree and the other degrees larger than `Δ` of sum at most
`2 N^(1/150)`. `theoremC_of` is the case of the sum at most `N^(1/150)`.

`E` = the colours of degree `> Δ` other than the big one; `B` = the exceptional colour if its degree is `≥ b`.
-/

namespace MixedDegree

open Finset Filter Topology BoundedDegree
open scoped Classical

noncomputable section

variable {N r Δ : ℕ} {d : Fin r → ℕ}

lemma eventually_neg_rpow (c K ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ (-c) ≤ ε := by
  have h : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-c)) atTop (𝓝 (K * 0)) :=
    ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hε)

lemma eventually_rpow_le (p q K : ℝ) (hpq : p < q) :
    ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ p ≤ (N : ℝ) ^ q := by
  filter_upwards [eventually_neg_rpow (q - p) K 1 (by linarith) one_pos, eventually_gt_atTop 0] with N h hN
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (N : ℝ) ^ p = (N : ℝ) ^ (-(q - p)) * (N : ℝ) ^ q := by
    rw [← Real.rpow_add NR]; congr 1; ring
  rw [e, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg NR.le _)).trans_eq (one_mul _)

/-- A block of small colours of one degree. -/
lemma block_exists {b : ℕ} (hb : 1 ≤ b) (hpos : ∀ i, 0 < d i) (Sm : Finset (Fin r))
    (hle : ∀ i ∈ Sm, d i ≤ Δ) (hbig : 3 * b * Δ ^ 2 < sdeg d Sm) :
    ∃ σ k : ℕ, ∃ S : Finset (Fin r), 1 ≤ σ ∧ σ ≤ Δ ∧ S ⊆ Sm ∧ (∀ i ∈ S, d i = σ) ∧ 1 ≤ k ∧ k ≤ b ∧
      3 * k ≤ S.card ∧ b ≤ k * σ ∧ k * σ ≤ b + Δ := by
  have hsum : sdeg d Sm = ∑ σ ∈ Icc 1 Δ, σ * (Sm.filter fun i => d i = σ).card := by
    rw [sdeg, ← sum_fiberwise_of_maps_to (t := Icc 1 Δ) (g := d)
      (fun i hi => mem_Icc.2 ⟨hpos i, hle i hi⟩) d]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_congr rfl fun i hi => (mem_filter.1 hi).2, sum_const, smul_eq_mul, mul_comm]
  have hΔ : 1 ≤ Δ := by
    obtain ⟨i, hi⟩ : Sm.Nonempty := by
      rcases Sm.eq_empty_or_nonempty with h | h
      · rw [h] at hbig; simp [sdeg] at hbig
      · exact h
    exact le_trans (hpos i) (hle i hi)
  have hsig : ∃ σ ∈ Icc 1 Δ, sdeg d Sm ≤ Δ * (σ * (Sm.filter fun i => d i = σ).card) := by
    by_contra hcon
    push Not at hcon
    have h : ∑ σ ∈ Icc 1 Δ, Δ * (σ * (Sm.filter fun i => d i = σ).card) < ∑ _σ ∈ Icc 1 Δ, sdeg d Sm :=
      sum_lt_sum_of_nonempty ⟨1, mem_Icc.2 ⟨le_rfl, hΔ⟩⟩ hcon
    rw [← mul_sum, ← hsum, sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at h
    exact lt_irrefl _ h
  obtain ⟨σ, hσ, hcount⟩ := hsig
  rw [mem_Icc] at hσ
  set S := Sm.filter fun i => d i = σ with hSdef
  set k := (b + σ - 1) / σ with hkdef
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
  have hkS : 3 * k ≤ S.card := by
    have h1 : Δ ^ 2 * (3 * b) < Δ ^ 2 * S.card := by
      rw [mul_comm]
      refine lt_of_lt_of_le hbig (hcount.trans ?_)
      rw [pow_two, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hσ.2)
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    omega
  exact ⟨σ, k, S, hσ.1, hσ.2, filter_subset _ _, fun i hi => (mem_filter.1 hi).2, hk1, hkb, hkS, hkσ1,
    by omega⟩

/-- What Lemma M and the counts of lists give for the sets of colours of total degree `≤ N^(1/100)`. -/
structure MixedData (N : ℕ) (d : Fin r → ℕ) (η : ℝ) : Prop where
  one : ∀ F : Finset (Fin r), F.Nonempty → bN N ≤ sdeg d F →
    (sdeg d F : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) →
      avg (regs N (sdeg d F)) (fun H => |fJ d F H - 1|) ≤ η ∧
        avg (regs N (sdeg d F)) (fun H => fJ d F H ^ 2) ≤ 1 + η
  two : ∀ F1 F2 : Finset (Fin r), Disjoint F1 F2 → F1.Nonempty → F2.Nonempty → bN N ≤ sdeg d F1 →
    bN N ≤ sdeg d F2 → (sdeg d (F1 ∪ F2) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) →
      ((lists N d (F1 ∪ F2)).card : ℝ)
          ≤ (1 + η) * (Bf N (N - 1) (sdeg d (F1 ∪ F2)) * phiJ N d (F1 ∪ F2)) ∧
        avg (lists N d (F1 ∪ F2)) (fun F => fJ d F1 (unionG F1 F) * fJ d F2 (unionG F2 F)) ≤ 1 + η

lemma eventually_mixed (hmix : MixedSecondMoment) (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 400) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → MixedData N d η := by
  set δ : ℝ := η ^ 2 / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδη : δ ≤ η := by
    have : η ^ 2 ≤ η * 1 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith) hη0.le
    rw [hδ]; linarith
  have h3δ : 3 * δ ≤ η ^ 2 := by rw [hδ]; linarith
  obtain ⟨Nm, hm⟩ := hmix δ hδ0
  filter_upwards [first_moment δ hδ0 (by linarith), eventually_small (η / 2) (by positivity),
    eventually_ge_atTop Nm] with N hfst ⟨h4, hsm⟩ hNm
  intro r d hd
  obtain ⟨hm1, hm2⟩ := hm N hNm
  constructor
  · intro F hF hbF hsF
    obtain ⟨e, he⟩ := exists_emb F rfl
    have hsd : sdeg d F = ∑ i, d (e i) := (congrArg (sdeg d) he.symm).trans (sdeg_map d e)
    have hf : ∀ H : SimpleGraph (Fin N), fJ d F H = fJ (d ∘ e) univ H := fun H => by
      rw [← fJ_map, he]
    rw [hsd] at hbF hsF
    obtain ⟨hreg, h1⟩ := hfst F.card (d ∘ e) hF.card_pos (fun i => hd.pos _) (fun i => hd.even _) hsF
    have h2 := hm1 F.card (d ∘ e) (fun i => hd.pos _) (fun i => hd.even _) hbF hsF
    rw [hsd]
    simp only [hf]
    exact ⟨l1_of_moments (card_pos.1 hreg) _ hη0.le h1 h2 h3δ, h2.trans (by linarith)⟩
  · intro F1 F2 hdis ne1 ne2 b1 b2 hs
    obtain ⟨m₁, m₂, e1, e2, e, he1, he2, c1, c2, u1, u2, u, a1, a2⟩ := exists_emb_pair F1 F2 hdis
    have happ : d ∘ e = Fin.append (d ∘ e1) (d ∘ e2) := by
      funext i
      induction i using Fin.addCases with
      | left i => simp [a1]
      | right i => simp [a2]
    have hs1 : sdeg d F1 = ∑ i, d (e1 i) := (congrArg (sdeg d) he1.symm).trans (sdeg_map d e1)
    have hs2 : sdeg d F2 = ∑ i, d (e2 i) := (congrArg (sdeg d) he2.symm).trans (sdeg_map d e2)
    have hs12 : sdeg d (F1 ∪ F2) = ∑ i, d (e i) := (congrArg (sdeg d) u.symm).trans (sdeg_map d e)
    have hadd : sdeg d (F1 ∪ F2) = sdeg d F1 + sdeg d F2 := sum_union hdis
    have hcl : (lists N d (F1 ∪ F2)).card = (lists N (d ∘ e) univ).card := by rw [← u, card_lists_map]
    have hph : phiJ N d (F1 ∪ F2) = phiJ N (d ∘ e) univ := by rw [← u, phiJ_map]
    constructor
    · have hm0 : 1 ≤ m₁ + m₂ := by have := ne1.card_pos; omega
      obtain ⟨hbig, herr⟩ := hsm _ hs
      obtain ⟨hpos, hest⟩ := Small.lists_estimate (N := N) (a := d ∘ e) (fun i => hd.pos _) hm0
        (fun i => hd.even _) (by
          change 168 * (∑ i, d (e i)) ^ 2 ≤ N
          rw [← hs12]; exact hbig) h4
      change |Real.log (lists N (d ∘ e) univ).card - Real.log (Bf N (N - 1) (∑ i, d (e i)) *
        phiJ N (d ∘ e) univ)| ≤ 100 * ((∑ i, d (e i) : ℕ) : ℝ) ^ 4 / N at hest
      rw [← hs12, ← hcl, ← hph] at hest
      rw [← hcl] at hpos
      have hL : (0 : ℝ) < (lists N d (F1 ∪ F2)).card := by exact_mod_cast hpos
      have hR : 0 < Bf N (N - 1) (sdeg d (F1 ∪ F2)) * phiJ N d (F1 ∪ F2) :=
        mul_pos (Bf_pos _ _ _) (phiJ_pos _ _ _)
      have h := Real.exp_le_exp.2 ((le_abs_self _).trans (hest.trans herr))
      rw [Real.exp_sub, Real.exp_log hL, Real.exp_log hR, div_le_iff₀ hR] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hR.le)
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_le (x := η / 2) (by
        rw [abs_of_nonneg (by positivity)]; linarith))).2
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ η / 2)] at h3
      linarith
    · have hs' : ((∑ i, (d ∘ e1) i + ∑ i, (d ∘ e2) i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
        change ((∑ i, d (e1 i) + ∑ i, d (e2 i) : ℕ) : ℝ) ≤ _
        rw [← hs1, ← hs2, ← hadd]; exact hs
      have h := hm2 m₁ m₂ (d ∘ e1) (d ∘ e2) (fun i => hd.pos _) (fun i => hd.pos _) (fun i => hd.even _)
        (fun i => hd.even _) (by change bN N ≤ ∑ i, d (e1 i); rw [← hs1]; exact b1)
        (by change bN N ≤ ∑ i, d (e2 i); rw [← hs2]; exact b2) hs'
      rw [← happ] at h
      have eq : avg (lists N d (F1 ∪ F2)) (fun F => fJ d F1 (unionG F1 F) * fJ d F2 (unionG F2 F))
          = avg (lists N (d ∘ e) univ) (fun F =>
              fJ (d ∘ e) (univ.map (Fin.castAddEmb m₂)) (unionG (univ.map (Fin.castAddEmb m₂)) F) *
              fJ (d ∘ e) (univ.map (Fin.natAddEmb m₁)) (unionG (univ.map (Fin.natAddEmb m₁)) F)) := by
        unfold avg
        rw [← u, sum_lists_map, card_lists_map]
        congr 1
        refine sum_congr rfl fun F _ => ?_
        beta_reduce
        have k : ∀ (n : ℕ) (g : Fin n ↪ Fin (m₁ + m₂)) (H : SimpleGraph (Fin N)),
            fJ d ((univ.map g).map e) H = fJ (d ∘ e) (univ.map g) H := fun n g H => by
          rw [Finset.map_map, fJ_map, fJ_map]; rfl
        rw [← u1, ← u2, unionG_map, unionG_map, k, k]
      rw [eq]
      exact h.trans (by linarith)

/-- Lower bound plus upper bound. -/
lemma conclude {C ω η ε : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 400) (hηε : 200 * η ≤ ε)
    (htω : C * tailSum N ω ≤ η)
    (hlow : (1 - η) * (1 - η) * mainTerm N d * (1 - 5 * η - 10 * C * tailSum N ω) ≤ (numFact N d : ℝ))
    (hup : (facts N d).Nonempty → Real.log (mainTerm N d) - 34 * η ≤ Real.log (facts N d).card →
      Real.log (facts N d).card ≤ Real.log (mainTerm N d) + 100 * η) :
    |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε := by
  have hM0 := mainTerm_pos N d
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
  have hRpos : (0 : ℝ) < numFact N d := lt_of_lt_of_le (mul_pos (by linarith) hM0) hlow'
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
  have hup' : (numFact N d : ℝ) ≤ (1 + 200 * η) * mainTerm N d := by
    have h := Real.exp_le_exp.2 (hup hU hlog)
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

set_option maxHeartbeats 2000000 in
/-- The intermediate form with twice the threshold on the sum of the intermediate degrees (needed for `TheoremMain`). -/
theorem theoremC_wide_of (hmix : MixedSecondMoment) (hloc : LocalEstimate) :
    ∀ Δ : ℕ, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d →
      ∀ L : Finset (Fin r), L.card ≤ 1 →
        (((∑ i ∈ (univ.filter fun i => Δ < d i) \ L, d i : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 150)) →
          |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε := by
  intro Δ ε hε
  have hR := regularCount_of_local hloc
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
  obtain ⟨N3, h3⟩ := blockEstimate Δ η hηpos
  have hω : 0 < ω := he.trans heω
  have ev : ∀ᶠ N : ℕ in atTop,
      (N1 ≤ N ∧ N2 ≤ N ∧ N3 ≤ N ∧ 4 ≤ N) ∧
      (C * tailSum N ω ≤ η ∧ tailSum N e ≤ η ∧ C * (bN N : ℝ) ^ (-(1 + ω)) ≤ 1 / 2) ∧
      (Δ ≤ bN N ∧ 1 ≤ bN N) ∧
      (16 * (N : ℝ) ^ ((1 : ℝ) / 150) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) ∧
        4 * (Δ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) ∧
        (3 * (Δ : ℝ) ^ 2 + 4) * (N : ℝ) ^ ((1 : ℝ) / 150) ≤ (N : ℝ) ^ ((1 : ℝ) / 10)) ∧
      (168 * (N : ℝ) ^ (-(4 / 5) : ℝ) ≤ 1 ∧ 100 * (N : ℝ) ^ (-(3 / 5) : ℝ) ≤ η ∧
        3 * (N : ℝ) ^ (-(149 / 150) : ℝ) ≤ η) ∧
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
    have a5 : ∀ᶠ N : ℕ in atTop, 4 * (Δ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, eventually_ge_atTop N3,
      eventually_ge_atTop 4, a1, a2, a3, a4, a5,
      eventually_rpow_le (1 / 150) (1 / 100) 16 (by norm_num),
      eventually_rpow_le (1 / 150) (1 / 10) (3 * (Δ : ℝ) ^ 2 + 4) (by norm_num),
      eventually_neg_rpow (4 / 5) 168 1 (by norm_num) one_pos,
      eventually_neg_rpow (3 / 5) 100 η (by norm_num) hηpos,
      eventually_neg_rpow (149 / 150) 3 η (by norm_num) hηpos,
      eventually_mixed hmix η hηpos hη]
      with N b1 b2 b3 b4 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    exact ⟨⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, c4, ⟨c6, c5, c7⟩, ⟨c8, c9, c10⟩, c11⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨N₀, fun N hN r d hd L hL hsumE => ?_⟩
  obtain ⟨⟨hN1, hN2, hN3, hN4⟩, ⟨htω, hte, hsmall2⟩, ⟨hΔb, hb1⟩, ⟨hx1, hxΔ, hx2⟩, ⟨hz1, hz2, hz3⟩,
    hmd⟩ := hN₀ N hN
  have MD := hmd r d hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨b, hbdef⟩ : ∃ b, b = bN N := ⟨_, rfl⟩
  rw [← hbdef] at hsmall2 hΔb hb1
  obtain ⟨x, hxdef⟩ : ∃ x, x = (N : ℝ) ^ ((1 : ℝ) / 150) := ⟨_, rfl⟩
  rw [← hxdef] at hsumE hx1 hx2
  have hx1' : (1 : ℝ) ≤ x := by
    rw [hxdef]; exact Real.one_le_rpow hN1R (by norm_num)
  have hbx : (b : ℝ) ≤ x := by
    have h1 : (bN N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (Real.rpow_nonneg hNR.le _)
    rw [← hbdef] at h1
    refine h1.trans ?_
    rw [hxdef]
    exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
  -- the big colour and the intermediate colours
  obtain ⟨B, hBdef⟩ : ∃ B, B = L.filter fun i => Δ < d i ∧ b ≤ d i := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E, E = (univ.filter fun i => Δ < d i) \ B := ⟨_, rfl⟩
  have hBcard : B.card ≤ 1 := hBdef ▸ (card_filter_le _ _).trans hL
  have hBb : ∀ i ∈ B, b ≤ d i := fun i hi => by rw [hBdef] at hi; exact (mem_filter.1 hi).2.2
  have hsm : ∀ i, i ∉ E → i ∉ B → d i ≤ Δ := by
    intro i hE hB
    by_contra h
    exact hE (hEdef ▸ mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, not_le.1 h⟩, hB⟩)
  obtain ⟨t, htdef⟩ : ∃ t, t = sdeg d E := ⟨_, rfl⟩
  have htx : (t : ℝ) ≤ 3 * x := by
    have hsub : E ⊆ ((univ.filter fun i => Δ < d i) \ L) ∪ L.filter fun i => d i < b := by
      intro i hi
      simp only [hEdef, Finset.mem_sdiff, Finset.mem_filter] at hi
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
      by_cases hiL : i ∈ L
      · refine Or.inr ⟨hiL, lt_of_not_ge fun h => hi.2 ?_⟩
        rw [hBdef]; exact mem_filter.2 ⟨hiL, hi.1.2, h⟩
      · exact Or.inl ⟨⟨mem_univ _, hi.1.2⟩, hiL⟩
    have hsmallL : ∑ i ∈ L.filter (fun i => d i < b), d i ≤ b := by
      refine (sum_le_card_nsmul _ _ b fun i hi => (mem_filter.1 hi).2.le).trans ?_
      rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hL)).trans_eq (one_mul _)
    have h : t ≤ (∑ i ∈ (univ.filter fun i => Δ < d i) \ L, d i) + b := by
      rw [htdef, sdeg]
      refine (sum_le_sum_of_subset hsub).trans ?_
      refine le_trans ?_ (Nat.add_le_add_left hsmallL _)
      rw [← sum_union_inter]
      exact Nat.le_add_right _ _
    have h' : (t : ℝ) ≤ ((∑ i ∈ (univ.filter fun i => Δ < d i) \ L, d i : ℕ) : ℝ) + b := by
      exact_mod_cast h
    linarith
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
  have hsmk : ∀ n : ℕ, (n : ℝ) ≤ 12 * x → (n : ℝ) / 4 / N ≤ η := by
    intro n hn
    refine le_trans ?_ hz3
    have e1 : (N : ℝ) ^ (-(149 / 150) : ℝ) = x / N := by
      rw [hxdef, eq_div_iff hNR.ne']
      nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNR]; norm_num
    rw [e1, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hNR.le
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
    linarith
  obtain ⟨Wsm, hWdef⟩ : ∃ W, W = ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ := ⟨_, rfl⟩
  have hWle : (Wsm : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := hWdef ▸ Nat.floor_le (Real.rpow_nonneg hNR.le _)
  have hWlt : (N : ℝ) ^ ((1 : ℝ) / 10) < Wsm + 1 := hWdef ▸ Nat.lt_floor_add_one _
  have hWbig : 3 * b * Δ ^ 2 + t + 1 ≤ Wsm := by
    have h : ((3 * b * Δ ^ 2 + t + 1 : ℕ) : ℝ) < Wsm + 1 := by
      refine lt_of_le_of_lt ?_ hWlt
      refine le_trans ?_ hx2
      have h1 : 3 * (b : ℝ) * (Δ : ℝ) ^ 2 ≤ 3 * x * (Δ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      push_cast
      nlinarith
    have h' : 3 * b * Δ ^ 2 + t + 1 < Wsm + 1 := by exact_mod_cast h
    omega
  have hW1 : 1 ≤ Wsm := by omega
  have h168 : 168 * Wsm ^ 2 ≤ N := by
    have h : 168 * (Wsm : ℝ) ^ 2 ≤ N := by
      have h1 : (Wsm : ℝ) ^ 2 ≤ (N : ℝ) ^ (-(4 / 5) : ℝ) * N := by
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hWle 2).trans_eq ?_
        rw [← Real.rpow_mul_natCast hNR.le]
        nth_rewrite 3 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNR]; norm_num
      have h2 := mul_le_mul_of_nonneg_right hz1 hNR.le
      nlinarith
    exact_mod_cast h
  have hWN : Wsm + 2 ≤ N := by
    have : Wsm ≤ Wsm ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hsdeg_univ : sdeg d univ = N - 1 := hd.sum
  rcases B.eq_empty_or_nonempty with hB0 | hBne
  -- no big colour
  · have hsm' : ∀ i, i ∉ E → d i ≤ Δ := fun i hi => hsm i hi (by rw [hB0]; exact notMem_empty _)
    have hSm : 3 * b * Δ ^ 2 < sdeg d (univ \ E) := by
      have h : sdeg d (univ \ E) + sdeg d E = N - 1 := by rw [← hsdeg_univ]; exact sum_sdiff (subset_univ _)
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
  -- one big colour
  · obtain ⟨r0, hBr⟩ := card_eq_one.1 (le_antisymm hBcard hBne.card_pos)
    have hr0 : r0 ∈ B := by rw [hBr]; exact mem_singleton_self _
    have hr0E : r0 ∉ E := fun h => by rw [hEdef] at h; exact (mem_sdiff.1 h).2 hr0
    by_cases hfew : sdeg d (univ.erase r0) ≤ Wsm
    · have herr : 100 * (Wsm : ℝ) ^ 4 / N ≤ η := by
        refine le_trans ?_ hz2
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [div_le_iff₀ hNR]
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hWle 4).trans_eq ?_
        rw [← Real.rpow_mul_natCast hNR.le]
        nth_rewrite 3 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNR]; norm_num
      have hcorr : ((Wsm : ℝ) + 1) / 4 / N ≤ η := by
        refine le_trans ?_ herr
        rw [div_div, div_le_div_iff₀ (by positivity) hNR]
        have h1 : (1 : ℝ) ≤ Wsm := by exact_mod_cast hW1
        have h2' : (Wsm : ℝ) ≤ (Wsm : ℝ) ^ 4 := le_self_pow₀ h1 (by norm_num)
        have h3' : (Wsm : ℝ) + 1 ≤ 100 * (Wsm : ℝ) ^ 4 * 4 := by linarith
        have h4' := mul_le_mul_of_nonneg_right h3' hNR.le
        linarith
      exact (few_small hd r0 hηpos (by linarith) hfew h168 hN4 herr hcorr).trans (by linarith)
    push Not at hfew
    have hEr0 : Disjoint E {r0} := disjoint_singleton_right.2 hr0E
    have hSm : 3 * b * Δ ^ 2 < sdeg d (univ \ (E ∪ {r0})) := by
      have h : sdeg d (univ \ (E ∪ {r0})) + sdeg d E = sdeg d (univ.erase r0) := by
        have e1 : univ \ (E ∪ {r0}) = univ.erase r0 \ E := by
          ext i; simp [and_comm]
        have hsub : E ⊆ univ.erase r0 := fun i hi => mem_erase.2 ⟨fun h => hr0E (h ▸ hi), mem_univ _⟩
        rw [e1]; exact sum_sdiff hsub
      omega
    obtain ⟨σ, k, S, hES, hSsub, hS, hk1, hkb, h3k, hkσ1, hkσ2, hblk⟩ := blocks (univ \ (E ∪ {r0}))
      (disjoint_of_subset_left subset_union_left disjoint_sdiff)
      (fun i hi => by
        have h := (mem_sdiff.1 hi).2
        rw [mem_union, not_or] at h
        exact hsm i h.1 (by rw [hBr]; exact h.2)) hSm
    have hr0S : r0 ∉ S := fun h => (mem_sdiff.1 (hSsub h)).2 (mem_union_right _ (mem_singleton_self _))
    have hmixed : ∀ A ⊆ S, A.card = k → (E ∪ A).Nonempty ∧ bN N ≤ sdeg d (E ∪ A) ∧
        (E ∪ A).card ≤ t + b ∧ Disjoint ({r0} : Finset (Fin r)) (E ∪ A) ∧
        avg (regs N (sdeg d (E ∪ A))) (fun H => |fJ d (E ∪ A) H - 1|) ≤ η ∧
        avg (regs N (sdeg d (E ∪ A))) (fun H => fJ d (E ∪ A) H ^ 2) ≤ 1 + η := by
      intro A hA hAk
      have hsA := (hblk A hA hAk).1
      have h : sdeg d (E ∪ A) = t + k * σ := by
        rw [htdef, ← hsA]; exact sum_union (disjoint_of_subset_right hA hES)
      have hne : (E ∪ A).Nonempty := (hblk A hA hAk).2.1.mono subset_union_right
      have hb' : bN N ≤ sdeg d (E ∪ A) := by omega
      refine ⟨hne, hb', (card_union_le _ _).trans (by omega), ?_, MD.one _ hne hb' (hsize _ (by omega))⟩
      rw [disjoint_singleton_left, mem_union, not_or]
      exact ⟨hr0E, fun h => hr0S (hA h)⟩
    obtain ⟨A, hAS, hAk⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
    obtain ⟨nA, bA, _, dA, fA, _⟩ := hmixed A hAS hAk
    have hb0 : bN N ≤ d r0 := by
      rw [← hbdef]; exact hBb r0 hr0
    have hrest : ∀ F : Finset (Fin r), ∀ i, i ∉ E ∪ F → i ∉ ({r0} : Finset (Fin r)) → d i ≤ Δ := by
      intro F i hi hi0
      exact hsm i (fun h => hi (mem_union_left _ h)) (by rw [hBr]; exact hi0)
    have hk2 : (2 * ((t + b + 1 : ℕ) : ℝ)) / 4 / N ≤ η := by
      have h := hsmk (2 * (t + b + 1)) (by push_cast; linarith)
      rwa [Nat.cast_mul, Nat.cast_ofNat] at h
    refine kept_conclude (N := N) hM I hηpos hη hηε (E ∪ A) {r0} dA.symm nA (singleton_nonempty _)
      (hrest A) bA (by rw [sdeg_single]; exact hb0) fA (by rw [sdeg_single]; exact avg_fJ_single hηpos.le r0)
      hreg {{r0}} ((S.powersetCard k).image fun A => E ∪ A) (t + b + 1) ?_ ?_ ?_ ?_ ?_ ?_ hte htω hk2
    · intro F hF
      rw [mem_singleton.1 hF, sdeg_single]
      exact ⟨singleton_nonempty _, hb0, by simp⟩
    · intro F hF
      obtain ⟨A', hA', rfl⟩ := mem_image.1 hF
      obtain ⟨s1, c1⟩ := mem_powersetCard.1 hA'
      obtain ⟨n', b', c', _⟩ := hmixed A' s1 c1
      exact ⟨n', b', by omega⟩
    · intro F1 hF1 F2 hF2 i hi1 hi2
      obtain ⟨A', _, rfl⟩ := mem_image.1 hF2
      rw [mem_singleton.1 hF1] at hi1
      exact hrest A' i hi2 hi1
    · refine ⟨{r0}, mem_singleton_self _, E ∪ A, mem_image.2 ⟨A, mem_powersetCard.2 ⟨hAS, hAk⟩, rfl⟩, dA⟩
    · intro F hF
      rw [mem_singleton.1 hF]
      exact fJ_single_facts r0
    · intro F hF
      obtain ⟨A', hA', rfl⟩ := mem_image.1 hF
      obtain ⟨s1, c1⟩ := mem_powersetCard.1 hA'
      obtain ⟨_, _, _, d', _, q⟩ := hmixed A' s1 c1
      exact Or.inr ⟨q, {r0}, mem_singleton_self _, d'⟩

/-- **The intermediate form from Lemma M and the local estimate.** -/
theorem theoremC_of (hmix : MixedSecondMoment) (hloc : LocalEstimate) : TheoremC := by
  intro Δ ε hε
  obtain ⟨N₀, h⟩ := theoremC_wide_of hmix hloc Δ ε hε
  refine ⟨N₀, fun N hN r d hd L hL hs => h N hN r d hd L hL (hs.trans ?_)⟩
  exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) one_le_two

end

end MixedDegree
