module

public import RuskeySavage.Paths.Blocks.Draw
public import RuskeySavage.Paths.Blocks.Numbers
public import RuskeySavage.Tools.Choice.Main

@[expose] public section

/-!
# The proposition on paths and their ends

The states of the blocks are drawn independently (`Draw`). The choice theorem (`toolChoice`) is applied to the weight
between blocks, without additional tests: the spectral gap comes from the marks, which are the same in every
state.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Pl

open Finset SimpleGraph RuskeySavage Mk

variable {n : ℕ}

/-- A position has at most `n` free edges. -/
lemma deg_freeE_le (M : Finset (Sym2 (V n))) (v : V n) : deg (freeE M) v ≤ n := by
  classical
  have h1 : (freeE M).filter (fun e => v ∈ e) ⊆ univ.image fun i : Fin n => s(v, fl i v) := fun e he => by
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 h2
    obtain ⟨i, hi⟩ := adj_iff_flip.1 (freeE_adj h1)
    exact mem_image.2 ⟨i, mem_univ _, by rw [hi]⟩
  exact (card_le_card h1).trans (card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin]))

/-- A free edge between the two sides of `s` is vertical. -/
lemma dir_of_cross {M : Finset (Sym2 (V n))} {s : Fin n} {u v : V n} (he : s(u, v) ∈ freeE M)
    (hne : u s ≠ v s) : v = fl s u := by
  obtain ⟨i, hi⟩ := adj_iff_flip.1 (freeE_adj he)
  have hi' : v = fl i u := hi
  have : s = i := by
    by_contra h
    exact hne (by rw [hi', fl_other h])
  rw [hi', this]

section Core

variable {c a B K₁ : ℝ} {M F : Finset (Sym2 (V n))} {o : Option (Fin n)} {W : Sym2 (V n) → ℝ}
  {K : Finset (V n × Fin n)}

open Classical in
/-- The data of the proposition on paths and their ends give the data of a block law. -/
lemma blkData (hN : PlNum c a B K₁ n) (hM : IsMaximalMatchingOf (Q n) M)
    (hF : ForestState a B (epsCut n) (1 / 500) M F W)
    (hlen : ∀ u, (F.filter fun g => InComp (M ∪ F) u g).card < lenCut n) :
    BlkData (epsCut n) ((n : ℝ) ^ (-a)) (lenCut n) M F W where
  maximal := hM
  F_free := hF.F_free
  forest := hF.forest
  weight := hF.weight
  deg_eq := hF.deg_eq
  quot := hF.quot
  chord := hF.chord
  len := fun u => by convert hlen u
  eps0 := hN.eps0
  eps1 := hN.eps1
  eta0 := by positivity
  small := hN.small
  small' := hN.small'

variable {ε η : ℝ} {L N : ℕ} (h : BlkData ε η L M F W) {p : Blk M F → BSt n → ℝ}
  (hp : ∀ κ, BlockLaw ε N M F W κ (p κ))

/-- The provisional weight. -/
noncomputable def Zpr (hp : ∀ κ, BlockLaw ε N M F W κ (p κ)) (ω : (lawOf hp).Outcome) : Sym2 (V n) → ℝ :=
  choiceZ (betw M F W) (elB hp) (fun _ => 1) ω

lemma Zpr_mk (ω : (lawOf hp).Outcome) (u v : V n) :
    Zpr hp ω s(u, v) = betw M F W s(u, v) * (elB hp u ω * elB hp v ω) := by
  unfold Zpr choiceZ; rw [prodEnds_mk, div_one]

include h

lemma Zpr_weight (ω : (lawOf hp).Outcome) : IsWeight (freeE M) (Zpr hp ω) := by
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · induction e using Sym2.ind with
    | h u v =>
      rw [Zpr_mk]
      exact mul_nonneg ((betw_weight h).nonneg _) (mul_nonneg (elB_nonneg h hp u ω) (elB_nonneg h hp v ω))
  · unfold Zpr choiceZ; rw [(betw_weight h).off e he, zero_mul, zero_div]

/-- Lower bound of the provisional weight between active positions of distinct blocks. -/
lemma Zpr_low (ω : (lawOf hp).Outcome) {u v : V n} (hr : ¬ Reach (M ∪ F) u v)
    (hu : deg (Pst M F (stt ω)) u ≤ 1) (hv : deg (Pst M F (stt ω)) v ≤ 1) :
    W s(u, v) / 4 ≤ Zpr hp ω s(u, v) := by
  classical
  have hel : ∀ x, deg (Pst M F (stt ω)) x ≤ 1 → 1 / 2 ≤ elB hp x ω := fun x hx => by
    have h1 := dem_eq h hp ω x
    have h2 := betw_pos h x
    have h3 : wdeg (betw M F W) x ≤ 2 := (sum_le_sum fun u _ => betw_le h _).trans (h.two x)
    have h4 : (deg (Pst M F (stt ω)) x : ℝ) ≤ 1 := by exact_mod_cast hx
    have h5 := mul_le_mul_of_nonneg_right h3 (elB_nonneg h hp x ω)
    linarith
  rw [Zpr_mk, betw_mk, if_neg fun h' => hr (bk_eq.1 h')]
  have h1 := mul_le_mul (hel u hu) (hel v hv) (by norm_num) (elB_nonneg h hp u ω)
  have h2 := mul_le_mul_of_nonneg_left h1 (h.weight.nonneg s(u, v))
  linarith

/-- Upper bound of the provisional weight. -/
lemma Zpr_high (ω : (lawOf hp).Outcome) (u v : V n) :
    Zpr hp ω s(u, v) ≤ 4 * η * ((2 - deg (Pst M F (stt ω)) u) * (2 - deg (Pst M F (stt ω)) v)) := by
  have hu0 := elB_nonneg h hp u ω
  have hv0 := elB_nonneg h hp v ω
  have h1 : betw M F W s(u, v) ≤ 4 * η * (wdeg (betw M F W) u * wdeg (betw M F W) v) := by
    have h2 := betw_low h u
    have h3 := betw_low h v
    calc betw M F W s(u, v) ≤ η * (wdeg W u * wdeg W v) := (betw_le h _).trans (h.quot u v)
      _ ≤ η * ((2 * wdeg (betw M F W) u) * (2 * wdeg (betw M F W) v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (h.pos v).le
            (by linarith [betw_pos h u])) h.eta0
      _ = _ := by ring
  rw [Zpr_mk, ← dem_eq h hp ω u, ← dem_eq h hp ω v]
  calc _ ≤ 4 * η * (wdeg (betw M F W) u * wdeg (betw M F W) v) * (elB hp u ω * elB hp v ω) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hu0 hv0)
    _ = _ := by ring

/-- An inactive position carries no weight. -/
lemma Zpr_act (ω : (lawOf hp).Outcome) {u v : V n} (hne : Zpr hp ω s(u, v) ≠ 0) :
    deg (Pst M F (stt ω)) u ≤ 1 := by
  by_contra hcon
  have h1 := (Pst_forest h (stt_good hp ω)).2.1 u
  have h2 := dem_eq h hp ω u
  rw [show deg (Pst M F (stt ω)) u = 2 by omega] at h2
  have h3 : elB hp u ω = 0 := by
    rcases mul_eq_zero.1 (h2.trans (by norm_num)) with h4 | h4
    · exact absurd h4 (betw_pos h u).ne'
    · exact h4
  exact hne (by rw [Zpr_mk, h3, zero_mul, mul_zero])

/-- A marked position is active, and is not in the block of its free neighbours. -/
lemma marked_act (ω : (lawOf hp).Outcome) {v : V n} (hv : v ∈ marked M F) :
    deg (Pst M F (stt ω)) v ≤ 1 := by
  refine le_trans (card_le_card fun e he => ?_) (h.maximal.1.2 v)
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  exact mem_filter.2 ⟨Pst_intact h (stt_good hp ω) hv h1 h2, h2⟩

omit h in
lemma marked_sep (hM : IsMatchingOf (Q n) M) {u v : V n} (hv : v ∈ marked M F) (he : s(u, v) ∈ freeE M) :
    ¬ Reach (M ∪ F) u v := fun hr => by
  rcases block_marked hM.2 hv hr.symm' with h1 | h1
  · exact (freeE_adj he).ne h1
  · exact (mem_freeE.1 he).2 (by rwa [Sym2.eq_swap])

end Core

open Classical in
/-- The proposition on paths and their ends for a given `n`. -/
theorem places_core {c a B K₁ : ℝ} (hN : PlNum c a B K₁ n) (hc : 0 < c) (ha : 0 < a) (hB : 0 < B)
    {M F : Finset (Sym2 (V n))} {o : Option (Fin n)} {W : Sym2 (V n) → ℝ} {K : Finset (V n × Fin n)}
    (hM : IsMaximalMatchingOf (Q n) M) (ho : InCase M o)
    (hF : ForestState a B (epsCut n) (1 / 500) M F W)
    (hlen : ∀ u, (F.filter fun g => InComp (M ∪ F) u g).card < lenCut n)
    (hMk : Marks c M o (marked M F) K)
    (hT : ∀ (o : Option (Fin n)) (m : ℝ) (α : Type) (_ : Fintype α) (_ : DecidableEq α) (pos : α → V n)
      (E : Finset (Sym2 α)) (Y : Sym2 α → ℝ) (Pr : FinProd) (ix : α → Pr.ι)
      (el : α → Pr.Outcome → ℝ) (cc : Sym2 α → ℝ) (τ : Type) (_ : Fintype τ)
      (bad : τ → Pr.Outcome → Prop),
      ChoiceData (a / 2) 1 (2 * B + 30) pos E Y Pr ix el cc → (o ≠ none → (2 : ℝ) ^ (freeExp * n) ≤ m) →
      (∀ ω, ∑ v, sgn (pos v) * (wdeg Y v * el v ω) = 0) → TestFamily (2 * B + 30) n Pr bad →
      (∀ ω, (∀ t, ¬ bad t ω) → (∀ v, wdeg (choiceZ Y el cc ω) v ≤ 2 * (wdeg Y v * el v ω)) →
        (∀ j, HasGap (restrictTo (choiceZ Y el cc ω) (univ.filter fun v => pos v ∈ region o j))
          ((n : ℝ) ^ (-(2 * B + 12)))) ∧
        ∀ s, o = some s → m * (n : ℝ) ^ (-(2 * B + 30)) ≤ ∑ e ∈ E.filter (fun e => ∃ u v, e = s(u, v) ∧
          pos u s ≠ pos v s), choiceZ Y el cc ω e) →
      (∀ s, o = some s →
        ((E.filter fun e => ∃ u v, e = s(u, v) ∧ pos u s ≠ pos v s).card : ℝ) ≤ m * (n : ℝ) ^ (2 * B + 30) ∧
        ∃ I : Finset Pr.ι, (I.card : ℝ) ≤ m * (n : ℝ) ^ (2 * B + 30) ∧ Pr.DependsOn (fun ω =>
          ∑ v ∈ univ.filter (fun v => pos v s = false), sgn (pos v) * (wdeg Y v * el v ω)) I) →
      ∃ (ω : Pr.Outcome) (W : Sym2 α → ℝ), (∀ t, ¬ bad t ω) ∧
        (∀ v, wdeg (choiceZ Y el cc ω) v ≤ 2 * (wdeg Y v * el v ω)) ∧ IsWeight E W ∧
        (∀ v, wdeg W v = wdeg Y v * el v ω) ∧
        ∀ e, |W e - choiceZ Y el cc ω e| ≤ K₁ * (n : ℝ) ^ (-(a / 2 / 4)) * choiceZ Y el cc ω e) :
    ∃ (P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ), PlacesState (a / 2) (B + 1) M F P Z := by
  have hn604 : 604 ≤ n := hN.large
  have hn1 : 1 ≤ n := by omega
  have hnR : (604 : ℝ) ≤ n := by exact_mod_cast hn604
  have hn0 : (0 : ℝ) < n := by linarith
  have hnR1 : (1 : ℝ) ≤ n := by linarith
  have hle : ∀ q r : ℝ, q ≤ r → (n : ℝ) ^ q ≤ (n : ℝ) ^ r := fun q r h =>
    Real.rpow_le_rpow_of_exponent_le hnR1 h
  have h := blkData hN hM hF hlen
  set ε := epsCut n with hε
  set η : ℝ := (n : ℝ) ^ (-a) with hη
  choose p hp using exists_blockLaw h
  have hx := fun ω => stt_good hp ω
  have hYw := betw_weight h
  have hD2 : ∀ (ω : (lawOf hp).Outcome) (v : V n), (2 : ℝ) - deg (Pst M F (stt ω)) v ≤ 2 := fun ω v => by
    have : (0 : ℝ) ≤ deg (Pst M F (stt ω)) v := Nat.cast_nonneg _
    linarith
  have hnC : (n : ℝ) ≤ (n : ℝ) ^ (2 * B + 30) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := hle _ _ (by linarith)
  -- a power of `n` as a quarter
  have hquart : ∀ q : ℝ, (n : ℝ) ^ (q - 1) ≤ (n : ℝ) ^ q / 604 := fun q => by
    rw [Real.rpow_sub hn0, Real.rpow_one]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hnR
  -- the data of the choice theorem
  have hdata : ChoiceData (a / 2) 1 (2 * B + 30) (fun v : V n => v) (freeE M) (betw M F W) (lawOf hp)
      (bk M F) (elB hp) (fun _ => 1) := by
    refine ⟨fun κ x => x.2, fun u v he => freeE_adj he, fun v => ?_, fun x => ?_, hYw, fun v => ?_,
      fun u v => ?_, elB_dep hp, elB_nonneg h hp, elB_mean h hp, fun v ω => ?_, fun x ω => ?_,
      fun κ ω => ?_, fun κ => ?_, fun u v hne => ?_, fun _ _ => rfl, fun u v hne => absurd rfl hne⟩
    · exact le_trans (by exact_mod_cast deg_freeE_le M v) hnC
    · rw [filter_eq' univ x, if_pos (mem_univ x), card_singleton, Nat.cast_one]
      exact Real.one_le_rpow hnR1 (by linarith)
    · have h1 := betw_low h v
      have h2 : ε ≤ wdeg W v := by
        have h3 := h.maximal.1.2 v
        have h4 := h.degH v
        rw [h.dem]
        rcases Nat.eq_zero_or_pos (deg F v) with h5 | h5
        · have : (1 : ℝ) ≤ ForestPieces.rr (M ∪ F) v := by
            exact_mod_cast (by unfold ForestPieces.rr; omega : 1 ≤ ForestPieces.rr (M ∪ F) v)
          rw [h5]; push_cast; linarith [h.eps1]
        · have h6 : (1 : ℝ) ≤ deg F v := by exact_mod_cast h5
          have h7 : (0 : ℝ) ≤ ForestPieces.rr (M ∪ F) v := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left h6 h.eps0.le
          linarith
      rw [Real.rpow_neg_one]
      linarith [hN.low]
    · have h1 := betw_low h u
      have h2 := betw_low h v
      have h3 : 0 ≤ wdeg (betw M F W) u * wdeg (betw M F W) v :=
        (mul_pos (betw_pos h u) (betw_pos h v)).le
      calc betw M F W s(u, v) ≤ η * (wdeg W u * wdeg W v) := (betw_le h _).trans (h.quot u v)
        _ ≤ η * ((2 * wdeg (betw M F W) u) * (2 * wdeg (betw M F W) v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (h.pos v).le
              (by linarith [betw_pos h u])) h.eta0
        _ = 4 * η * (wdeg (betw M F W) u * wdeg (betw M F W) v) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ h3
            have := hN.quot
            have := h.eta0
            linarith
    · rw [dem_eq h hp]
      refine (dem_nat h hp ω v).imp id fun h1 => le_trans ?_ h1
      exact Real.rpow_le_one_of_one_le_of_nonpos hnR1 (by norm_num)
    · rw [filter_eq' univ x, if_pos (mem_univ x), sum_singleton, dem_eq h hp]
      linarith [hD2 ω x]
    · have h1 := dem_block h hp ω κ
      have h2 : univ.filter (fun v => bk M F v = κ) = Bl M F κ := by
        ext v; rw [mem_Bl, mem_filter]; simp
      refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) (h1.trans hN.dem)
      rw [← h2]
    · have h1 := card_block h κ
      have h2 : ((univ.filter fun v => bk M F v = κ).card : ℝ) = (Bl M F κ).card := by
        congr 2
      refine le_trans ?_ hnC
      have h3 : ((Bl M F κ).card : ℝ) ≤ n := le_of_mul_le_mul_right (h1.trans hN.block) h.eps0
      refine le_trans (le_of_eq ?_) h3
      rw [← h2]
    · have h1 : bk M F u ≠ bk M F v := fun h' => hne (by rw [betw_mk, if_pos h'])
      exact ⟨(elB_indep h hp h1).symm, le_rfl⟩
  -- the scale of the vertical free edges
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℝ, (∀ s, o = some s → m = freeDir M s) ∧
      (o ≠ none → (2 : ℝ) ^ (freeExp * n) ≤ m) := by
    cases o with
    | none => exact ⟨0, fun s hs => by simp at hs, fun h' => absurd rfl h'⟩
    | some s => exact ⟨freeDir M s, fun s' hs => by rw [Option.some.inj hs], fun _ => ho.1⟩
  have hnoT : TestFamily (2 * B + 30) n (lawOf hp) (fun (t : Empty) _ => t.elim) := by
    refine ⟨fun t => t.elim, fun _ => True, fun _ => 0, fun t => t.elim, fun t => t.elim, fun i => ?_, ?_,
      fun t => t.elim⟩
    · simp; positivity
    · simp; positivity
  -- the marks give the gap and the crossing mass
  have hgap : ∀ ω : (lawOf hp).Outcome, (∀ v, wdeg (Zpr hp ω) v ≤ 2 * (wdeg (betw M F W) v * elB hp v ω)) →
      (∀ j, HasGap (restrictTo (Zpr hp ω) (region o j)) ((n : ℝ) ^ (-(2 * B + 12)))) ∧
      ∀ e ∈ freeE M, (∀ v ∈ e, v ∈ marked M F) → (n : ℝ) ^ (-(B + 2)) ≤ Zpr hp ω e := by
    intro ω hω
    have hlow : ∀ u v, s(u, v) ∈ freeE M → deg (Pst M F (stt ω)) u ≤ 1 → v ∈ marked M F →
        (n : ℝ) ^ (-(B + 2)) ≤ Zpr hp ω s(u, v) := fun u v he hu hv => by
      have h1 := Zpr_low h hp ω (marked_sep hM.1 hv he) hu (marked_act h hp ω hv)
      have h2 := hF.floor _ he
      have h3 := hquart (-(B + 1))
      have h4 := hquart (-B)
      rw [show -(B + 1) - 1 = -(B + 2) by ring] at h3
      rw [show -B - 1 = -(B + 1) by ring] at h4
      have h5 : 0 < (n : ℝ) ^ (-B) := Real.rpow_pos_of_pos hn0 _
      linarith
    refine ⟨fun j => ?_, fun e he hU => ?_⟩
    · have h1 := gap_of_marks (C₀ := B + 2) (by omega) hM.1.2 hc hMk (by linarith) hN.marks (Zpr_weight h hp ω)
        (act := univ.filter fun v => deg (Pst M F (stt ω)) v ≤ 1)
        (fun u v hne => mem_filter.2 ⟨mem_univ _, Zpr_act h hp ω hne⟩)
        (fun v hv => mem_filter.2 ⟨mem_univ _, marked_act h hp ω hv⟩)
        (fun u v he hu hv => hlow u v he (mem_filter.1 hu).2 hv)
        (fun v => by
          refine (hω v).trans ?_
          rw [dem_eq h hp]; linarith [hD2 ω v]) j
      refine h1.mono ?_ (isWeight_restrictTo (Zpr_weight h hp ω) _).wdeg_nonneg
      have h3 := hquart (-(2 * (B + 2) + 7))
      rw [show -(2 * (B + 2) + 7) - 1 = -(2 * B + 12) by ring] at h3
      have h5 : 0 < (n : ℝ) ^ (-(2 * (B + 2) + 7)) := Real.rpow_pos_of_pos hn0 _
      linarith
    · induction e using Sym2.ind with
      | h u v =>
        exact hlow u v he (marked_act h hp ω (hU u (Sym2.mem_mk_left _ _))) (hU v (Sym2.mem_mk_right _ _))
  -- vertical free edges
  have hvert : ∀ s, ((freeE M).filter fun e => ∃ u v : V n, e = s(u, v) ∧ u s ≠ v s).card ≤ freeDir M s :=
    fun s => by
      unfold freeDir Wcount
      refine card_le_card fun e he => ?_
      obtain ⟨h1, u, v, rfl, h2⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨mem_univ _, mem_freeE.1 h1, u, by rw [dir_of_cross h1 h2]⟩
  obtain ⟨ω, Z, -, hZ2, hZw, hZd, hZe⟩ := hT o m (V n) inferInstance inferInstance (fun v => v) (freeE M)
    (betw M F W) (lawOf hp) (bk M F) (elB hp) (fun _ => 1) Empty inferInstance (fun (t : Empty) _ => t.elim)
    hdata hm2 (dem_bal h hp hn1) hnoT (fun ω _ hω => by
      obtain ⟨h1, h2⟩ := hgap ω hω
      refine ⟨fun j => ?_, fun s hs => ?_⟩
      · have h3 : (univ.filter fun v : V n => v ∈ region o j) = region o j := by ext v; simp
        rw [h3]; exact h1 j
      · rw [hm1 s hs]
        set T := (freeVert M o).filter fun e => ∀ v ∈ e, v ∈ marked M F with hTdef
        have h3 : c * freeDir M s * (n : ℝ) ^ (-(1 / 5) : ℝ) ≤ T.card := hMk.two_free s hs
        have hTsub : T ⊆ (freeE M).filter fun e => ∃ u v : V n, e = s(u, v) ∧ u s ≠ v s := fun e he => by
          obtain ⟨h4, -⟩ := mem_filter.1 he
          obtain ⟨h5, s', hs', x, rfl⟩ := mem_filter.1 h4
          rw [hs] at hs'; obtain rfl := Option.some.inj hs'
          refine mem_filter.2 ⟨h5, x, fl s x, rfl, ?_⟩
          rw [fl_same]; cases x s <;> simp
        have h4 : (0 : ℝ) ≤ freeDir M s := Nat.cast_nonneg _
        have h5 : 0 < (n : ℝ) ^ (-(B + 2)) := Real.rpow_pos_of_pos hn0 _
        calc (freeDir M s : ℝ) * (n : ℝ) ^ (-(2 * B + 30)) ≤
              freeDir M s * ((n : ℝ) ^ (-(B + 2)) * (n : ℝ) ^ (-(B + 2))) := by
              refine mul_le_mul_of_nonneg_left ?_ h4
              rw [← Real.rpow_add hn0]; exact hle _ _ (by linarith)
          _ = freeDir M s * (n : ℝ) ^ (-(B + 2)) * (n : ℝ) ^ (-(B + 2)) := by ring
          _ ≤ freeDir M s * (c * (n : ℝ) ^ (-(1 / 5) : ℝ)) * (n : ℝ) ^ (-(B + 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN.marks h4) h5.le
          _ = c * freeDir M s * (n : ℝ) ^ (-(1 / 5) : ℝ) * (n : ℝ) ^ (-(B + 2)) := by ring
          _ ≤ T.card * (n : ℝ) ^ (-(B + 2)) := mul_le_mul_of_nonneg_right h3 h5.le
          _ = T.card • (n : ℝ) ^ (-(B + 2)) := (nsmul_eq_mul _ _).symm
          _ ≤ ∑ e ∈ T, Zpr hp ω e := card_nsmul_le_sum _ _ _ fun e he =>
              h2 e (mem_filter.1 (mem_filter.1 he).1).1 (mem_filter.1 he).2
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hTsub fun e _ _ => (Zpr_weight h hp ω).nonneg e)
    (fun s hs => by
      have h4 : (0 : ℝ) ≤ freeDir M s := Nat.cast_nonneg _
      have h5 : (freeDir M s : ℝ) ≤ freeDir M s * (n : ℝ) ^ (2 * B + 30) :=
        le_mul_of_one_le_right h4 (hnR1.trans hnC)
      rw [hm1 s hs]
      refine ⟨le_trans (by exact_mod_cast hvert s) h5,
        (univ.filter fun v : V n => v s = false ∧ s(v, fl s v) ∈ freeE M).image (bk M F), ?_, ?_⟩
      · refine le_trans ?_ h5
        have h6 : (univ.filter fun v : V n => v s = false ∧ s(v, fl s v) ∈ freeE M).card ≤ freeDir M s := by
          unfold freeDir Wcount
          refine card_le_card_of_injOn (fun v => s(v, fl s v)) (fun v hv => ?_) fun v hv w hw hvw => ?_
          · have h7 := (mem_filter.1 (mem_coe.1 hv)).2.2
            exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_freeE.1 h7, v, rfl⟩)
          · have h7 := (mem_filter.1 (mem_coe.1 hv)).2.1
            have h8 := (mem_filter.1 (mem_coe.1 hw)).2.1
            rcases Sym2.eq_iff.1 hvw with ⟨h9, -⟩ | ⟨h9, -⟩
            · exact h9
            · rw [h9, fl_same, h8] at h7; simp at h7
        exact_mod_cast card_image_le.trans h6
      · intro ω η' he
        refine region_dep h hp s ω η' fun κ ⟨v, h6, h7, h8⟩ => he κ ?_
        exact mem_coe.2 (mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, h6, h7⟩, h8⟩))
  -- the conclusion
  have hZ0 := (Zpr_weight h hp ω).nonneg
  have hZe' : ∀ e, |Z e - Zpr hp ω e| ≤ 1 / 2 * Zpr hp ω e := fun e =>
    (hZe e).trans (mul_le_mul_of_nonneg_right hN.err (hZ0 e))
  have hdegZ : ∀ v, wdeg Z v = 2 - deg (Pst M F (stt ω)) v := fun v => by rw [hZd, dem_eq h hp]
  refine ⟨Pst M F (stt ω), Z, M_sub_Pst h (hx ω), Pst_sub h, Pst_forest h (hx ω),
    fun u v hr => Pst_block h (hx ω) hr, hZw, fun u v hr => ?_, hdegZ, fun u v => ?_,
    fun u v he hr hu hv => ?_, fun v hv e he hve => Pst_intact h (hx ω) hv he hve⟩
  · have h1 := hZe' s(u, v)
    rw [Zpr_mk, betw_mk, if_pos (bk_eq.2 hr), zero_mul, mul_zero, sub_zero] at h1
    exact abs_nonpos_iff.1 h1
  · rw [hdegZ, hdegZ]
    have h1 := (abs_le.1 (hZe' s(u, v))).2
    have h2 := Zpr_high h hp ω u v
    have h3 : 0 ≤ ((2 : ℝ) - deg (Pst M F (stt ω)) u) * (2 - deg (Pst M F (stt ω)) v) := by
      rw [← hdegZ, ← hdegZ]; exact mul_nonneg (hZw.wdeg_nonneg u) (hZw.wdeg_nonneg v)
    calc Z s(u, v) ≤ 6 * η * ((2 - deg (Pst M F (stt ω)) u) * (2 - deg (Pst M F (stt ω)) v)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hN.quot h3
  · have h1 := (abs_le.1 (hZe' s(u, v))).1
    have h2 := Zpr_low h hp ω hr hu hv
    have h3 := hF.floor _ he
    have h4 := hquart (-B)
    rw [show -B - 1 = -(B + 1) by ring] at h4
    have h5 : 0 < (n : ℝ) ^ (-B) := Real.rpow_pos_of_pos hn0 _
    linarith

end Combined.Proofs.Pl

namespace Combined

open Finset SimpleGraph RuskeySavage Proofs Proofs.Pl

/-- **The block law lemma and the proposition on paths and their ends**: the hypothesis `StepPlaces` of the main
proof. -/
theorem stepPlaces : StepPlaces := by
  classical
  intro c a B hc ha _ hB
  obtain ⟨K₁, n₁, hK, h₁⟩ := toolChoice (a / 2) 1 (2 * B + 12) (2 * B + 30) (by linarith) one_pos
    (by linarith) (by linarith)
  obtain ⟨n₂, h₂⟩ := Filter.eventually_atTop.1 (eventually_plNum (K₁ := K₁) hc ha hB hK)
  refine ⟨max n₁ n₂, fun n hn M o F Y K hM ho hF hlen hMk => ?_⟩
  exact places_core (h₂ n ((le_max_right _ _).trans hn)) hc ha hB hM ho hF
    (fun u => by convert hlen u) hMk fun o m α _ _ pos E Y Pr ix el cc τ _ bad g1 g2 g3 g4 g5 g6 => by
      obtain ⟨ω, W, q1, q2, q3, q4, q5⟩ := h₁ n ((le_max_left _ _).trans hn) o m α _ _ pos E Y Pr ix el cc τ _
        bad g1 g2 g3 g4 g5 g6
      exact ⟨ω, W, q1, q2, q3, q4, q5⟩

end Combined
