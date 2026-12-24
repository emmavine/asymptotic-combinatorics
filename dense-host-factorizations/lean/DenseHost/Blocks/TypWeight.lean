module

public import DenseHost.Blocks.TypBound

@[expose] public section

/-!
# `StepTyp`, part 2: reduction to a concentration statement for the weights `gaussW` of the complete graph
-/

namespace DenseHost.Blocks

open Finset Equiv Matrix OneFactorizations OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.ClusterExpansion
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

/-- Relabelling the points. -/
lemma mh_relabel {M N : ℕ} (W : Fin M → Fin M → ℂ) (hW : ∀ a b, W a b = W b a) (e : Fin N → Fin M)
    (he : Function.Injective e) (S : Finset (Fin N)) :
    mh W (S.image e) = mh (fun a b => W (e a) (e b)) S := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · rw [image_empty, mh_empty, mh_empty]
    rw [mh_rec W hW (mem_image_of_mem e hc), mh_rec _ (fun a b => hW _ _) hc, ← image_erase he,
      sum_image he.injOn]
    refine sum_congr rfl fun d _ => ?_
    have h : S.image e \ {e c, e d} = (S \ {c, d}).image e := by
      rw [image_sdiff _ _ he, image_insert, image_singleton]
    rw [h, ih _ ((ssubset_iff_of_subset sdiff_subset).2 ⟨c, hc, by simp⟩)]

/-- A weight which vanishes between different colours: the sum over matchings factorizes. -/
lemma mh_split {M : ℕ} {κ : Type} (W : Fin M → Fin M → ℂ) (hW : ∀ a b, W a b = W b a) (col : Fin M → κ)
    (h0 : ∀ a b, col a ≠ col b → W a b = 0) (C : Finset κ) (U : Finset (Fin M)) (hU : ∀ a ∈ U, col a ∈ C) :
    mh W U = ∏ c ∈ C, mh W (U.filter fun a => col a = c) := by
  induction C using Finset.induction_on generalizing U with
  | empty =>
    have : U = ∅ := eq_empty_of_forall_notMem fun a ha => by simpa using hU a ha
    rw [this, mh_empty, prod_empty]
  | insert c C hc ih =>
    set T : Finset (Fin M) := univ.filter fun a => col a = c with hT
    have h1 : haf W (ind U) = haf W (rst T (ind U)) * haf W (rst Tᶜ (ind U)) :=
      haf_factor W hW T (fun a b hab => h0 a b fun e => hab (by simp [hT, e])) _
    have e1 : rst T (ind U) = ind (U.filter fun a => col a = c) := by
      funext a
      simp only [rst, ind, hT, mem_filter, mem_univ, true_and]
      by_cases h : col a = c <;> simp [h]
    have e2 : rst Tᶜ (ind U) = ind (U.filter fun a => col a ≠ c) := by
      funext a
      simp only [rst, ind, hT, mem_compl, mem_filter, mem_univ, true_and]
      by_cases h : col a = c <;> simp [h]
    rw [e1, e2, haf_ind W hW, haf_ind W hW, haf_ind W hW] at h1
    rw [h1, prod_insert hc, ih (U.filter fun a => col a ≠ c) fun a ha => ?_]
    · congr 1
      refine prod_congr rfl fun c' hc' => ?_
      congr 1
      rw [filter_filter]
      refine filter_congr fun a _ => ⟨fun h => h.2, fun h => ⟨fun e => hc ?_, h⟩⟩
      rwa [← e, h]
    · rw [mem_filter] at ha
      exact (mem_insert.1 (hU a ha.1)).resolve_left ha.2

/-- The perfect matchings of the graph of potential links as matchings of `Fin (N k)`. -/
lemma card_pms_lab {N k : ℕ} {κ : Type} (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) :
    ((pms G lab).card : ℂ) = mh (fun a b : Fin (N * k) =>
      if LK G lab (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) then 1 else 0) univ := by
  set Q : Fin (N * k) → Fin (N * k) → Prop := fun a b =>
    LK G lab (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) with hQ
  have Qsym : ∀ a b, Q a b → Q b a := fun a b h => ⟨h.1.symm, h.2.symm⟩
  have h : (pms G lab).card = ((mOn (univ : Finset (Fin (N * k)))).filter fun σ => ∀ a, Q a (σ a)).card := by
    refine card_equiv (permCongr finProdFinEquiv) fun ω => ?_
    have ap : ∀ a, permCongr finProdFinEquiv ω a =
        finProdFinEquiv (ω (finProdFinEquiv.symm a)) := fun a => rfl
    have st : ∀ a, Q a (permCongr finProdFinEquiv ω a) ↔
        LK G lab (finProdFinEquiv.symm a) (ω (finProdFinEquiv.symm a)) := fun a => by
      simp only [hQ, ap, symm_apply_apply]
    simp only [pms, mem_filter, mem_univ, true_and, mem_mOn, iff_true, st]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun a => ?_, fun a ha => ?_⟩, fun a => h2 _⟩
      · rw [ap, ap, symm_apply_apply, h1, apply_symm_apply]
      · have h3 := (h2 (finProdFinEquiv.symm a)).2
        rw [ap] at ha
        rw [← finProdFinEquiv.eq_symm_apply] at ha
        rw [ha] at h3
        exact G.irrefl h3
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨fun a => ?_, fun a => ?_⟩
      · have := h1 (finProdFinEquiv a)
        rw [ap, ap, symm_apply_apply, symm_apply_apply] at this
        exact finProdFinEquiv.injective this
      · have := h2 (finProdFinEquiv a)
        rwa [symm_apply_apply] at this
  rw [h, mh, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have h1 : (∀ a, Q a (σ a)) ↔ ∀ v ∈ (univ : Finset (Fin (N * k))).filter (fun v => v < σ v), Q v (σ v) := by
    refine ⟨fun h v _ => h v, fun h a => ?_⟩
    have ha : σ a ≠ a := ((mem_mOn.1 hσ).2 a).2 (mem_univ a)
    rcases lt_or_gt_of_ne ha with hlt | hlt
    · have := h (σ a) (mem_filter.2 ⟨mem_univ _, by rwa [(mem_mOn.1 hσ).1]⟩)
      rw [(mem_mOn.1 hσ).1] at this
      exact Qsym _ _ this
    · exact h a (mem_filter.2 ⟨mem_univ _, hlt⟩)
  rw [prod_boole]
  simp only [h1]
  split_ifs <;> simp

/-- The bound for one labelling of the case `S_k`. -/
lemma pms_labP_le {N k n g : ℕ} {β : ℝ} (G : SimpleGraph (Fin N)) (hNn : N = 2 * n) (hN : 0 < N) (hg : 0 < g)
    (hβ : 0 < β) (hnorm : opNorm (centred G g) ≤ β) (σ : Fin N → Perm (Fin k)) :
    ((pms G (labP σ)).card : ℝ) ≤
      gaussW σ * ((g : ℝ) / N) ^ (n * k) * Real.exp (6 * N * Real.sqrt β) ^ (k * k) := by
  set p : ℝ := (g : ℝ) / N with hp
  have p0 : 0 < p := div_pos (by exact_mod_cast hg) (by exact_mod_cast hN)
  set E : ℝ := Real.exp (6 * N * Real.sqrt β) with hE
  have E0 : 0 < E := Real.exp_pos _
  set W : Fin (N * k) → Fin (N * k) → ℂ := fun a b =>
    if LK G (labP σ) (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) then 1 else 0 with hW
  have Wsym : ∀ a b, W a b = W b a := fun a b => by
    have : LK G (labP σ) (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) ↔
        LK G (labP σ) (finProdFinEquiv.symm b) (finProdFinEquiv.symm a) :=
      ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
    simp only [hW, this]
  set col : Fin (N * k) → Fin k × Fin k := fun a => labP σ (finProdFinEquiv.symm a) with hcol
  have hsplit := mh_split W Wsym col (fun a b h => by
    simp only [hW]; rw [if_neg]; exact fun h' => h h'.1) univ univ (fun _ _ => mem_univ _)
  -- the matchings of one cell
  have hcell : ∀ c : Fin k × Fin k, mh W (univ.filter fun a => col a = c) =
      mh (fun u v => if G.Adj u v then (1 : ℂ) else 0) (cell σ c.1 c.2) := by
    intro c
    set e : Fin N → Fin (N * k) := fun v => finProdFinEquiv (v, c.1) with he
    have einj : Function.Injective e := fun u v h => (Prod.ext_iff.1 (finProdFinEquiv.injective h)).1
    have himg : (univ.filter fun a => col a = c) = (cell σ c.1 c.2).image e := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_image, cell, hcol, labP, he]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        dsimp only at h1 h2
        refine ⟨(finProdFinEquiv.symm a).1, by rw [← h1]; exact h2, ?_⟩
        rw [← h1, Prod.mk.eta, apply_symm_apply]
      · rintro ⟨v, hv, rfl⟩
        rw [symm_apply_apply]
        exact Prod.ext rfl hv
    rw [himg, mh_relabel W Wsym e einj]
    unfold mh
    refine sum_congr rfl fun τ hτ => prod_congr rfl fun v hv => ?_
    have hv' : v ∈ cell σ c.1 c.2 := (mem_filter.1 hv).1
    have hτv := mOn_apply_mem hτ hv'
    have h1 : σ v c.1 = c.2 := (mem_filter.1 hv').2
    have h2 : σ (τ v) c.1 = c.2 := (mem_filter.1 hτv).2
    have : LK G (labP σ) (finProdFinEquiv.symm (e v)) (finProdFinEquiv.symm (e (τ v))) ↔ G.Adj v (τ v) := by
      simp only [he, symm_apply_apply, LK, labP, h1, h2, true_and]
    exact if_congr this rfl rfl
  have hsum : ∑ c : Fin k × Fin k, (cell σ c.1 c.2).card = N * k := by
    have h1 : ∀ i : Fin k, ∑ j, (cell σ i j).card = N := fun i => by
      have := card_eq_sum_card_fiberwise (f := fun v => σ v i) (s := univ) (t := univ) fun _ _ => mem_univ _
      rw [card_univ, Fintype.card_fin] at this
      exact this.symm
    rw [Fintype.sum_prod_type]
    simp only [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hmain : ((pms G (labP σ)).card : ℝ) =
      ∏ c : Fin k × Fin k, ‖mh (fun u v => if G.Adj u v then (1 : ℂ) else 0) (cell σ c.1 c.2)‖ := by
    have h := card_pms_lab G (labP σ)
    rw [← hW, hsplit] at h
    have h2 : ((pms G (labP σ)).card : ℂ) =
        ∏ c : Fin k × Fin k, mh (fun u v => if G.Adj u v then (1 : ℂ) else 0) (cell σ c.1 c.2) := by
      rw [h]; exact prod_congr (by congr) fun c _ => by convert hcell c
    rw [← norm_prod, ← h2, Complex.norm_natCast]
  have eW : gaussW σ = ∏ c : Fin k × Fin k,
      (if Even (cell σ c.1 c.2).card then (((cell σ c.1 c.2).card - 1).doubleFactorial : ℝ) else 0) := by
    rw [gaussW, Fintype.prod_prod_type]
  by_cases hev : ∀ c : Fin k × Fin k, Even (cell σ c.1 c.2).card
  swap
  · push Not at hev
    obtain ⟨c, hc⟩ := hev
    have h0 : mh (fun u v => if G.Adj u v then (1 : ℂ) else 0) (cell σ c.1 c.2) = 0 := by
      have : mOn (cell σ c.1 c.2) = ∅ := by rw [← card_eq_zero, card_mOn, if_neg (Nat.not_even_iff_odd.2 hc)]
      rw [mh, this, sum_empty]
    rw [hmain, prod_eq_zero (mem_univ c) (by rw [h0, norm_zero])]
    have : 0 ≤ gaussW σ := by
      rw [eW]; exact prod_nonneg fun c _ => by split_ifs <;> positivity
    positivity
  have hhalf : ∑ c : Fin k × Fin k, (cell σ c.1 c.2).card / 2 = n * k := by
    have h1 : 2 * ∑ c : Fin k × Fin k, (cell σ c.1 c.2).card / 2 = N * k := by
      rw [mul_sum, ← hsum]
      exact sum_congr rfl fun c _ => Nat.two_mul_div_two_of_even (hev c)
    have h2 : N * k = 2 * (n * k) := by rw [← mul_assoc, ← hNn]
    omega
  rw [hmain, eW]
  have h1 : ∀ c ∈ (univ : Finset (Fin k × Fin k)),
      ‖mh (fun u v => if G.Adj u v then (1 : ℂ) else 0) (cell σ c.1 c.2)‖ ≤
        (if Even (cell σ c.1 c.2).card then (((cell σ c.1 c.2).card - 1).doubleFactorial : ℝ) else 0) *
          p ^ ((cell σ c.1 c.2).card / 2) * E := by
    intro c _
    rw [if_pos (hev c)]
    exact pm_le G hN hg hβ hnorm _
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) h1).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, hhalf, prod_const, card_univ,
    Fintype.card_prod, Fintype.card_fin]

/-- What is left of `StepTyp`: a statement about the complete graph weights only (the host enters through
`TypState`). -/
def TypK : Prop := Unif fun _ δ ε n g G k => 3 ≤ k →
  ∑ σ ∈ (univ : Finset (Fin (2 * n) → Perm (Fin k))).filter (fun σ => ¬ TypState δ n g G ε σ), gaussW σ ≤
    ε * Real.exp (-((k : ℝ) ^ 2 / (4 * pp n g))) /
      Real.exp (6 * (2 * n : ℕ) * Real.sqrt (((2 * n : ℕ) : ℝ) ^ (-δ))) ^ (k * k) * Ik (2 * n) k

theorem stepTyp_of_typK (h : TypK) : StepTyp := by
  intro c₀ hc δ hδ hδ1 ε hε
  obtain ⟨n₀, hn₀⟩ := h c₀ hc δ hδ hδ1 ε hε
  refine ⟨max n₀ 1, fun n hn g G hG k hk hkT hk3 => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have N0 : 0 < 2 * n := by omega
  have NR : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast N0
  have g0 : 0 < g := by
    have : (0 : ℝ) < g := lt_of_lt_of_le (mul_pos hc NR) hG.dense
    exact_mod_cast this
  have h1 := hn₀ n ((le_max_left _ _).trans hn) g G hG k hk hkT hk3
  set β : ℝ := ((2 * n : ℕ) : ℝ) ^ (-δ) with hβ
  set E : ℝ := Real.exp (6 * (2 * n : ℕ) * Real.sqrt β) ^ (k * k) with hE
  have E0 : 0 < E := pow_pos (Real.exp_pos _) _
  have hb : ∀ σ : Fin (2 * n) → Perm (Fin k),
      ((pms G (labP σ)).card : ℝ) ≤ gaussW σ * (pp n g ^ (n * k) * E) := fun σ => by
    have := pms_labP_le (n := n) (β := β) G rfl N0 g0 (Real.rpow_pos_of_pos NR _) hG.norm_le σ
    rw [mul_assoc] at this
    exact this
  refine (sum_le_sum fun σ _ => hb σ).trans ?_
  rw [← sum_mul]
  have p0 : 0 ≤ pp n g ^ (n * k) := pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg p0 E0.le)).trans_eq ?_
  field_simp

end

end DenseHost.Blocks
