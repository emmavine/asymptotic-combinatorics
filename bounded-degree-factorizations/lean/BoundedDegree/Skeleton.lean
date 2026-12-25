module

public import BoundedDegree.Upper

@[expose] public section

/-!
# Theorem A from four ingredients

`theoremA_of_ingredients` deduces Theorem A from the four statements of `Hypotheses.lean` (section 3 of the article).
The four statements are proved in other files; `Main.lean` puts everything together.
-/

namespace BoundedDegree

open Finset Filter Topology
open scoped Classical

noncomputable section

/-! ## Asymptotics -/

lemma tendsto_bN : Tendsto bN atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp tendsto_natCast_atTop_atTop)

lemma tendsto_tailSum {ω : ℝ} (hω : 0 < ω) : Tendsto (fun N => tailSum N ω) atTop (𝓝 0) := by
  set f : ℕ → ℝ := fun k => (k : ℝ) ^ (-(1 + ω)) with hf
  have hs : Summable f := Real.summable_nat_rpow.2 (by linarith)
  have h0 : Tendsto (fun N => ∑' k, f (k + bN N)) atTop (𝓝 0) := (tendsto_sum_nat_add f).comp tendsto_bN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun N => sum_nonneg fun k _ => hterm_nonneg _ _ _) (fun N => ?_)
  have e : tailSum N ω = ∑ k ∈ Ico (bN N) (N + 1), f k := by
    unfold tailSum hterm
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    exact and_comm
  rw [e, sum_Ico_eq_sum_range]
  simp_rw [add_comm (bN N)]
  exact Summable.sum_le_tsum _ (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    ((summable_nat_add_iff (bN N)).2 hs)

lemma tendsto_bN_div : Tendsto (fun N : ℕ => ((bN N : ℝ) + 1) / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(199 / 200 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(199 / 200 : ℝ)) + 1 / (N : ℝ)) atTop (𝓝 (0 + 0)) :=
    h1.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hb : (bN N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (Real.rpow_nonneg hN'.le _)
    have e : (N : ℝ) ^ (-(199 / 200 : ℝ)) = (N : ℝ) ^ ((1 : ℝ) / 200) / N := by
      rw [eq_div_iff hN'.ne']
      nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN']
      norm_num
    rw [e, add_div]
    gcongr

/-! ## Blocks as lists indexed by `Fin m` -/

variable {N r : ℕ}

lemma phiJ_map {m : ℕ} (d : Fin r → ℕ) (e : Fin m ↪ Fin r) (T : Finset (Fin m)) :
    phiJ N d (T.map e) = phiJ N (d ∘ e) T := by
  unfold phiJ sdeg
  rw [card_map, sum_map, prod_map]
  rfl

lemma fJ_block {d : Fin r → ℕ} {m σ : ℕ} (e : Fin m ↪ Fin r) (h : ∀ i, d (e i) = σ)
    (H : SimpleGraph (Fin N)) : fJ d (univ.map e) H = fJ (cst m σ) univ H := by
  have he : d ∘ e = cst m σ := funext h
  unfold fJ
  rw [Tn_map, phiJ_map, he]

lemma exists_emb (E : Finset (Fin r)) {k : ℕ} (h : E.card = k) : ∃ e : Fin k ↪ Fin r, univ.map e = E := by
  refine ⟨(E.equivFinOfCardEq h).symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext i
  simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact ((E.equivFinOfCardEq h).symm a).2
  · intro hi
    exact ⟨E.equivFinOfCardEq h ⟨i, hi⟩, by simp⟩

lemma exists_emb_two (E1 E2 : Finset (Fin r)) {k : ℕ} (h1 : E1.card = k) (h2 : E2.card = k)
    (hd : Disjoint E1 E2) : ∃ e : Fin (k + k) ↪ Fin r,
      (univ.map (Fin.castAddEmb k)).map e = E1 ∧ (univ.map (Fin.natAddEmb k)).map e = E2 ∧
        univ.map e = E1 ∪ E2 := by
  obtain ⟨e1, he1⟩ := exists_emb E1 h1
  obtain ⟨e2, he2⟩ := exists_emb E2 h2
  have m1 : ∀ a, e1 a ∈ E1 := fun a => he1 ▸ Finset.mem_map_of_mem _ (mem_univ _)
  have m2 : ∀ a, e2 a ∈ E2 := fun a => he2 ▸ Finset.mem_map_of_mem _ (mem_univ _)
  have hinj : Function.Injective (Sum.elim e1 e2) :=
    Function.Injective.sumElim e1.injective e2.injective
      (fun a b h => disjoint_left.1 hd (m1 a) (h ▸ m2 b))
  set e : Fin (k + k) ↪ Fin r := finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim e1 e2, hinj⟩ with he
  have c1 : (Fin.castAddEmb k).trans e = e1 := by
    ext a
    simp [he]
  have c2 : (Fin.natAddEmb k).trans e = e2 := by
    refine DFunLike.ext _ _ fun a => ?_
    change Sum.elim e1 e2 (finSumFinEquiv.symm (Fin.natAdd k a)) = e2 a
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  have u1 : (univ.map (Fin.castAddEmb k)).map e = E1 := by rw [Finset.map_map, c1, he1]
  have u2 : (univ.map (Fin.natAddEmb k)).map e = E2 := by rw [Finset.map_map, c2, he2]
  refine ⟨e, u1, u2, ?_⟩
  have hu : (univ : Finset (Fin (k + k)))
      = univ.map (Fin.castAddEmb k) ∪ univ.map (Fin.natAddEmb k) := by
    ext x
    simp only [mem_univ, mem_union, Finset.mem_map, true_and, true_iff]
    induction x using Fin.addCases with
    | left a => exact Or.inl ⟨a, rfl⟩
    | right a => exact Or.inr ⟨a, rfl⟩
  rw [hu, map_union, u1, u2]

/-! ## The theorem -/

set_option maxHeartbeats 1000000 in
/-- **Theorem A, conditional on the four ingredients of the article.** -/
theorem theoremA_of_ingredients (hreg : RegularCount) (hsmall : SmallLists) (hblock : BlockEstimate)
    (hloc : LocalEstimate) : TheoremA := by
  intro Δ ε hε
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
  obtain ⟨N2, h2⟩ := hreg η hηpos
  obtain ⟨N3, h3⟩ := hsmall Δ η hηpos
  obtain ⟨N4, h4⟩ := hblock Δ η hηpos
  have hω : 0 < ω := he.trans heω
  have ev : ∀ᶠ N : ℕ in atTop,
      (N1 ≤ N ∧ N2 ≤ N ∧ N3 ≤ N ∧ N4 ≤ N ∧ 2 ≤ N) ∧
      (C * tailSum N ω ≤ η ∧ tailSum N e ≤ η) ∧
      C * (bN N : ℝ) ^ (-(1 + ω)) ≤ 1 / 2 ∧
      (Δ ≤ bN N ∧ 1 ≤ bN N) ∧
      (((bN N : ℝ) + 1) / N ≤ 1 / (6 * (Δ : ℝ) ^ 2 + 6) ∧ ((bN N : ℝ) + 1) / N ≤ η) := by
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
    have a5 : ∀ᶠ N : ℕ in atTop, ((bN N : ℝ) + 1) / N ≤ 1 / (6 * (Δ : ℝ) ^ 2 + 6) :=
      tendsto_bN_div.eventually (ge_mem_nhds (by positivity))
    have a6 : ∀ᶠ N : ℕ in atTop, ((bN N : ℝ) + 1) / N ≤ η := tendsto_bN_div.eventually (ge_mem_nhds hηpos)
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, eventually_ge_atTop N3,
      eventually_ge_atTop N4, eventually_ge_atTop 2, a1, a2, a3, a4, a5, a6]
      with N b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6
    exact ⟨⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, c3, c4, ⟨c5, c6⟩⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨N₀, fun N hN r d hd hle => ?_⟩
  obtain ⟨⟨hN1, hN2, hN3, hN4, hN22⟩, ⟨htω, hte⟩, hsmall2, ⟨hΔb, hb1⟩, ⟨hdiv1, hdiv2⟩⟩ := hN₀ N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set b := bN N with hbdef
  -- `Δ ≥ 1`
  have hΔ : 1 ≤ Δ := by
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        have := hd.sum
        simp at this
        omega
      · exact h
    exact le_trans (hd.pos ⟨0, hr⟩) (hle _)
  -- inequalities on `b`
  have hbig : 3 * (b + 1) * (Δ ^ 2 + 1) * 2 ≤ N := by
    have h := hdiv1
    rw [div_le_div_iff₀ hNR (by positivity), one_mul] at h
    have h' : ((3 * (b + 1) * (Δ ^ 2 + 1) * 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h'
  have hbig2 : 3 * b * Δ ^ 2 ≤ N - 1 ∧ 4 * b + 2 ≤ N := by
    have e1 : 3 * (b + 1) * (Δ ^ 2 + 1) * 2 = 6 * b * Δ ^ 2 + 6 * b + 6 * Δ ^ 2 + 6 := by ring
    have e2 : 6 * b * Δ ^ 2 = 2 * (3 * b * Δ ^ 2) := by ring
    constructor <;> omega
  -- the degree of the blocks
  have hsig : ∃ σ ∈ Icc 1 Δ, N - 1 ≤ Δ * (σ * (univ.filter fun i => d i = σ).card) := by
    by_contra hcon
    push Not at hcon
    have hsum : N - 1 = ∑ σ ∈ Icc 1 Δ, σ * (univ.filter fun i => d i = σ).card := by
      rw [← hd.sum, ← sum_fiberwise_of_maps_to (t := Icc 1 Δ) (g := d)
        (fun i _ => mem_Icc.2 ⟨hd.pos i, hle i⟩) d]
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_congr rfl fun i hi => (mem_filter.1 hi).2, sum_const, smul_eq_mul, mul_comm]
    have h : ∑ σ ∈ Icc 1 Δ, Δ * (σ * (univ.filter fun i => d i = σ).card)
        < ∑ _σ ∈ Icc 1 Δ, (N - 1) :=
      sum_lt_sum_of_nonempty ⟨1, mem_Icc.2 ⟨le_rfl, hΔ⟩⟩ hcon
    rw [← mul_sum, ← hsum, sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at h
    exact lt_irrefl _ h
  obtain ⟨σ, hσ, hcount⟩ := hsig
  rw [mem_Icc] at hσ
  set S := univ.filter fun i => d i = σ with hSdef
  have hS : ∀ i ∈ S, d i = σ := fun i hi => (mem_filter.1 hi).2
  set k := (b + σ - 1) / σ with hkdef
  have hσpos : 0 < σ := hσ.1
  have hkσ1 : b ≤ k * σ := by
    have h1 := Nat.div_add_mod (b + σ - 1) σ
    have h2 := Nat.mod_lt (b + σ - 1) hσpos
    rw [← hkdef, mul_comm] at h1
    omega
  have hkσ2 : k * σ ≤ b + σ - 1 := Nat.div_mul_le_self _ _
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
  set β := k * σ with hβdef
  have hβb : β ≤ 2 * b := by omega
  have h3k : 3 * k ≤ S.card := by
    have h1 : N - 1 ≤ Δ ^ 2 * S.card := by
      refine hcount.trans ?_
      rw [pow_two, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hσ.2)
    have h2 : Δ ^ 2 * (3 * b) ≤ Δ ^ 2 * S.card := by
      refine le_trans ?_ h1
      rw [mul_comm]; exact hbig2.1
    have h3 := Nat.le_of_mul_le_mul_left h2 (pow_pos hΔ 2)
    omega
  have hβev : Even (N * σ) := by
    obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
    rw [← hS i hi]; exact hd.even i
  have hsdegS : ∀ E : Finset (Fin r), E ⊆ S → E.card = k → sdeg d E = β := by
    intro E h1 h2
    rw [sdeg, sum_congr rfl fun i hi => hS i (h1 hi), sum_const, h2, smul_eq_mul]
  have hβev' : Even (N * β) := by
    have : N * β = (N * σ) * k := by rw [hβdef]; ring
    rw [this]; exact hβev.mul_right _
  have h2β : 2 * β ≤ N - 2 := by omega
  -- regular graphs
  have hregabs : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) →
      (1 - η) * Bf N (N - 1) s ≤ ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) ∧
        ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) ≤ (1 + η) * Bf N (N - 1) s := by
    intro s s1 s2 s3
    have h := abs_le.1 (h2 N hN2 s s1 s2 s3)
    have hB := Bf_pos N (N - 1) s
    constructor
    · have h1 : 1 - η ≤ ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) s := by
        linarith [h.1]
      exact (le_div_iff₀ hB).1 h1
    · have h1 : ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) s ≤ 1 + η := by
        linarith [h.2]
      exact (div_le_iff₀ hB).1 h1
  -- the blocks
  have hblk : ∀ E : Finset (Fin r), E ⊆ S → E.card = k →
      avg (regs N β) (fun H => |fJ d E H - 1|) ≤ η ∧ avg (regs N β) (fun H => fJ d E H ^ 2) ≤ 1 + η := by
    intro E h1 h2
    obtain ⟨em, hem⟩ := exists_emb E h2
    have hdσ : ∀ a, d (em a) = σ := fun a => hS _ (h1 (hem ▸ Finset.mem_map_of_mem _ (mem_univ _)))
    have h := (h4 N hN4 k σ hσ.1 hσ.2 hβev (by omega) (by omega)).1
    have e : ∀ H : SimpleGraph (Fin N), fJ d E H = fJ (cst k σ) univ H := fun H => by
      rw [← hem]; exact fJ_block em hdσ H
    simp only [e]
    exact h
  have htwoblk : ∀ E1 E2 : Finset (Fin r), E1 ⊆ S → E1.card = k → E2 ⊆ S → E2.card = k → Disjoint E1 E2 →
      ((lists N d (E1 ∪ E2)).card : ℝ)
          ≤ (1 + η) * (Bf N (N - 1) (sdeg d (E1 ∪ E2)) * phiJ N d (E1 ∪ E2)) ∧
        avg (lists N d (E1 ∪ E2)) (fun F => fJ d E1 (unionG E1 F) * fJ d E2 (unionG E2 F)) ≤ 1 + η := by
    intro E1 E2 s1 c1 s2 c2 hdis
    obtain ⟨em, u1, u2, u⟩ := exists_emb_two E1 E2 c1 c2 hdis
    have hdσ : ∀ a, d (em a) = σ := by
      intro a
      have : em a ∈ E1 ∪ E2 := u ▸ Finset.mem_map_of_mem _ (mem_univ _)
      rcases mem_union.1 this with h | h
      exacts [hS _ (s1 h), hS _ (s2 h)]
    have hcomp : d ∘ em = cst (k + k) σ := funext hdσ
    constructor
    · have hsum : (∑ _i : Fin (k + k), σ : ℕ) = (k + k) * σ := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have h := h3 N hN3 (k + k) σ (by omega) hσ.1 hσ.2 hβev (by
        have : (k + k) * σ = 2 * β := by rw [hβdef]; ring
        omega)
      have hsd : sdeg d (E1 ∪ E2) = (k + k) * σ := by
        rw [← hsum, ← u, sdeg, sum_map]; exact sum_congr rfl fun a _ => hdσ a
      have hcl : (lists N d (E1 ∪ E2)).card = (lists N (cst (k + k) σ) univ).card := by
        rw [← u, card_lists_map, hcomp]
      have hph : phiJ N d (E1 ∪ E2) = phiJ N (cst (k + k) σ) univ := by
        rw [← u, phiJ_map, hcomp]
      rw [hsd, hcl, hph]
      have hpos := mul_pos (Bf_pos N (N - 1) ((k + k) * σ)) (phiJ_pos N (cst (k + k) σ) univ)
      have h' := (abs_le.1 h).2
      refine (div_le_iff₀ hpos).1 ?_
      linarith
    · have h := (h4 N hN4 k σ hσ.1 hσ.2 hβev (by omega) (by omega)).2 (by omega)
      have hcast : ∀ a, cst (k + k) σ (Fin.castAddEmb k a) = σ := fun _ => rfl
      have hnat : ∀ a, cst (k + k) σ (Fin.natAddEmb k a) = σ := fun _ => rfl
      have e : avg (lists N d (E1 ∪ E2)) (fun F => fJ d E1 (unionG E1 F) * fJ d E2 (unionG E2 F))
          = avg (lists N (cst (k + k) σ) univ) (fun F =>
              fJ (cst (k + k) σ) (univ.map (Fin.castAddEmb k)) (unionG (univ.map (Fin.castAddEmb k)) F) *
              fJ (cst (k + k) σ) (univ.map (Fin.natAddEmb k)) (unionG (univ.map (Fin.natAddEmb k)) F)) := by
        unfold avg
        rw [← u, sum_lists_map, card_lists_map, hcomp]
        congr 1
        refine sum_congr rfl fun F _ => ?_
        beta_reduce
        rw [← u1, ← u2, unionG_map, unionG_map, Finset.map_map, Finset.map_map,
          fJ_block (σ := σ) ((Fin.castAddEmb k).trans em) (fun a => hdσ _),
          fJ_block (σ := σ) ((Fin.natAddEmb k).trans em) (fun a => hdσ _),
          fJ_block (σ := σ) (Fin.castAddEmb k) hcast, fJ_block (σ := σ) (Fin.natAddEmb k) hnat]
      rw [e]; exact h
  -- the two blocks of the lower bound
  obtain ⟨A1, hA1S, hA1⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
  obtain ⟨A2, hA2S', hA2⟩ := exists_subset_card_eq (show k ≤ (S \ A1).card by
    have := le_card_sdiff A1 S; omega)
  have hA2S : A2 ⊆ S := hA2S'.trans sdiff_subset
  have hA12 : Disjoint A1 A2 := (disjoint_of_subset_left hA2S' sdiff_disjoint).symm
  have hregsne : ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) → (regs N s : Finset (SimpleGraph (Fin N))).Nonempty := by
    intro s s1 s2 s3
    have h := (hregabs s s1 s2 s3).1
    have : (0 : ℝ) < (1 - η) * Bf N (N - 1) s := mul_pos (by linarith) (Bf_pos _ _ _)
    exact card_pos.1 (by exact_mod_cast lt_of_lt_of_le this h)
  let I : Inst N Δ r d C ω :=
    { E1 := A1
      E2 := A2
      β := β
      pos := hd.pos
      le := hle
      sum := hd.sum
      even := hd.even
      dis := hA12
      ne1 := card_pos.1 (by omega)
      ne2 := card_pos.1 (by omega)
      s1 := hsdegS _ hA1S hA1
      s2 := hsdegS _ hA2S hA2
      b_le := by omega
      β_pos := by omega
      two_β := by omega
      regs_ne := hregsne
      est := fun j a j1 j2 a1 a2 ej ea => (hest N hN1 j a j1 j2 a1 a2 ej ea).1
      C_nonneg := hC.le
      small := fun j hj => by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hsmall2
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < b by omega))
          (by exact_mod_cast hj) (by linarith) }
  have hM : Moments N Δ C ω e :=
    { b_pos := hb1
      e_pos := he
      C_nonneg := hC.le
      est := fun j a j1 j2 a1 a2 ej ea => (hest N hN1 j a j1 j2 a1 a2 ej ea).2 }
  -- the lower bound
  have hM0 := mainTerm_pos N d
  have hβrange : 1 ≤ β ∧ β ≤ N - 2 := by omega
  have hlow := lower_bound (N := N) I (η₀ := η) (ηr := η) (hblk _ hA1S hA1).1 (hblk _ hA2S hA2).1
    (by linarith) (hregabs β hβrange.1 hβrange.2 hβev').1 (by linarith)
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
  -- the upper bound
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
  have hsmk : (3 * k : ℝ) / 4 / N ≤ η := by
    refine le_trans ?_ hdiv2
    rw [div_div, div_le_div_iff₀ (by positivity) hNR]
    have : (k : ℝ) ≤ b := by exact_mod_cast hkb
    nlinarith
  have hup := upper_bound (N := N) hM I S σ k hS hk1 h3k rfl hU hηpos.le hη hlog
    (fun s s1 s2 s3 => (hregabs s s1 s2 s3).2)
    (fun E1 E2 s1 c1 s2 c2 hdis => (htwoblk E1 E2 s1 c1 s2 c2 hdis).1)
    (fun E s1 c1 => (hblk E s1 c1).2)
    (fun E1 E2 s1 c1 s2 c2 hdis => (htwoblk E1 E2 s1 c1 s2 c2 hdis).2) hte htω hsmk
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

end

end BoundedDegree
