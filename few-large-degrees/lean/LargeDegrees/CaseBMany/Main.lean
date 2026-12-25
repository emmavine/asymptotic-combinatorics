module

public import LargeDegrees.CaseA.Main
public import LargeDegrees.CaseB.Few

@[expose] public section

/-!
# § 8.3 of the article: one or two large colours, many other colours

`lowerB : LowerB`, `upperB : UpperB`. On one side the set `Γ` of the large colours is kept, on the other side a mixed list
`E ∪ A` (`E` the intermediate colours, `A` a block of small colours of one degree). Only small colours are removed.
* lower bound: `lower_kept` (55), with `HostMean` for `f_Γ` when `Γ` has two elements;
* upper bound: `upper_gen` (`CaseA/Upper.lean`) without large removal, with `HostEntropy` for `f_Γ` and the second moment
  of the mixed lists (59, `MixedData.one`, valid up to the total degree `N^(1/100)`).
-/

namespace LargeDegrees.CaseBMany

open Finset BoundedDegree Filter Topology MixedDegree LargeDegrees.CaseA
open scoped Classical

noncomputable section

variable {N r Δ : ℕ} {d : Fin r → ℕ} {ω : ℕ → ℝ}

/-! ## The set of the large colours -/

lemma small_of (i : Fin r) (h1 : i ∉ large N ω d) (h2 : i ∉ inter N Δ ω d) : d i ≤ Δ := by
  by_contra h
  refine h2 (mem_filter.2 ⟨mem_univ _, not_le.1 h, ?_⟩)
  by_contra h'
  exact h1 (mem_filter.2 ⟨mem_univ _, not_lt.1 h'⟩)

/-- One large colour, or two and then `f_Γ = Z_{d_b} / B`. -/
lemma large_cases (h1 : (large N ω d).Nonempty) (h2 : (large N ω d).card ≤ 2) :
    (∃ a, large N ω d = {a}) ∨ ∃ a b, a ≠ b ∧ large N ω d = {a, b} ∧ (N : ℝ) / ω N ≤ d a ∧ (N : ℝ) / ω N ≤ d b := by
  have := h1.card_pos
  rcases (show (large N ω d).card = 1 ∨ (large N ω d).card = 2 by omega) with h | h
  · exact Or.inl (card_eq_one.1 h)
  · obtain ⟨a, b, hab, he⟩ := card_eq_two.1 h
    have ha : a ∈ large N ω d := by rw [he]; exact mem_insert_self _ _
    have hb : b ∈ large N ω d := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact Or.inr ⟨a, b, hab, he, (mem_filter.1 ha).2, (mem_filter.1 hb).2⟩

lemma fJ_pair {a b : Fin r} (hab : a ≠ b) {H : SimpleGraph (Fin N)} (hH : IsRegular H (d a + d b)) :
    fJ d {a, b} H = (Zf H (d b) : ℝ) / Bf N (d a + d b) (d b) := by
  rw [fJ, Tn_pair hab hH, phiJ_pair hab]

lemma sdeg_pair {a b : Fin r} (hab : a ≠ b) : sdeg d {a, b} = d a + d b := by rw [sdeg, sum_pair hab]

lemma sdeg_le (hd : Admissible N d) (J : Finset (Fin r)) : sdeg d J ≤ N - 1 := by
  rw [← hd.sum]; exact sum_le_sum_of_subset (subset_univ _)

/-- `E |f_Γ - 1|` for a uniform host. -/
lemma mean_large (hm : HostMean) (hω : SlowFunction ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → (large N ω d).Nonempty → (large N ω d).card ≤ 2 →
      avg (regs N (sdeg d (large N ω d))) (fun H => |fJ d (large N ω d) H - 1|) ≤ ε := by
  obtain ⟨N₀, h⟩ := hm ω hω ε hε
  filter_upwards [eventually_ge_atTop N₀] with N n0 r d hd h1 h2
  rcases large_cases h1 h2 with ⟨a, ha⟩ | ⟨a, b, hab, he, da, db⟩
  · rw [ha, sdeg_single]; exact avg_fJ_single hε.le a
  · have hs := sdeg_le hd {a, b}
    rw [he, sdeg_pair hab]
    rw [sdeg_pair hab] at hs
    obtain ⟨-, hav⟩ := h N n0 (d a + d b) (d b) hs (by rw [mul_add]; exact (hd.even a).add (hd.even b)) (hd.even b) db
      (by push_cast; linarith)
    rw [avg_congr fun H hH => by rw [fJ_pair hab (mem_regs.1 hH)]]
    exact hav.trans (div_le_self hε.le (hω.one_le N))

/-- `E log f_Γ` for a uniform factorization. -/
lemma ent_large (he : HostEntropy) (hω : SlowFunction ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → (large N ω d).Nonempty → (large N ω d).card ≤ 2 →
      (facts N d).Nonempty → avg (facts N d) (fun x => Real.log (fJ d (large N ω d) (unionG (large N ω d) x)))
        ≤ ε * (1 + DJ N d (large N ω d)) := by
  obtain ⟨N₀, h⟩ := he ω hω ε hε
  filter_upwards [eventually_ge_atTop N₀] with N n0 r d hd h1 h2 hU
  have hD : 0 ≤ DJ N d (large N ω d) := kl_nonneg hU (unionG _) (regs N (sdeg d (large N ω d))) (unionG_facts _)
  rcases large_cases h1 h2 with ⟨a, ha⟩ | ⟨a, b, hab, he, da, db⟩
  · rw [ha] at hD ⊢
    rw [avg_congr (g := fun _ => (0 : ℝ)) (fun x hx => by rw [fJ_single_facts a x hx, Real.log_one]), avg_const hU]
    exact mul_nonneg hε.le (by linarith)
  · rw [he] at hD ⊢
    have hs := sdeg_le hd {a, b}
    have hreg : ∀ x ∈ facts N d, unionG {a, b} x ∈ regs N (d a + d b) := fun x hx => by
      rw [← sdeg_pair hab]; exact unionG_facts _ x hx
    have hb : b ∈ ({a, b} : Finset (Fin r)) := mem_insert_of_mem (mem_singleton_self _)
    rw [sdeg_pair hab] at hs
    have hav := h N n0 (d a + d b) (d b) hs (by rw [mul_add]; exact (hd.even a).add (hd.even b)) (hd.even b) db
      (by push_cast; linarith) _ (facts N d) (unionG {a, b}) hU hreg (Zf_facts_pos hb)
    rw [avg_congr fun x hx => by rw [fJ_pair hab (mem_regs.1 (hreg x hx))]]
    have hK : kl (facts N d) (unionG {a, b})
        (fun _ => ((regs N (d a + d b) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹) = DJ N d {a, b} := by
      rw [DJ, sdeg_pair hab]
    rw [hK] at hav
    exact hav.trans (mul_le_mul_of_nonneg_right (div_le_self hε.le (hω.one_le N)) (by linarith))

/-! ## The mixed lists -/

/-- `E log f_F ≤ D_F / 2 + η / 2` from the second moment. -/
lemma log_f_le_of_sq (hU : (facts N d).Nonempty) (F : Finset (Fin r)) {η : ℝ}
    (hsq : avg (regs N (sdeg d F)) (fun H => fJ d F H ^ 2) ≤ 1 + η) :
    avg (facts N d) (fun x => Real.log (fJ d F (unionG F x))) ≤ (DJ N d F + η) / 2 := by
  have hf : ∀ x ∈ facts N d, 0 < fJ d F (unionG F x) := by
    intro x hx
    have h : restr F x ∈ decs d F (unionG F x) := by
      rw [decs, mem_filter]
      exact ⟨restr_mem_lists (mem_facts_lists hx) (subset_univ F), unionG_congr fun k hk => by simp [restr, hk]⟩
    have h' : (0 : ℝ) < Tn d F (unionG F x) := by exact_mod_cast card_pos.2 ⟨_, h⟩
    exact div_pos h' (phiJ_pos _ _ _)
  obtain ⟨x0, hx0⟩ := hU
  have hn : (0 : ℝ) < (regs N (sdeg d F) : Finset (SimpleGraph (Fin N))).card := by
    exact_mod_cast card_pos.2 ⟨_, unionG_facts F x0 hx0⟩
  have h := gibbs ⟨x0, hx0⟩ (unionG F) (fun _ => ((regs N (sdeg d F) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹)
    (fun H => fJ d F H ^ 2) (regs N (sdeg d F)) (unionG_facts F) (fun _ _ => inv_pos.2 hn)
    (fun _ _ => sq_nonneg _) (fun x hx => pow_pos (hf x hx) 2)
  have e1 : avg (facts N d) (fun x => Real.log (fJ d F (unionG F x) ^ 2))
      = 2 * avg (facts N d) (fun x => Real.log (fJ d F (unionG F x))) := by
    rw [← avg_mul_left]
    exact avg_congr fun x _ => by simp only [Real.log_pow, Nat.cast_ofNat]
  have e2 : ∑ H ∈ regs N (sdeg d F), ((regs N (sdeg d F) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹ * fJ d F H ^ 2
      = avg (regs N (sdeg d F)) (fun H => fJ d F H ^ 2) := by
    unfold avg; rw [← mul_sum, inv_mul_eq_div]
  have hpos : 0 < avg (regs N (sdeg d F)) (fun H => fJ d F H ^ 2) := by
    rw [← e2]
    exact lt_of_lt_of_le (mul_pos (inv_pos.2 hn) (pow_pos (hf x0 hx0) 2))
      (single_le_sum (f := fun H => ((regs N (sdeg d F) : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹ * fJ d F H ^ 2)
        (fun _ _ => mul_nonneg (inv_nonneg.2 hn.le) (sq_nonneg _)) (unionG_facts F x0 hx0))
  have hl := Real.log_le_sub_one_of_pos hpos
  rw [e1, e2] at h
  have h' : 2 * avg (facts N d) (fun x => Real.log (fJ d F (unionG F x)))
      ≤ DJ N d F + Real.log (avg (regs N (sdeg d F)) (fun H => fJ d F H ^ 2)) := h
  linarith

/-- What is used of a mixed list `F`. -/
structure Mixed (N : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) (η : ℝ) (F : Finset (Fin r)) : Prop where
  ne : F.Nonempty
  b_le : bN N ≤ sdeg d F
  card_le : (F.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)
  dis : Disjoint F (large N ω d)
  l1 : avg (regs N (sdeg d F)) (fun H => |fJ d F H - 1|) ≤ η
  sq : avg (regs N (sdeg d F)) (fun H => fJ d F H ^ 2) ≤ 1 + η

/-- For large `N` there are blocks of small colours, and all the mixed lists `E ∪ A` are good. -/
lemma eventually_blocks (Δ : ℕ) (ω : ℕ → ℝ) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 400) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → CMany N Δ ω d →
      ∃ (S : Finset (Fin r)) (k : ℕ), k ≤ S.card ∧
        ∀ A ⊆ S, A.card = k → Mixed N ω d η (inter N Δ ω d ∪ A) := by
  filter_upwards [eventually_mixed mixedSecondMoment η hη0 hη, tendsto_bN.eventually_ge_atTop 1,
    eventually_rpow_le (1 / 200) (1 / 100) 8 (by norm_num), eventually_rpow_ge (1 / 100) (8 * (Δ : ℝ)) (by norm_num),
    eventually_rpow_le (1 / 100) (1 / 10) (3 * (Δ : ℝ) ^ 2 + 4) (by norm_num), eventually_ge_atTop 1]
    with N hmd hb1 hy hΔ hW n1
  rintro r d hd ⟨⟨⟨-, hE⟩, -⟩, -, hrest⟩
  have MD := hmd r d hd
  set E := inter N Δ ω d with hEdef
  set G := large N ω d with hGdef
  set y := (N : ℝ) ^ ((1 : ℝ) / 100) with hydef
  have N0 : (0 : ℝ) < N := by exact_mod_cast n1
  have hby : 8 * (bN N : ℝ) ≤ y := by
    have h1 : (bN N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (Real.rpow_nonneg N0.le _)
    linarith
  have hbR : (1 : ℝ) ≤ bN N := by exact_mod_cast hb1
  have hEG : Disjoint E G := disjoint_left.2 fun i h1 h2 =>
    absurd (mem_filter.1 h2).2 (not_le.2 (mem_filter.1 h1).2.2)
  have hE' : (sdeg d E : ℝ) ≤ y / 2 := hE
  set Sm := univ \ (E ∪ G) with hSm
  have hsum : sdeg d Sm + (sdeg d E + sdeg d G) = N - 1 := by
    have h1 : sdeg d (E ∪ G) = sdeg d E + sdeg d G := sum_union hEG
    rw [← h1, ← hd.sum]; exact sum_sdiff (subset_univ _)
  have hrest' : rest N ω d = sdeg d Sm + sdeg d E := by
    have : rest N ω d = N - 1 - sdeg d G := rfl
    omega
  have hbig : 3 * bN N * Δ ^ 2 < sdeg d Sm := by
    have h1 : 3 * (bN N : ℝ) * (Δ : ℝ) ^ 2 ≤ 3 * y * (Δ : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [hrest'] at hrest
    push_cast at hrest
    have h2 : ((3 * bN N * Δ ^ 2 : ℕ) : ℝ) < sdeg d Sm := by push_cast; nlinarith
    exact_mod_cast h2
  obtain ⟨σ, k, S, -, -, hSsub, hS, hk1, hkb, h3k, hkσ1, hkσ2⟩ := block_exists hb1 hd.pos Sm (fun i hi => by
    have h := (mem_sdiff.1 hi).2
    rw [mem_union, not_or] at h
    exact small_of i h.2 h.1) hbig
  refine ⟨S, k, by omega, fun A hA hAk => ?_⟩
  have hdA : Disjoint A (E ∪ G) := disjoint_of_subset_left (hA.trans hSsub) sdiff_disjoint
  have hEA : Disjoint E A := (disjoint_of_subset_right subset_union_left hdA).symm
  have hsA : sdeg d A = k * σ := by
    rw [sdeg, sum_congr rfl fun i hi => hS i (hA hi), sum_const, hAk, smul_eq_mul]
  have hsF : sdeg d (E ∪ A) = sdeg d E + k * σ := by rw [← hsA]; exact sum_union hEA
  have hne : (E ∪ A).Nonempty := (card_pos.1 (by omega : 0 < A.card)).mono subset_union_right
  have hb : bN N ≤ sdeg d (E ∪ A) := by omega
  have hsize : (sdeg d (E ∪ A) : ℝ) ≤ y := by
    have h : (sdeg d (E ∪ A) : ℝ) ≤ sdeg d E + (bN N + Δ) := by
      have : sdeg d (E ∪ A) ≤ sdeg d E + (bN N + Δ) := by omega
      exact_mod_cast this
    linarith
  have hcard : (E ∪ A).card ≤ sdeg d (E ∪ A) := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun i _ => hd.pos i
  obtain ⟨q1, q2⟩ := MD.one (E ∪ A) hne hb hsize
  exact ⟨hne, hb, le_trans (by exact_mod_cast hcard) hsize,
    disjoint_union_left.2 ⟨hEG, disjoint_of_subset_right subset_union_right hdA⟩, q1, q2⟩

/-- `b ≤ s_Γ`. -/
lemma b_le_large (hb : (bN N : ℝ) ≤ (N : ℝ) / ω N) (h : (large N ω d).Nonempty) : bN N ≤ sdeg d (large N ω d) := by
  obtain ⟨i, hi⟩ := h
  have h1 : bN N ≤ d i := by exact_mod_cast hb.trans (mem_filter.1 hi).2
  exact h1.trans (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)

/-! ## The two bounds -/

/-- § 8.3, lower bound. -/
theorem lowerB : LowerB := by
  intro hm Δ ω hω ε hε
  obtain ⟨C, w, e, hC, hbase⟩ := eventually_base Δ
  set η : ℝ := min ε 1 / 400 with hηdef
  have hη0 : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have hη1 : η ≤ 1 / 400 := by
    have := min_le_right ε 1
    rw [hηdef]; linarith
  have hηε : 400 * η ≤ ε := by
    have := min_le_left ε 1
    rw [hηdef]; linarith
  refine eventually_atTop.1 ?_
  filter_upwards [hbase η hη0, eventually_b_le hω, mean_large hm hω hη0, eventually_blocks Δ ω hη0 hη1]
    with N hB hb hX hBl
  obtain ⟨hData, -, htw, -, hN4, hreg⟩ := hB
  intro r d hd hc
  obtain ⟨S, k, hkS, hmix⟩ := hBl r d hd hc
  obtain ⟨⟨⟨hcard, -⟩, -⟩, hGne, -⟩ := hc
  obtain ⟨A, hAS, hAk⟩ := exists_subset_card_eq hkS
  have M := hmix A hAS hAk
  have I := hData r d hd
  have hr : (1 - η) * Bf N (N - 1) (sdeg d (inter N Δ ω d ∪ A)) ≤ ((regs N (sdeg d (inter N Δ ω d ∪ A))).card : ℝ) := by
    have h12 : sdeg d (inter N Δ ω d ∪ A) + sdeg d (large N ω d) ≤ N - 1 := by
      rw [← I.sum, sdeg, sdeg, ← sum_union M.dis]; exact sum_le_sum_of_subset (subset_univ _)
    have hpos1 : ∀ F : Finset (Fin r), F.Nonempty → 1 ≤ sdeg d F := by
      rintro F ⟨i, hi⟩
      exact le_trans (I.pos i) (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)
    have p1 := hpos1 _ M.ne
    have p2 := hpos1 _ hGne
    have h := (abs_le.1 (hreg _ p1 (by omega) (even_sdegD I _))).1
    exact (le_div_iff₀ (Bf_pos _ _ _)).1 (by linarith)
  have hmain := lower_kept I (inter N Δ ω d ∪ A) (large N ω d) M.dis M.ne hGne
    (fun i h1 h2 => small_of i h2 fun h => h1 (mem_union_left _ h)) M.b_le (b_le_large hb hGne) (η₀ := η) (ηr := η)
    M.l1 (hX r d hd hGne hcard) (by linarith) hr (by linarith)
  refine le_trans ?_ hmain
  have hM := mainTerm_pos N d
  have h1 : 1 - 15 * η ≤ 1 - 5 * η - 10 * C * tailSum N w := by
    have : 10 * C * tailSum N w = 10 * (C * tailSum N w) := by ring
    linarith
  have h2 : 1 - ε ≤ (1 - η) * (1 - η) * (1 - 15 * η) := by
    have e : (1 - η) * (1 - η) * (1 - 15 * η) = 1 - 17 * η + η ^ 2 * (31 - 15 * η) := by ring
    have : 0 ≤ η ^ 2 * (31 - 15 * η) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  calc (1 - ε) * mainTerm N d ≤ ((1 - η) * (1 - η) * (1 - 15 * η)) * mainTerm N d :=
        mul_le_mul_of_nonneg_right h2 hM.le
    _ = (1 - η) * (1 - η) * mainTerm N d * (1 - 15 * η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM.le)

/-- § 8.3, upper bound. -/
theorem upperB : UpperB := by
  intro he hlow Δ ω hω ε hε
  obtain ⟨C, w, e, hC, hbase⟩ := eventually_base Δ
  set η : ℝ := min ε 1 / 400 with hηdef
  have hη0 : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have hη1 : η ≤ 1 / 400 := by
    have := min_le_right ε 1
    rw [hηdef]; linarith
  have hηε : 200 * η ≤ ε := by
    have := min_le_left ε 1
    rw [hηdef]; linarith
  obtain ⟨N₁, hlow⟩ := hlow Δ ω hω η hη0
  refine eventually_atTop.1 ?_
  filter_upwards [hbase η hη0, eventually_b_le hω, ent_large he hω hη0, eventually_blocks Δ ω hη0 hη1,
    eventually_ge_atTop N₁, eventually_neg_rpow (99 / 100) 2 η (by norm_num) hη0] with N hB hb hX hBl n1 hsz
  obtain ⟨hData, hMom, htw, hte, hN4, hreg⟩ := hB
  intro r d hd hc
  have hlow := hlow N n1 r d hd hc
  obtain ⟨S, k, hkS, hmix⟩ := hBl r d hd hc
  obtain ⟨⟨⟨hcard, -⟩, -⟩, hGne, -⟩ := hc
  have I := hData r d hd
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hM := mainTerm_pos N d
  set E := inter N Δ ω d
  set G := large N ω d
  set y := (N : ℝ) ^ ((1 : ℝ) / 100) with hydef
  have hy1 : 1 ≤ y := Real.one_le_rpow N1 (by norm_num)
  obtain ⟨A, hAS, hAk⟩ := exists_subset_card_eq hkS
  set K := ⌊y⌋₊ + 2 with hK
  have hKy : (K : ℝ) ≤ 3 * y := by
    have : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    rw [hK]; push_cast; linarith
  have hsmk : (2 * K : ℝ) / 4 / N ≤ η := by
    refine le_trans ?_ hsz
    have e1 : (N : ℝ) ^ (-(99 / 100) : ℝ) = y / N := by
      rw [hydef, eq_div_iff N0.ne']
      nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add N0]; norm_num
    rw [e1, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) N0.le
  have hℬ : ∀ F ∈ (S.powersetCard k).image (fun A => E ∪ A), ∃ A ⊆ S, A.card = k ∧ F = E ∪ A := by
    intro F hF
    obtain ⟨A', hA', rfl⟩ := mem_image.1 hF
    obtain ⟨s1, c1⟩ := mem_powersetCard.1 hA'
    exact ⟨A', s1, c1, rfl⟩
  have hAmem : E ∪ A ∈ (S.powersetCard k).image (fun A => E ∪ A) :=
    mem_image.2 ⟨A, mem_powersetCard.2 ⟨hAS, hAk⟩, rfl⟩
  have hconc := MixedDegree.conclude (N := N) (d := d) (C := 0) (ω := 0) hη0 hη1 hηε (by rw [zero_mul]; exact hη0.le)
    (by
      refine le_trans ?_ hlow
      have h1 : (1 - η) * (1 - 5 * η) ≤ 1 := by nlinarith
      calc (1 - η) * (1 - η) * mainTerm N d * (1 - 5 * η - 10 * 0 * tailSum N 0)
          = ((1 - η) * mainTerm N d) * ((1 - η) * (1 - 5 * η)) := by ring
        _ ≤ ((1 - η) * mainTerm N d) * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) hM.le)
        _ = (1 - η) * mainTerm N d := mul_one _)
    (fun hU hlog => upper_gen (τ := 0) hMom I {G} ((S.powersetCard k).image fun A => E ∪ A) ∅ K
      (fun F hF => by
        rw [mem_singleton.1 hF]; exact ⟨hGne, b_le_large hb hGne, hcard.trans (by omega)⟩)
      (fun F hF => by
        obtain ⟨A', s1, c1, rfl⟩ := hℬ F hF
        have M := hmix A' s1 c1
        have hcd : (E ∪ A').card ≤ ⌊y⌋₊ := Nat.le_floor M.card_le
        exact ⟨M.ne, M.b_le, by omega⟩)
      (fun F1 hF1 F2 hF2 i h1 h2 _ => by
        obtain ⟨A', s1, c1, rfl⟩ := hℬ F2 hF2
        rw [mem_singleton.1 hF1] at h1
        exact small_of i h1 fun h => h2 (mem_union_left _ h))
      ⟨G, mem_singleton_self _, E ∪ A, hAmem, (hmix A hAS hAk).dis.symm⟩ hU hη0.le hη1 le_rfl
      (by rw [zero_mul]; exact hη0.le) hlog
      (fun s s1 s2 s3 => (div_le_iff₀ (Bf_pos _ _ _)).1 (by linarith [(abs_le.1 (hreg s s1 s2 s3)).2]))
      (fun _ _ _ _ i _ _ hi => absurd hi (notMem_empty i))
      (fun F hF => by
        rw [mem_singleton.1 hF]
        exact ⟨hX r d hd hGne hcard hU, E ∪ A, hAmem, (hmix A hAS hAk).dis.symm⟩)
      (fun F hF => by
        obtain ⟨A', s1, c1, rfl⟩ := hℬ F hF
        have M := hmix A' s1 c1
        have hD : 0 ≤ DJ N d (E ∪ A') := kl_nonneg hU (unionG _) (regs N (sdeg d (E ∪ A'))) (unionG_facts _)
        have h1 := log_f_le_of_sq hU _ M.sq
        have h2 : 0 ≤ η * DJ N d (E ∪ A') := mul_nonneg hη0.le hD
        exact ⟨by linarith, G, mem_singleton_self _, M.dis.symm⟩)
      hte htw hsmk)
  have h := (abs_le.1 hconc).2
  exact (div_le_iff₀ hM).1 (by linarith)

end

end LargeDegrees.CaseBMany
