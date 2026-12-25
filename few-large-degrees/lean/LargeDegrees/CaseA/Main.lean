module

public import LargeDegrees.Skeleton
public import LargeDegrees.CaseA.Lower
public import LargeDegrees.CaseA.Upper

@[expose] public section

/-!
# § 7 of the article: at least three large degrees, no intermediate degree

`lowerA : LowerA`, `upperA : UpperA`. Two large colours `p`, `q` are kept; the small colours and the other large colours
are removed one at a time, in any order. `HostMean` and `HostEntropy` are used once per large removal, with an error
`O(ε / ω)`, and there are at most `ω` large colours. The lemmas before `keep` do not depend on the case.
-/

namespace LargeDegrees.CaseA

open Finset BoundedDegree Filter Topology
open scoped Classical

noncomputable section

variable {N r Δ : ℕ} {d : Fin r → ℕ}

/-! ## The results of 55 and 59, for all large `N` -/

lemma eventually_base (Δ : ℕ) : ∃ C w e : ℝ, 0 < C ∧ ∀ η > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → Data N Δ r d C w) ∧ Moments N Δ C w e ∧
      C * tailSum N w ≤ η ∧ tailSum N e ≤ η ∧ 4 ≤ N ∧
      ∀ s, 1 ≤ s → s ≤ N - 2 → Even (N * s) →
        |((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) s - 1| ≤ η := by
  have hR := regularCount_of_local BoundedDegree.localEstimate
  obtain ⟨C, w, e, N1, hC, he, hew, hest⟩ := BoundedDegree.localEstimate Δ
  have hw : 0 < w := he.trans hew
  refine ⟨C, w, e, hC, fun η hη => ?_⟩
  obtain ⟨N2, h2⟩ := hR (min η (1 / 2)) (lt_min hη (by norm_num))
  have a1 : ∀ᶠ N : ℕ in atTop, C * tailSum N w ≤ η := by
    have h := (tendsto_tailSum hw).const_mul C
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds hη)
  have a2 : ∀ᶠ N : ℕ in atTop, tailSum N e ≤ η := (tendsto_tailSum he).eventually (ge_mem_nhds hη)
  have a3 : ∀ᶠ N : ℕ in atTop, C * (bN N : ℝ) ^ (-(1 + w)) ≤ 1 / 2 := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 + w by linarith)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_bN)).const_mul C
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, eventually_ge_atTop 4,
    tendsto_bN.eventually_ge_atTop 1, a1, a2, a3] with N n1 n2 n4 hb1 c1 c2 c3
  have hreg := h2 N n2
  refine ⟨fun r d hd => ?_, ?_, c1, c2, n4, fun s s1 s2 s3 => (hreg s s1 s2 s3).trans (min_le_left _ _)⟩
  · refine
      { pos := hd.pos
        sum := hd.sum
        even := hd.even
        regs_ne := fun s s1 s2 s3 => ?_
        est := fun j a j1 j2 a1 a2 ej ea => (hest N n1 j a j1 j2 a1 a2 ej ea).1
        C_nonneg := hC.le
        small := fun j hj => ?_ }
    · have h := (abs_le.1 ((hreg s s1 s2 s3).trans (min_le_right _ _))).1
      have hB := Bf_pos N (N - 1) s
      have h' : (0 : ℝ) < ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ) / Bf N (N - 1) s := by
        linarith
      have h'' := mul_pos h' hB
      rw [div_mul_cancel₀ _ hB.ne'] at h''
      exact card_pos.1 (by exact_mod_cast h'')
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) c3
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < bN N by omega))
        (by exact_mod_cast hj) (by linarith)
  · exact { b_pos := hb1, e_pos := he, C_nonneg := hC.le,
            est := fun j a j1 j2 a1 a2 ej ea => (hest N n1 j a j1 j2 a1 a2 ej ea).2 }

/-- `b ≤ N / ω` for large `N`. -/
lemma eventually_b_le {ω : ℕ → ℝ} (hω : SlowFunction ω) : ∀ᶠ N : ℕ in atTop, (bN N : ℝ) ≤ (N : ℝ) / ω N := by
  filter_upwards [eventually_omega_le hω 1 one_pos, eventually_log_rpow (1 / 2) 1 (by norm_num) one_pos,
    eventually_ge_atTop 1] with N h1 h2 h3
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast h3
  have N0 : (0 : ℝ) < N := by linarith
  have w0 : 0 < ω N := zero_lt_one.trans_le (hω.one_le N)
  rw [one_mul] at h1 h2
  rw [le_div_iff₀ w0]
  have hb : (bN N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (Real.rpow_nonneg N0.le _)
  calc (bN N : ℝ) * ω N ≤ (N : ℝ) ^ ((1 : ℝ) / 200) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul hb (h1.trans h2) w0.le (Real.rpow_nonneg N0.le _)
    _ = (N : ℝ) ^ ((101 : ℝ) / 200) := by rw [← Real.rpow_add N0]; norm_num
    _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)
    _ = N := Real.rpow_one _

/-- There are at most `ω` large colours. -/
lemma card_big_le {ω : ℕ → ℝ} (hω : SlowFunction ω) (hN : 1 ≤ N) (hd : Admissible N d) (G : Finset (Fin r))
    (hG : ∀ i ∈ G, (N : ℝ) / ω N ≤ d i) : (G.card : ℝ) ≤ ω N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have w0 : 0 < ω N := zero_lt_one.trans_le (hω.one_le N)
  have h1 : (G.card : ℝ) * ((N : ℝ) / ω N) ≤ ∑ i ∈ G, (d i : ℝ) := by
    rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ hG
  have h2 : ∑ i ∈ G, (d i : ℝ) ≤ N := by
    have h : ∑ i ∈ G, d i ≤ N := (sum_le_sum_of_subset (subset_univ G)).trans (by rw [hd.sum]; omega)
    exact_mod_cast h
  have h3 := h1.trans h2
  rw [← mul_div_assoc, div_le_iff₀ w0, mul_comm (N : ℝ)] at h3
  exact le_of_mul_le_mul_right h3 N0

/-! ## From `Z / B` to `X = Z / (B exp (u / N))` -/

lemma uu_bounds {a : ℕ} (ha : 1 ≤ a) : -(1 / 4) ≤ uu a ∧ uu a ≤ 0 := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : 1 / (12 * (a : ℝ)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 0 ≤ 1 / (12 * (a : ℝ)) := by positivity
  unfold uu
  constructor <;> linarith

lemma Xv_eq (s a : ℕ) (H : SimpleGraph (Fin N)) :
    Xv s a H = (Zf H a : ℝ) / Bf N s a * Real.exp (-(uu a / N)) := by
  unfold Xv
  rw [Real.exp_neg, ← div_div, div_eq_mul_inv]

lemma abs_Xv_sub_one_le (hN : 1 ≤ N) {s a : ℕ} (ha : 1 ≤ a) (H : SimpleGraph (Fin N)) :
    |Xv s a H - 1| ≤ 2 * |(Zf H a : ℝ) / Bf N s a - 1| + 1 / N := by
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0 : ℝ) < N := by linarith
  obtain ⟨u1, u2⟩ := uu_bounds ha
  rw [Xv_eq]
  set x := (Zf H a : ℝ) / Bf N s a
  set t := -(uu a / N) with ht
  have t0 : 0 ≤ t := by rw [ht, ← neg_div]; exact div_nonneg (by linarith) N0.le
  have t1 : t ≤ 1 / 4 / N := by
    rw [ht, ← neg_div]; exact div_le_div_of_nonneg_right (by linarith) N0.le
  have hN1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one N0]; exact N1
  have e4 : 1 / 4 / (N : ℝ) = 1 / N / 4 := by ring
  have t2 : |t| ≤ 1 := by rw [abs_of_nonneg t0]; linarith
  have h := Real.abs_exp_sub_one_le t2
  rw [abs_of_nonneg t0] at h
  have q0 := Real.exp_pos t
  have hq : Real.exp t ≤ 2 := by linarith [(abs_le.1 h).2]
  calc |x * Real.exp t - 1| = |(x - 1) * Real.exp t + (Real.exp t - 1)| := by ring_nf
    _ ≤ |x - 1| * Real.exp t + |Real.exp t - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos q0]
    _ ≤ 2 * |x - 1| + 1 / N := by
        have := mul_le_mul_of_nonneg_left hq (abs_nonneg (x - 1))
        linarith

lemma avg_mul_left {α : Type*} (s : Finset α) (c : ℝ) (f : α → ℝ) : avg s (fun x => c * f x) = c * avg s f := by
  unfold avg; rw [← mul_sum, mul_div_assoc]

lemma eventually_inv_le {ω : ℕ → ℝ} (hω : SlowFunction ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) ≤ ε / ω N := by
  filter_upwards [eventually_omega_le hω 1 one_pos, eventually_log_rpow 1 ε one_pos hε, eventually_ge_atTop 1]
    with N h1 h2 h3
  have N0 : (0 : ℝ) < N := by exact_mod_cast h3
  have w0 : 0 < ω N := zero_lt_one.trans_le (hω.one_le N)
  rw [one_mul] at h1
  rw [Real.rpow_one] at h2
  rw [div_le_div_iff₀ N0 w0, one_mul]
  exact h1.trans h2

/-- `HostMean` for `X`. -/
lemma meanX (hm : HostMean) {ω : ℕ → ℝ} (hω : SlowFunction ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s a : ℕ, s ≤ N - 1 → Even (N * s) → Even (N * a) → 1 ≤ a → (N : ℝ) / ω N ≤ a →
      (N : ℝ) / ω N ≤ (s : ℝ) - a → avg (regs N s) (fun H => |Xv s a H - 1|) ≤ ε / ω N := by
  obtain ⟨N₀, h⟩ := hm ω hω (ε / 4) (by positivity)
  filter_upwards [eventually_ge_atTop N₀, eventually_inv_le hω (half_pos hε), eventually_ge_atTop 1]
    with N n0 hinv n1 s a h1 h2 h3 h4 h5 h6
  obtain ⟨hne, hav⟩ := h N n0 s a h1 h2 h3 h5 h6
  have hle := avg_mono (U := regs N s) (fun H _ => abs_Xv_sub_one_le n1 (s := s) h4 H)
  rw [avg_add, avg_mul_left, avg_const hne] at hle
  have e : 2 * (ε / 4 / ω N) + ε / 2 / ω N = ε / ω N := by ring
  linarith

lemma Zf_facts_pos {J : Finset (Fin r)} {i : Fin r} (hi : i ∈ J) :
    ∀ x ∈ facts N d, 0 < Zf (unionG J x) (d i) := fun x hx =>
  card_pos.2 ⟨x i, mem_factorsOf.2 ⟨le_unionG hi, (mem_lists.1 (mem_facts_lists hx)).1 i (mem_univ _)⟩⟩

lemma unionG_facts (J : Finset (Fin r)) : ∀ x ∈ facts N d, unionG J x ∈ regs N (sdeg d J) := by
  intro x hx
  have h := unionG_mem_regs (restr_mem_lists (mem_facts_lists hx) (subset_univ J))
  rwa [unionG_congr (F' := x) (fun k hk => by simp [restr, hk])] at h

/-- `HostEntropy` for `X` and the unions of colours of a uniform factorization. -/
lemma entX (he : HostEntropy) {ω : ℕ → ℝ} (hω : SlowFunction ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (d : Fin r → ℕ) (J : Finset (Fin r)), ∀ i ∈ J, (facts N d).Nonempty →
      sdeg d J ≤ N - 1 → Even (N * sdeg d J) → Even (N * d i) → 1 ≤ d i → (N : ℝ) / ω N ≤ d i →
      (N : ℝ) / ω N ≤ (sdeg d J : ℝ) - d i →
        avg (facts N d) (fun x => Real.log (Xv (sdeg d J) (d i) (unionG J x))) ≤ ε / ω N * (1 + DJ N d J) := by
  obtain ⟨N₀, h⟩ := he ω hω (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N₀, eventually_inv_le hω (half_pos hε), eventually_ge_atTop 1]
    with N n0 hinv n1 r d J i hi hU h1 h2 h3 h4 h5 h6
  have N0 : (0 : ℝ) < N := by exact_mod_cast n1
  have w0 : 0 < ω N := zero_lt_one.trans_le (hω.one_le N)
  have hav := h N n0 (sdeg d J) (d i) h1 h2 h3 h5 h6 _ (facts N d) (unionG J) hU (unionG_facts J) (Zf_facts_pos hi)
  have hD : 0 ≤ DJ N d J := kl_nonneg hU (unionG J) (regs N (sdeg d J)) (unionG_facts J)
  have e : ∀ x ∈ facts N d, Real.log (Xv (sdeg d J) (d i) (unionG J x))
      = Real.log ((Zf (unionG J x) (d i) : ℝ) / Bf N (sdeg d J) (d i)) + -(uu (d i) / N) := by
    intro x hx
    have hz : (0 : ℝ) < Zf (unionG J x) (d i) := by exact_mod_cast Zf_facts_pos hi x hx
    rw [Xv_eq, Real.log_mul (div_pos hz (Bf_pos _ _ _)).ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [avg_congr e, avg_add, avg_const hU]
  have hu : -(uu (d i) / N) ≤ 1 / N := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [(uu_bounds h4).1]) N0.le
  have hav' : avg (facts N d) (fun x => Real.log ((Zf (unionG J x) (d i) : ℝ) / Bf N (sdeg d J) (d i)))
      ≤ ε / 2 / ω N * (1 + DJ N d J) := hav
  have h7 : 0 ≤ ε / 2 / ω N * DJ N d J := mul_nonneg (by positivity) hD
  have e2 : ε / ω N * (1 + DJ N d J) = ε / 2 / ω N * (1 + DJ N d J) + ε / 2 / ω N + ε / 2 / ω N * DJ N d J := by ring
  linarith

/-! ## Case (a): the two kept colours -/

/-- Two kept large colours, and what is needed for the removals. -/
structure Keep (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) (G : Finset (Fin r)) (p q : Fin r) : Prop where
  ne : p ≠ q
  hp : (N : ℝ) / ω N ≤ d p
  hq : (N : ℝ) / ω N ≤ d q
  big : ∀ i ∈ G, (N : ℝ) / ω N ≤ d i
  small : ∀ i, i ∉ G → d i ≤ Δ

lemma keep {ω : ℕ → ℝ} (h : CA N Δ ω d) : ∃ p q, Keep N Δ ω d (univ.filter fun i => Δ < d i) p q := by
  obtain ⟨hA, h3⟩ := h
  have big : ∀ i ∈ univ.filter (fun i => Δ < d i), (N : ℝ) / ω N ≤ d i := fun i hi =>
    (hA i).resolve_left (not_le.2 (mem_filter.1 hi).2)
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (show 1 < (univ.filter fun i => Δ < d i).card by omega)
  exact ⟨p, q, hpq, big p hp, big q hq, big, fun i hi => by
    by_contra h; exact hi (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)⟩

/-- § 7, lower bound. -/
theorem lowerA : LowerA := by
  intro hm Δ ω hω ε hε
  obtain ⟨C, w, e, hC, hbase⟩ := eventually_base Δ
  set η : ℝ := min ε 1 / 21 with hηdef
  have hη0 : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have hη1 : η ≤ 1 / 21 := by
    have := min_le_right ε 1
    rw [hηdef]; linarith
  have hηε : 21 * η ≤ ε := by
    have := min_le_left ε 1
    rw [hηdef]; linarith
  refine eventually_atTop.1 ?_
  filter_upwards [hbase η hη0, eventually_b_le hω, meanX hm hω hη0] with N hB hb hX
  obtain ⟨hData, -, htw, -, hN4, hreg⟩ := hB
  intro r d hd hCA
  obtain ⟨p, q, K⟩ := keep hCA
  set G := univ.filter fun i => Δ < d i
  have I := hData r d hd
  have w1 := hω.one_le N
  have w0 : 0 < ω N := zero_lt_one.trans_le w1
  have hcard := card_big_le hω (by omega) hd G K.big
  have hτ : η / ω N * G.card ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ w0]; exact mul_le_mul_of_nonneg_left hcard hη0.le
  have hdis : Disjoint ({p} : Finset (Fin r)) {q} := by simpa using K.ne
  have b1 : bN N ≤ sdeg d {p} := by rw [sdeg_single]; exact_mod_cast hb.trans K.hp
  have b2 : bN N ≤ sdeg d {q} := by rw [sdeg_single]; exact_mod_cast hb.trans K.hq
  have hsN : ∀ J : Finset (Fin r), sdeg d J ≤ N - 1 := fun J => by
    rw [← I.sum]; exact sum_le_sum_of_subset (subset_univ _)
  have hr : (1 - η) * Bf N (N - 1) (sdeg d {p}) ≤ ((regs N (sdeg d {p})).card : ℝ) := by
    have h12 : sdeg d {p} + sdeg d {q} ≤ N - 1 := by
      rw [← I.sum, sdeg, sdeg, ← sum_union hdis]; exact sum_le_sum_of_subset (subset_univ _)
    have := I.pos p
    have := I.pos q
    simp only [sdeg_single] at h12 ⊢
    have h := (abs_le.1 (hreg (d p) (I.pos p) (by omega) (I.even p))).1
    exact (le_div_iff₀ (Bf_pos _ _ _)).1 (by linarith)
  have hmain := lower_gen I {p} {q} G hdis (singleton_nonempty _) (singleton_nonempty _)
    (fun i _ _ hi => K.small i hi) b1 b2 (η₀ := 0) (ηr := η) (τ := η / ω N)
    (by rw [sdeg_single]; exact avg_fJ_single le_rfl p) (by rw [sdeg_single]; exact avg_fJ_single le_rfl q)
    (by norm_num) hr (by linarith) (by positivity)
    ((div_le_self hη0.le w1).trans (by linarith)) (fun i hi J hpJ hiJ hJq => by
      have hs : sdeg d (insert i J) = d i + sdeg d J := sum_insert hiJ
      have hroom : sdeg d (insert i J) + d q ≤ N - 1 := by
        rw [← sdeg_single (d := d) q, ← I.sum, sdeg, sdeg, ← sum_union hJq]
        exact sum_le_sum_of_subset (subset_univ _)
      have hlow : d p ≤ sdeg d J := by
        rw [← sdeg_single (d := d) p]; exact sum_le_sum_of_subset hpJ
      constructor
      · refine hX _ (d i) (Nat.sub_le _ _) (even_sub_sdegD I J) (I.even i) (I.pos i) (K.big i hi) ?_
        have h : d q + d i ≤ N - 1 - sdeg d J := by omega
        have h' : (d q : ℝ) + d i ≤ ((N - 1 - sdeg d J : ℕ) : ℝ) := by exact_mod_cast h
        linarith [K.hq]
      · refine hX _ (d i) (hsN _) (even_sdegD I _) (I.even i) (I.pos i) (K.big i hi) ?_
        have h' : (d p : ℝ) ≤ sdeg d J := by exact_mod_cast hlow
        rw [hs]; push_cast
        linarith [K.hp])
  refine le_trans ?_ hmain
  have hM := mainTerm_pos N d
  have h1 : 1 - 20 * η ≤ 1 - 5 * 0 - 10 * C * tailSum N w - 10 * (η / ω N * G.card) := by
    have : 10 * C * tailSum N w = 10 * (C * tailSum N w) := by ring
    linarith
  have h2 : 1 - ε ≤ (1 - η) * (1 - 20 * η) := by nlinarith [sq_nonneg η]
  calc (1 - ε) * mainTerm N d ≤ ((1 - η) * (1 - 20 * η)) * mainTerm N d := mul_le_mul_of_nonneg_right h2 hM.le
    _ = (1 - η) * (1 - 0) * mainTerm N d * (1 - 20 * η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) hM.le)

/-- § 7, upper bound. -/
theorem upperA : UpperA := by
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
  filter_upwards [hbase η hη0, eventually_b_le hω, entX he hω hη0, eventually_ge_atTop N₁,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / η))] with N hB hb hX n1 hinv
  obtain ⟨hData, hMom, htw, hte, hN4, hreg⟩ := hB
  intro r d hd hCA
  have hlow := hlow N n1 r d hd hCA
  obtain ⟨p, q, K⟩ := keep hCA
  set G := univ.filter fun i => Δ < d i
  have I := hData r d hd
  have w1 := hω.one_le N
  have w0 : 0 < ω N := zero_lt_one.trans_le w1
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM := mainTerm_pos N d
  have hcard := card_big_le hω (by omega) hd G K.big
  have hτ : η / ω N * G.card ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ w0]; exact mul_le_mul_of_nonneg_left hcard hη0.le
  have hdis : Disjoint ({p} : Finset (Fin r)) {q} := by simpa using K.ne
  have b1 : bN N ≤ sdeg d {p} := by rw [sdeg_single]; exact_mod_cast hb.trans K.hp
  have b2 : bN N ≤ sdeg d {q} := by rw [sdeg_single]; exact_mod_cast hb.trans K.hq
  have hsN : ∀ J : Finset (Fin r), sdeg d J ≤ N - 1 := fun J => by
    rw [← I.sum]; exact sum_le_sum_of_subset (subset_univ _)
  -- a removal from a set of colours which contains `p` or `q`
  have hstep : (facts N d).Nonempty → ∀ s : Fin r, (N : ℝ) / ω N ≤ d s → ∀ J, {s} ⊆ J → ∀ i ∈ J,
      i ∉ ({s} : Finset (Fin r)) → i ∈ G →
      avg (facts N d) (fun x => Real.log (Xv (sdeg d J) (d i) (unionG J x))) ≤ η / ω N * (1 + DJ N d J) := by
    intro hU s hs J hsJ i hiJ his hi
    refine hX r d J i hiJ hU (hsN J) (even_sdegD I J) (I.even i) (I.pos i) (K.big i hi) ?_
    have h : d s + d i ≤ sdeg d J := by
      have h1 : ({s, i} : Finset (Fin r)) ⊆ J := by
        intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · exact hsJ (mem_singleton_self _)
        · rw [mem_singleton.1 hk]; exact hiJ
      have h2 : ∑ k ∈ ({s, i} : Finset (Fin r)), d k = d s + d i :=
        sum_pair fun h => his (by rw [h]; exact mem_singleton_self _)
      rw [← h2]; exact sum_le_sum_of_subset h1
    have h' : (d s : ℝ) + d i ≤ sdeg d J := by exact_mod_cast h
    linarith
  have hD0 : (facts N d).Nonempty → ∀ J, 0 ≤ DJ N d J := fun hU J =>
    kl_nonneg hU (unionG J) (regs N (sdeg d J)) (unionG_facts J)
  have hzero : (facts N d).Nonempty → ∀ s : Fin r,
      avg (facts N d) (fun x => Real.log (fJ d {s} (unionG {s} x))) = 0 := by
    intro hU s
    rw [avg_congr (g := fun _ => (0 : ℝ)) (fun x hx => by rw [fJ_single_facts s x hx, Real.log_one]), avg_const hU]
  have hconc := MixedDegree.conclude (N := N) (d := d) (C := 0) (ω := 0) hη0 hη1 hηε (by rw [zero_mul]; exact hη0.le)
    (by
      refine le_trans ?_ hlow
      have h1 : (1 - η) * (1 - 5 * η) ≤ 1 := by nlinarith
      calc (1 - η) * (1 - η) * mainTerm N d * (1 - 5 * η - 10 * 0 * tailSum N 0)
          = ((1 - η) * mainTerm N d) * ((1 - η) * (1 - 5 * η)) := by ring
        _ ≤ ((1 - η) * mainTerm N d) * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) hM.le)
        _ = (1 - η) * mainTerm N d := mul_one _)
    (fun hU hlog => upper_gen hMom I {{p}} {{q}} G 1
      (fun E hE => by rw [mem_singleton.1 hE]; exact ⟨singleton_nonempty _, b1, by simp⟩)
      (fun E hE => by rw [mem_singleton.1 hE]; exact ⟨singleton_nonempty _, b2, by simp⟩)
      (fun _ _ _ _ i _ _ hi => K.small i hi)
      ⟨{p}, mem_singleton_self _, {q}, mem_singleton_self _, hdis⟩ hU hη0.le hη1 (by positivity) hτ hlog
      (fun s s1 s2 s3 => (div_le_iff₀ (Bf_pos _ _ _)).1 (by linarith [(abs_le.1 (hreg s s1 s2 s3)).2]))
      (fun E hE => by
        rcases hE with hE | hE <;> rw [mem_singleton.1 hE]
        · exact hstep hU p K.hp
        · exact hstep hU q K.hq)
      (fun E hE => by
        rw [mem_singleton.1 hE, hzero hU p]
        exact ⟨mul_nonneg hη0.le (by linarith [hD0 hU {p}]), {q}, mem_singleton_self _, hdis⟩)
      (fun E hE => by
        rw [mem_singleton.1 hE, hzero hU q]
        have h0 := hD0 hU {q}
        have h1 : 0 ≤ η * (1 + DJ N d {q}) := mul_nonneg hη0.le (by linarith)
        exact ⟨by linarith, {p}, mem_singleton_self _, hdis⟩)
      hte htw (by
        rw [div_le_iff₀ hη0] at hinv
        rw [div_le_iff₀ N0]
        push_cast; linarith))
  have h := (abs_le.1 hconc).2
  exact (div_le_iff₀ hM).1 (by linarith)

end

end LargeDegrees.CaseA
