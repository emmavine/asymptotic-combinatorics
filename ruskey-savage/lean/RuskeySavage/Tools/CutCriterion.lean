module

public import RuskeySavage.Statements.Tools

@[expose] public section

/-!
# The cut criterion for a finite bipartite graph

Proof by separation of convex sets (instead of the maximum flow of the article) and a layer-cake
integration of the cut condition.
-/

set_option linter.unusedSectionVars false

namespace Combined.Flow

open Finset MeasureTheory Combined

/-- Layer-cake: the integral of `1[t < x]` over `(0, T]` is `x`. -/
lemma integral_ite_lt {x T : ℝ} (h0 : 0 ≤ x) (hx : x ≤ T) :
    ∫ t in (0:ℝ)..T, (if t < x then (1:ℝ) else 0) = x := by
  have h : (fun t : ℝ => if t < x then (1:ℝ) else 0) = (Set.Iio x).indicator 1 := by
    funext t; simp [Set.indicator_apply]
  rw [h, intervalIntegral.integral_of_le (h0.trans hx), integral_indicator_one measurableSet_Iio,
    measureReal_restrict_apply measurableSet_Iio]
  have : Set.Iio x ∩ Set.Ioc 0 T = Set.Ioo 0 x := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun a => ⟨a.2.1, a.1⟩, fun a => ⟨a.2, a.1, (a.2.le).trans hx⟩⟩
  rw [this, Real.volume_real_Ioo_of_le h0, sub_zero]

lemma integrable_ite_lt (x T : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t < x then (1:ℝ) else 0) volume 0 T := by
  have h : Antitone (fun t : ℝ => if t < x then (1:ℝ) else 0) := by
    intro a b hab
    simp only
    split_ifs with h1 h2 <;> linarith
  exact h.intervalIntegrable

/-- Indicator of `h ≤ t < g`, written as a difference. -/
lemma ite_between (g h t : ℝ) :
    (if t < g ∧ ¬ t < h then (1:ℝ) else 0) =
      (if t < max g h then 1 else 0) - (if t < h then 1 else 0) := by
  by_cases hg : t < g <;> by_cases hh : t < h <;> simp [hg, hh, lt_max_iff]

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The dual inequality of the transport problem, from the cut condition. -/
theorem dual_ineq (c : ι → κ → ℝ) (p : ι → ℝ) (q : κ → ℝ) (hbal : ∑ i, p i = ∑ j, q j)
    (hcut : ∀ (A : ι → Prop) (B : κ → Prop) [DecidablePred A] [DecidablePred B],
      (∑ i, if A i then p i else 0) - (∑ j, if B j then q j else 0) ≤
        ∑ i, ∑ j, if A i ∧ ¬ B j then c i j else 0)
    (g : ι → ℝ) (h : κ → ℝ) :
    ∑ i, p i * g i - ∑ j, q j * h j ≤ ∑ i, ∑ j, c i j * max (g i - h j) 0 := by
  classical
  -- shift so that all values are in `[0, T]`
  obtain ⟨m, hmg, hmh⟩ : ∃ m : ℝ, (∀ i, m ≤ g i) ∧ (∀ j, m ≤ h j) := by
    refine ⟨-(∑ i, |g i| + ∑ j, |h j|), fun i => ?_, fun j => ?_⟩
    · have h1 := single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _) (mem_univ i)
      have h2 : 0 ≤ ∑ j, |h j| := sum_nonneg fun _ _ => abs_nonneg _
      linarith [neg_abs_le (g i)]
    · have h1 := single_le_sum (f := fun j => |h j|) (fun _ _ => abs_nonneg _) (mem_univ j)
      have h2 : 0 ≤ ∑ i, |g i| := sum_nonneg fun _ _ => abs_nonneg _
      linarith [neg_abs_le (h j)]
  set G : ι → ℝ := fun i => g i - m with hG
  set H : κ → ℝ := fun j => h j - m with hH
  have hG0 : ∀ i, 0 ≤ G i := fun i => sub_nonneg.2 (hmg i)
  have hH0 : ∀ j, 0 ≤ H j := fun j => sub_nonneg.2 (hmh j)
  set T : ℝ := ∑ i, G i + ∑ j, H j with hT
  have hGT : ∀ i, G i ≤ T := fun i => by
    have h1 := single_le_sum (f := G) (fun k _ => hG0 k) (mem_univ i)
    have h2 : 0 ≤ ∑ j, H j := sum_nonneg fun k _ => hH0 k
    linarith
  have hHT : ∀ j, H j ≤ T := fun j => by
    have h1 := single_le_sum (f := H) (fun k _ => hH0 k) (mem_univ j)
    have h2 : 0 ≤ ∑ i, G i := sum_nonneg fun k _ => hG0 k
    linarith
  have hT0 : 0 ≤ T := add_nonneg (sum_nonneg fun k _ => hG0 k) (sum_nonneg fun k _ => hH0 k)
  -- the integrated cut condition
  set F1 : ℝ → ℝ := fun t =>
    (∑ i, p i * (if t < G i then 1 else 0)) - ∑ j, q j * (if t < H j then 1 else 0) with hF1
  set F2 : ℝ → ℝ := fun t => ∑ i, ∑ j,
    c i j * ((if t < max (G i) (H j) then 1 else 0) - (if t < H j then 1 else 0)) with hF2
  have hle : ∀ t, F1 t ≤ F2 t := by
    intro t
    have := hcut (fun i => t < G i) (fun j => t < H j)
    simp only [hF1, hF2, ← ite_between, mul_ite, mul_one, mul_zero]
    exact this
  have i1 : ∀ i, IntervalIntegrable (fun t => p i * (if t < G i then (1:ℝ) else 0)) volume 0 T :=
    fun i => (integrable_ite_lt _ _).const_mul _
  have i2 : ∀ j, IntervalIntegrable (fun t => q j * (if t < H j then (1:ℝ) else 0)) volume 0 T :=
    fun j => (integrable_ite_lt _ _).const_mul _
  have i3 : ∀ i j, IntervalIntegrable (fun t => c i j *
      ((if t < max (G i) (H j) then (1:ℝ) else 0) - (if t < H j then 1 else 0))) volume 0 T :=
    fun i j => ((integrable_ite_lt _ _).sub (integrable_ite_lt _ _)).const_mul _
  have I1 : IntervalIntegrable (fun t => ∑ i, p i * (if t < G i then (1:ℝ) else 0)) volume 0 T := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ fun i _ => i1 i
  have I2 : IntervalIntegrable (fun t => ∑ j, q j * (if t < H j then (1:ℝ) else 0)) volume 0 T := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ fun j _ => i2 j
  have I3 : ∀ i, IntervalIntegrable (fun t => ∑ j, c i j *
      ((if t < max (G i) (H j) then (1:ℝ) else 0) - (if t < H j then 1 else 0))) volume 0 T :=
    fun i => by simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ fun j _ => i3 i j
  have I4 : IntervalIntegrable F2 volume 0 T := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ fun i _ => I3 i
  have hint : ∫ t in (0:ℝ)..T, F1 t ≤ ∫ t in (0:ℝ)..T, F2 t :=
    intervalIntegral.integral_mono_on hT0 (I1.sub I2) I4 fun t _ => hle t
  have e1 : ∫ t in (0:ℝ)..T, F1 t = ∑ i, p i * G i - ∑ j, q j * H j := by
    rw [hF1]
    rw [intervalIntegral.integral_sub I1 I2, intervalIntegral.integral_finsetSum fun i _ => i1 i,
      intervalIntegral.integral_finsetSum fun j _ => i2 j]
    congr 1
    · exact sum_congr rfl fun i _ => by
        rw [intervalIntegral.integral_const_mul, integral_ite_lt (hG0 i) (hGT i)]
    · exact sum_congr rfl fun j _ => by
        rw [intervalIntegral.integral_const_mul, integral_ite_lt (hH0 j) (hHT j)]
  have e2 : ∫ t in (0:ℝ)..T, F2 t = ∑ i, ∑ j, c i j * max (g i - h j) 0 := by
    rw [hF2, intervalIntegral.integral_finsetSum fun i _ => I3 i]
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => i3 i j]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (integrable_ite_lt _ _) (integrable_ite_lt _ _),
      integral_ite_lt ((hG0 i).trans (le_max_left _ _)) (max_le (hGT i) (hHT j)),
      integral_ite_lt (hH0 j) (hHT j), ← max_sub_sub_right, sub_self]
    congr 2
    simp only [hG, hH]; ring
  rw [e1, e2] at hint
  have e3 : ∑ i, p i * G i - ∑ j, q j * H j = ∑ i, p i * g i - ∑ j, q j * h j := by
    simp only [hG, hH, mul_sub, sum_sub_distrib, ← sum_mul, hbal]
    ring
  linarith

end

section
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Sum over the pairs of a bipartite graph as a double sum over the two sides. -/
lemma sum_bip (left : α → Prop) [DecidablePred left] (F : Sym2 α → ℝ)
    (hF : ∀ u v, F s(u, v) ≠ 0 → (left u ↔ ¬ left v)) :
    ∑ e, F e = ∑ u ∈ univ.filter left, ∑ v ∈ univ.filter (fun v => ¬ left v), F s(u, v) := by
  have hd : ∀ v, F s(v, v) = 0 := fun v => by
    by_contra h
    exact iff_not_self (hF v v h)
  have h2 := sum_sum_mk hd
  have z1 : ∀ u v, left u → left v → F s(u, v) = 0 := fun u v a b => by
    by_contra h; exact ((hF u v h).1 a) b
  have z2 : ∀ u v, ¬ left u → ¬ left v → F s(u, v) = 0 := fun u v a b => by
    by_contra h; exact a ((hF u v h).2 b)
  have split : ∀ f : α → ℝ, ∑ u, f u =
      ∑ u ∈ univ.filter left, f u + ∑ u ∈ univ.filter (fun v => ¬ left v), f u :=
    fun f => (sum_filter_add_sum_filter_not univ left f).symm
  rw [split] at h2
  have a1 : ∑ u ∈ univ.filter left, ∑ v, F s(u, v) =
      ∑ u ∈ univ.filter left, ∑ v ∈ univ.filter (fun v => ¬ left v), F s(u, v) := by
    refine sum_congr rfl fun u hu => ?_
    rw [split, sum_eq_zero (fun v hv => z1 u v (mem_filter.1 hu).2 (mem_filter.1 hv).2), zero_add]
  have a2 : ∑ u ∈ univ.filter (fun v => ¬ left v), ∑ v, F s(u, v) =
      ∑ u ∈ univ.filter left, ∑ v ∈ univ.filter (fun v => ¬ left v), F s(u, v) := by
    have : ∑ u ∈ univ.filter (fun v => ¬ left v), ∑ v, F s(u, v) =
        ∑ u ∈ univ.filter (fun v => ¬ left v), ∑ v ∈ univ.filter left, F s(u, v) := by
      refine sum_congr rfl fun u hu => ?_
      rw [split, sum_eq_zero (s := univ.filter (fun v => ¬ left v))
        (fun v hv => z2 u v (mem_filter.1 hu).2 (mem_filter.1 hv).2), add_zero]
    rw [this, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Sym2.eq_swap]
  rw [a1, a2] at h2
  linarith

/-- **The cut criterion.** -/
theorem toolFlow : ToolFlow := by
  intro α _ _ E left cap d hbip hcap hd hbal
  classical
  set L := univ.filter left with hL
  set R := univ.filter (fun v => ¬ left v) with hR
  have hsplit : ∀ f : α → ℝ, ∑ u, f u = ∑ u ∈ L, f u + ∑ u ∈ R, f u :=
    fun f => (sum_filter_add_sum_filter_not univ left f).symm
  have hDLR : ∑ v ∈ L, d v = ∑ v ∈ R, d v := by
    rw [hL, hR, sum_filter, sum_filter]
    refine Eq.trans (sum_congr rfl fun v _ => ?_) (Eq.trans hbal (sum_congr rfl fun v _ => ?_))
    · split_ifs <;> rfl
    · by_cases hv : left v <;> simp [hv]
  -- a weight below `cap` is supported on bipartite pairs
  have hsupp : ∀ W : Sym2 α → ℝ, (∀ e, 0 ≤ W e) → (∀ e, W e ≤ cap e) →
      ∀ u v, W s(u, v) ≠ 0 → (left u ↔ ¬ left v) := by
    intro W h0 h1 u v h
    refine hbip u v (hcap.mem_of_ne fun hc => h ?_)
    exact le_antisymm (hc ▸ h1 _) (h0 _)
  have hzero : ∀ W : Sym2 α → ℝ, (∀ e, 0 ≤ W e) → (∀ e, W e ≤ cap e) →
      ∀ u v, (left u ↔ left v) → W s(u, v) = 0 := by
    intro W h0 h1 u v h
    by_contra hn
    have := hsupp W h0 h1 u v hn
    by_cases hu : left u
    · exact (this.1 hu) (h.1 hu)
    · exact hu (this.2 (fun hv => hu (h.2 hv)))
  have hdegL : ∀ W : Sym2 α → ℝ, (∀ e, 0 ≤ W e) → (∀ e, W e ≤ cap e) → ∀ u ∈ L,
      wdeg W u = ∑ v ∈ R, W s(u, v) := by
    intro W h0 h1 u hu
    rw [wdeg, hsplit, sum_eq_zero, zero_add]
    intro v hv
    exact hzero W h0 h1 u v (iff_of_true (mem_filter.1 hu).2 (mem_filter.1 hv).2)
  have hdegR : ∀ W : Sym2 α → ℝ, (∀ e, 0 ≤ W e) → (∀ e, W e ≤ cap e) → ∀ v ∈ R,
      wdeg W v = ∑ u ∈ L, W s(u, v) := by
    intro W h0 h1 v hv
    have : ∑ u ∈ R, W s(v, u) = 0 := sum_eq_zero fun u hu =>
      hzero W h0 h1 v u (iff_of_false (mem_filter.1 hv).2 (mem_filter.1 hu).2)
    rw [wdeg, hsplit, this, add_zero]
    exact sum_congr rfl fun u _ => by rw [Sym2.eq_swap]
  have hmass : ∀ I : Finset α, massIn cap I =
      ∑ u ∈ L, ∑ v ∈ R, if u ∈ I ∧ v ∈ I then cap s(u, v) else 0 := by
    intro I
    have h1 : massIn cap I = ∑ e, restrictTo cap I e := by
      unfold massIn restrictTo
      rw [sum_filter]
    rw [h1, sum_bip left]
    · exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => restrictTo_mk _ _ _ _
    · intro u v h
      rw [restrictTo_mk] at h
      split_ifs at h with hI
      · exact hbip u v (hcap.mem_of_ne h)
      · exact absurd rfl h
  have hmem : ∀ (I : Finset α), ∑ v ∈ I, d v - (∑ v, d v) / 2 =
      (∑ u ∈ L, if u ∈ I then d u else 0) - ∑ v ∈ R, if v ∈ I then 0 else d v := by
    intro I
    have h1 : ∑ v ∈ I, d v = (∑ u ∈ L, if u ∈ I then d u else 0) +
        ∑ u ∈ R, if u ∈ I then d u else 0 := by
      rw [← hsplit (fun u => if u ∈ I then d u else 0), sum_ite_mem, univ_inter]
    have h2 : (∑ v, d v) / 2 = ∑ v ∈ R, d v := by rw [hsplit d, hDLR]; ring
    have h3 : (∑ v ∈ R, if v ∈ I then 0 else d v) =
        ∑ v ∈ R, d v - ∑ v ∈ R, if v ∈ I then d v else 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [h1, h2, h3]; ring
  constructor
  · -- necessity
    rintro ⟨W, hW, hWc, hWd⟩ I
    rw [hmem, hmass]
    have h1 : (∑ u ∈ L, if u ∈ I then d u else 0) =
        ∑ u ∈ L, ∑ v ∈ R, if u ∈ I then W s(u, v) else 0 := by
      refine sum_congr rfl fun u hu => ?_
      split_ifs with h
      · rw [← hWd u, hdegL W hW.nonneg hWc u hu]
      · simp
    have h2 : (∑ v ∈ R, if v ∈ I then 0 else d v) =
        ∑ u ∈ L, ∑ v ∈ R, if v ∈ I then 0 else W s(u, v) := by
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      split_ifs with h
      · simp
      · rw [← hWd v, hdegR W hW.nonneg hWc v hv]
    rw [h1, h2, ← sum_sub_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    have a := hW.nonneg s(u, v); have b := hWc s(u, v); have c := hcap.nonneg s(u, v)
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> simp [hu, hv] <;> linarith
  · -- sufficiency
    intro hcut
    let Δ : (Sym2 α → ℝ) →ₗ[ℝ] (α → ℝ) :=
      { toFun := fun W v => wdeg W v
        map_add' := fun a b => by funext v; simp [wdeg, sum_add_distrib]
        map_smul' := fun r a => by funext v; simp [wdeg, mul_sum] }
    set K : Set (Sym2 α → ℝ) := Set.Icc 0 cap with hK
    have hKc : IsCompact (Δ '' K) :=
      isCompact_Icc.image (Δ.continuous_of_finiteDimensional)
    have hKconv : Convex ℝ (Δ '' K) := (convex_Icc _ _).linear_image Δ
    by_cases hdK : d ∈ Δ '' K
    · obtain ⟨W, ⟨h0, h1⟩, hW⟩ := hdK
      refine ⟨W, ⟨fun e => h0 e, fun e he => ?_⟩, fun e => h1 e, fun v => congrFun hW v⟩
      exact le_antisymm (hcap.off e he ▸ h1 e) (h0 e)
    exfalso
    obtain ⟨f, s, hfK, hfd⟩ := geometric_hahn_banach_closed_point hKconv hKc.isClosed hdK
    set a : α → ℝ := fun v => f (fun w => if v = w then 1 else 0) with ha
    have hf : ∀ x : α → ℝ, f x = ∑ v, x v * a v := by
      intro x
      have := LinearMap.pi_apply_eq_sum_univ (f : (α → ℝ) →ₗ[ℝ] ℝ) x
      simpa [ha, smul_eq_mul] using this
    set W0 : Sym2 α → ℝ := fun e =>
      if 0 < Sym2.lift ⟨fun u v => a u + a v, fun _ _ => add_comm _ _⟩ e then cap e else 0 with hW0
    have hW00 : ∀ e, 0 ≤ W0 e := fun e => by
      simp only [hW0]; split_ifs
      exacts [hcap.nonneg e, le_rfl]
    have hW01 : ∀ e, W0 e ≤ cap e := fun e => by
      simp only [hW0]; split_ifs
      exacts [le_rfl, hcap.nonneg e]
    have h1 := hfK (Δ W0) ⟨W0, ⟨fun e => hW00 e, fun e => hW01 e⟩, rfl⟩
    have h2 : f (Δ W0) = ∑ u ∈ L, ∑ v ∈ R, cap s(u, v) * max (a u - -a v) 0 := by
      rw [hf]
      change ∑ v, wdeg W0 v * a v = _
      rw [hsplit]
      have e1 : ∑ u ∈ L, wdeg W0 u * a u = ∑ u ∈ L, ∑ v ∈ R, W0 s(u, v) * a u :=
        sum_congr rfl fun u hu => by rw [hdegL W0 hW00 hW01 u hu, sum_mul]
      have e2 : ∑ v ∈ R, wdeg W0 v * a v = ∑ u ∈ L, ∑ v ∈ R, W0 s(u, v) * a v := by
        rw [sum_comm]
        exact sum_congr rfl fun v hv => by rw [hdegR W0 hW00 hW01 v hv, sum_mul]
      rw [e1, e2, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← mul_add, sub_neg_eq_add]
      have e : W0 s(u, v) = if 0 < a u + a v then cap s(u, v) else 0 := rfl
      rw [e]
      split_ifs with h
      · rw [max_eq_left h.le]
      · rw [max_eq_right (not_lt.1 h), zero_mul, mul_zero]
    have h3 : f d = ∑ u : L, d u * a u - ∑ v : R, d v * -a v := by
      rw [hf, hsplit, univ_eq_attach, univ_eq_attach, sum_attach L (fun u => d u * a u),
        sum_attach R (fun v => d v * -a v)]
      simp [mul_neg]
    have h4 := dual_ineq (ι := L) (κ := R) (fun u v => cap s((u : α), (v : α))) (fun u => d u)
      (fun v => d v) (by
        rw [univ_eq_attach, univ_eq_attach, sum_attach L d, sum_attach R d]; exact hDLR)
      (fun A B _ _ => by
        set I : Finset α := univ.filter (fun x => (∃ h : x ∈ L, A ⟨x, h⟩) ∨
          (∃ h : x ∈ R, ¬ B ⟨x, h⟩)) with hI
        have hIL : ∀ u : L, ((u : α) ∈ I ↔ A u) := by
          intro u
          have hu : (u : α) ∉ R := fun h => (mem_filter.1 h).2 (mem_filter.1 u.2).2
          simp [hI, hu, u.2]
        have hIR : ∀ v : R, ((v : α) ∈ I ↔ ¬ B v) := by
          intro v
          have hv : (v : α) ∉ L := fun h => (mem_filter.1 v.2).2 (mem_filter.1 h).2
          simp [hI, hv, v.2]
        have := hcut I
        rw [hmem, hmass, ← sum_attach L, ← sum_attach R (fun v => if v ∈ I then 0 else d v)] at this
        rw [univ_eq_attach, univ_eq_attach]
        refine le_of_eq_of_le ?_ (this.trans (le_of_eq ?_))
        · congr 1
          · exact sum_congr rfl fun u _ => by simp only [hIL]
          · exact sum_congr rfl fun v _ => by simp only [hIR, ite_not]
        · rw [← sum_attach L (fun u => ∑ v ∈ R, if u ∈ I ∧ v ∈ I then cap s(u, v) else 0)]
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_attach R]
          exact sum_congr rfl fun v _ => by simp only [hIL, hIR])
      (fun u => a u) (fun v => -a v)
    have h5 : ∑ u : L, ∑ v : R, cap s((u : α), (v : α)) * max (a u - -a v) 0 =
        ∑ u ∈ L, ∑ v ∈ R, cap s(u, v) * max (a u - -a v) 0 := by
      rw [univ_eq_attach, univ_eq_attach,
        ← sum_attach L (fun u => ∑ v ∈ R, cap s(u, v) * max (a u - -a v) 0)]
      exact sum_congr rfl fun u _ =>
        sum_attach R (fun v => cap s((u : α), v) * max (a u - -a v) 0)
    linarith

end

end Combined.Flow
