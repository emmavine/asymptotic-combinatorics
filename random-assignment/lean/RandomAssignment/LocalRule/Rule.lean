module

public import RandomAssignment.LocalRule.Tree

/-!
# The local rule on a regular graph

The rule is applied to the retained graph. Its value on an edge agrees with the value on
the root edge of the tree, except when two reached nodes of the tree lie over the same
vertex, which has probability `O(1/d²)`.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory

namespace RandomAssignment.LocalRule

variable {n q R d : ℕ} (P : Par)

/-! ## The rule on the graph and on the tree -/

/-- Open neighbours in the graph. -/
noncomputable def OG (lam : ℝ) (d : ℕ) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (v : V n) : Finset (V n) :=
  {u ∈ nbrs E v | IsOpenC lam d (w (edgeOf v u))}

noncomputable def gG (lam : ℝ) (d : ℕ) (w : Fin n × Fin n → ℝ) (v u : V n) : ℝ :=
  if v.isLeft = u.isLeft then 0 else gainC lam d (w (edgeOf v u))

noncomputable def NG (lam : ℝ) (d b : ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) : V n → Finset (V n) :=
  retN (OG lam d E w) Sum.isLeft b

/-- The fractional matching of the rule. -/
noncomputable def mG (d : ℕ) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (e : Fin n × Fin n) : ℝ :=
  mbar P (NG P.lam d P.b E w) (gG P.lam d w) (.inl e.1) (.inr e.2)

noncomputable def NT (lam : ℝ) (d b : ℕ) (a : Node q R → ℝ) : Node q R → Finset (Node q R) :=
  retN (OT lam d a) sideT b

/-- The value of the rule on the root edge of the tree. -/
noncomputable def mT (d : ℕ) (a : Node q R → ℝ) : ℝ :=
  mbar P (NT P.lam d P.b a) (gT P.lam d a) root0 root1

lemma edgeOf_comm {u v : V n} (h : u.isLeft = !v.isLeft) : edgeOf u v = edgeOf v u := by
  rcases u with i | j <;> rcases v with i' | j' <;> simp at h <;> rfl

variable {E : Finset (Fin n × Fin n)}

lemma mem_OG {lam : ℝ} {w : Fin n × Fin n → ℝ} {u v : V n} :
    u ∈ OG lam d E w v ↔ u ∈ nbrs E v ∧ IsOpenC lam d (w (edgeOf v u)) := mem_filter

lemma OG_symm (lam : ℝ) (w : Fin n × Fin n → ℝ) (v u : V n) :
    u ∈ OG lam d E w v ↔ v ∈ OG lam d E w u := by
  have key : ∀ v u : V n, u ∈ OG lam d E w v → v ∈ OG lam d E w u := by
    intro v u h
    obtain ⟨h1, h2⟩ := mem_OG.1 h
    refine mem_OG.2 ⟨(mem_nbrs_symm E _ _).1 h1, ?_⟩
    rw [edgeOf_comm (isLeft_nbr E h1)]
    exact h2
  exact ⟨key v u, key u v⟩

lemma OG_side (lam : ℝ) (w : Fin n × Fin n → ℝ) (v : V n) :
    ∀ u ∈ OG lam d E w v, u.isLeft = !v.isLeft :=
  fun _ hu => isLeft_nbr E (mem_OG.1 hu).1

lemma NG_symm (lam : ℝ) (b : ℕ) (w : Fin n × Fin n → ℝ) (v u : V n) :
    u ∈ NG lam d b E w v ↔ v ∈ NG lam d b E w u :=
  retN_symm _ _ b (OG_symm lam w) (OG_side lam w) v u

lemma card_NG (lam : ℝ) (b : ℕ) (w : Fin n × Fin n → ℝ) (v : V n) :
    (NG lam d b E w v).card ≤ b := card_retN _ _ _ _

lemma NG_sub (lam : ℝ) (b : ℕ) (w : Fin n × Fin n → ℝ) (v : V n) :
    NG lam d b E w v ⊆ OG lam d E w v := retN_subset _ _ _ _

lemma gG_symm (lam : ℝ) (w : Fin n × Fin n → ℝ) (v u : V n) : gG lam d w v u = gG lam d w u v := by
  unfold gG
  by_cases h : v.isLeft = u.isLeft
  · rw [if_pos h, if_pos h.symm]
  · have h' : v.isLeft = !u.isLeft := by
      revert h; cases v.isLeft <;> cases u.isLeft <;> simp
    rw [if_neg h, if_neg (Ne.symm h), edgeOf_comm h']

lemma gG_nonneg (lam : ℝ) (w : Fin n × Fin n → ℝ) (v u : V n) : 0 ≤ gG lam d w v u := by
  unfold gG gainC
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma gG_le {lam : ℝ} (h : 0 ≤ lam) (w : Fin n × Fin n → ℝ) (v u : V n) :
    gG lam d w v u ≤ lam := by
  unfold gG gainC
  split_ifs
  · exact h
  · exact max_le h (min_le_left _ _)

lemma mG_nonneg (w : Fin n × Fin n → ℝ) (e : Fin n × Fin n) : 0 ≤ mG P d E w e :=
  mbar_nonneg _ _ _ _ _

lemma mG_le_one (w : Fin n × Fin n → ℝ) (e : Fin n × Fin n) : mG P d E w e ≤ 1 :=
  mbar_le_one _ _ _ _ _

lemma mG_open {w : Fin n × Fin n → ℝ} {e : Fin n × Fin n} (h : mG P d E w e ≠ 0) :
    e ∈ E ∧ IsOpenC P.lam d (w e) := by
  have h1 : (.inr e.2 : V n) ∈ NG P.lam d P.b E w (.inl e.1) := by
    by_contra hc
    exact h (mbar_of_not_mem _ _ _ hc)
  obtain ⟨h2, h3⟩ := mem_OG.1 (NG_sub _ _ _ _ h1)
  refine ⟨?_, h3⟩
  simpa [nbrs] using h2

lemma mG_frac (w : Fin n × Fin n → ℝ) : IsFracMatching E (mG P d E w) := by
  refine ⟨mG_nonneg P w, fun e he => ?_, fun i => ?_, fun j => ?_⟩
  · by_contra h
    exact he (mG_open P h).1
  · have h := sum_mbar_le_univ P (NG P.lam d P.b E w) (gG P.lam d w) (.inl i)
    rw [Fintype.sum_sum_type] at h
    refine le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => ?_)) h
    exact mbar_nonneg _ _ _ _ _
  · have h := sum_mbar_le_univ P (NG P.lam d P.b E w) (gG P.lam d w) (.inr j)
    rw [Fintype.sum_sum_type] at h
    have h2 : ∑ i, mG P d E w (i, j)
        = ∑ i, mbar P (NG P.lam d P.b E w) (gG P.lam d w) (.inr j) (.inl i) :=
      sum_congr rfl fun i _ => mbar_symm P _ _ (NG_symm _ _ _) (gG_symm _ _) _ _
    rw [h2]
    refine le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => ?_)) h
    exact mbar_nonneg _ _ _ _ _

lemma measurableSet_open (lam : ℝ) {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : MeasurableSet {ω | IsOpenC lam d (f ω)} :=
  measurableSet_le (hf.const_mul _) measurable_const

lemma measurable_gainC (lam : ℝ) {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable fun ω => gainC lam d (f ω) :=
  measurable_const.max (measurable_const.min (measurable_const.sub (hf.const_mul _)))

lemma measurable_mG (e : Fin n × Fin n) : Measurable fun w => mG P d E w e := by
  refine measurable_mbar P _ _ (fun v u => ?_) (fun v u => ?_) _ _
  · have hO : ∀ v u : V n, MeasurableSet {w | u ∈ OG P.lam d E w v} := by
      intro v u
      simp only [mem_OG]
      exact (MeasurableSet.const _).inter (measurableSet_open _ (measurable_pi_apply _))
    have := measurable_of_nbhd (fun w => OG P.lam d E w) hO
      (fun O => u ∈ retN O Sum.isLeft P.b v)
    exact measurableSet_setOfPred.2 this
  · unfold gG
    split_ifs
    · exact measurable_const
    · exact measurable_gainC _ (measurable_pi_apply _)

lemma measurable_mT : Measurable fun a : Node q R → ℝ => mT P d a := by
  refine measurable_mbar P _ _ (fun v u => ?_) (fun v u => ?_) _ _
  · have hO : ∀ v u : Node q R, MeasurableSet {a : Node q R → ℝ | u ∈ OT P.lam d a v} := by
      intro v u
      simp only [mem_OT]
      exact (MeasurableSet.const _).inter (measurableSet_open _ (measurable_pi_apply _))
    have := measurable_of_nbhd (fun a : Node q R → ℝ => OT P.lam d a) hO
      (fun O => u ∈ retN O sideT P.b v)
    exact measurableSet_setOfPred.2 this
  · exact measurable_gainC _ (measurable_pi_apply _)

/-! ## Stability -/

/-- The bound on the change of the matching. -/
def Δbound : ℝ := 2 * ((1 + 2*P.b + 4*P.b^2) * (2*P.b+1)^(P.κ+1) : ℕ)

lemma sum_edges_le_vertices (f : V n → V n → ℝ) (hf : ∀ v u, 0 ≤ f v u) :
    ∑ e : Fin n × Fin n, f (.inl e.1) (.inr e.2) ≤ ∑ v, ∑ u, f v u := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  refine le_trans (sum_le_sum fun i _ => ?_)
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _))
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hf _ _)

lemma mG_stable (i : Fin n) (w w' : Fin n × Fin n → ℝ) (h : ∀ e, e.1 ≠ i → w e = w' e) :
    ∑ e, |mG P d E w e - mG P d E w' e| ≤ Δbound P := by
  have hag : ∀ v u : V n, v ≠ .inl i → u ≠ .inl i →
      ∀ _ : v.isLeft = !u.isLeft, w (edgeOf v u) = w' (edgeOf v u) := by
    intro v u hv hu hs
    refine h _ ?_
    rcases v with a | a <;> rcases u with b | b <;> simp at hs
    · exact fun hc => hv (congrArg Sum.inl hc)
    · exact fun hc => hu (congrArg Sum.inl hc)
  have hagO : ∀ v u : V n, v ≠ .inl i → u ≠ .inl i →
      (u ∈ OG P.lam d E w v ↔ u ∈ OG P.lam d E w' v) := by
    intro v u hv hu
    rw [mem_OG, mem_OG]
    refine and_congr_right fun hm => ?_
    have hs : v.isLeft = !u.isLeft := by rw [isLeft_nbr E hm, Bool.not_not]
    rw [hag v u hv hu hs]
  obtain ⟨D, hDc, hDN, hDx⟩ := retN_stable (OG P.lam d E w) Sum.isLeft P.b (OG P.lam d E w')
    (OG_symm _ _) (OG_symm _ _) (OG_side _ _) (OG_side _ _) (.inl i) rfl hagO
  have hg : ∀ v ∉ D, ∀ u ∈ NG P.lam d P.b E w v, gG P.lam d w v u = gG P.lam d w' v u := by
    intro v hv u hu
    obtain ⟨hux, hvx⟩ := hDx v hv u hu
    have hs : v.isLeft = !u.isLeft := by
      rw [OG_side _ _ v u (NG_sub _ _ _ _ hu), Bool.not_not]
    unfold gG
    rw [hag v u hvx hux hs]
  have h1 := sum_abs_mbar_sub P (NG P.lam d P.b E w) (gG P.lam d w) (NG P.lam d P.b E w')
    (gG P.lam d w') D (NG_symm _ _ _) hDN hg
  have h2 := card_ball (NG P.lam d P.b E w) (NG P.lam d P.b E w') D
    (card_NG P.lam P.b w) (card_NG P.lam P.b w') (P.κ+1)
  refine le_trans (sum_edges_le_vertices
    (fun v u => |mbar P (NG P.lam d P.b E w) (gG P.lam d w) v u
      - mbar P (NG P.lam d P.b E w') (gG P.lam d w') v u|) fun _ _ => abs_nonneg _)
    (h1.trans ?_)
  unfold Δbound
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact_mod_cast h2.trans (Nat.mul_le_mul hDc le_rfl)

/-! ## Near-optimality -/

/-- The number of open edge ends, divided by `b`. -/
noncomputable def badX (lam : ℝ) (d b : ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) : ℝ :=
  ∑ v, ((OG lam d E w v).card : ℝ) / b

lemma total_eq (w : Fin n × Fin n → ℝ) :
    total (NG P.lam d P.b E w) (gG P.lam d w)
        (mbar P (NG P.lam d P.b E w) (gG P.lam d w))
      = ∑ e : Fin n × Fin n, gG P.lam d w (.inl e.1) (.inr e.2) * mG P d E w e := by
  set N := NG P.lam d P.b E w
  set g := gG P.lam d w
  have h1 : ∀ v, ∑ u ∈ N v, g v u * mbar P N g v u = ∑ u, g v u * mbar P N g v u := by
    intro v
    refine sum_subset (subset_univ _) fun u _ hu => ?_
    rw [mbar_of_not_mem P N g hu, mul_zero]
  have hll : ∀ i j : Fin n, g (.inl i) (.inl j) = 0 := fun i j => if_pos rfl
  have hrr : ∀ i j : Fin n, g (.inr i) (.inr j) = 0 := fun i j => if_pos rfl
  unfold total
  rw [sum_congr rfl fun v _ => h1 v, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, hll, hrr, zero_mul, sum_const_zero, zero_add, add_zero]
  have h2 : ∑ j, ∑ i, g (.inr j) (.inl i) * mbar P N g (.inr j) (.inl i)
      = ∑ i, ∑ j, g (.inl i) (.inr j) * mbar P N g (.inl i) (.inr j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show g (.inr j) (.inl i) = g (.inl i) (.inr j) from gG_symm _ _ _ _,
      mbar_symm P N g (NG_symm _ _ _) (gG_symm _ _)]
  rw [h2, Fintype.sum_prod_type]
  change _ = ∑ i, ∑ j, g (.inl i) (.inr j) * mbar P N g (.inl i) (.inr j)
  ring

lemma value_le {w : Fin n × Fin n → ℝ} (hw : ∀ e, 0 ≤ w e) :
    penValue P.lam d w (mG P d E w)
      ≤ penCost P.lam d E w + P.lam * badX P.lam d P.b E w + 2 * n * err P := by
  have hb : (0:ℝ) < P.b := by exact_mod_cast P.b1
  have hgain : ∀ e, IsOpenC P.lam d (w e) → gainC P.lam d (w e) = P.lam - d * w e := by
    intro e he
    have h1 : 0 ≤ (d:ℝ) * w e := mul_nonneg (Nat.cast_nonneg d) (hw e)
    unfold IsOpenC at he
    unfold gainC
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  obtain ⟨M, hM, hmin⟩ := exists_mem_eq_inf' (s := matchings E) ⟨∅, empty_mem_matchings E⟩
    fun M => ∑ e ∈ M, (d:ℝ) * w e + P.lam * ((n:ℝ) - M.card)
  have hC : penCost P.lam d E w = ∑ e ∈ M, (d:ℝ) * w e + P.lam * ((n:ℝ) - M.card) := hmin
  obtain ⟨hMs, hMm⟩ := mem_filter.1 hM
  rw [mem_powerset] at hMs
  set N := NG P.lam d P.b E w with hN
  set M' := M.filter fun e => (.inr e.2 : V n) ∈ N (.inl e.1) with hM'
  set Mv : Finset (V n × V n) := M'.image fun e => (.inl e.1, .inr e.2) with hMv
  have hinj : Set.InjOn (fun e : Fin n × Fin n => ((.inl e.1 : V n), (.inr e.2 : V n))) M' := by
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2)
  have hrule := gain_le_rule P N (gG P.lam d w) (NG_symm _ _ _) (card_NG _ _ _) (gG_symm _ _)
    (fun v u _ => gG_nonneg _ _ _ _) (fun v u _ => gG_le P.lam0 _ _ _) Mv
    (fun a ha => by
      obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      exact (mem_filter.1 he).2)
    (fun a ha b hb h => by
      obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hb
      have := (hMm e (mem_filter.1 he).1 f (mem_filter.1 hf).1).1 (Sum.inl.inj h)
      rw [this])
    (fun a ha b hb h => by
      obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hb
      have := (hMm e (mem_filter.1 he).1 f (mem_filter.1 hf).1).2 (Sum.inr.inj h)
      rw [this])
    (fun a ha b hb h => by
      obtain ⟨e, _, rfl⟩ := mem_image.1 ha
      obtain ⟨f, _, rfl⟩ := mem_image.1 hb
      exact Sum.inl_ne_inr h)
  have hMvsum : ∑ a ∈ Mv, gG P.lam d w a.1 a.2 = ∑ e ∈ M', (P.lam - d * w e) := by
    rw [hMv, sum_image hinj]
    refine sum_congr rfl fun e he => ?_
    have h1 := (mem_OG.1 (NG_sub _ _ _ _ (mem_filter.1 he).2)).2
    change (if true = false then 0 else gainC P.lam d (w e)) = _
    rw [if_neg (by decide), hgain e h1]
  have hcard : (Fintype.card (V n) : ℝ) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  rw [hMvsum, total_eq, hcard] at hrule
  have hV : penValue P.lam d w (mG P d E w)
      = P.lam * n - ∑ e, gG P.lam d w (.inl e.1) (.inr e.2) * mG P d E w e := by
    have h1 : ∀ e : Fin n × Fin n, gG P.lam d w (.inl e.1) (.inr e.2) * mG P d E w e
        = P.lam * mG P d E w e - d * w e * mG P d E w e := by
      intro e
      by_cases h0 : mG P d E w e = 0
      · simp [h0]
      have h2 := (mG_open P h0).2
      change (if true = false then 0 else gainC P.lam d (w e)) * _ = _
      rw [if_neg (by decide), hgain e h2]; ring
    rw [sum_congr rfl fun e _ => h1 e, sum_sub_distrib, ← mul_sum]
    unfold penValue
    ring
  -- the edges lost by retention
  set badL : Fin n → ℝ := fun i => ((OG P.lam d E w (.inl i)).card : ℝ) / P.b
  set badR : Fin n → ℝ := fun j => ((OG P.lam d E w (.inr j)).card : ℝ) / P.b
  have hbad : ∀ e ∈ M, P.lam - d * w e ≤ (if (.inr e.2 : V n) ∈ N (.inl e.1) then
      P.lam - d * w e else 0) + P.lam * (badL e.1 + badR e.2) := by
    intro e he
    have hb0 : 0 ≤ P.lam * (badL e.1 + badR e.2) :=
      mul_nonneg P.lam0 (add_nonneg (by positivity) (by positivity))
    split_ifs with hr
    · linarith
    rw [zero_add]
    by_cases ho : IsOpenC P.lam d (w e)
    swap
    · unfold IsOpenC at ho
      linarith
    have h1 : 0 ≤ (d:ℝ) * w e := mul_nonneg (Nat.cast_nonneg d) (hw e)
    have heE := hMs he
    have hmem : (.inr e.2 : V n) ∈ OG P.lam d E w (.inl e.1) :=
      mem_OG.2 ⟨by simp [nbrs, heE], ho⟩
    have big : ∀ s : Finset (V n), P.b < s.card → 1 ≤ (s.card : ℝ) / P.b := by
      intro s hs
      rw [le_div_iff₀ hb, one_mul]
      exact_mod_cast hs.le
    have h2 : 1 ≤ badL e.1 + badR e.2 := by
      by_cases hp : (OG P.lam d E w (.inl e.1)).card ≤ P.b
      swap
      · exact le_add_of_le_of_nonneg (big _ (not_le.1 hp)) (by positivity)
      have hna : ¬ acc (OG P.lam d E w) P.b (.inr e.2) := by
        intro ha
        refine hr ?_
        change (.inr e.2 : V n) ∈ retN (OG P.lam d E w) Sum.isLeft P.b (.inl e.1)
        unfold retN
        simp only [Sum.isLeft_inl, if_true, if_pos hp]
        exact mem_filter.2 ⟨hmem, ha⟩
      unfold acc at hna
      exact le_add_of_nonneg_of_le (by positivity)
        (big _ (lt_of_lt_of_le (not_le.1 hna) (card_filter_le _ _)))
    have := mul_le_mul_of_nonneg_left h2 P.lam0
    linarith
  have hbadsum : ∑ e ∈ M, (badL e.1 + badR e.2) ≤ badX P.lam d P.b E w := by
    have h1 : ∑ e ∈ M, badL e.1 ≤ ∑ i, badL i := by
      rw [← sum_image (f := badL) (g := Prod.fst) fun a ha b hb h => (hMm a ha b hb).1 h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    have h2 : ∑ e ∈ M, badR e.2 ≤ ∑ j, badR j := by
      rw [← sum_image (f := badR) (g := Prod.snd) fun a ha b hb h => (hMm a ha b hb).2 h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    unfold badX
    rw [sum_add_distrib, Fintype.sum_sum_type]
    exact add_le_add h1 h2
  have h3 := sum_le_sum hbad
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← hM'] at h3
  have h4 := mul_le_mul_of_nonneg_left hbadsum P.lam0
  have h5 : ∑ e ∈ M, (P.lam - d * w e) = P.lam * M.card - ∑ e ∈ M, (d:ℝ) * w e := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]
  rw [hV, hC]
  linarith

/-! ## The coupling with the tree -/

variable (e : Fin n × Fin n) (hd : 0 < d) (hE : IsRegular d E) (he : e ∈ E) (hq : q = d - 1)

/-- The costs on the tree read from the costs of the graph and fresh ones. -/
noncomputable def readT (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (lam : ℝ) (d : ℕ)
    (x : (Fin n × Fin n → ℝ) × (Node q R → ℝ)) : Node q R → ℝ :=
  fun y => (selection E e lam d).read (Sum.elim x.1 x.2) ((enum q R).symm y)

open Classical in
lemma readT_eq (lam : ℝ) (w : Fin n × Fin n → ℝ) (z : Node q R → ℝ) (y : Node q R) :
    readT E e lam d (w, z) y =
      if IsQ lam d (readT E e lam d (w, z)) y ∧
          ∀ j < (enum q R).symm y, IsQ lam d (readT E e lam d (w, z)) (enum q R j) →
            fE E e (enum q R j) ≠ fE E e y
      then w (fE E e y) else z y := by
  have h := (selection (q := q) (R := R) E e lam d).read_eq (Sum.elim w z) ((enum q R).symm y)
  have hb : (selection E e lam d).read (Sum.elim w z) ∘ (enum q R).symm
      = readT E e lam d (w, z) := rfl
  change readT E e lam d (w, z) y = Sum.elim w z (selF E e lam d _ _) at h
  rw [h]
  unfold selF
  rw [hb]
  simp only [Equiv.apply_symm_apply]
  split_ifs <;> rfl

lemma fE_root0 : fE E e (root0 : Node q R) = e := rfl
lemma fE_root1 : fE E e (root1 : Node q R) = e := rfl

lemma readT_root (lam : ℝ) (w : Fin n × Fin n → ℝ) (z : Node q R → ℝ) :
    readT E e lam d (w, z) root0 = w e := by
  rw [readT_eq, if_pos, fE_root0]
  refine ⟨⟨by simp [root0, root1], fun h => absurd rfl h⟩, fun j hj hQ => ?_⟩
  have hlen : (enum q R j).2.1.length = 0 := by
    have := enum_mono (q := q) (R := R) hj.le
    simp only [Equiv.apply_symm_apply] at this
    exact Nat.le_zero.1 this
  have hnil := List.length_eq_zero_iff.1 hlen
  have hne : enum q R j ≠ root0 := by
    intro h
    rw [← h, Equiv.symm_apply_apply] at hj
    exact lt_irrefl _ hj
  refine absurd ?_ hQ.1
  generalize enum q R j = x at hnil hne ⊢
  obtain ⟨s, l, hl⟩ := x
  subst hnil
  cases s
  · exact absurd rfl hne
  · rfl

lemma parentN_child {x y : Node q R} (h : IsChild y x) : parentN y = x := by
  obtain ⟨h1, c, h2⟩ := h
  unfold parentN
  split
  · rename_i h'
    rw [h2] at h'
    exact absurd h' (List.cons_ne_nil _ _)
  · rename_i c' l h'
    rw [h2] at h'
    exact Prod.ext h1 (Subtype.ext (List.cons.inj h').2.symm)

include hd hE he hq in
/-- On a child of a reached node, the cost read and the cost in the graph are both closed
or equal, unless there is a collision. -/
lemma agree {lam : ℝ} {w : Fin n × Fin n → ℝ} {z : Node q R → ℝ}
    (hroot : IsOpenC lam d (w e))
    (hcoll : ¬ Coll E e lam d (readT E e lam d (w, z)))
    {x y : Node q R} (hxy : IsChild y x) (hx : Reach lam d (readT E e lam d (w, z)) x) :
    readT E e lam d (w, z) y = w (fE E e y) ∨
      (¬ IsOpenC lam d (readT E e lam d (w, z) y) ∧ ¬ IsOpenC lam d (w (fE E e y))) := by
  classical
  set a := readT E e lam d (w, z) with ha
  have hroot' : IsOpenC lam d (a root0) := by rw [ha, readT_root]; exact hroot
  have hy1 : y ≠ root1 := by
    rintro rfl
    obtain ⟨_, c, h⟩ := hxy
    exact List.cons_ne_nil _ _ h.symm
  have hPy : ParReach lam d a y := fun _ => by rw [parentN_child hxy]; exact hx
  have hQy : IsQ lam d a y := ⟨hy1, hPy⟩
  by_cases hfirst : ∀ j < (enum q R).symm y, IsQ lam d a (enum q R j) →
      fE E e (enum q R j) ≠ fE E e y
  · left
    rw [ha, readT_eq, if_pos]
    exact ⟨hQy, hfirst⟩
  right
  push Not at hfirst
  -- the first node which read this edge
  set F : Finset (Fin (Fintype.card (Node q R))) :=
    {j | IsQ lam d a (enum q R j) ∧ fE E e (enum q R j) = fE E e y} with hF
  obtain ⟨j₁, hj₁, hQ₁, hf₁⟩ := hfirst
  have hFne : F.Nonempty := ⟨j₁, mem_filter.2 ⟨mem_univ _, hQ₁, hf₁⟩⟩
  set j₀ := F.min' hFne with hj₀
  obtain ⟨hQ0, hf0⟩ := (mem_filter.1 (F.min'_mem hFne)).2
  rw [← hj₀] at hQ0 hf0
  set x' := enum q R j₀ with hx'
  have hlt : j₀ < (enum q R).symm y :=
    lt_of_le_of_lt (F.min'_le j₁ (mem_filter.2 ⟨mem_univ _, hQ₁, hf₁⟩)) hj₁
  have hne : x' ≠ y := by
    intro h
    rw [← h, hx', Equiv.symm_apply_apply] at hlt
    exact lt_irrefl _ hlt
  have hax' : a x' = w (fE E e y) := by
    rw [← hf0]
    conv_lhs => rw [ha, readT_eq]
    rw [← ha, if_pos]
    refine ⟨hQ0, fun j hj hQ h => ?_⟩
    rw [hx', Equiv.symm_apply_apply] at hj
    have : j₀ ≤ j := F.min'_le j (mem_filter.2 ⟨mem_univ _, hQ, h.trans hf0⟩)
    exact absurd hj (not_lt.2 this)
  constructor
  · intro ho
    have hy : Reach lam d a y := (reach_child hxy).2 ⟨hx, ho⟩
    exact hcoll (coll_of_same_edge hd hE he hq hroot' hne hQ0.1 hy1 hQ0.2 hPy hf0 (Or.inr hy))
  · intro ho
    have hx'r : Reach lam d a x' := by
      by_cases h : x'.2.1 = []
      · exact (reach_nil h).2 hroot'
      · exact (reach_child (isChild_parentN h)).2 ⟨hQ0.2 h, by rw [hax']; exact ho⟩
    exact hcoll (coll_of_same_edge hd hE he hq hroot' hne hQ0.1 hy1 hQ0.2 hPy hf0 (Or.inl hx'r))

include hd hE he hq in
/-- Unless there is a collision, the rule takes the same value on the graph and on the tree. -/
lemma mG_eq_mT {w : Fin n × Fin n → ℝ} {z : Node q R → ℝ} (hR : P.κ + 3 ≤ R)
    (hroot : IsOpenC P.lam d (w e))
    (hcoll : ¬ Coll E e P.lam d (readT E e P.lam d (w, z))) :
    mG P d E w e = mT P d (readT E e P.lam d (w, z)) := by
  set a := readT E e P.lam d (w, z) with ha
  have hroot' : IsOpenC P.lam d (a root0) := by rw [ha, readT_root]; exact hroot
  have hagree : ∀ {x y : Node q R}, IsChild y x → Reach P.lam d a x →
      a y = w (fE E e y) ∨ (¬ IsOpenC P.lam d (a y) ∧ ¬ IsOpenC P.lam d (w (fE E e y))) :=
    fun hxy hx => agree (z := z) e hd hE he hq hroot hcoll hxy hx
  -- on reached nodes the cost read is the cost of the graph
  have hread : ∀ x : Node q R, Reach P.lam d a x → x ≠ root1 →
      a x = w (fE E e x) ∧ IsOpenC P.lam d (a x) := by
    intro x hx hx1
    by_cases h : x.2.1 = []
    · have hx0 : x = root0 := by
        obtain ⟨s, l, hl⟩ := x
        change l = [] at h
        subst h
        cases s
        · rfl
        · exact absurd rfl hx1
      subst hx0
      exact ⟨by rw [ha, readT_root, fE_root0], hroot'⟩
    · have hc := isChild_parentN h
      obtain ⟨hp, ho⟩ := (reach_child hc).1 hx
      rcases hagree hc hp with h1 | ⟨h1, _⟩
      · exact ⟨h1, ho⟩
      · exact absurd ho h1
  -- the cost of the edge towards the parent
  have hup : ∀ x : Node q R, Reach P.lam d a x →
      a (costNode x (parentN x)) = w (fE E e x) ∧ IsOpenC P.lam d (w (fE E e x))
        ∧ Adj x (parentN x) := by
    intro x hx
    by_cases h : x.2.1 = []
    · have hcost : costNode x (parentN x) = root0 := by
        have h1 : ¬ IsChild (parentN x) x := by
          rintro ⟨_, c, hc⟩
          rw [parentN_nil h] at hc
          exact List.cons_ne_nil _ _ hc.symm
        have h2 : ¬ IsChild x (parentN x) := by
          rintro ⟨_, c, hc⟩
          rw [h] at hc
          exact List.cons_ne_nil _ _ hc.symm
        unfold costNode
        rw [if_neg h1, if_neg h2]
      have hf : fE E e x = e := by
        obtain ⟨s, l, hl⟩ := x
        change l = [] at h
        subst h
        cases s <;> rfl
      refine ⟨by rw [hcost, hf, ha, readT_root], by rw [hf]; exact hroot, ?_⟩
      refine Or.inr (Or.inr ⟨h, ?_, ?_⟩)
      · rw [parentN_nil h]
      · rw [parentN_nil h]
        change x.1 ≠ !x.1
        cases x.1 <;> decide
    · have hc := isChild_parentN h
      have hx1 : x ≠ root1 := fun hc => h (by rw [hc]; rfl)
      obtain ⟨h1, h2⟩ := hread x hx hx1
      have hcost : costNode x (parentN x) = x := by
        have h3 : ¬ IsChild (parentN x) x := by
          rintro ⟨_, c, hc'⟩
          have h4 := parentN_length h
          rw [hc', List.length_cons] at h4
          omega
        unfold costNode
        rw [if_neg h3, if_pos hc]
      exact ⟨by rw [hcost, h1], h1 ▸ h2, Or.inr (Or.inl hc)⟩
  set S : ℕ → Set (Node q R) := fun k => {x | Reach P.lam d a x ∧ x.2.1.length + k ≤ R} with hS
  have hmono : ∀ k, S (k+1) ⊆ S k := fun k x hx => ⟨hx.1, by have := hx.2; omega⟩
  have hiso : ∀ k x, x ∈ S (k+1) →
      (OG P.lam d E w (cur E e x) = (OT P.lam d a x).image (cur E e)
        ∧ Set.InjOn (cur E e) ((OT P.lam d a x : Finset (Node q R)) : Set (Node q R))
        ∧ (cur E e x).isLeft = sideT x)
      ∧ (∀ y ∈ OT P.lam d a x, y ∈ S k
          ∧ gG P.lam d w (cur E e x) (cur E e y) = gT P.lam d a x y) := by
    intro k x hx
    obtain ⟨hxr, hlen⟩ := hx
    obtain ⟨hupc, hupo, hupa⟩ := hup x hxr
    have hOT : ∀ y, y ∈ OT P.lam d a x ↔
        y = parentN x ∨ (IsChild y x ∧ IsOpenC P.lam d (a y)) := by
      intro y
      rw [mem_OT]
      constructor
      · rintro ⟨hadj, ho⟩
        rcases hadj with h | h | ⟨h1, h2, h3⟩
        · right
          refine ⟨h, ?_⟩
          have : costNode x y = y := by unfold costNode; rw [if_pos h]
          rwa [this] at ho
        · exact Or.inl (parentN_child h).symm
        · left
          rw [parentN_nil h1]
          refine Prod.ext ?_ (Subtype.ext h2)
          change y.1 = !x.1
          revert h3
          cases x.1 <;> cases y.1 <;> simp
      · rintro (rfl | ⟨h, ho⟩)
        · exact ⟨hupa, by rw [hupc]; exact hupo⟩
        · have : costNode x y = y := by unfold costNode; rw [if_pos h]
          exact ⟨Or.inl h, by rwa [this]⟩
    have hpar : cur E e (parentN x) = par E e x := cur_parentN x
    have hparmem := par_mem hd hE he hq x
    have hfy : ∀ y, IsChild y x → edgeOf (cur E e x) (cur E e y) = fE E e y := by
      intro y hy
      have h1 := mem_of_mem_erase (cur_child hd hE he hq hy)
      unfold fE
      rw [par_child hy, edgeOf_comm (isLeft_nbr E h1)]
    refine ⟨⟨?_, ?_, isLeft_cur hd hE he hq x⟩, fun y hy => ?_⟩
    · ext u
      rw [mem_OG, mem_image]
      constructor
      · rintro ⟨hu, ho⟩
        by_cases hup' : u = par E e x
        · exact ⟨parentN x, (hOT _).2 (Or.inl rfl), hpar.trans hup'.symm⟩
        obtain ⟨c, hc⟩ := chV_surj (q := q) hd hE hq (x := walk E e q x.1 x.2.1) hparmem
          (mem_erase.2 ⟨hup', hu⟩)
        have hl : (c :: x.2.1).length ≤ R := by rw [List.length_cons]; omega
        set y : Node q R := (x.1, ⟨c :: x.2.1, hl⟩) with hy
        have hyc : IsChild y x := ⟨rfl, c, rfl⟩
        have hcy : cur E e y = u := hc
        refine ⟨y, (hOT y).2 (Or.inr ⟨hyc, ?_⟩), hcy⟩
        rw [← hcy, hfy y hyc] at ho
        rcases hagree hyc hxr with h1 | ⟨_, h2⟩
        · rw [h1]; exact ho
        · exact absurd ho h2
      · rintro ⟨y, hy, rfl⟩
        rcases (hOT y).1 hy with rfl | ⟨hyc, ho⟩
        · rw [hpar]
          exact ⟨hparmem, hupo⟩
        · refine ⟨mem_of_mem_erase (cur_child hd hE he hq hyc), ?_⟩
          rw [hfy y hyc]
          rcases hagree hyc hxr with h1 | ⟨h1, _⟩
          · rwa [← h1]
          · exact absurd ho h1
    · intro y hy y' hy' h
      rcases (hOT y).1 (mem_coe.1 hy) with h1 | ⟨h1, _⟩ <;>
        rcases (hOT y').1 (mem_coe.1 hy') with h2 | ⟨h2, _⟩
      · rw [h1, h2]
      · rw [h1, hpar] at h
        exact absurd h.symm (ne_of_mem_erase (cur_child hd hE he hq h2))
      · rw [h2, hpar] at h
        exact absurd h (ne_of_mem_erase (cur_child hd hE he hq h1))
      · exact child_inj hd hE he hq h1 h2 h
    · rcases (hOT y).1 hy with rfl | ⟨hyc, ho⟩
      · refine ⟨⟨reach_parentN hroot' fun _ => ?_, ?_⟩, ?_⟩
        · by_cases h : x.2.1 = []
          · rw [parentN_nil h]; exact (reach_nil rfl).2 hroot'
          · exact ((reach_child (isChild_parentN h)).1 hxr).1
        · have : (parentN x).2.1.length ≤ x.2.1.length := by
            by_cases h : x.2.1 = []
            · rw [parentN_nil h]; exact Nat.zero_le _
            · exact (parentN_length h).le
          omega
        · have hs : (cur E e x).isLeft ≠ (par E e x).isLeft := by
            rw [isLeft_nbr E hparmem]
            cases (cur E e x).isLeft <;> decide
          have hed : edgeOf (cur E e x) (par E e x) = fE E e x := rfl
          rw [hpar]
          unfold gG gT
          rw [if_neg hs, hed, hupc]
      · have hyr : Reach P.lam d a y := (reach_child hyc).2 ⟨hxr, ho⟩
        have hylen : y.2.1.length = x.2.1.length + 1 := by
          obtain ⟨_, c, hc⟩ := hyc
          rw [hc, List.length_cons]
        refine ⟨⟨hyr, by omega⟩, ?_⟩
        have h1 := mem_of_mem_erase (cur_child hd hE he hq hyc)
        have hs : (cur E e x).isLeft ≠ (cur E e y).isLeft := by
          rw [isLeft_nbr E h1]
          cases (cur E e x).isLeft <;> decide
        have hcost : costNode x y = y := by unfold costNode; rw [if_pos hyc]
        unfold gG gT
        rw [if_neg hs, hfy y hyc, hcost]
        rcases hagree hyc hxr with h2 | ⟨h2, _⟩
        · rw [h2]
        · exact absurd ho h2
  -- retention commutes with the covering map
  have hret : ∀ x ∈ S 3, NG P.lam d P.b E w (cur E e x)
      = (NT P.lam d P.b a x).image (cur E e) := fun x hx =>
    retN_cover (OT P.lam d a) sideT P.b (OG P.lam d E w) Sum.isLeft (cur E e) S hmono
      (fun k v hv u hu => ((hiso k v hv).2 u hu).1) (fun k v hv => (hiso k v hv).1) hx
  have h0 : (root0 : Node q R) ∈ S (P.κ+3) := by
    refine ⟨(reach_nil rfl).2 hroot', ?_⟩
    change 0 + (P.κ+3) ≤ R
    omega
  have hmon : ∀ i j, i ≤ j → S j ⊆ S i := fun i j h => antitone_nat_of_succ_le (f := S) hmono h
  have hr3 : (root0 : Node q R) ∈ S 3 := hmon _ _ (by omega) h0
  change mbar P (NG P.lam d P.b E w) (gG P.lam d w) (cur E e (root0 : Node q R))
      (cur E e (root1 : Node q R))
    = mbar P (NT P.lam d P.b a) (gT P.lam d a) root0 root1
  by_cases hr : (root1 : Node q R) ∈ NT P.lam d P.b a root0
  swap
  · rw [mbar_of_not_mem P (NT P.lam d P.b a) _ hr, mbar_of_not_mem]
    rw [hret _ hr3, mem_image]
    rintro ⟨y, hy, hc⟩
    have h1 : (root1 : Node q R) ∈ OT P.lam d a root0 := by
      refine mem_OT.2 ⟨Or.inr (Or.inr ⟨rfl, rfl, Bool.false_ne_true⟩), ?_⟩
      have : costNode (root0 : Node q R) root1 = root0 := by
        have h1 : ¬ IsChild (root1 : Node q R) root0 := by
          rintro ⟨_, c, h⟩; exact List.cons_ne_nil _ _ h.symm
        have h2 : ¬ IsChild (root0 : Node q R) root1 := by
          rintro ⟨_, c, h⟩; exact List.cons_ne_nil _ _ h.symm
        unfold costNode
        rw [if_neg h1, if_neg h2]
      rw [this]; exact hroot'
    have h2 := (hiso 2 _ hr3).1.2.1 (mem_coe.2 (retN_subset _ _ _ _ hy)) (mem_coe.2 h1) hc
    exact hr (h2 ▸ hy)
  refine cover_mbar P (NT P.lam d P.b a) (gT P.lam d a) (NG P.lam d P.b E w) (gG P.lam d w)
    (cur E e) (fun k => S (k+2)) (fun k => hmono _) (fun k v hv u hu => ?_) (fun k v hv => ?_)
    ?_ hr
  · exact ((hiso (k+2) v hv).2 u (retN_subset _ _ _ _ hu)).1
  · have hv3 : v ∈ S 3 := hmon _ _ (by omega) hv
    have hsub : NT P.lam d P.b a v ⊆ OT P.lam d a v := retN_subset _ _ _ _
    refine ⟨hret v hv3, ?_, fun u hu => ((hiso (k+2) v hv).2 u (hsub hu)).2⟩
    exact (hiso (k+2) v hv).1.2.1.mono (by exact_mod_cast hsub)
  · exact hmon _ _ (by omega) h0

include hd hE he hq in
lemma abs_mG_sub_mT {w : Fin n × Fin n → ℝ} {z : Node q R → ℝ} (hR : P.κ + 3 ≤ R) :
    |mG P d E w e - mT P d (readT E e P.lam d (w, z))|
      ≤ {a : Node q R → ℝ | Coll E e P.lam d a}.indicator 1 (readT E e P.lam d (w, z)) := by
  set a := readT E e P.lam d (w, z) with ha
  have hind : 0 ≤ {a : Node q R → ℝ | Coll E e P.lam d a}.indicator (1 : (Node q R → ℝ) → ℝ) a :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hroot : IsOpenC P.lam d (w e)
  swap
  · have h1 : mG P d E w e = 0 := by
      by_contra h
      exact hroot (mG_open P h).2
    have h2 : mT P d a = 0 := by
      refine mbar_of_not_mem _ _ _ fun h => hroot ?_
      have h3 := (mem_OT.1 (retN_subset _ _ _ _ h)).2
      have : costNode (root0 : Node q R) root1 = root0 := by
        have h1 : ¬ IsChild (root1 : Node q R) root0 := by
          rintro ⟨_, c, h⟩; exact List.cons_ne_nil _ _ h.symm
        have h2 : ¬ IsChild (root0 : Node q R) root1 := by
          rintro ⟨_, c, h⟩; exact List.cons_ne_nil _ _ h.symm
        unfold costNode
        rw [if_neg h1, if_neg h2]
      rwa [this, ha, readT_root] at h3
    rwa [h1, h2, sub_self, abs_zero]
  by_cases hc : Coll E e P.lam d a
  swap
  · rw [mG_eq_mT P e hd hE he hq hR hroot hc, sub_self, abs_zero]; exact hind
  rw [Set.indicator_of_mem hc, Pi.one_apply, abs_le]
  have h1 := mG_nonneg P (d := d) (E := E) w e
  have h2 := mG_le_one P (d := d) (E := E) w e
  have h3 : 0 ≤ mT P d a := mbar_nonneg _ _ _ _ _
  have h4 : mT P d a ≤ 1 := mbar_le_one _ _ _ _ _
  constructor <;> linarith

/-! ## The probability of a collision -/

/-- I.i.d. costs on the tree. -/
noncomputable def treeLaw (q R : ℕ) : Measure (Node q R → ℝ) := Measure.pi fun _ => expMeasure 1

instance : IsProbabilityMeasure (treeLaw q R) := by unfold treeLaw; infer_instance

lemma measurePreserving_readT (lam : ℝ) :
    MeasurePreserving (readT (q := q) (R := R) E e lam d)
      ((costLaw n).prod (treeLaw q R)) (treeLaw q R) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : (Fin n × Fin n) ⊕ Node q R => expMeasure 1)
  have h2 : MeasurePreserving (selection (q := q) (R := R) E e lam d).read
      (Measure.pi fun _ : (Fin n × Fin n) ⊕ Node q R => expMeasure 1)
      (Measure.pi fun _ : Fin (Fintype.card (Node q R)) => expMeasure 1) :=
    ⟨Selection.measurable_read _, map_read _ _⟩
  have h3 := measurePreserving_piCongrLeft (fun _ : Node q R => expMeasure (1:ℝ)) (enum q R)
  have h := (h3.comp h2).comp h1
  unfold costLaw treeLaw
  convert h using 1
  funext x y
  change (selection E e lam d).read (Sum.elim x.1 x.2) ((enum q R).symm y)
    = (MeasurableEquiv.piCongrLeft (fun _ : Node q R => ℝ) (enum q R))
        ((selection E e lam d).read
          ((MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin n × Fin n) ⊕ Node q R => ℝ).symm x)) y
  have h4 : (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin n × Fin n) ⊕ Node q R => ℝ).symm x
      = Sum.elim x.1 x.2 := by
    funext s; cases s <;> rfl
  rw [h4]
  have h5 := MeasurableEquiv.piCongrLeft_apply_apply (e := enum q R)
    (β := fun _ : Node q R => ℝ)
    ((selection E e lam d).read (Sum.elim x.1 x.2)) ((enum q R).symm y)
  rw [Equiv.apply_symm_apply] at h5
  exact h5.symm

lemma measure_open_le {lam : ℝ} (hlam : 0 ≤ lam) (hd : 0 < d) (U : Finset (Node q R)) :
    (treeLaw q R).real {a | ∀ u ∈ U, IsOpenC lam d (a u)} ≤ (min 1 (lam / d)) ^ U.card := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : {a : Node q R → ℝ | ∀ u ∈ U, IsOpenC lam d (a u)}
      = Set.pi Set.univ fun u => if u ∈ U then Set.Iic (lam / d) else Set.univ := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
    refine forall_congr' fun u => ?_
    by_cases hu : u ∈ U
    · simp only [hu, forall_true_left, if_true, Set.mem_Iic, IsOpenC]
      rw [le_div_iff₀ hd', mul_comm]
    · simp [hu]
  have h2 : (expMeasure 1).real (Set.Iic (lam / d)) ≤ min 1 (lam / d) := by
    refine le_min measureReal_le_one ?_
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos, if_pos (by positivity)]
    have := Real.add_one_le_exp (-(1 * (lam / d)))
    linarith
  rw [h1, measureReal_def, treeLaw, Measure.pi_pi, ENNReal.toReal_prod]
  have h3 : ∀ u : Node q R, ((expMeasure 1) (if u ∈ U then Set.Iic (lam / d) else Set.univ)).toReal
      = if u ∈ U then (expMeasure 1).real (Set.Iic (lam / d)) else 1 := by
    intro u
    split_ifs
    · rfl
    · rw [measure_univ, ENNReal.toReal_one]
  rw [prod_congr rfl fun u _ => h3 u, prod_ite_mem, univ_inter, prod_const]
  exact pow_le_pow_left₀ measureReal_nonneg h2 _

/-- The constant of the collision bound. -/
noncomputable def Ccoll (lam : ℝ) (R : ℕ) : ℝ :=
  (2 * (R+1) * max 1 lam ^ R) * (2 * (R+1) * ((R+1) * max 1 lam ^ R))

lemma sum_word_le (f : Word q R → ℝ) (hf : ∀ l, 0 ≤ f l)
    {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (h : Word q R → ι)
    (hinj : Function.Injective h) (hfg : ∀ l, f l ≤ g (h l)) : ∑ l, f l ≤ ∑ i, g i := by
  classical
  refine (sum_le_sum fun l _ => hfg l).trans ?_
  rw [← sum_image (f := g) (g := h) fun a _ b _ hab => hinj hab]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg i

lemma sum_vectors_le {p Λ : ℝ} (hp : 0 ≤ p) (hΛ : 1 ≤ Λ) (hqp : (q:ℝ) * p ≤ Λ) :
    ∑ m : Σ k : Fin (R+1), (Fin k → Fin q), p ^ (m.1:ℕ) ≤ (R+1) * Λ ^ R := by
  rw [Fintype.sum_sigma]
  have h1 : ∀ k : Fin (R+1), ∑ _t : Fin k → Fin q, p ^ (k:ℕ) ≤ Λ ^ R := by
    intro k
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hqp _).trans
      (pow_le_pow_right₀ hΛ (Nat.le_of_lt_succ k.2))
  refine (sum_le_sum fun k _ => h1 k).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]

/-- Every word of length at most `R` is an enumerated vector. -/
noncomputable def toVec (l : List (Fin q)) (h : l.length ≤ R) :
    Σ k : Fin (R+1), (Fin k → Fin q) :=
  ⟨⟨l.length, Nat.lt_succ_of_le h⟩, l.get⟩

lemma toVec_eq {l l' : List (Fin q)} {h : l.length ≤ R} {h' : l'.length ≤ R}
    (heq : toVec (R := R) l h = toVec l' h') : l = l' := by
  have := congrArg (fun s : Σ k : Fin (R+1), (Fin k → Fin q) => List.ofFn s.2) heq
  simpa [toVec] using this

lemma sum_path {p Λ : ℝ} (hp : 0 ≤ p) (hΛ : 1 ≤ Λ) (hqp : (q:ℝ) * p ≤ Λ) :
    ∑ x : Node q R, p ^ x.2.1.length ≤ 2 * ((R+1) * Λ ^ R) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ _s : Bool, ∑ l : Word q R, p ^ l.1.length ≤ (R+1) * Λ ^ R := by
    intro _
    refine le_trans ?_ (sum_vectors_le hp hΛ hqp)
    refine sum_word_le _ (fun _ => pow_nonneg hp _)
      (fun m : Σ k : Fin (R+1), (Fin k → Fin q) => p ^ (m.1:ℕ)) (fun _ => pow_nonneg hp _)
      (fun l => toVec l.1 l.2) (fun a b h => Subtype.ext (toVec_eq h)) fun l => le_rfl
  refine (sum_le_sum fun s _ => h1 s).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]

open Classical in
/-- Length of the longest common suffix. -/
noncomputable def lcs (x z : Node q R) : ℕ :=
  if x.1 = z.1 then
    Nat.findGreatest (fun k => z.2.1.drop (z.2.1.length - k) <:+ x.2.1) z.2.1.length
  else 0

lemma lcs_spec (x z : Node q R) : lcs x z ≤ z.2.1.length ∧
    z.2.1.drop (z.2.1.length - lcs x z) <:+ x.2.1 := by
  classical
  have h0 : z.2.1.drop (z.2.1.length - 0) <:+ x.2.1 := by simp
  unfold lcs
  split_ifs
  · exact ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (m := 0)
      (P := fun k => z.2.1.drop (z.2.1.length - k) <:+ x.2.1) (Nat.zero_le _) h0⟩
  · exact ⟨Nat.zero_le _, h0⟩

lemma card_path_union (x z : Node q R) :
    1 + x.2.1.length + (z.2.1.length - lcs x z) ≤ (path x ∪ path z).card := by
  classical
  have suf : ∀ (w : Node q R) (k : ℕ), k ≤ w.2.1.length →
      (w.2.1.drop (w.2.1.length - k)).length = k := by
    intro w k hk
    rw [List.length_drop]; omega
  set mk : Node q R → ℕ → Node q R := fun w k =>
    (w.1, ⟨w.2.1.drop (w.2.1.length - k), le_trans (by simp) w.2.2⟩) with hmk
  have hinj : ∀ w : Node q R, ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ w.2.1.length) →
      Set.InjOn (mk w) s := by
    intro w s hs a ha b hb h
    have := congrArg (fun y : Node q R => y.2.1.length) h
    simp only [hmk, suf w a (hs a ha), suf w b (hs b hb)] at this
    exact this
  have hmem : ∀ w : Node q R, ∀ k, 1 ≤ k → k ≤ w.2.1.length → mk w k ∈ path w := by
    intro w k h1 h2
    refine mem_path.2 (Or.inr ⟨rfl, ?_, List.drop_suffix _ _⟩)
    intro h
    have := suf w k h2
    simp only [hmk] at h
    rw [h, List.length_nil] at this
    omega
  set A := insert (root0 : Node q R) ((Finset.Ioc 0 x.2.1.length).image (mk x)) with hA
  set B := (Finset.Ioc (lcs x z) z.2.1.length).image (mk z) with hB
  have hAs : A ⊆ path x := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact mem_path.2 (Or.inl rfl)
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
    rw [Finset.mem_Ioc] at hk
    exact hmem x k (by omega) hk.2
  have hBs : B ⊆ path z := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
    rw [Finset.mem_Ioc] at hk
    exact hmem z k (by omega) hk.2
  have hdisj : Disjoint A B := by
    rw [disjoint_right]
    intro y hy hyA
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    rcases mem_path.1 (hAs hyA) with h | ⟨h1, _, h3⟩
    · have := congrArg (fun y : Node q R => y.2.1.length) h
      simp only [hmk, suf z k hk.2, root0, List.length_nil] at this
      omega
    · have hxz : x.1 = z.1 := h1.symm
      have : k ≤ lcs x z := by
        unfold lcs
        rw [if_pos hxz]
        exact Nat.le_findGreatest hk.2 h3
      omega
  have hAc : A.card = 1 + x.2.1.length := by
    rw [hA, card_insert_of_notMem, card_image_of_injOn, Nat.card_Ioc]
    · omega
    · exact hinj x _ fun k hk => (Finset.mem_Ioc.1 hk).2
    · intro h
      obtain ⟨k, hk, hk'⟩ := mem_image.1 h
      rw [Finset.mem_Ioc] at hk
      have := congrArg (fun y : Node q R => y.2.1.length) hk'
      simp only [hmk, suf x k hk.2, root0, List.length_nil] at this
      omega
  have hBc : B.card = z.2.1.length - lcs x z := by
    rw [hB, card_image_of_injOn, Nat.card_Ioc]
    exact hinj z _ fun k hk => (Finset.mem_Ioc.1 hk).2
  rw [← hAc, ← hBc, ← card_union_of_disjoint hdisj]
  exact card_le_card (union_subset_union hAs hBs)

lemma sum_branch {p Λ : ℝ} (hp : 0 ≤ p) (hΛ : 1 ≤ Λ) (hqp : (q:ℝ) * p ≤ Λ) (x : Node q R) :
    ∑ z : Node q R, p ^ (z.2.1.length - lcs x z) ≤ 2 * ((R+1) * ((R+1) * Λ ^ R)) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ s : Bool, ∑ l : Word q R, p ^ (l.1.length - lcs x (s, l))
      ≤ (R+1) * ((R+1) * Λ ^ R) := by
    intro s
    set g : Fin (R+1) × (Σ k : Fin (R+1), (Fin k → Fin q)) → ℝ := fun i => p ^ (i.2.1:ℕ) with hg
    have hlen : ∀ l : Word q R, lcs x (s, l) < R+1 := fun l =>
      Nat.lt_succ_of_le (le_trans (lcs_spec x (s, l)).1 l.2)
    have htake : ∀ l : Word q R, (l.1.take (l.1.length - lcs x (s, l))).length
        = l.1.length - lcs x (s, l) := by
      intro l; rw [List.length_take]; omega
    set h : Word q R → Fin (R+1) × (Σ k : Fin (R+1), (Fin k → Fin q)) := fun l =>
      (⟨lcs x (s, l), hlen l⟩, toVec (l.1.take (l.1.length - lcs x (s, l)))
        (le_trans (List.length_take_le' _ _) l.2)) with hh
    have hrec : ∀ l : Word q R, l.1 = l.1.take (l.1.length - lcs x (s, l))
        ++ x.2.1.drop (x.2.1.length - lcs x (s, l)) := by
      intro l
      obtain ⟨h1, h2⟩ := lcs_spec x (s, l)
      have h3 := List.suffix_iff_eq_drop.1 h2
      have h4 : (l.1.drop (l.1.length - lcs x (s, l))).length = lcs x (s, l) := by
        rw [List.length_drop]
        change lcs x (s, l) ≤ l.1.length at h1
        omega
      change l.1.drop (l.1.length - lcs x (s, l)) = _ at h3
      rw [h4] at h3
      rw [← h3, List.take_append_drop]
    have hinj : Function.Injective h := by
      intro a b hab
      simp only [hh, Prod.mk.injEq, Fin.mk.injEq] at hab
      obtain ⟨h1, h2⟩ := hab
      have h3 := toVec_eq h2
      refine Subtype.ext ?_
      rw [hrec a, hrec b, h3, h1]
    have hbound := sum_word_le (fun l : Word q R => p ^ (l.1.length - lcs x (s, l)))
      (fun _ => pow_nonneg hp _) g (fun _ => pow_nonneg hp _) h hinj fun l => by
        refine le_of_eq ?_
        change _ = p ^ (l.1.take (l.1.length - lcs x (s, l))).length
        rw [htake]
    refine hbound.trans ?_
    rw [hg, Fintype.sum_prod_type]
    refine (sum_le_sum fun _ _ => sum_vectors_le hp hΛ hqp).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
  refine (sum_le_sum fun s _ => h1 s).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]

include hd hE he hq in
/-- A collision has probability `O(1/d²)`. -/
lemma coll_prob {lam : ℝ} (hlam : 0 ≤ lam) :
    (treeLaw q R).real {a | Coll E e lam d a} ≤ (lam / d) ^ 2 * Ccoll lam R := by
  classical
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  set p : ℝ := min 1 (lam / d) with hp
  have hp0 : 0 ≤ p := le_min zero_le_one (by positivity)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hpd : p ≤ lam / d := min_le_right _ _
  set Λ := max 1 lam with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hqp : (q:ℝ) * p ≤ Λ := by
    have h1 : (q:ℝ) ≤ d := by rw [hq]; exact_mod_cast Nat.sub_le _ _
    refine (mul_le_mul h1 hpd hp0 hd'.le).trans ?_
    rw [mul_div_cancel₀ _ hd'.ne']
    exact le_max_right _ _
  set kids : Node q R → Node q R → Finset (Node q R) := fun x z =>
    {y | IsChild y z ∧ cur E e y = cur E e x ∧ y ≠ x ∧ x.2.1.length ≤ y.2.1.length} with hkids
  have hsub : {a | Coll E e lam d a} ⊆ ⋃ x ∈ (univ : Finset (Node q R)),
      ⋃ z ∈ (univ : Finset (Node q R)), ⋃ y ∈ kids x z,
        {a : Node q R → ℝ | ∀ u ∈ path x ∪ path z ∪ {y}, IsOpenC lam d (a u)} := by
    intro a ha
    obtain ⟨x, y, hxy, hx, hy, hc⟩ := ha
    have key : ∀ x y : Node q R, x ≠ y → Reach lam d a x → Reach lam d a y →
        cur E e x = cur E e y → x.2.1.length ≤ y.2.1.length →
        a ∈ ⋃ x ∈ (univ : Finset (Node q R)), ⋃ z ∈ (univ : Finset (Node q R)),
          ⋃ y ∈ kids x z,
            {a : Node q R → ℝ | ∀ u ∈ path x ∪ path z ∪ {y}, IsOpenC lam d (a u)} := by
      intro x y hxy hx hy hc hlen
      have hyl : y.2.1 ≠ [] := by
        intro h
        have hxl : x.2.1 = [] := by
          rw [h, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
          exact hlen
        refine hxy (Prod.ext ?_ (Subtype.ext (hxl.trans h.symm)))
        unfold cur at hc
        rw [h, hxl] at hc
        change rootV e x.1 = rootV e y.1 at hc
        revert hc
        cases x.1 <;> cases y.1 <;> simp [rootV]
      have hyc := isChild_parentN hyl
      obtain ⟨hz, ho⟩ := (reach_child hyc).1 hy
      refine Set.mem_iUnion₂.2 ⟨x, mem_univ _, Set.mem_iUnion₂.2 ⟨parentN y, mem_univ _,
        Set.mem_iUnion₂.2 ⟨y, ?_, ?_⟩⟩⟩
      · exact mem_filter.2 ⟨mem_univ _, hyc, hc.symm, hxy.symm, hlen⟩
      · intro u hu
        rcases mem_union.1 hu with hu | hu
        · rcases mem_union.1 hu with hu | hu
          · exact hx u hu
          · exact hz u hu
        · rw [mem_singleton.1 hu]; exact ho
    rcases le_total x.2.1.length y.2.1.length with h | h
    · exact key x y hxy hx hy hc h
    · exact key y x hxy.symm hy hx hc.symm h
  have hterm : ∀ x z : Node q R, ∑ y ∈ kids x z,
      (treeLaw q R).real {a | ∀ u ∈ path x ∪ path z ∪ {y}, IsOpenC lam d (a u)}
      ≤ p ^ 2 * (p ^ x.2.1.length * p ^ (z.2.1.length - lcs x z)) := by
    intro x z
    have h1 : (kids x z).card ≤ 1 := by
      refine card_le_one.2 fun y hy y' hy' => ?_
      obtain ⟨_, h1, h2, _⟩ := mem_filter.1 hy
      obtain ⟨_, h1', h2', _⟩ := mem_filter.1 hy'
      exact child_inj hd hE he hq h1 h1' (h2.trans h2'.symm)
    have h2 : ∀ y ∈ kids x z,
        (treeLaw q R).real {a | ∀ u ∈ path x ∪ path z ∪ {y}, IsOpenC lam d (a u)}
          ≤ p ^ 2 * (p ^ x.2.1.length * p ^ (z.2.1.length - lcs x z)) := by
      intro y hy
      obtain ⟨_, hyc, _, hne, hlen⟩ := mem_filter.1 hy
      have hylen : y.2.1.length = z.2.1.length + 1 := by
        obtain ⟨_, c, hc⟩ := hyc
        rw [hc, List.length_cons]
      have hyx : y ∉ path x := by
        intro h
        rcases mem_path.1 h with h | ⟨h1, _, h3⟩
        · rw [h] at hylen
          change 0 = z.2.1.length + 1 at hylen
          omega
        · exact hne (Prod.ext h1 (Subtype.ext
            (h3.eq_of_length (le_antisymm h3.length_le hlen))))
      have hyz : y ∉ path z := fun h => by
        have := path_length h
        omega
      have hcard : 2 + x.2.1.length + (z.2.1.length - lcs x z)
          ≤ (path x ∪ path z ∪ {y}).card := by
        rw [union_comm _ {y}, ← insert_eq, card_insert_of_notMem]
        · have := card_path_union x z
          omega
        · rw [mem_union, not_or]; exact ⟨hyx, hyz⟩
      refine (measure_open_le hlam hd _).trans ?_
      rw [← hp, ← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one hp0 hp1 (by omega)
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast h1)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun x _ => (measureReal_biUnion_finset_le _ _).trans
    (sum_le_sum fun z _ => (measureReal_biUnion_finset_le _ _).trans (hterm x z))).trans ?_
  have h3 : ∀ x : Node q R, ∑ z : Node q R,
      p ^ 2 * (p ^ x.2.1.length * p ^ (z.2.1.length - lcs x z))
      ≤ p ^ 2 * (p ^ x.2.1.length * (2 * ((R+1) * ((R+1) * Λ ^ R)))) := by
    intro x
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_branch hp0 hΛ1 hqp x)
      (pow_nonneg hp0 _)) (by positivity)
  refine (sum_le_sum fun x _ => h3 x).trans ?_
  rw [← mul_sum, ← sum_mul]
  refine mul_le_mul (pow_le_pow_left₀ hp0 hpd 2) ?_ (mul_nonneg
    (sum_nonneg fun _ _ => pow_nonneg hp0 _) (by positivity)) (by positivity)
  refine (mul_le_mul_of_nonneg_right (sum_path hp0 hΛ1 hqp) (by positivity)).trans_eq ?_
  unfold Ccoll
  rw [← hΛ]
  ring

end RandomAssignment.LocalRule
