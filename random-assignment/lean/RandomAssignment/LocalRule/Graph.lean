module

public import RandomAssignment.LocalRule.Descent
public import RandomAssignment.Basic
public import RandomAssignment.Centres

/-!
# The rule on a graph: retention of bounded degree, stability, matchings

Edges of cost at most `lam / d` are *open*. A left vertex with at most `b` open edges
proposes them; a right vertex with at most `b` proposals accepts them. The retained graph
has degrees at most `b`, and the rule of `Descent.lean` is applied to it.
-/

@[expose] public section

open Finset Real MeasureTheory

namespace RandomAssignment.LocalRule

/-! ## Retention -/

section Retention

variable {W : Type*} [DecidableEq W] (O : W → Finset W) (side : W → Bool) (b : ℕ)

def acc (v : W) : Prop := ((O v).filter fun l => (O l).card ≤ b).card ≤ b

instance (v : W) : Decidable (acc O b v) := by unfold acc; infer_instance

/-- The retained neighbours. -/
def retN (v : W) : Finset W :=
  if side v then (if (O v).card ≤ b then (O v).filter (acc O b) else ∅)
  else (if acc O b v then (O v).filter fun l => (O l).card ≤ b else ∅)

lemma retN_subset (v : W) : retN O side b v ⊆ O v := by
  unfold retN
  split_ifs <;> first | exact filter_subset _ _ | exact empty_subset _

lemma card_retN (v : W) : (retN O side b v).card ≤ b := by
  unfold retN
  split_ifs with _ h h
  · exact (card_filter_le _ _).trans h
  · exact Nat.zero_le _
  · exact h
  · exact Nat.zero_le _

lemma retN_symm (hO : ∀ v u, u ∈ O v ↔ v ∈ O u) (hs : ∀ v, ∀ u ∈ O v, side u = !side v)
    (v u : W) : u ∈ retN O side b v ↔ v ∈ retN O side b u := by
  have key : ∀ v u, u ∈ retN O side b v → v ∈ retN O side b u := by
    intro v u h
    have huv : u ∈ O v := retN_subset O side b v h
    have hvu : v ∈ O u := (hO v u).1 huv
    have hsu := hs v u huv
    unfold retN at h ⊢
    cases hv : side v
    · rw [hv] at h hsu
      simp only [Bool.false_eq_true, if_false] at h
      split_ifs at h with ha
      · rw [mem_filter] at h
        rw [hsu]
        simp only [Bool.not_false, if_true, if_pos h.2]
        exact mem_filter.2 ⟨hvu, ha⟩
      · exact absurd h (notMem_empty _)
    · rw [hv] at h hsu
      simp only [if_true] at h
      split_ifs at h with hp
      · rw [mem_filter] at h
        rw [hsu]
        simp only [Bool.not_true, Bool.false_eq_true, if_false, if_pos h.2]
        exact mem_filter.2 ⟨hvu, hp⟩
      · exact absurd h (notMem_empty _)
  exact ⟨key v u, key u v⟩

/-- Retention commutes with local isomorphisms. -/
lemma retN_cover {W' : Type*} [DecidableEq W'] (O' : W' → Finset W') (side' : W' → Bool)
    (φ : W → W') (S : ℕ → Set W) (hmono : ∀ k, S (k+1) ⊆ S k)
    (hnb : ∀ k v, v ∈ S (k+1) → ∀ u ∈ O v, u ∈ S k)
    (hiso : ∀ k v, v ∈ S (k+1) → O' (φ v) = (O v).image φ ∧ Set.InjOn φ (O v) ∧
      side' (φ v) = side v)
    {v : W} (hv : v ∈ S 3) : retN O' side' b (φ v) = (retN O side b v).image φ := by
  have card1 : ∀ w ∈ S 1, (O' (φ w)).card = (O w).card := by
    intro w hw
    obtain ⟨h1, h2, _⟩ := hiso 0 w hw
    rw [h1, card_image_of_injOn h2]
  have filt : ∀ w ∈ S 2, (O' (φ w)).filter (fun l => (O' l).card ≤ b)
      = ((O w).filter fun l => (O l).card ≤ b).image φ := by
    intro w hw
    obtain ⟨h1, _, _⟩ := hiso 1 w hw
    rw [h1, filter_image]
    congr 1
    refine filter_congr fun u hu => ?_
    rw [card1 u (hnb 1 w hw u hu)]
  have acc2 : ∀ w ∈ S 2, (acc O' b (φ w) ↔ acc O b w) := by
    intro w hw
    unfold acc
    rw [filt w hw, card_image_of_injOn]
    exact (hiso 1 w hw).2.1.mono (by exact_mod_cast filter_subset _ _)
  have h2 : v ∈ S 2 := hmono 2 hv
  have h1 : v ∈ S 1 := hmono 1 h2
  obtain ⟨hO, _, hs⟩ := hiso 2 v hv
  have hacc : (O' (φ v)).filter (acc O' b) = ((O v).filter (acc O b)).image φ := by
    rw [hO, filter_image]
    congr 1
    exact filter_congr fun u hu => acc2 u (hnb 2 v hv u hu)
  unfold retN
  rw [hs]
  cases side v
  · simp only [Bool.false_eq_true, if_false, acc2 v h2]
    split_ifs
    · exact filt v h2
    · rfl
  · simp only [if_true, card1 v h1]
    split_ifs
    · exact hacc
    · rfl

/-- Changing the open edges at one left vertex changes the retained graph only near it. -/
lemma retN_stable (O' : W → Finset W) (hO : ∀ v u, u ∈ O v ↔ v ∈ O u)
    (hO' : ∀ v u, u ∈ O' v ↔ v ∈ O' u) (hs : ∀ v, ∀ u ∈ O v, side u = !side v)
    (hs' : ∀ v, ∀ u ∈ O' v, side u = !side v) (x : W) (hx : side x = true)
    (hag : ∀ v u, v ≠ x → u ≠ x → (u ∈ O v ↔ u ∈ O' v)) :
    ∃ D : Finset W, D.card ≤ 1 + 2*b + 4*b^2 ∧
      (∀ v ∉ D, retN O side b v = retN O' side b v) ∧
      (∀ v ∉ D, ∀ u ∈ retN O side b v, u ≠ x ∧ v ≠ x) := by
  set J : Finset W := (if (O x).card ≤ b then O x else ∅) ∪ (if (O' x).card ≤ b then O' x else ∅)
    with hJ
  set D : Finset W := insert x (J ∪ J.biUnion fun j => retN O side b j ∪ retN O' side b j)
    with hD
  have hJc : J.card ≤ 2*b := by
    refine (card_union_le _ _).trans ?_
    have : ∀ (F : Finset W), (if F.card ≤ b then F else ∅).card ≤ b := by
      intro F
      split_ifs with h
      · exact h
      · exact Nat.zero_le _
    have h1 := this (O x)
    have h2 := this (O' x)
    omega
  have hxD : ∀ v ∉ D, v ≠ x := fun v hv h => hv (h ▸ mem_insert_self _ _)
  have hJD : ∀ v ∉ D, v ∉ J := fun v hv h =>
    hv (mem_insert_of_mem (mem_union_left _ h))
  have hxJ : ∀ v, v ∉ J → (x ∈ O v → ¬ (O x).card ≤ b) ∧ (x ∈ O' v → ¬ (O' x).card ≤ b) := by
    intro v hv
    constructor
    · intro h hp
      exact hv (mem_union_left _ (by rw [if_pos hp]; exact (hO _ _).1 h))
    · intro h hp
      exact hv (mem_union_right _ (by rw [if_pos hp]; exact (hO' _ _).1 h))
  have hsame : ∀ v, v ≠ x → side v = true → O v = O' v := by
    intro v hv hsv
    ext u
    by_cases hu : u = x
    · subst hu
      constructor
      · intro h
        have := hs v u h
        rw [hx, hsv] at this
        exact absurd this (by decide)
      · intro h
        have := hs' v u h
        rw [hx, hsv] at this
        exact absurd this (by decide)
    · exact hag v u hv hu
  -- proposals at a vertex outside `J` are unchanged
  have hfilt : ∀ j, j ≠ x → side j = false → j ∉ J →
      (O j).filter (fun l => (O l).card ≤ b) = (O' j).filter fun l => (O' l).card ≤ b := by
    intro j hj hsj hjJ
    have hl : ∀ l ∈ O j, side l = true := fun l hl => by rw [hs j l hl, hsj]; rfl
    have hl' : ∀ l ∈ O' j, side l = true := fun l hl => by rw [hs' j l hl, hsj]; rfl
    ext l
    simp only [mem_filter]
    by_cases hlx : l = x
    · subst hlx
      constructor
      · rintro ⟨h1, h2⟩; exact absurd h2 ((hxJ j hjJ).1 h1)
      · rintro ⟨h1, h2⟩; exact absurd h2 ((hxJ j hjJ).2 h1)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hag j l hj hlx).1 h1, hsame l hlx (hl l h1) ▸ h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := (hag j l hj hlx).2 h1
      exact ⟨h3, (hsame l hlx (hl l h3)).symm ▸ h2⟩
  have hmain : ∀ v ∉ D, retN O side b v = retN O' side b v := by
    intro v hv
    have hvx := hxD v hv
    have hvJ := hJD v hv
    cases hsv : side v
    swap
    · have hOv := hsame v hvx hsv
      unfold retN
      rw [hsv]
      simp only [if_true, ← hOv]
      split_ifs with hp
      swap
      · rfl
      refine filter_congr fun j hj => ?_
      have hsj : side j = false := by rw [hs v j hj, hsv]; rfl
      have hjx : j ≠ x := fun h => by rw [h, hx] at hsj; exact Bool.noConfusion hsj
      by_cases hjJ : j ∈ J
      · -- `v` is not retained next to `j` in either graph
        have hvn : v ∉ retN O side b j ∪ retN O' side b j := fun h =>
          hv (mem_insert_of_mem (mem_union_right _ (mem_biUnion.2 ⟨j, hjJ, h⟩)))
        rw [mem_union, not_or] at hvn
        have h1 : ¬ acc O b j := by
          intro ha
          refine hvn.1 ?_
          unfold retN
          rw [hsj]
          simp only [Bool.false_eq_true, if_false, if_pos ha]
          exact mem_filter.2 ⟨(hO _ _).1 hj, hp⟩
        have h2 : ¬ acc O' b j := by
          intro ha
          refine hvn.2 ?_
          unfold retN
          rw [hsj]
          simp only [Bool.false_eq_true, if_false, if_pos ha]
          exact mem_filter.2 ⟨(hO' _ _).1 (hOv ▸ hj), hOv ▸ hp⟩
        exact iff_of_false h1 h2
      · unfold acc
        rw [hfilt j hjx hsj hjJ]
    · have h1 := hfilt v hvx hsv hvJ
      unfold retN acc
      rw [hsv]
      simp only [Bool.false_eq_true, if_false, h1]
  refine ⟨D, ?_, hmain, fun v hv u hu => ⟨?_, hxD v hv⟩⟩
  · refine (card_insert_le _ _).trans ?_
    have h1 := card_union_le J (J.biUnion fun j => retN O side b j ∪ retN O' side b j)
    have h2 : (J.biUnion fun j => retN O side b j ∪ retN O' side b j).card ≤ J.card * (2*b) := by
      refine card_biUnion_le_card_mul _ _ _ fun j _ => (card_union_le _ _).trans ?_
      have := card_retN O side b j
      have := card_retN O' side b j
      omega
    have h3 : J.card * (2*b) ≤ 2*b*(2*b) := Nat.mul_le_mul hJc le_rfl
    have h4 : 2*b*(2*b) = 4*b^2 := by ring
    omega
  · rintro rfl
    have h1 := (retN_symm O side b hO hs v u).1 hu
    unfold retN at h1
    rw [hx] at h1
    simp only [if_true] at h1
    split_ifs at h1 with hp
    · exact hJD v hv (mem_union_left _ (by rw [if_pos hp]; exact (mem_filter.1 h1).1))
    · exact notMem_empty _ h1

end Retention

/-! ## Measurability -/

section Meas

variable {Ω W : Type*} [MeasurableSpace Ω] [Fintype W] [DecidableEq W]

/-- A function of a neighbourhood map is measurable if memberships are. -/
lemma measurable_of_nbhd {β : Type*} [MeasurableSpace β] (O : Ω → W → Finset W)
    (hO : ∀ v u, MeasurableSet {ω | u ∈ O ω v}) (F : (W → Finset W) → β) :
    Measurable fun ω => F (O ω) := by
  letI : MeasurableSpace (W → Finset W) := ⊤
  have : Measurable O := by
    refine measurable_to_countable' fun N => ?_
    have h : O ⁻¹' {N} = ⋂ v, ⋂ u, {ω | u ∈ O ω v ↔ u ∈ N v} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · rintro rfl v u; rfl
      · intro h; funext v; ext u; exact h v u
    rw [h]
    refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun u => ?_
    by_cases hu : u ∈ N v
    · simpa [hu] using hO v u
    · simp only [hu, iff_false]
      exact (hO v u).compl
  exact (measurable_from_top (f := F)).comp this

lemma measurable_mbar (P : Par) (N : Ω → W → Finset W) (g : Ω → W → W → ℝ)
    (hN : ∀ v u, MeasurableSet {ω | u ∈ N ω v}) (hg : ∀ v u, Measurable fun ω => g ω v u)
    (v u : W) : Measurable fun ω => mbar P (N ω) (g ω) v u := by
  have hsum : ∀ (v : W) (f : Ω → W → ℝ), (∀ x, Measurable fun ω => f ω x) →
      Measurable fun ω => ∑ x ∈ N ω v, f ω x := by
    intro v f hf
    have : (fun ω => ∑ x ∈ N ω v, f ω x)
        = fun ω => ∑ x, ({ω | x ∈ N ω v}).indicator (fun ω => f ω x) ω := by
      funext ω
      rw [← univ_inter (N ω v), ← sum_ite_mem]
      exact sum_congr rfl fun x _ => by simp [Set.indicator_apply]
    rw [this]
    exact Finset.measurable_sum _ fun x _ => (hf x).indicator (hN v x)
  have hload : ∀ (t : ℕ), (∀ v, Measurable fun ω => price P (N ω) (g ω) t v) →
      ∀ v, Measurable fun ω => load P (N ω) (g ω) (price P (N ω) (g ω) t) v := by
    intro t ht v
    refine hsum v (fun ω x => mu P (g ω) (price P (N ω) (g ω) t) v x) fun x => ?_
    unfold mu
    exact Real.measurable_exp.comp ((((hg v x).sub (ht v)).sub (ht x)).div_const _)
  have hprice : ∀ t v, Measurable fun ω => price P (N ω) (g ω) t v := by
    intro t
    induction t with
    | zero => intro v; simp only [price_zero]; exact measurable_const
    | succ t ih =>
      intro v
      simp only [price_succ, step]
      exact measurable_const.max (measurable_const.min
        ((ih v).sub ((measurable_const.sub (hload t ih v)).div_const _)))
  have hmt : ∀ t, Measurable fun ω => mt P (N ω) (g ω) t v u := by
    intro t
    unfold mt mu
    refine Measurable.ite (hN v u) ?_ measurable_const
    exact (Real.measurable_exp.comp ((((hg v u).sub (hprice t v)).sub (hprice t u)).div_const _)).div
      (measurable_const.max ((hload t (hprice t) v).max (hload t (hprice t) u)))
  unfold mbar
  exact (Finset.measurable_sum _ fun t _ => hmt t).div_const _

end Meas

/-! ## Symmetry of the rule -/

lemma mbar_symm {W : Type*} [DecidableEq W] (P : Par) (N : W → Finset W) (g : W → W → ℝ)
    (hN : ∀ v u, u ∈ N v ↔ v ∈ N u) (hg : ∀ v u, g v u = g u v) (v u : W) :
    mbar P N g v u = mbar P N g u v := by
  unfold mbar
  congr 1
  refine sum_congr rfl fun t _ => ?_
  unfold mt
  by_cases h : u ∈ N v
  · rw [if_pos h, if_pos ((hN v u).1 h), max_comm (load P N g _ v)]
    congr 1
    unfold mu
    rw [hg]; ring_nf
  · rw [if_neg h, if_neg fun h' => h ((hN v u).2 h')]

/-! ## Fractional matchings and `C_λ` -/

variable {n : ℕ}

/-- `C_λ` is at most the value of any fractional matching (Birkhoff–von Neumann). -/
lemma penCost_le_frac (lam : ℝ) (d : ℕ) (E : Finset (Fin n × Fin n)) (w m : Fin n × Fin n → ℝ)
    (hm : IsFracMatching E m) : penCost lam d E w ≤ penValue lam d w m := by
  set r : Fin n → ℝ := fun i => 1 - ∑ j, m (i, j) with hr
  set c : Fin n → ℝ := fun j => 1 - ∑ i, m (i, j) with hc
  set M : Matrix (Fin n) (Fin n) ℝ := fun i j => m (i, j) with hM
  set A : Matrix (V n) (V n) ℝ :=
    Matrix.fromBlocks M (Matrix.diagonal r) (Matrix.diagonal c) M.transpose with hA
  have hr0 : ∀ i, 0 ≤ r i := fun i => sub_nonneg.2 (hm.row i)
  have hc0 : ∀ j, 0 ≤ c j := fun j => sub_nonneg.2 (hm.col j)
  have hdiag : ∀ (f : Fin n → ℝ) (a b : Fin n), 0 ≤ f a → 0 ≤ Matrix.diagonal f a b := by
    intro f a b h
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact h
    · exact le_rfl
  have hds : A ∈ doublyStochastic ℝ (V n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · rcases a with i | j <;> rcases b with i' | j'
      · exact hm.nonneg _
      · exact hdiag r _ _ (hr0 _)
      · exact hdiag c _ _ (hc0 _)
      · exact hm.nonneg _
    · rcases a with i | j
      · rw [Fintype.sum_sum_type]
        change ∑ x, m (i, x) + ∑ x, Matrix.diagonal r i x = 1
        simp [Matrix.diagonal_apply, hr]
      · rw [Fintype.sum_sum_type]
        change ∑ x, Matrix.diagonal c j x + ∑ x, m (x, j) = 1
        simp [Matrix.diagonal_apply, hc]
    · rcases b with i | j
      · rw [Fintype.sum_sum_type]
        change ∑ x, m (x, i) + ∑ x, Matrix.diagonal c x i = 1
        simp [Matrix.diagonal_apply, hc]
      · rw [Fintype.sum_sum_type]
        change ∑ x, Matrix.diagonal r x j + ∑ x, m (j, x) = 1
        simp [Matrix.diagonal_apply, hr]
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
  set Mp : Equiv.Perm (V n) → Finset (Fin n × Fin n) := fun p =>
    {e ∈ E | p (.inl e.1) = .inl e.2} with hMp
  have hmatch : ∀ p, Mp p ∈ matchings E := by
    intro p
    refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), fun a ha b hb => ?_⟩
    have ha' := (mem_filter.1 ha).2
    have hb' := (mem_filter.1 hb).2
    constructor
    · intro h
      rw [h, hb'] at ha'
      exact Prod.ext h (Sum.inl.inj ha').symm
    · intro h
      rw [h, ← hb'] at ha'
      exact Prod.ext (Sum.inl.inj (p.injective ha')) h
  have hcost : ∀ p : Equiv.Perm (V n), penCost lam d E w
      ≤ lam * n - ∑ e ∈ E, (if p (.inl e.1) = .inl e.2 then lam - d * w e else 0) := by
    intro p
    refine (inf'_le _ (hmatch p)).trans_eq ?_
    rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul]
    change ∑ e ∈ Mp p, (d:ℝ) * w e + lam * ((n:ℝ) - (Mp p).card)
      = lam * n - (((Mp p).card : ℝ) * lam - ∑ e ∈ Mp p, (d:ℝ) * w e)
    ring
  have havg := sum_le_sum (s := univ) fun p _ => mul_le_mul_of_nonneg_left (hcost p) (hθ0 p)
  rw [← sum_mul, hθ1, one_mul] at havg
  have hent : ∀ e : Fin n × Fin n,
      ∑ p, θ p * (if p (.inl e.1) = .inl e.2 then (1:ℝ) else 0) = m e := by
    intro e
    have h := congrFun (congrFun hθ (.inl e.1)) (.inl e.2)
    rw [Matrix.sum_apply] at h
    have h2 : A (.inl e.1) (.inl e.2) = m e := rfl
    rw [← h2, ← h]
    refine sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  refine havg.trans_eq ?_
  have h1 : ∑ p, θ p * (lam * n - ∑ e ∈ E,
      (if p (.inl e.1) = .inl e.2 then lam - d * w e else 0))
      = lam * n - ∑ e ∈ E, (lam - d * w e) * m e := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [← sum_mul, hθ1, one_mul]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← hent e, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [h1]
  have h2 : ∑ e ∈ E, (lam - d * w e) * m e = ∑ e, (lam - d * w e) * m e := by
    refine sum_subset (subset_univ E) fun e _ he => ?_
    rw [hm.support e he, mul_zero]
  rw [h2]
  unfold penValue
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

end RandomAssignment.LocalRule
