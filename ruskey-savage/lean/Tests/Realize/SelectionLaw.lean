module

public import Tests.Realize.SelectionData
public import Tests.UniformWeight

@[expose] public section

/-!
# A law that satisfies (T1) to (T6) for the selection data with many holes

For the datum of `Tests/Realize/SelectionData.lean`, each hole selects one of its two edges, with probability `1/2`,
independently. This law satisfies all the conclusions of `InterfaceT` (`interface_MH`), with absolute constants.
So (D1) to (D4) and (T1) to (T6) are compatible on a datum with holes of density `1/16` and `x ≠ 0`. This says
nothing about the proof of `InterfaceT`: here the selection never closes a cycle, by construction.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Realize.Holes

open Finset SimpleGraph RuskeySavage Combined Filter Topology

/-! ## Push-forward of a finite product law -/

section Push

variable {β : Type*} (Pr : FinProd) (F : Pr.Outcome → β) (hp : ∀ i x, 0 < Pr.p i x)

open Classical in
/-- Law of `F` under the product law. -/
noncomputable def push : FinDist β where
  supp := univ.image F
  w b := ∑ ω ∈ univ.filter (fun ω => F ω = b), Pr.weight ω
  w_nonneg _ _ := sum_nonneg fun ω _ => Pr.weight_nonneg ω
  w_sum := by
    rw [← Pr.sum_weight]
    exact sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem F (mem_univ ω)) _

lemma mem_push {b : β} : b ∈ (push Pr F).supp ↔ ∃ ω, F ω = b := by
  classical
  unfold push; simp

lemma push_expec (f : β → ℝ) : expec (push Pr F) f = Pr.expect fun ω => f (F ω) := by
  classical
  unfold expec push FinProd.expect
  simp only
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image F) (g := F)
    (fun ω _ => mem_image_of_mem F (mem_univ ω))]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

lemma push_prob (A : β → Prop) : (push Pr F).prob A = Pr.prob fun ω => A (F ω) := by
  classical
  rw [prob_eq_expec, push_expec]
  unfold FinProd.expect FinProd.prob
  exact sum_congr rfl fun ω _ => by by_cases h : A (F ω) <;> simp [h]

include hp in
lemma push_pos {b : β} (hb : b ∈ (push Pr F).supp) : 0 < (push Pr F).w b := by
  classical
  obtain ⟨ω, rfl⟩ := (mem_push Pr F).1 hb
  refine (prod_pos fun i _ => hp i (ω i)).trans_le (single_le_sum (f := fun ω => Pr.weight ω)
    (fun ω _ => Pr.weight_nonneg ω) (mem_filter.2 ⟨mem_univ ω, rfl⟩))

/-- Expectation of a product of functions of distinct variables. -/
lemma expect_prod (f : ∀ i, Pr.Ω i → ℝ) :
    Pr.expect (fun ω => ∏ i, f i (ω i)) = ∏ i, ∑ x, Pr.p i x * f i x := by
  rw [Fintype.prod_sum (fun i x => Pr.p i x * f i x)]
  exact sum_congr rfl fun ω _ => prod_mul_distrib.symm

lemma expect_mono' {f g : Pr.Outcome → ℝ} (h : ∀ ω, f ω ≤ g ω) : Pr.expect f ≤ Pr.expect g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (Pr.weight_nonneg ω)

end Push

/-- `cosh s ≤ exp (s²/2)`, in the form used here. -/
lemma cosh_le (s : ℝ) : 1 / 2 * Real.exp s + 1 / 2 * Real.exp (-s) ≤ Real.exp (s ^ 2 / 2) := by
  have := Real.cosh_le_exp_half_sq s
  rw [Real.cosh_eq] at this
  linarith

/-! ## Stars -/

variable {n m : ℕ} (ix : Fin 3 ⊕ (Fin 3 × Fin m) ≃ Fin n)

/-- The two directions of the support at a hole. -/
def sdir (a : B3) (b : Bool) : Fin 3 := if a 0 then (if b then 2 else 0) else (if b then 0 else 1)

lemma sdir_ed : ∀ (a : B3) (b : Bool), md 0 a = none → ed a (sdir a b) = true := by decide +kernel
lemma sdir_of_ed : ∀ (a : B3) (i : Fin 3), md 0 a = none → ed a i = true → ∃ b, i = sdir a b := by
  decide +kernel
lemma sdir_inj : ∀ (a a' : B3) (b b' : Bool), md 0 a = none → md 0 a' = none →
    fb (sdir a b) a = fb (sdir a' b') a' → a = a' ∧ b = b' := by decide +kernel

/-- The neighbour `b` of the hole `h`. -/
def nb (h : V n) (b : Bool) : V n := fl (ix (Sum.inl (sdir (ac ix h) b))) h

/-- The edge from the hole `h` to its neighbour `b`. -/
def se (h : V n) (b : Bool) : Sym2 (V n) := s(h, nb ix h b)

variable {ix}

lemma nb_supp {h : V n} (hh : isH ix h) (b : Bool) : xH ix (se ix h b) = 1 / 2 := by
  have hc := isH_class ix hh
  unfold se nb
  rw [xH_inl, if_pos ⟨hc, sdir_ed _ b ((isH_iff ix hc).1 hh)⟩]

lemma nb_free {h : V n} (hh : isH ix h) (b : Bool) : se ix h b ∈ freeE (MH ix) :=
  xH_weight.mem_of_ne (by rw [nb_supp hh]; norm_num)

lemma nb_cov {h : V n} (hh : isH ix h) (b : Bool) : ¬ isH ix (nb ix h b) :=
  not_both_holes ix hh

lemma nb_inj {h h' : V n} {b b' : Bool} (hh : isH ix h) (hh' : isH ix h')
    (e : nb ix h b = nb ix h' b') : h = h' ∧ b = b' := by
  have hc := isH_class ix hh
  have hc' := isH_class ix hh'
  have h1 : fb (sdir (ac ix h) b) (ac ix h) = fb (sdir (ac ix h') b') (ac ix h') := by
    rw [← ac_inl, ← ac_inl]; exact congrArg (ac ix) e
  obtain ⟨h2, h3⟩ := sdir_inj _ _ _ _ ((isH_iff ix hc).1 hh) ((isH_iff ix hc').1 hh') h1
  refine ⟨?_, h3⟩
  unfold nb at e
  rw [h2, h3] at e
  exact (RuskeySavage.flip_flip _ h).symm.trans
    ((congrArg (RuskeySavage.flip (ix (Sum.inl (sdir (ac ix h') b')))) e).trans
      (RuskeySavage.flip_flip _ h'))

/-- Every edge of the support is the edge of a star. -/
lemma se_of_supp {e : Sym2 (V n)} (h : xH ix e ≠ 0) : ∃ v b, isH ix v ∧ e = se ix v b := by
  obtain ⟨v, i, hc, he, h1, -⟩ := xH_ne ix h
  have h2 := (xH_edge ix (u := v) (v := fl (ix (Sum.inl i)) v) (h1 ▸ h)).2.1
  by_cases hv : isH ix v
  · obtain ⟨b, hb⟩ := sdir_of_ed _ i ((isH_iff ix hc).1 hv) he
    exact ⟨v, b, hv, by rw [h1, hb]; rfl⟩
  · have hv' : isH ix (fl (ix (Sum.inl i)) v) := by
      by_contra h'; exact hv (h2.2 h')
    have hc' : cl ix (fl (ix (Sum.inl i)) v) = 0 := isH_class ix hv'
    obtain ⟨b, hb⟩ := sdir_of_ed _ i ((isH_iff ix hc').1 hv') (by rw [ac_inl, ed_fb]; exact he)
    refine ⟨_, b, hv', ?_⟩
    unfold se nb
    rw [← hb, h1, Sym2.eq_swap]
    exact congrArg (fun z => s(fl (ix (Sum.inl i)) v, z)) (RuskeySavage.flip_flip _ _).symm

lemma se_inj {h h' : V n} {b b' : Bool} (hh : isH ix h) (hh' : isH ix h')
    (e : se ix h b = se ix h' b') : h = h' ∧ b = b' := by
  rcases Sym2.eq_iff.1 e with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact nb_inj hh hh' h2
  · exact absurd (h1 ▸ hh) (nb_cov hh' b')

/-! ## The law -/

/-- One fair bit per vertex (only those of the holes are used). -/
noncomputable def PrH (n : ℕ) : FinProd where
  ι := V n
  Ω := fun _ => Bool
  p := fun _ _ => 1 / 2
  p_nonneg := fun _ _ => by norm_num
  p_sum := fun _ => by simp

open Classical in
/-- The selection: each hole takes its edge `ω h`. -/
noncomputable def GH (ix : Fin 3 ⊕ (Fin 3 × Fin m) ≃ Fin n) (ω : V n → Bool) : Finset (Sym2 (V n)) :=
  (univ.filter fun h => isH ix h).image fun h => se ix h (ω h)

lemma mem_GH {ω : V n → Bool} {e : Sym2 (V n)} : e ∈ GH ix ω ↔ ∃ h, isH ix h ∧ e = se ix h (ω h) := by
  classical
  unfold GH; rw [mem_image]
  exact ⟨fun ⟨h, h1, h2⟩ => ⟨h, (mem_filter.1 h1).2, h2.symm⟩,
    fun ⟨h, h1, h2⟩ => ⟨h, mem_filter.2 ⟨mem_univ h, h1⟩, h2.symm⟩⟩

lemma GH_hole {ω : V n → Bool} {h : V n} (hh : isH ix h) : deg (GH ix ω) h = 1 := by
  classical
  unfold deg
  rw [card_eq_one]
  refine ⟨se ix h (ω h), ?_⟩
  ext e
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨he, hhe⟩
    obtain ⟨h', h1, rfl⟩ := mem_GH.1 he
    rcases Sym2.mem_iff.1 hhe with rfl | rfl
    · rfl
    · exact absurd hh (nb_cov h1 _)
  · rintro rfl
    exact ⟨mem_GH.2 ⟨h, hh, rfl⟩, Sym2.mem_mk_left _ _⟩

lemma GH_nb {ω : V n → Bool} {h : V n} (hh : isH ix h) (b : Bool) :
    deg (GH ix ω) (nb ix h b) = if ω h = b then 1 else 0 := by
  classical
  have key : ∀ e ∈ GH ix ω, nb ix h b ∈ e → ω h = b ∧ e = se ix h b := by
    intro e he hhe
    obtain ⟨h', h1, rfl⟩ := mem_GH.1 he
    rcases Sym2.mem_iff.1 hhe with h2 | h2
    · exact absurd (h2 ▸ h1) (nb_cov hh b)
    · obtain ⟨rfl, h3⟩ := nb_inj hh h1 h2
      exact ⟨h3.symm, by rw [← h3]⟩
  split_ifs with hb
  · unfold deg
    rw [card_eq_one]
    refine ⟨se ix h b, ?_⟩
    ext e
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, hhe⟩; exact (key e he hhe).2
    · rintro rfl
      exact ⟨mem_GH.2 ⟨h, hh, by rw [hb]⟩, Sym2.mem_mk_right _ _⟩
  · rw [deg_eq_zero_iff]
    intro e he hhe
    exact hb (key e he hhe).1

lemma GH_other {ω : V n → Bool} {v : V n} (hv : ¬ isH ix v) (h : ∀ u b, isH ix u → v ≠ nb ix u b) :
    deg (GH ix ω) v = 0 ∧ wdeg (xH ix) v = 0 := by
  classical
  constructor
  · rw [deg_eq_zero_iff]
    intro e he hve
    obtain ⟨h', h1, rfl⟩ := mem_GH.1 he
    rcases Sym2.mem_iff.1 hve with rfl | rfl
    · exact hv h1
    · exact h _ _ h1 rfl
  · refine sum_eq_zero fun u _ => ?_
    by_contra h0
    obtain ⟨w, b, h1, h2⟩ := se_of_supp h0
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, -⟩ | ⟨h3, -⟩
    · exact hv h1
    · exact h _ _ h1 h3

lemma x_hole {h : V n} (hh : isH ix h) : wdeg (xH ix) h = 1 := by
  have hc := isH_class ix hh
  rw [xH_deg, if_pos hc, xd_hole ((isH_iff ix hc).1 hh)]

lemma x_nb {h : V n} (hh : isH ix h) (b : Bool) : wdeg (xH ix) (nb ix h b) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have := xH_deg_le (ix := ix) (nb ix h b)
    rwa [if_neg (nb_cov hh b)] at this
  · have := (xH_weight (ix := ix)).le_wdeg (nb ix h b) h
    rwa [Sym2.eq_swap, show s(h, nb ix h b) = se ix h b from rfl, nb_supp hh] at this

/-- **Decomposition over the stars** of a linear form in the degrees. -/
theorem star_sum (ω : V n → Bool) (a : V n → ℝ) :
    ∑ v, a v * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v) =
      ∑ h, if isH ix h then (if ω h then (1 : ℝ) else -1) * ((a (nb ix h true) - a (nb ix h false)) / 2)
        else 0 := by
  classical
  -- only the neighbours of the holes contribute
  let S : Finset (V n × Bool) := (univ.filter fun p => isH ix p.1)
  have hinj : Set.InjOn (fun p : V n × Bool => nb ix p.1 p.2) S := fun p hp q hq h => by
    obtain ⟨h1, h2⟩ := nb_inj (mem_filter.1 (mem_coe.1 hp)).2 (mem_filter.1 (mem_coe.1 hq)).2 h
    exact Prod.ext h1 h2
  have h1 : ∑ v, a v * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v) =
      ∑ p ∈ S, a (nb ix p.1 p.2) * ((if ω p.1 = p.2 then (1 : ℝ) else 0) - 1 / 2) := by
    rw [← sum_subset (subset_univ (S.image fun p => nb ix p.1 p.2)), sum_image hinj]
    · refine sum_congr rfl fun p hp => ?_
      have hh := (mem_filter.1 hp).2
      rw [GH_nb hh, x_nb hh]; split_ifs <;> norm_num
    · intro v _ hv
      by_cases hh : isH ix v
      · rw [GH_hole hh, x_hole hh]; norm_num
      · obtain ⟨h2, h3⟩ := GH_other (ω := ω) hh fun u b hu h => hv
          (mem_image.2 ⟨(u, b), mem_filter.2 ⟨mem_univ _, hu⟩, h.symm⟩)
        rw [h2, h3]; norm_num
  rw [h1]
  show ∑ p ∈ univ.filter (fun p : V n × Bool => isH ix p.1), _ = _
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_bool]
  by_cases hh : isH ix h
  · simp only [if_pos hh]
    cases ω h
    · simp only [Bool.false_eq_true, if_false, if_true]; ring
    · simp only [if_true, reduceCtorEq, if_false]; ring
  · simp only [if_neg hh, add_zero]

/-- Exponential moment of such a form. -/
theorem star_exp (a : V n → ℝ) (δ : V n → ℝ)
    (hδ : ∀ h, isH ix h → ((a (nb ix h true) - a (nb ix h false)) / 2) ^ 2 / 2 ≤ δ h)
    (hδ' : ∀ h, ¬ isH ix h → 0 ≤ δ h) :
    (PrH n).expect (fun ω => Real.exp (∑ v, a v * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v))) ≤
      Real.exp (∑ h, δ h) := by
  classical
  let f : ∀ h : V n, Bool → ℝ := fun h b => Real.exp (if isH ix h then
    (if b then (1 : ℝ) else -1) * ((a (nb ix h true) - a (nb ix h false)) / 2) else 0)
  have h1 : (PrH n).expect (fun ω => Real.exp (∑ v, a v * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v))) =
      (PrH n).expect (fun ω => ∏ h, f h (ω h)) := by
    refine congrArg _ (funext fun ω => ?_)
    exact (congrArg Real.exp (star_sum (ix := ix) ω a)).trans (Real.exp_sum _ _)
  rw [h1, Real.exp_sum]
  refine (le_of_eq (expect_prod (PrH n) f)).trans ?_
  refine Finset.prod_le_prod₀ (fun h _ => ?_) fun h _ => ?_
  · exact sum_nonneg fun b _ => mul_nonneg ((PrH n).p_nonneg h b) (Real.exp_pos _).le
  · have h2 : ∑ b, (PrH n).p h b * f h b = 1 / 2 * f h true + 1 / 2 * f h false := Fintype.sum_bool _
    rw [h2]
    by_cases hh : isH ix h
    · have h3 := cosh_le ((a (nb ix h true) - a (nb ix h false)) / 2)
      simp only [f, if_pos hh, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
      exact h3.trans (Real.exp_le_exp.2 (hδ h hh))
    · simp only [f, if_neg hh, Real.exp_zero]
      have := Real.one_le_exp (hδ' h hh)
      linarith

/-! ## Structure of the states: no cycle, no chord of `supp x` -/

/-- The matched pair followed by a component of `M ∪ G`: an invariant of the components. -/
def col (ix : Fin 3 ⊕ (Fin 3 × Fin m) ≃ Fin n) (ω : V n → Bool) (v : V n) : Bool :=
  if isH ix v then ω v else decide (cl ix v = 0) && (ac ix v 0 && !ac ix v 2)

lemma col_md : ∀ (a : B3) (i : Fin 3), md 0 a = some i →
    (fb i a 0 && !fb i a 2) = (a 0 && !a 2) := by decide +kernel
lemma col_sdir : ∀ (a : B3) (b : Bool), md 0 a = none →
    (fb (sdir a b) a 0 && !fb (sdir a b) a 2) = b := by decide +kernel

lemma col_nb {ω : V n → Bool} {h : V n} (hh : isH ix h) (b : Bool) : col ix ω (nb ix h b) = b := by
  have hc := isH_class ix hh
  unfold col
  rw [if_neg (nb_cov hh b)]
  unfold nb
  rw [cl_inl, ac_inl, hc, decide_eq_true rfl, Bool.true_and]
  exact col_sdir _ b ((isH_iff ix hc).1 hh)

lemma col_reach {ω : V n → Bool} {u v : V n} (h : Reach (MH ix ∪ GH ix ω) u v) :
    col ix ω v = col ix ω u := by
  classical
  refine Components.reach_closed (W := fun w => col ix ω w = col ix ω u) (fun x y hx hxy => ?_) h rfl
  rw [← hx]
  rcases mem_union.1 hxy with h | h
  · obtain ⟨j, rfl⟩ := adj_iff_flip.1 (show (Q n).Adj x y from (matching_MH ix).1 _ h)
    obtain ⟨i, hi, rfl⟩ := (mem_MH ix).1 h
    have h1 : ¬ isH ix x := cov_of_mem h
    have h2 : ¬ isH ix (fl (ix (Sum.inl i)) x) :=
      cov_of_mem (ix := ix) (show s(fl (ix (Sum.inl i)) x, x) ∈ MH ix by rw [Sym2.eq_swap]; exact h)
    show col ix ω (fl (ix (Sum.inl i)) x) = _
    unfold col
    rw [if_neg h1, if_neg h2, cl_inl, ac_inl]
    by_cases hc : cl ix x = 0
    · rw [hc] at hi ⊢; rw [col_md _ _ hi]
    · simp [hc]
  · obtain ⟨w, hw, h1⟩ := mem_GH.1 h
    have h2 : col ix ω w = ω w := if_pos hw
    rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [col_nb hw, h2]
    · rw [col_nb hw, h2]

lemma disj_GH (ω : V n → Bool) : Disjoint (MH ix) (GH ix ω) := by
  classical
  rw [Finset.disjoint_right]
  intro e he
  obtain ⟨h, hh, rfl⟩ := mem_GH.1 he
  exact (mem_freeE.1 (nb_free hh _)).2

lemma GH_sub (ω : V n → Bool) : GH ix ω ⊆ wsupp (xH ix) := by
  intro e he
  obtain ⟨h, hh, rfl⟩ := mem_GH.1 he
  exact mem_wsupp.2 (by rw [nb_supp hh]; norm_num)

/-- No edge of the support of `x` is a chord. -/
lemma chords_disj (ω : V n → Bool) : chords (MH ix) (GH ix ω) ∅ ∩ wsupp (xH ix) = ∅ := by
  classical
  ext e
  simp only [mem_inter, notMem_empty, iff_false, not_and]
  intro h1 h2
  obtain ⟨-, u, v, rfl, ⟨-, hu, hv, huv⟩, -⟩ := mem_chords.1 h1
  obtain ⟨h, b, hh, h3⟩ := se_of_supp (mem_wsupp.1 h2)
  have key : deg (MH ix ∪ GH ix ω) (nb ix h b) = 1 → Reach (MH ix ∪ GH ix ω) h (nb ix h b) → False := by
    intro h4 h5
    rw [deg_union_of_disjoint (disj_GH ω), deg_MH,
      if_neg (show ¬ md (cl ix (nb ix h b)) (ac ix (nb ix h b)) = none from nb_cov hh b), GH_nb hh] at h4
    have h6 : ω h ≠ b := fun h' => by rw [if_pos h'] at h4; omega
    have h7 := col_reach h5
    rw [col_nb hh, show col ix ω h = ω h from if_pos hh] at h7
    exact h6 h7.symm
  rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key hv huv
  · exact key hu huv.symm'

/-- `M ∪ G` has no cycle. -/
lemma acyc_GH (ω : V n → Bool) : IsAcyc (MH ix ∪ GH ix ω) := by
  classical
  intro S hS hne
  by_cases hG : ∃ e ∈ S, e ∈ GH ix ω
  · obtain ⟨e, he, heG⟩ := hG
    obtain ⟨h, hh, rfl⟩ := mem_GH.1 heG
    refine ⟨h, le_antisymm ?_ (card_pos.2 ⟨_, mem_filter.2 ⟨he, Sym2.mem_mk_left _ _⟩⟩)⟩
    calc deg S h ≤ deg (MH ix ∪ GH ix ω) h := card_le_card (filter_subset_filter _ hS)
      _ = 1 := by
        rw [deg_union_of_disjoint (disj_GH ω), deg_MH, if_pos (show md _ _ = none from hh), GH_hole hh]
  · push Not at hG
    have hSM : S ⊆ MH ix := fun e he => (mem_union.1 (hS he)).resolve_right (hG e he)
    exact deg_le_one_isAcyc (matching_MH ix).2 S hSM hne

/-! ## The six properties -/

/-- The law of the draw: independent stars, no late double. -/
noncomputable def lawH (ix : Fin 3 ⊕ (Fin 3 × Fin m) ≃ Fin n) : FinDist (DrawState n) :=
  push (PrH n) fun ω => (GH ix ω, ∅)

/-- The deviation `d - r = - w (deg G - deg x)`. -/
lemma dOf_sub (hb : Big n m) (ω : V n → Bool) (v : V n) : dOf (MH ix) (GH ix ω) v - wdeg (YH ix) v =
    -wP n * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v) := by
  rw [YH_total hb, dOf]; ring

/-- (T2). -/
theorem T2_MH (a : V n → ℝ) : expec (lawH ix) (fun s => Real.exp (∑ v, a v *
    ((deg s.1 v : ℝ) - wdeg (xH ix) v))) ≤ Real.exp (2 * ∑ v, a v ^ 2) := by
  classical
  unfold lawH
  rw [push_expec]
  refine (star_exp (ix := ix) a (fun h => if isH ix h then
    a (nb ix h true) ^ 2 + a (nb ix h false) ^ 2 else 0) (fun h hh => ?_) fun h hh => ?_).trans ?_
  · rw [if_pos hh]; nlinarith [sq_nonneg (a (nb ix h true) + a (nb ix h false)),
      sq_nonneg (a (nb ix h true)), sq_nonneg (a (nb ix h false))]
  · rw [if_neg hh]
  · refine Real.exp_le_exp.2 ?_
    -- the neighbours of the holes are distinct
    let S : Finset (V n × Bool) := univ.filter fun p => isH ix p.1
    have hinj : Set.InjOn (fun p : V n × Bool => nb ix p.1 p.2) S := fun p hp q hq h => by
      obtain ⟨h1, h2⟩ := nb_inj (mem_filter.1 (mem_coe.1 hp)).2 (mem_filter.1 (mem_coe.1 hq)).2 h
      exact Prod.ext h1 h2
    have h1 : (∑ h, if isH ix h then a (nb ix h true) ^ 2 + a (nb ix h false) ^ 2 else 0) =
        ∑ p ∈ S, a (nb ix p.1 p.2) ^ 2 := by
      show _ = ∑ p ∈ univ.filter (fun p : V n × Bool => isH ix p.1), _
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_bool]
      by_cases hh : isH ix h <;> simp [hh]
    have h2 : ∑ p ∈ S, a (nb ix p.1 p.2) ^ 2 ≤ ∑ v, a v ^ 2 := by
      rw [← sum_image (f := fun v => a v ^ 2) hinj]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => sq_nonneg _
    have h3 : 0 ≤ ∑ v, a v ^ 2 := sum_nonneg fun v _ => sq_nonneg _
    rw [h1]; linarith

/-- (T3). A star contributes only if exactly one of its two neighbours is in `A`; then one of its two edges
does not cross `A`. -/
theorem T3_MH (hb : Big n m) (A : Finset (V n)) (l : ℝ) : expec (lawH ix) (fun s => Real.exp (l *
    (muOf (dOf (MH ix) s.1) A - (massIn (YH ix) A - massIn (YH ix) Aᶜ)))) ≤
      Real.exp (2 * l ^ 2 * innerCount (MH ix) A) := by
  classical
  obtain ⟨hw1, hw2⟩ := hb.w
  have hY := YH_weight (ix := ix) hb (dim_eq ix)
  unfold lawH
  rw [push_expec]
  let χ : V n → ℝ := fun v => if v ∈ A then 1 else 0
  let a : V n → ℝ := fun v => -(l * wP n) * (χ v - 1 / 2)
  -- the deviation is a linear form in the degrees
  have h1 : ∀ ω : V n → Bool, l * (muOf (dOf (MH ix) (GH ix ω)) A - (massIn (YH ix) A -
      massIn (YH ix) Aᶜ)) = ∑ v, a v * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v) := by
    intro ω
    rw [← muOf_wdeg hY (fun v h => not_isDiag_of_edge (mem_freeE.1 h).1 (Sym2.mk_isDiag_iff.2 rfl)) A]
    have h2 : ∀ d : V n → ℝ, muOf d A = ∑ v, (χ v - 1 / 2) * d v := by
      intro d
      unfold muOf
      rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ A)]
      simp only [χ, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum,
        ← sum_filter_add_sum_filter_not univ (fun v => v ∈ A) d, filter_mem_eq_inter, univ_inter]
      ring
    rw [h2, h2, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sub, dOf_sub hb]; ring
  have h3 : (PrH n).expect (fun ω => Real.exp (l * (muOf (dOf (MH ix) (GH ix ω)) A -
      (massIn (YH ix) A - massIn (YH ix) Aᶜ)))) = (PrH n).expect (fun ω =>
        Real.exp (∑ v, a v * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v))) :=
    congrArg _ (funext fun ω => congrArg Real.exp (h1 ω))
  refine (le_of_eq h3).trans ?_
  -- stars with exactly one neighbour in `A`
  let T : Finset (V n) := univ.filter fun h => isH ix h ∧ (nb ix h true ∈ A ↔ nb ix h false ∉ A)
  refine (star_exp (ix := ix) a (fun h => if h ∈ T then l ^ 2 else 0) (fun h hh => ?_)
    fun h _ => ?_).trans ?_
  · have h4 : ((a (nb ix h true) - a (nb ix h false)) / 2) ^ 2 / 2 =
        (l * wP n) ^ 2 * (χ (nb ix h true) - χ (nb ix h false)) ^ 2 / 8 := by simp only [a]; ring
    have h5 : (l * wP n) ^ 2 ≤ l ^ 2 := by
      rw [mul_pow]
      have : wP n ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hw2
      nlinarith [sq_nonneg l]
    rw [h4]
    by_cases hT : h ∈ T
    · rw [if_pos hT]
      have : (χ (nb ix h true) - χ (nb ix h false)) ^ 2 ≤ 1 := by
        simp only [χ]; split_ifs <;> norm_num
      nlinarith [sq_nonneg (l * wP n), sq_nonneg (χ (nb ix h true) - χ (nb ix h false)), sq_nonneg l]
    · rw [if_neg hT]
      have h6 : χ (nb ix h true) = χ (nb ix h false) := by
        have h7 : ¬ (nb ix h true ∈ A ↔ nb ix h false ∉ A) := fun h' => hT
          (mem_filter.2 ⟨mem_univ _, hh, h'⟩)
        simp only [χ]
        by_cases c1 : nb ix h true ∈ A <;> by_cases c2 : nb ix h false ∈ A <;> simp_all
      rw [h6, sub_self]; norm_num
  · split_ifs <;> positivity
  · refine Real.exp_le_exp.2 ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h8 : (univ.filter fun h => h ∈ T) = T := by ext h; simp
    rw [h8]
    -- each such star has an inner edge
    have h9 : T.card ≤ innerCount (MH ix) A := by
      unfold innerCount
      let c : V n → Bool := fun h => decide (h ∈ A ↔ nb ix h true ∈ A)
      refine card_le_card_of_injOn (fun h => se ix h (c h)) (fun h hh => ?_) fun h hh h' hh' e => ?_
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hh)
        refine mem_coe.2 (mem_filter.2 ⟨nb_free h1 _, ?_⟩)
        by_cases c0 : h ∈ A <;> by_cases c1 : nb ix h true ∈ A <;>
          simp_all [se, c, Sym2.mem_iff]
      · exact (se_inj (mem_filter.1 (mem_coe.1 hh)).2.1 (mem_filter.1 (mem_coe.1 hh')).2.1 e).1
    have h10 : (T.card : ℝ) ≤ innerCount (MH ix) A := by exact_mod_cast h9
    have h11 : (0 : ℝ) ≤ innerCount (MH ix) A := Nat.cast_nonneg _
    nlinarith [sq_nonneg l]

/-- The multiplier `ℓ_v` in a state. -/
lemma ell_eq (hb : Big n m) (ω : V n → Bool) (v : V n) : ellOf (MH ix) (GH ix ω) (YH ix) v =
    1 - wP n * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v) / wdeg (YH ix) v := by
  have h1 := (YH_deg_bounds (ix := ix) hb v).1
  have h2 := dOf_sub (ix := ix) hb ω v
  unfold ellOf
  rw [div_eq_iff (by linarith)]
  have h3 : wP n * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v) / wdeg (YH ix) v * wdeg (YH ix) v =
      wP n * ((deg (GH ix ω) v : ℝ) - wdeg (xH ix) v) := div_mul_cancel₀ _ (by linarith)
  rw [sub_mul, h3]; linarith

/-- Expectation of a function of one bit. -/
lemma expect_bit (u : V n) (f : Bool → ℝ) :
    (PrH n).expect (fun ω => f (ω u)) = 1 / 2 * f true + 1 / 2 * f false := by
  let g : ∀ i : (PrH n).ι, (PrH n).Ω i → ℝ := fun i b =>
    @ite ℝ (i = u) (Classical.propDecidable _) (f b) 1
  have h1 := expect_prod (PrH n) g
  have h2 : (fun ω : (PrH n).Outcome => ∏ i, g i (ω i)) = fun ω => f (ω u) := by
    funext ω
    refine (prod_eq_single (M := ℝ) u (fun i _ hi => if_neg hi) fun h => absurd (mem_univ u) h).trans ?_
    exact if_pos rfl
  have h3 : ∀ i, ∑ x, (PrH n).p i x * g i x =
      @ite ℝ (i = u) (Classical.propDecidable _) (1 / 2 * f true + 1 / 2 * f false) 1 := by
    intro i
    refine (Fintype.sum_bool _).trans ?_
    show (1 / 2 : ℝ) * (g i true) + 1 / 2 * (g i false) = _
    by_cases hi : i = u
    · have h4 : ∀ b : Bool, g i b = f b := fun b => if_pos hi
      exact (congrArg₂ (fun s t : ℝ => 1 / 2 * s + 1 / 2 * t) (h4 true) (h4 false)).trans
        (if_pos hi).symm
    · have h4 : ∀ b : Bool, g i b = 1 := fun b => if_neg hi
      refine (congrArg₂ (fun s t : ℝ => 1 / 2 * s + 1 / 2 * t) (h4 true) (h4 false)).trans ?_
      rw [if_neg hi]; norm_num
  rw [h2] at h1
  rw [h1, prod_congr rfl fun i _ => h3 i]
  exact (prod_eq_single (M := ℝ) u (fun i _ hi => if_neg hi) fun h => absurd (mem_univ u) h).trans
    (if_pos rfl)

/-- `ℓ_v` reads at most one bit, that of the hole next to `v`; it lies in `[0, 2]` and has mean one. -/
lemma ell_dep (hb : Big n m) (v : V n) : ∃ S : Finset (V n),
    (PrH n).DependsOn (fun ω => ellOf (MH ix) (GH ix ω) (YH ix) v) (S : Set (V n)) ∧
      (∀ h ∈ S, isH ix h ∧ ∃ b, v = nb ix h b) ∧
      (∀ ω, 0 ≤ ellOf (MH ix) (GH ix ω) (YH ix) v ∧ ellOf (MH ix) (GH ix ω) (YH ix) v ≤ 2) ∧
      (PrH n).expect (fun ω => ellOf (MH ix) (GH ix ω) (YH ix) v) = 1 := by
  classical
  obtain ⟨hw1, hw2⟩ := hb.w
  have hone : (∀ ω, ellOf (MH ix) (GH ix ω) (YH ix) v = 1) → ∃ S : Finset (V n),
      (PrH n).DependsOn (fun ω => ellOf (MH ix) (GH ix ω) (YH ix) v) (S : Set (V n)) ∧
      (∀ h ∈ S, isH ix h ∧ ∃ b, v = nb ix h b) ∧
      (∀ ω, 0 ≤ ellOf (MH ix) (GH ix ω) (YH ix) v ∧ ellOf (MH ix) (GH ix ω) (YH ix) v ≤ 2) ∧
      (PrH n).expect (fun ω => ellOf (MH ix) (GH ix ω) (YH ix) v) = 1 := by
    intro h1
    refine ⟨∅, fun ω ω' _ => (h1 ω).trans (h1 ω').symm, fun h hh => absurd hh (notMem_empty h),
      fun ω => by rw [h1 ω]; norm_num, ?_⟩
    exact (congrArg _ (funext h1)).trans ((PrH n).expect_const 1)
  by_cases hh : isH ix v
  · exact hone fun ω => by rw [ell_eq hb, GH_hole hh, x_hole hh]; norm_num
  by_cases hN : ∃ u b, isH ix u ∧ v = nb ix u b
  · obtain ⟨u, b, hu, rfl⟩ := hN
    have hY : wdeg (YH ix) (nb ix u b) = 1 - wP n / 2 := by
      rw [YH_total hb, bdem_MH, if_neg (nb_cov hu b), x_nb hu]; push_cast; ring
    have hpos : 0 < 1 - wP n / 2 := by linarith
    have hform : ∀ ω : V n → Bool, ellOf (MH ix) (GH ix ω) (YH ix) (nb ix u b) =
        (fun c : Bool => if c = b then (1 - wP n) / (1 - wP n / 2) else 1 / (1 - wP n / 2)) (ω u) := by
      intro ω
      rw [ell_eq hb, GH_nb hu, x_nb hu, hY]
      by_cases hc : ω u = b
      · simp only [if_pos hc]
        rw [eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']; push_cast; ring
      · simp only [if_neg hc]
        rw [eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']; push_cast; ring
    refine ⟨{u}, fun ω ω' h => ?_, fun h hh => ?_, fun ω => ?_, ?_⟩
    · show ellOf _ _ _ _ = ellOf _ _ _ _
      rw [hform ω, hform ω', h u (mem_coe.2 (mem_singleton_self u))]
    · rw [mem_singleton.1 hh]; exact ⟨hu, b, rfl⟩
    · rw [hform ω]
      simp only
      split_ifs
      · exact ⟨div_nonneg (by linarith) hpos.le, by rw [div_le_iff₀ hpos]; linarith⟩
      · exact ⟨div_nonneg (by norm_num) hpos.le, by rw [div_le_iff₀ hpos]; linarith⟩
    · let φ : Bool → ℝ := fun c => if c = b then (1 - wP n) / (1 - wP n / 2) else 1 / (1 - wP n / 2)
      have h1 : (PrH n).expect (fun ω => ellOf (MH ix) (GH ix ω) (YH ix) (nb ix u b)) =
          1 / 2 * φ true + 1 / 2 * φ false :=
        (congrArg (PrH n).expect (funext hform)).trans (expect_bit u φ)
      rw [h1]
      have h2 : φ true + φ false = 2 := by
        cases b
        · simp only [φ, reduceCtorEq, if_false, if_true]
          rw [← add_div, div_eq_iff hpos.ne']; ring
        · simp only [φ, reduceCtorEq, if_false, if_true]
          rw [← add_div, div_eq_iff hpos.ne']; ring
      linarith
  · refine hone fun ω => ?_
    obtain ⟨h2, h3⟩ := GH_other (ω := ω) hh fun u b hu h => hN ⟨u, b, hu, h⟩
    rw [ell_eq hb, h2, h3]; norm_num

lemma expect_sum_mul {ι' : Type*} (Pr : FinProd) (s : Finset ι') (c : ι' → ℝ)
    (f : ι' → Pr.Outcome → ℝ) :
    Pr.expect (fun ω => ∑ i ∈ s, c i * f i ω) = ∑ i ∈ s, c i * Pr.expect (f i) := by
  unfold FinProd.expect
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => by ring

lemma prob_mono' (Pr : FinProd) {A B : Pr.Outcome → Prop} (h : ∀ ω, A ω → B ω) :
    Pr.prob A ≤ Pr.prob B := by
  classical
  unfold FinProd.prob
  refine sum_le_sum fun ω _ => ?_
  by_cases h1 : A ω
  · rw [if_pos h1, if_pos (h ω h1)]
  · rw [if_neg h1]; split_ifs <;> [exact Pr.weight_nonneg ω; exact le_rfl]

/-- (T6), with `c = 1/128` and `C = 2`. -/
theorem T6_MH (hb : Big n m) (L : Finset (Sym2 (V n))) (hL : L ⊆ freeE (MH ix)) (hL1 : ∀ v, deg L v ≤ 1)
    (hne : L.Nonempty) (y : Sym2 (V n) → ℝ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) (z : ℝ) (hz : 0 < z) :
    (lawH ix).prob (fun s => ∑ e ∈ L \ (chords (MH ix) s.1 s.2 ∩ wsupp (xH ix)),
        y e * prodEnds (ellOf (MH ix) s.1 (YH ix)) e < (1 - 2 * zetaP n) * ∑ e ∈ L, y e - z) ≤
      2 * Real.exp (-(1 / 128) * qP n ^ 4 * z ^ 2 / L.card) := by
  classical
  unfold lawH
  rw [push_prob]
  let F : (PrH n).Outcome → ℝ := fun ω => ∑ e ∈ L, y e * prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e
  choose S hS1 hS2 hS3 hS4 using ell_dep (ix := ix) hb
  have hloop : IsLoopless L := fun e he => not_isDiag_of_edge (mem_freeE.1 (hL he)).1
  -- mean of `F`
  have hmean : (PrH n).expect F = ∑ e ∈ L, y e := by
    rw [show F = fun ω => ∑ e ∈ L, y e * (fun ω : (PrH n).Outcome =>
      prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e) ω from rfl, expect_sum_mul (PrH n) L y
      (fun e ω => prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e)]
    refine sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | h u v =>
      have hadj : (Q n).Adj u v := (mem_freeE.1 (hL he)).1
      have hdis : Disjoint (S u) (S v) := by
        rw [Finset.disjoint_left]
        intro h h1 h2
        obtain ⟨-, b, rfl⟩ := hS2 u h h1
        obtain ⟨-, b', rfl⟩ := hS2 v h h2
        have e1 : sgn (nb ix h b) = -sgn h := sgn_fl _ _
        have e2 : sgn (nb ix h b') = -sgn h := sgn_fl _ _
        have e3 := sgn_adj hadj
        have e4 : sgn h ≠ 0 := by unfold sgn; split_ifs <;> norm_num
        rw [e1, e2] at e3
        exact e4 (by linarith)
      have h1 := (PrH n).expect_independent (hS1 u) (hS1 v) hdis
      have h2 : (PrH n).expect (fun ω => prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) s(u, v)) = 1 := by
        refine Eq.trans (congrArg _ (funext fun ω => prodEnds_mk _ u v)) (h1.trans ?_)
        rw [hS4 u, hS4 v, one_mul]
      rw [h2, mul_one]
  -- effect of one bit
  obtain ⟨e₀, he₀⟩ := hne
  let h₀ : V n := fun _ => false
  let c : V n → ℝ := fun h => (if isH ix h then
    4 * ((deg L (nb ix h true) : ℝ) + deg L (nb ix h false)) else 0) + if h = h₀ then 8 else 0
  have hprod : ∀ (ω : V n → Bool) (e : Sym2 (V n)),
      0 ≤ prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e ∧
        prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e ≤ 4 := by
    intro ω e
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨a1, a2⟩ := hS3 u ω
      obtain ⟨b1, b2⟩ := hS3 v ω
      rw [prodEnds_mk]
      exact ⟨mul_nonneg a1 b1, by nlinarith⟩
  have hlip : ∀ (h : V n) (ω ω' : (PrH n).Outcome), (∀ j, j ≠ h → ω j = ω' j) → |F ω - F ω'| ≤ c h := by
    intro h ω ω' hj
    have hsame : ∀ v, h ∉ S v → ellOf (MH ix) (GH ix ω) (YH ix) v = ellOf (MH ix) (GH ix ω') (YH ix) v :=
      fun v hv => hS1 v ω ω' fun i hi => hj i fun h' => hv (h' ▸ mem_coe.1 hi)
    have hterm : ∀ e ∈ L, |y e * prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e -
        y e * prodEnds (ellOf (MH ix) (GH ix ω') (YH ix)) e| ≤
          if isH ix h then (if nb ix h true ∈ e then (4 : ℝ) else 0) + (if nb ix h false ∈ e then 4 else 0)
            else 0 := by
      intro e _
      by_cases hin : ∃ v ∈ e, h ∈ S v
      · obtain ⟨v, hve, hv⟩ := hin
        obtain ⟨hh, b, rfl⟩ := hS2 v h hv
        rw [if_pos hh]
        have h1 : |y e * prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e -
            y e * prodEnds (ellOf (MH ix) (GH ix ω') (YH ix)) e| ≤ 4 := by
          obtain ⟨a1, a2⟩ := hprod ω e
          obtain ⟨b1, b2⟩ := hprod ω' e
          obtain ⟨c1, c2⟩ := hy e
          rw [← mul_sub, abs_mul, abs_of_nonneg c1]
          have : |prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e -
              prodEnds (ellOf (MH ix) (GH ix ω') (YH ix)) e| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e -
            prodEnds (ellOf (MH ix) (GH ix ω') (YH ix)) e)]
        refine h1.trans ?_
        cases b
        · rw [if_pos hve]; split_ifs <;> norm_num
        · rw [if_pos hve]; split_ifs <;> norm_num
      · push Not at hin
        have h1 : prodEnds (ellOf (MH ix) (GH ix ω) (YH ix)) e =
            prodEnds (ellOf (MH ix) (GH ix ω') (YH ix)) e := by
          induction e using Sym2.ind with
          | h u v =>
            rw [prodEnds_mk, prodEnds_mk, hsame u (hin u (Sym2.mem_mk_left _ _)),
              hsame v (hin v (Sym2.mem_mk_right _ _))]
        rw [h1, sub_self, abs_zero]; split_ifs <;> norm_num
    have h2 : |F ω - F ω'| ≤ ∑ e ∈ L, if isH ix h then (if nb ix h true ∈ e then (4 : ℝ) else 0) +
        (if nb ix h false ∈ e then 4 else 0) else 0 := by
      show |∑ e ∈ L, _ - ∑ e ∈ L, _| ≤ _
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    refine h2.trans ?_
    have h3 : ∀ v : V n, ∑ e ∈ L, (if v ∈ e then (4 : ℝ) else 0) = 4 * deg L v := fun v => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
    simp only [c]
    by_cases hh : isH ix h
    · simp only [if_pos hh]
      rw [sum_add_distrib, h3, h3]
      split_ifs <;> linarith
    · simp only [if_neg hh, sum_const_zero]
      split_ifs <;> norm_num
  -- sum of the squares
  have hsq : ∑ h, c h ^ 2 ≤ 256 * L.card := by
    have h1 : ∀ h, c h ^ 2 ≤ (if isH ix h then
        64 * ((deg L (nb ix h true) : ℝ) + deg L (nb ix h false)) else 0) + if h = h₀ then 128 else 0 := by
      intro h
      have d1 : (deg L (nb ix h true) : ℝ) ≤ 1 := by exact_mod_cast hL1 _
      have d2 : (deg L (nb ix h false) : ℝ) ≤ 1 := by exact_mod_cast hL1 _
      have d3 : (0 : ℝ) ≤ deg L (nb ix h true) := Nat.cast_nonneg _
      have d4 : (0 : ℝ) ≤ deg L (nb ix h false) := Nat.cast_nonneg _
      simp only [c]
      split_ifs <;> nlinarith
    have h2 : ∑ h, (if isH ix h then
        64 * ((deg L (nb ix h true) : ℝ) + deg L (nb ix h false)) else 0) ≤ 128 * L.card := by
      let S' : Finset (V n × Bool) := univ.filter fun p => isH ix p.1
      have hinj : Set.InjOn (fun p : V n × Bool => nb ix p.1 p.2) S' := fun p hp q hq h => by
        obtain ⟨h1, h2⟩ := nb_inj (mem_filter.1 (mem_coe.1 hp)).2 (mem_filter.1 (mem_coe.1 hq)).2 h
        exact Prod.ext h1 h2
      have e1 : ∑ h, (if isH ix h then
          64 * ((deg L (nb ix h true) : ℝ) + deg L (nb ix h false)) else 0) =
            64 * ∑ p ∈ S', (deg L (nb ix p.1 p.2) : ℝ) := by
        show _ = 64 * ∑ p ∈ univ.filter (fun p : V n × Bool => isH ix p.1), _
        rw [sum_filter, Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [Fintype.sum_bool]
        by_cases hh : isH ix h <;> simp [hh]
      have e2 : ∑ p ∈ S', (deg L (nb ix p.1 p.2) : ℝ) ≤ ∑ v, (deg L v : ℝ) := by
        rw [← sum_image (f := fun v => (deg L v : ℝ)) hinj]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => Nat.cast_nonneg _
      have e3 : ∑ v, (deg L v : ℝ) = 2 * L.card := by exact_mod_cast ForestPieces.sum_deg_eq hloop
      rw [e1]; linarith
    have h3 : (1 : ℝ) ≤ L.card := by exact_mod_cast card_pos.2 ⟨e₀, he₀⟩
    calc ∑ h, c h ^ 2 ≤ ∑ h, ((if isH ix h then
          64 * ((deg L (nb ix h true) : ℝ) + deg L (nb ix h false)) else 0) +
            if h = h₀ then 128 else 0) := sum_le_sum fun h _ => h1 h
      _ = ∑ h, (if isH ix h then
          64 * ((deg L (nb ix h true) : ℝ) + deg L (nb ix h false)) else 0) + 128 := by
          rw [sum_add_distrib, sum_ite_eq']; simp
      _ ≤ _ := by linarith
  have hsq0 : 0 < ∑ h, c h ^ 2 := by
    refine (by norm_num : (0 : ℝ) < 64).trans_le (le_trans ?_ (single_le_sum (f := fun h => c h ^ 2)
      (fun h _ => sq_nonneg _) (mem_univ h₀)))
    have : (8 : ℝ) ≤ c h₀ := by
      simp only [c, if_true]
      split_ifs <;> [skip; norm_num]
      have d3 : (0 : ℝ) ≤ deg L (nb ix h₀ true) := Nat.cast_nonneg _
      have d4 : (0 : ℝ) ≤ deg L (nb ix h₀ false) := Nat.cast_nonneg _
      linarith
    nlinarith
  have hLc : (0 : ℝ) < L.card := by exact_mod_cast card_pos.2 ⟨e₀, he₀⟩
  have hmc := mcDiarmid (PrH n) F c hlip z hz
  refine le_trans (prob_mono' (PrH n) fun ω hω => ?_) (hmc.trans ?_)
  · -- the event is a deviation of `F`
    have h0 : L \ (chords (MH ix) (GH ix ω) ∅ ∩ wsupp (xH ix)) = L := by
      rw [chords_disj (ix := ix) ω, sdiff_empty]
    have h1 : F ω < (1 - 2 * zetaP n) * ∑ e ∈ L, y e - z := by
      have h2 := hω
      simp only at h2
      rwa [h0] at h2
    rw [hmean]
    have h2 : 0 ≤ ∑ e ∈ L, y e := sum_nonneg fun e _ => (hy e).1
    have h3 : 0 ≤ zetaP n := Real.rpow_nonneg (qP_pos n).le _
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hq1 : qP n ^ 4 ≤ 1 := pow_le_one₀ (qP_pos n).le (qP_le_one n)
    have h1 : (∑ i, c i ^ 2) ≤ 256 * L.card := hsq
    have h2 : 0 ≤ qP n ^ 4 := pow_nonneg (qP_pos n).le _
    have h4 := sq_nonneg z
    have key : ∀ s : ℝ, 0 < s → s ≤ 256 * L.card →
        -2 * z ^ 2 / s ≤ -(1 / 128) * qP n ^ 4 * z ^ 2 / L.card := by
      intro s hs hs'
      rw [div_le_div_iff₀ hs hLc]
      have h3 : qP n ^ 4 * s ≤ 256 * L.card := by nlinarith
      nlinarith
    exact key _ hsq0 h1

/-- **The conclusions of the selection theorem hold for this datum**: a law with (T1) to (T4) and (T6), for the
constants `c = 1/128`, `C = 2`, and without late double, so that (T5) is trivial. -/
theorem lawT_MH (hb : Big n m) : LawT (1 / 128) 2 (MH ix) (kH ix) (xH ix) (YH ix) (wsupp (xH ix)) (lawH ix) ∧
    ∀ s ∈ (lawH ix).supp, s.2 = ∅ := by
  classical
  have hst : ∀ s ∈ (lawH ix).supp, ∃ ω, s = (GH ix ω, ∅) := fun s hs => by
    obtain ⟨ω, h⟩ := (mem_push _ _).1 hs; exact ⟨ω, h.symm⟩
  refine ⟨⟨⟨fun s hs => push_pos _ _ (fun _ _ => by simp [PrH]) hs, ?_, ?_, ?_, ?_, ?_, T2_MH, T3_MH hb,
    fun L hL h1 hne y hy z hz => T6_MH hb L hL h1 hne y hy z hz⟩, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨ω, rfl⟩ := hst s hs; exact GH_sub ω
  · intro s hs v
    obtain ⟨ω, rfl⟩ := hst s hs
    calc deg (GH ix ω) v ≤ deg (wsupp (xH ix)) v := card_le_card (filter_subset_filter _ (GH_sub ω))
      _ ≤ _ := by rw [bdem_MH]; exact supp_deg v
  · intro e he
    unfold lawH
    rw [push_prob]
    by_cases h0 : xH ix e = 0
    · rw [h0]
      have : ∀ ω : (PrH n).Outcome, ¬ e ∈ GH ix ω := fun ω h => mem_wsupp.1 (GH_sub ω h) h0
      unfold FinProd.prob
      exact sum_eq_zero fun ω _ => if_neg (this ω)
    · obtain ⟨h, b, hh, rfl⟩ := se_of_supp h0
      rw [nb_supp hh]
      have h1 : ∀ ω : V n → Bool, se ix h b ∈ GH ix ω ↔ ω h = b := by
        intro ω
        constructor
        · intro h2
          obtain ⟨h', h3, h4⟩ := mem_GH.1 h2
          obtain ⟨rfl, h5⟩ := se_inj hh h3 h4
          exact h5.symm
        · intro h2; exact mem_GH.2 ⟨h, hh, by rw [h2]⟩
      let φ : Bool → ℝ := fun c => if c = b then 1 else 0
      have h2 : (PrH n).prob (fun ω => se ix h b ∈ GH ix ω) = (PrH n).expect (fun ω => φ (ω h)) := by
        unfold FinProd.prob FinProd.expect
        refine sum_congr rfl fun ω _ => ?_
        by_cases h3 : ω h = b
        · have h4 : φ (ω h) = 1 := if_pos h3
          rw [if_pos ((h1 ω).2 h3)]
          exact ((congrArg ((PrH n).weight ω * ·) h4).trans (mul_one _)).symm
        · have h4 : φ (ω h) = 0 := if_neg h3
          rw [if_neg fun h' => h3 ((h1 ω).1 h')]
          exact ((congrArg ((PrH n).weight ω * ·) h4).trans (mul_zero _)).symm
      refine h2.trans ((expect_bit h φ).trans ?_)
      cases b <;> simp [φ]
  · intro s hs
    obtain ⟨ω, rfl⟩ := hst s hs; exact empty_subset _
  · intro s hs t ht
    obtain ⟨ω, rfl⟩ := hst s hs; exact absurd ht (notMem_empty t)
  · intro s hs
    obtain ⟨ω, rfl⟩ := hst s hs
    intro u p hp
    exfalso
    refine (isAcyc_iff_isAcyclic (fun e he => ?_)).1 (acyc_GH (ix := ix) ω) p hp
    rcases mem_union.1 he with h | h
    · exact not_isDiag_of_edge ((matching_MH ix).1 e h)
    · obtain ⟨w, hw, rfl⟩ := mem_GH.1 h
      exact not_isDiag_of_edge (mem_freeE.1 (nb_free hw _)).1
  · intro s hs
    obtain ⟨ω, rfl⟩ := hst s hs; rfl

/-- **(D1) to (D4) and (T1) to (T6) are compatible on a datum with many holes.** For all large `m`, in dimension
`n = 3 + 3 m`: the matching `MH` is maximal, in case (a), with holes; `DrawData 33` holds with `x ≠ 0`; and a law
satisfies the conclusions of `InterfaceT`, the failure probability in (T5) being zero for all `H, p`. -/
theorem interface_MH : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (n : ℕ) (ix : Fin 3 ⊕ (Fin 3 × Fin m) ≃ Fin n),
    (holes (MH ix)).Nonempty ∧ DrawData 33 (MH ix) none (kH ix) (xH ix) (YH ix) (wsupp (xH ix)) ∧
      (wsupp (xH ix)).Nonempty ∧ ∃ μ : FinDist (DrawState n),
        LawT (1 / 128) 2 (MH ix) (kH ix) (xH ix) (YH ix) (wsupp (xH ix)) μ ∧
          ∀ H p : ℕ, μ.prob (fun ω => ¬ LateSparse (MH ix) none H p ω.2) = 0 := by
  classical
  obtain ⟨m₀, h₀⟩ := drawData_MH (B₀ := 33) (by norm_num)
  refine ⟨m₀, fun m hm n ix => ?_⟩
  obtain ⟨hb, hD⟩ := h₀ m hm n ix
  obtain ⟨hL, hT⟩ := lawT_MH (ix := ix) hb
  -- the origin is a hole
  have h0 : isH ix (fun _ => false) := by
    have h1 : cl ix (fun _ => false) = 0 := by unfold cl; simp
    rw [isH_iff ix h1]
    show md 0 (fun _ => false) = none
    decide
  refine ⟨⟨_, (mem_holes ix).2 h0⟩, hD, ⟨se ix _ true, mem_wsupp.2 (by rw [nb_supp h0]; norm_num)⟩,
    lawH ix, hL, fun H p => ?_⟩
  unfold FinDist.prob
  refine sum_eq_zero fun s hs => if_neg ?_
  rw [not_not, hT s hs]
  exact ⟨fun v => by simp, fun s hs => absurd hs (by simp)⟩

end Combined.Realize.Holes
