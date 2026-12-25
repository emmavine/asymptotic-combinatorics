module

public import HyperTours.Join.FewStep

/-!
# `FewStep`: probability of the good event, and the factor it gives
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours
namespace Join

variable {d b : ℕ} (P : Params) (s β C : ℝ)

lemma hasSel_eventually {s : ℝ} (hs : 0 < s) (hP : P.Valid s) :
    ∀ᶠ d : ℕ in atTop, ∀ b : ℕ, (d : ℝ) ^ (1 - P.ρ) / 2 ≤ b →
      (b : ℝ) ≤ 2 * (d : ℝ) ^ (1 - P.ρ) → HasSel P d b := by
  filter_upwards [contacts s P hs hP] with d hd b h1 h2 h hh hhb D hD
  have h3 : (b : ℝ) / 3 ≤ h := by
    rw [div_le_iff₀ three_pos, mul_comm]; exact_mod_cast hh
  obtain ⟨sel, m, l, pr, mean⟩ := hd b h1 h2 h h3 hhb D.1 D.2.1 D.2.2 hD
  exact ⟨sel, ⟨m, l, pr, mean⟩⟩

lemma card_levels (b : ℕ) :
    ∑ j ∈ range (b + 1), #(univ.filter fun y : Cube b => level y = b - j) = 2 ^ b := by
  have hl : ∀ y : Cube b, level y ≤ b := fun y =>
    (card_le_univ _).trans_eq (Fintype.card_fin b)
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Cube b)))
    (t := range (b + 1)) (f := fun y => b - level y) (fun _ _ =>
      mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le _ _))))
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [h]
  refine sum_congr rfl fun j hj => congrArg card (filter_congr fun y _ => ?_)
  have := hl y
  rw [mem_range] at hj
  constructor <;> intro <;> omega

/-- **One level.** -/
lemma level_prob (hsel : HasSel P d b)
    (hgood : ∀ R, Admissible P d R → (1:ℝ) / 2 ≤ (marks d).real {Z | (gset P s β C R Z).Nonempty})
    {j : ℕ} (hj : j ≤ b) :
    (1 / 2) ^ (#(univ.filter fun y : Cube b => level y = b - j) + 1)
        * (marks (d + b)).real (Ev P s β C j)
      ≤ (marks (d + b)).real (Ev (d := d) (b := b) P s β C (j + 1)) := by
  set h := b - j with hh
  set L := univ.filter fun y : Cube b => level y = h with hL
  -- first the horizontal marks of the level
  have step1 : (1 / 2) ^ #L * (marks (d + b)).real (Ev P s β C j)
      ≤ (marks (d + b)).real (Ev (d := d) (b := b) P s β C j ∩ Good P s β C j) := by
    refine resample_le (expMeasure 1) (T1 h) (measurableSet_Ev P s β C j)
      (measurableSet_Good P s β C j) (fun x z => ?_) (fun x _ => ?_)
    · exact dep_Ev P s β C (piecewise_agree (past_T1 hj) x z)
    set R : Cube b → Finset (Sym2 (Cube d)) :=
      fun y => reservedBy (st (d := d) (b := b) P s β C j x).1 y with hR
    set A : Cube b → Set (Sym2 (Cube (d + b)) → ℝ) :=
      fun y => lay (d := d) y ⁻¹' {Z | (gset P s β C (R y) Z).Nonempty} with hA
    have mG : ∀ y, MeasurableSet {Z : Sym2 (Cube d) → ℝ | (gset P s β C (R y) Z).Nonempty} :=
      fun y => (fm_gset P s β C (R y)).set fun G => G.Nonempty
    have hset : {z | (T1 h).piecewise z x ∈ Good P s β C j} = ⋂ y ∈ L, A y := by
      ext z
      have h0 := st_loc P s β C j (Y := (T1 h).piecewise z x) (Y' := x)
        (piecewise_agree (past_T1 hj) x z)
      have hl : ∀ y : Cube b, level y = h → lay y ((T1 h).piecewise z x) = lay (d := d) y z :=
        fun y hy => funext fun e => piecewise_eq_of_mem _ _ _ (mem_T1 hy e)
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hL, mem_filter, mem_univ, true_and, hA,
        Set.mem_preimage]
      refine forall₂_congr fun y hy => ?_
      rw [h0, hl y hy]
    have hprod := pi_real_biInter (μ := fun _ : Sym2 (Cube (d + b)) => expMeasure 1) L
      (fun y => univ.image (inLayer (d := d) y)) A (by
        intro y _ y' _ hne
        refine disjoint_left.2 fun f hf hf' => hne ?_
        obtain ⟨e, -, rfl⟩ := mem_image.1 hf
        obtain ⟨e', -, he⟩ := mem_image.1 hf'
        exact (inLayer_layer he).symm)
      (fun y _ => measurable_lay y (mG y))
      (fun y _ u v huv => by
        have : lay y u = lay (d := d) y v :=
          funext fun e => huv _ (mem_image_of_mem _ (mem_univ e))
        simp only [hA, Set.mem_preimage, this])
    have each : ∀ y ∈ L, (1:ℝ) / 2 ≤ (marks (d + b)).real (A y) := by
      intro y _
      have mp : MeasurePreserving (lay (d := d) y) (marks (d + b)) (marks d) :=
        mp_comp (expMeasure 1) (inLayer_injective y)
      have : (marks (d + b)).real (A y)
          = (marks d).real {Z | (gset P s β C (R y) Z).Nonempty} := by
        rw [measureReal_def, measureReal_def, hA]
        exact congrArg ENNReal.toReal (mp.measure_preimage (mG y).nullMeasurableSet)
      rw [this]
      exact hgood _ ((inv P s β C j (by omega) x).adm y)
    change _ ≤ (marks (d + b)).real {z | (T1 h).piecewise z x ∈ Good P s β C j}
    rw [hset]
    refine le_trans ?_ (le_of_eq hprod.symm)
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) each
  -- then the vertical marks
  have step2 : (1 / 2) * (marks (d + b)).real (Ev (d := d) (b := b) P s β C j ∩ Good P s β C j)
      ≤ (marks (d + b)).real (Ev (d := d) (b := b) P s β C j ∩ Good P s β C j
          ∩ Count P s β C j) := by
    refine resample_le (expMeasure 1) (T2 h)
      ((measurableSet_Ev P s β C j).inter (measurableSet_Good P s β C j))
      (measurableSet_Count P s β C j) (fun x z => ?_) (fun x hx => ?_)
    · have ag := piecewise_agree (past_T2 (d := d) (b := b) hj) x z
      exact and_congr (dep_Ev P s β C fun f hf => ag f (mem_union_left _ hf))
        (dep_Good P s β C ag)
    change _ ≤ (marks (d + b)).real {z | (T2 h).piecewise z x ∈ Count P s β C j}
    by_cases h3 : b ≤ 3 * h
    swap
    · have : {z | (T2 h).piecewise z x ∈ Count P s β C j} = Set.univ :=
        Set.eq_univ_of_forall fun z hb => absurd hb h3
      rw [this, probReal_univ]; norm_num
    set X := st (d := d) (b := b) P s β C j x with hX
    set D := dat P s β C h X x with hD
    have I := inv P s β C j (by omega) x
    have cond : Cond P h D := by
      intro y hy
      have hne := hx.2 y hy
      have hM : D.1 y = pickM (gset P s β C (reservedBy X.1 y) (lay y x)) := if_pos hy
      have hE : D.2.2 y = elig P (reservedBy X.1 y) (D.1 y) (lay y x) := if_pos hy
      have hR : D.2.1 y = reservedBy X.1 y := rfl
      have G := pickM_spec P s β C hne
      rw [← hM] at G
      obtain ⟨⟨g1, g2, g3, g4⟩, -, -⟩ := G
      classical
      refine ⟨by rw [hR]; exact I.adm y, g1, by rw [hR]; exact g2,
        by rw [hE, hR]; exact filter_subset _ _, fun f _ => ?_, g3, ?_⟩
      · rcases (parNb f ∩ D.2.2 y).eq_empty_or_nonempty with h0 | ⟨e, he⟩
        · rw [h0, card_empty, Nat.cast_zero]
          exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        obtain ⟨he1, he2⟩ := mem_inter.1 he
        rw [hE] at he2
        have el := (mem_filter.1 he2).2
        refine le_trans ?_ (el.2.2.2 f (parNb_symm he1))
        have hsub : ((parNb f ∩ D.2.2 y : Finset _) : Set (Sym2 (Cube d)))
            ⊆ {e' | e' ∈ parNb f ∧ lay y x e' ≤ P.h0 d} := by
          intro e' he'
          obtain ⟨a1, a2⟩ := mem_inter.1 (mem_coe.1 he')
          rw [hE] at a2
          exact ⟨a1, (mem_filter.1 a2).2.2.2.1⟩
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset] at this
        exact_mod_cast this
      · refine le_trans (le_of_eq ?_) g4
        have : (((D.1 y \ D.2.1 y) \ D.2.2 y : Finset _) : Set (Sym2 (Cube d)))
            = {e | e ∈ D.1 y \ reservedBy X.1 y
              ∧ ¬ Eligible P d (reservedBy X.1 y) (lay y x) e} := by
          ext e
          rw [hE, hR]
          simp only [elig, coe_sdiff, Set.mem_diff, mem_coe, mem_filter, Set.mem_ofPred_eq,
            Finset.mem_sdiff]
          tauto
        rw [← this, Set.ncard_coe_finset]
    obtain ⟨sel0, hsel0⟩ := hsel h h3 (by omega) D cond
    obtain ⟨sel, -, hs, he⟩ : ∃ sel, b ≤ 3 * h ∧ Sel P h D sel ∧ selF P h D = sel := by
      classical
      have H : ∃ sel, b ≤ 3 * h ∧ Sel P h D sel := ⟨sel0, h3, hsel0⟩
      exact ⟨H.choose, H.choose_spec.1, H.choose_spec.2,
        funext fun Y => by unfold selF; rw [dif_pos H]⟩
    set bound := 8 * (#L : ℝ) * (2 ^ d * (d : ℝ) ^ (-P.τ - 2)) with hbound
    set F : (Sym2 (Cube (d + b)) → ℝ) → ℝ :=
      fun W => ∑ y ∈ L, (unserved D.1 (sel W) y : ℝ) with hF
    have Fm : Measurable F := by
      have : FM sel := FM.finset hs.meas
      refine Finset.measurable_sum _ fun y _ => ?_
      have h2 : FM (fun W => unserved D.1 (sel W) y) := this.comp fun S => unserved D.1 S y
      refine measurable_from_top.comp (f := fun W => unserved D.1 (sel W) y)
        (g := fun n : ℕ => (n : ℝ)) (measurable_to_countable' fun n => h2 n)
    have F0 : ∀ W, 0 ≤ F W := fun W => sum_nonneg fun _ _ => Nat.cast_nonneg _
    have Fi : Integrable F (marks (d + b)) := by
      refine Integrable.of_bound Fm.aestronglyMeasurable
        (∑ y ∈ L, (Nat.card (gr (D.1 y)).ConnectedComponent : ℝ)) (ae_of_all _ fun W => ?_)
      rw [Real.norm_of_nonneg (F0 W)]
      refine sum_le_sum fun y _ => ?_
      unfold unserved
      exact_mod_cast Finite.card_subtype_le _
    have sub : {W | F W ≤ bound} ⊆ {z | (T2 h).piecewise z x ∈ Count P s β C j} := by
      intro W hW _
      have n1 := (new_props P h D ((T2 h).piecewise W x)).1
      have agT1 : ∀ f ∈ T1 (d := d) (b := b) h, (T2 h).piecewise W x f = x f :=
        piecewise_agree (T1_T2 h h) x W
      have h0 := st_loc P s β C j (Y := (T2 h).piecewise W x) (Y' := x)
        (piecewise_agree (disjoint_of_subset_left subset_union_left (past_T2 hj)) x W)
      have h1 := (newM_loc P s β C h X agT1).2
      have h2 : selF P h D ((T2 h).piecewise W x) = sel W := by
        rw [selF_loc P h D (Y' := W) fun f hf => piecewise_eq_of_mem _ _ _ hf, he]
      have hstj : st (d := d) (b := b) P s β C (j + 1) ((T2 h).piecewise W x)
          = (X.1 ∪ sel W, D.1) := by
        change step P s β C h (st P s β C j ((T2 h).piecewise W x)) ((T2 h).piecewise W x) = _
        rw [h0]
        unfold step
        rw [← hX, h1, ← hD, h2]
        have : newM P s β C h X ((T2 h).piecewise W x) = D.1 := (newM_loc P s β C h X agT1).1
        rw [this]
      rw [hstj]
      refine le_trans (le_of_eq (sum_congr rfl fun y hy => ?_)) hW
      have hyh : level y = h := (mem_filter.1 hy).2
      have key : ∀ c : Contact d b, c.1 = y → (c ∈ X.1 ∪ sel W ↔ c ∈ sel W) := by
        intro c hc
        refine ⟨fun h' => ?_, mem_union_right _⟩
        rcases mem_union.1 h' with h' | h'
        swap
        · exact h'
        have := (I.lev c h').1
        rw [hc, hyh] at this
        omega
      congr 1
      unfold unserved
      refine Nat.card_congr (Equiv.subtypeEquivRight fun K => ?_)
      exact forall_congr' fun c => ⟨fun h' hc hy' => h' ((key c hy').2 hc) hy',
        fun h' hc hy' => h' ((key c hy').1 hc) hy'⟩
    refine le_trans ?_ (measureReal_mono sub)
    have mean : ∫ W, F W ∂marks (d + b)
        ≤ 4 * (#L : ℝ) * (2 ^ d * (d : ℝ) ^ (-P.τ - 2)) := hs.mean
    have hm : MeasurableSet {W | F W ≤ bound} := Fm measurableSet_Iic
    have key : (1:ℝ) / 2 ≤ 1 - (marks (d + b)).real {W | F W ≤ bound}ᶜ := by
      have hb0 : 0 ≤ bound := by positivity
      rcases hb0.lt_or_eq with hpos | h0
      · have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ F0) Fi bound
        have : (marks (d + b)).real {W | F W ≤ bound}ᶜ ≤ (marks (d + b)).real {W | bound ≤ F W} :=
          measureReal_mono (show {W | F W ≤ bound}ᶜ ⊆ {W | bound ≤ F W} from
            fun W hW => by
              have h' : ¬ F W ≤ bound := hW
              exact (not_le.1 h').le)
        have h2 : bound * (marks (d + b)).real {W | F W ≤ bound}ᶜ ≤ bound * (1 / 2) := by
          refine (mul_le_mul_of_nonneg_left this hb0).trans (mk.trans (mean.trans_eq ?_))
          rw [hbound]; ring
        have := le_of_mul_le_mul_left h2 hpos
        linarith
      · have hF0 : ∫ W, F W ∂marks (d + b) = 0 := by
          refine le_antisymm (mean.trans (le_of_eq ?_)) (integral_nonneg F0)
          have : bound = 2 * (4 * (#L : ℝ) * (2 ^ d * (d : ℝ) ^ (-P.τ - 2))) := by
            rw [hbound]; ring
          linarith
        have hae := (integral_eq_zero_iff_of_nonneg F0 Fi).1 hF0
        have : (marks (d + b)).real {W | F W ≤ bound}ᶜ = 0 := by
          rw [measureReal_def]
          refine (ENNReal.toReal_eq_zero_iff _).2 (Or.inl (ae_iff.1 ?_))
          filter_upwards [hae] with W hW
          rw [hW, ← h0]; exact le_rfl
        rw [this]; norm_num
    rw [probReal_compl_eq_one_sub hm] at key
    linarith
  rw [Ev_succ]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left step1 (by norm_num : (0:ℝ) ≤ 1 / 2)).trans step2)
  rw [pow_succ']
  exact le_of_eq (mul_assoc _ _ _)

/-- The probability of the good event. -/
lemma Ev_prob (hsel : HasSel P d b)
    (hgood : ∀ R, Admissible P d R → (1:ℝ) / 2 ≤ (marks d).real {Z | (gset P s β C R Z).Nonempty}) :
    (1 / 2 : ℝ) ^ (2 ^ b + (b + 1))
      ≤ (marks (d + b)).real (Ev (d := d) (b := b) P s β C (b + 1)) := by
  have all : ∀ j ≤ b + 1,
      (1 / 2 : ℝ) ^ (∑ i ∈ range j, (#(univ.filter fun y : Cube b => level y = b - i) + 1))
        ≤ (marks (d + b)).real (Ev (d := d) (b := b) P s β C j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [Ev]
    | succ j ih =>
      intro hj
      rw [sum_range_succ, pow_add, mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
        (level_prob P s β C hsel hgood (by omega))
  have := all (b + 1) le_rfl
  rwa [sum_add_distrib, card_levels, sum_const, card_range, smul_eq_mul, mul_one] at this

/-! ## The factor on the good event -/

/-- A layer does not change after its level has been treated. -/
lemma stable (Y : Sym2 (Cube (d + b)) → ℝ) {y : Cube b} {j : ℕ} (hj : j ≤ b)
    (hy : level y = b - j) (k : ℕ) (hk : j + 1 ≤ k) (hkb : k ≤ b + 1) :
    (st P s β C k Y).2 y = (st (d := d) (b := b) P s β C (j + 1) Y).2 y ∧
      reservedBy (st P s β C k Y).1 y = reservedBy (st (d := d) (b := b) P s β C j Y).1 y ∧
      ∀ c : Contact d b, c.1 = y →
        (c ∈ (st P s β C k Y).1 ↔ c ∈ (st (d := d) (b := b) P s β C (j + 1) Y).1) := by
  have res : ∀ i, j ≤ i → i ≤ b →
      reservedBy (st (d := d) (b := b) P s β C (i + 1) Y).1 y
        = reservedBy (st (d := d) (b := b) P s β C i Y).1 y := by
    intro i hi hib
    change reservedBy (_ ∪ selF P (b - i) _ Y) y = _
    rw [reservedBy_union, reservedBy_empty_of (A := selF P (b - i) _ Y), union_empty]
    intro c hc e
    have h1 := ((new_props P _ _ _).1 c hc).2.2.1
    rw [e, hy] at h1
    omega
  induction k, hk using Nat.le_induction with
  | base => exact ⟨rfl, res j le_rfl hj, fun _ _ => Iff.rfl⟩
  | succ k hk ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    refine ⟨?_, (res k (by omega) (by omega)).trans h2, fun c hc => ?_⟩
    · rw [← h1]
      change newM P s β C (b - k) _ Y y = _
      exact if_neg (by omega)
    · rw [← h3 c hc]
      change c ∈ _ ∪ selF P (b - k) _ Y ↔ _
      refine ⟨fun h => ?_, mem_union_left _⟩
      rcases mem_union.1 h with h | h
      · exact h
      have h4 := ((new_props P _ _ _).1 c h).1
      rw [hc, hy] at h4
      omega

lemma factor_of_Ev (hℓ : 0 < P.ℓ d) {Y : Sym2 (Cube (d + b)) → ℝ}
    (hY : Y ∈ Ev P s β C (b + 1)) :
    ∃ M : Finset (Sym2 (Cube (d + b))), IsTwoFactor (Q (d + b)) M ∧
      (numCycles M : ℝ) ≤ 8 * 2 ^ b * (2 ^ d * (d : ℝ) ^ (-P.τ - 2))
        + #(univ.filter fun y : Cube b => 3 * level y < b) * 2 ^ d ∧
      ∀ (g : ℝ → ℝ) (B : ℝ), Monotone g → (∀ t, 0 ≤ g t) →
        (∀ (y : Cube b) (R N : Finset (Sym2 (Cube d))), Gd P s β C R (lay y Y) N →
          ∑ e ∈ N \ R, g (lay y Y e) ≤ B) →
        ∑ e ∈ M, g (Y e) ≤ 2 ^ b * B + 2 * (2 ^ b * 2 ^ d / P.ℓ d) * g (P.h1 d) := by
  set x := st (d := d) (b := b) P s β C (b + 1) Y with hx
  have hlev : ∀ y : Cube b, level y ≤ b := fun y =>
    (card_le_univ _).trans_eq (Fintype.card_fin b)
  have I := inv (d := d) (b := b) P s β C (b + 1) le_rfl Y
  rw [← hx] at I
  have hGood : ∀ y : Cube b, Gd P s β C (reservedBy x.1 y) (lay y Y) (x.2 y) := by
    intro y
    have hl := hlev y
    set j := b - level y with hj
    have hjb : j ≤ b := by omega
    have hyj : level y = b - j := by omega
    have hg := (Set.mem_iInter₂.1 hY j (mem_range.2 (by omega))).1 y hyj
    obtain ⟨s1, s2, -⟩ := stable P s β C Y hjb hyj (b + 1) (by omega) le_rfl
    rw [hx, s1, s2]
    have : (st (d := d) (b := b) P s β C (j + 1) Y).2 y
        = pickM (gset P s β C (reservedBy (st (d := d) (b := b) P s β C j Y).1 y) (lay y Y)) :=
      if_pos hyj
    rw [this]
    exact pickM_spec P s β C hg
  have hsw : ∀ y, IsTwoFactor (Q d) (x.2 y) ∧ reservedBy x.1 y ⊆ x.2 y := fun y =>
    ⟨(hGood y).1.1, (hGood y).1.2.1⟩
  have hval : ValidContacts x.2 x.1 :=
    ⟨fun c hc => ⟨(I.lev c hc).2.2, (I.lev c hc).2.1⟩,
      fun c hc => mem_sdiff.2 (I.src c hc), I.disj, I.one⟩
  obtain ⟨M, h2, hcyc, hsub⟩ := switching d b x.2 x.1 hsw hval
  have ucard : ∀ y, (unserved x.2 x.1 y : ℝ) ≤ 2 ^ d := by
    intro y
    have h1 : unserved x.2 x.1 y ≤ Fintype.card (Cube d) := by
      unfold unserved
      refine (Finite.card_subtype_le _).trans ?_
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_surjective (gr (x.2 y)).connectedComponentMk Quot.mk_surjective
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact_mod_cast h1
  refine ⟨M, h2, ?_, fun g B gm g0 hB => ?_⟩
  · refine (Nat.cast_le.2 hcyc).trans ?_
    rw [Nat.cast_sum, ← sum_filter_add_sum_filter_not univ (fun y : Cube b => 3 * level y < b),
      add_comm]
    refine add_le_add ?_ ?_
    swap
    · refine (sum_le_card_nsmul _ _ _ fun y _ => ucard y).trans_eq (nsmul_eq_mul _ _)
    set w := 2 ^ d * (d : ℝ) ^ (-P.τ - 2) with hw
    have w0 : 0 ≤ w := by positivity
    set up := univ.filter fun y : Cube b => ¬ 3 * level y < b with hup
    have fib : ∑ y ∈ up, (unserved x.2 x.1 y : ℝ)
        = ∑ j ∈ range (b + 1), ∑ y ∈ up.filter (fun y => b - level y = j),
            (unserved x.2 x.1 y : ℝ) :=
      (sum_fiberwise_of_maps_to (fun y _ => mem_range.2 (by omega)) _).symm
    have each : ∀ j ∈ range (b + 1), ∑ y ∈ up.filter (fun y => b - level y = j),
        (unserved x.2 x.1 y : ℝ)
          ≤ 8 * #(univ.filter fun y : Cube b => level y = b - j) * w := by
      intro j hj
      rw [mem_range] at hj
      by_cases h3 : b ≤ 3 * (b - j)
      swap
      · have : up.filter (fun y => b - level y = j) = ∅ := by
          refine filter_eq_empty_iff.2 fun y hy e => ?_
          have h4 := (mem_filter.1 hy).2
          have := hlev y
          omega
        rw [this, sum_empty]
        positivity
      have hc := (Set.mem_iInter₂.1 hY j (mem_range.2 hj)).2 h3
      have e1 : up.filter (fun y => b - level y = j)
          = univ.filter fun y : Cube b => level y = b - j := by
        ext y
        have := hlev y
        simp only [hup, mem_filter, mem_univ, true_and]
        omega
      rw [e1]
      refine le_trans (le_of_eq (sum_congr rfl fun y hy => ?_)) hc
      have hyj : level y = b - j := (mem_filter.1 hy).2
      obtain ⟨s1, -, s3⟩ := stable P s β C Y (show j ≤ b by omega) hyj (b + 1) (by omega) le_rfl
      congr 1
      unfold unserved
      rw [hx, s1]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun K => ?_)
      exact forall_congr' fun c => ⟨fun h' hc hy' => h' ((s3 c hy').2 hc) hy',
        fun h' hc hy' => h' ((s3 c hy').1 hc) hy'⟩
    rw [fib]
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [← sum_mul, ← mul_sum, ← Nat.cast_sum, card_levels]
    push_cast; ring
  · -- the weights
    have union_le : ∀ (S T : Finset (Sym2 (Cube (d + b)))),
        ∑ e ∈ S ∪ T, g (Y e) ≤ ∑ e ∈ S, g (Y e) + ∑ e ∈ T, g (Y e) := by
      intro S T
      have h := sum_union_inter (s₁ := S) (s₂ := T) (f := fun e => g (Y e))
      have : 0 ≤ ∑ e ∈ S ∩ T, g (Y e) := sum_nonneg fun _ _ => g0 _
      linarith
    have biU : ∀ {ι : Type} [DecidableEq ι] (I0 : Finset ι)
        (F : ι → Finset (Sym2 (Cube (d + b)))),
        ∑ e ∈ I0.biUnion F, g (Y e) ≤ ∑ i ∈ I0, ∑ e ∈ F i, g (Y e) := by
      intro ι _ I0 F
      induction I0 using Finset.induction with
      | empty => simp
      | insert i I0 hi ih =>
        rw [biUnion_insert, sum_insert hi]
        exact (union_le _ _).trans (add_le_add le_rfl ih)
    have biU' : ∀ (F : Cube b → Finset (Sym2 (Cube (d + b)))),
        ∑ e ∈ univ.biUnion F, g (Y e) ≤ ∑ y, ∑ e ∈ F y, g (Y e) := by
      intro F
      have : ∀ I0 : Finset (Cube b),
          ∑ e ∈ I0.biUnion F, g (Y e) ≤ ∑ i ∈ I0, ∑ e ∈ F i, g (Y e) := by
        intro I0
        induction I0 using Finset.induction with
        | empty => simp
        | insert i I0 hi ih =>
          rw [biUnion_insert, sum_insert hi]
          exact (union_le _ _).trans (add_le_add le_rfl ih)
      exact this univ
    have biC : ∀ (F : Contact d b → Finset (Sym2 (Cube (d + b)))) (I0 : Finset (Contact d b)),
        ∑ e ∈ I0.biUnion F, g (Y e) ≤ ∑ i ∈ I0, ∑ e ∈ F i, g (Y e) := by
      intro F I0
      induction I0 using Finset.induction with
      | empty => simp
      | insert i I0 hi ih =>
        rw [biUnion_insert, sum_insert hi]
        exact (union_le _ _).trans (add_le_add le_rfl ih)
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => g0 _).trans ((union_le _ _).trans
      (add_le_add ?_ ?_))
    · refine (biU' _).trans ?_
      refine (sum_le_card_nsmul univ _ B fun y _ => ?_).trans_eq (by
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl)
      rw [sum_image (fun e _ e' _ h => inLayer_injective y h)]
      exact hB y _ _ (hGood y)
    · refine (biC _ _).trans ?_
      have per : ∀ c ∈ x.1, ∑ e ∈ (univ.filter fun u => u ∈ c.2.1).image
          (fun u => vert u c.1 c.2.2), g (Y e) ≤ 2 * g (P.h1 d) := by
        intro c hc
        have h1 : #((univ.filter fun u => u ∈ c.2.1).image fun u => vert u c.1 c.2.2) ≤ 2 := by
          refine card_image_le.trans ?_
          obtain ⟨y, e, z⟩ := c
          induction e using Sym2.ind with
          | _ a a' =>
            have : (univ.filter fun u => u ∈ s(a, a')) = {a, a'} := by ext; simp
            dsimp only
            rw [this]; exact card_le_two
        refine (sum_le_card_nsmul _ _ (g (P.h1 d)) fun e he => ?_).trans ?_
        · obtain ⟨u, hu, rfl⟩ := mem_image.1 he
          exact gm (I.marks c hc u (mem_filter.1 hu).2)
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (g0 _)
      have ccard : (#x.1 : ℝ) ≤ 2 ^ b * 2 ^ d / P.ℓ d := by
        have hℓ' : (0:ℝ) < P.ℓ d := by exact_mod_cast hℓ
        rw [le_div_iff₀ hℓ']
        have fib : #x.1 = ∑ y, #(x.1.filter fun c => c.1 = y) :=
          card_eq_sum_card_fiberwise fun _ _ => mem_univ _
        have each : ∀ y : Cube b, #(x.1.filter fun c => c.1 = y) * P.ℓ d ≤ 2 ^ d := by
          intro y
          set S := x.1.filter fun c => c.1 = y with hS
          set cyc : Contact d b → Finset (Cube d) := fun c =>
            univ.filter fun v => (gr (x.2 y)).Reachable c.2.1.out.1 v with hcyc'
          have big : ∀ c ∈ S, P.ℓ d ≤ #(cyc c) := by
            intro c hc
            obtain ⟨hcx, hcy⟩ := mem_filter.1 hc
            have h1 := I.long c hcx _ c.2.1.out_fst_mem
            have h2 : ((gr (x.2 c.1)).connectedComponentMk c.2.1.out.1).supp.ncard
                = #(cyc c) := by
              rw [Set.ncard_eq_toFinset_card']
              refine congrArg card (ext fun v => ?_)
              simp only [hcyc', Set.mem_toFinset, mem_filter, mem_univ, true_and,
                SimpleGraph.ConnectedComponent.mem_supp_iff,
                SimpleGraph.ConnectedComponent.eq, hcy]
              exact SimpleGraph.reachable_comm
            omega
          have dj : (S : Set (Contact d b)).PairwiseDisjoint cyc := by
            intro c hc c' hc' hne
            refine disjoint_left.2 fun v hv hv' => hne ?_
            obtain ⟨hcx, hcy⟩ := mem_filter.1 hc
            obtain ⟨hcx', hcy'⟩ := mem_filter.1 hc'
            have r1 := (mem_filter.1 hv).2
            have r2 := (mem_filter.1 hv').2
            refine I.one c hcx c' hcx' (hcy.trans hcy'.symm) _ _ c.2.1.out_fst_mem
              c'.2.1.out_fst_mem ?_
            rw [hcy]; exact r1.trans r2.symm
          have h1 := card_nsmul_le_sum S (fun c => #(cyc c)) _ big
          rw [← card_biUnion dj, smul_eq_mul] at h1
          refine h1.trans ((card_le_univ _).trans_eq ?_)
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have h1 : #x.1 * P.ℓ d ≤ 2 ^ b * 2 ^ d := by
          rw [fib, sum_mul]
          refine (sum_le_card_nsmul univ _ _ fun y _ => each y).trans_eq ?_
          rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
        exact_mod_cast h1
      refine (sum_le_card_nsmul _ _ _ per).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right ccard (mul_nonneg zero_le_two (g0 _))).trans_eq ?_
      ring

end Join
end HyperTours
