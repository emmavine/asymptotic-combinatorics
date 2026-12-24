module

public import GrayFine.Cycles.Spread

/-!
# Section 8.4: the union bound over concentrated marks

A marked cycle is a pair: a short cycle and one of its edges. We bound the number of elements of the family with three
disjoint sets of marked cycles: a small sample, many cycles with marks predicted by the sample, and others. The margin
is `1.59 * 0.43 + 0.876 * 0.54 > 1`, see (8.11).
-/

@[expose] public section

open SimpleGraph Finset Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

variable {d : ℕ} {J : Finset (V d)} {P X : SimpleGraph (V d)}

/-- A cycle with a mark. -/
abbrev Marked (d : ℕ) := SimpleGraph (V d) × Sym2 (V d)

/-- The marked short cycles with a mark in `F`. -/
def markedCls (k : ℕ) (J : Finset (V d)) (P : SimpleGraph (V d)) (F : Finset (Flag d)) : Finset (Marked d) :=
  (Ishort k).biUnion fun q => marked J P F q.1 q.2

/-- The flags of the marks. -/
def fl (A : Finset (Marked d)) : Finset (Flag d) := univ.filter fun f => edgeOf f ∈ A.image Prod.snd

lemma markedCls_sum (k : ℕ) (J : Finset (V d)) (P : SimpleGraph (V d)) (F : Finset (Flag d)) {w : ℕ → ℝ} :
    ∑ a ∈ markedCls k J P F, w (len a.1) = ∑ q ∈ Ishort k, ((marked J P F q.1 q.2).card : ℝ) * w q.1 := by
  have hdis : ((Ishort k : Finset _) : Set (ℕ × ℕ)).PairwiseDisjoint fun q => marked J P F q.1 q.2 := by
    intro q _ q' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha ha'
    have h1 := (mem_filter.mp (mem_filter.mp ha).2.1).2.2
    have h2 := (mem_filter.mp (mem_filter.mp ha').2.1).2.2
    exact hne (Prod.ext (by omega) (by omega))
  rw [markedCls, sum_biUnion hdis]
  refine sum_congr rfl fun q _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a ha => ?_
  rw [(mem_filter.mp (mem_filter.mp ha).2.1).2.2.1]

lemma marked_univ_card (l j : ℕ) (F : Finset (Flag d)) : (marked J P F l j).card ≤ l * (pieces J P l j).card := by
  have h : marked J P F l j ⊆ (pieces J P l j).biUnion fun κ => (univ.filter fun e => e ∈ κ.edgeSet).image (Prod.mk κ) := by
    intro a ha
    obtain ⟨h1, h2, -⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨a.1, h1, mem_image.mpr ⟨a.2, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [mul_comm]
  refine (sum_le_card_nsmul _ _ l fun κ hκ => ?_).trans_eq (smul_eq_mul _ _)
  refine card_image_le.trans ?_
  rw [← (mem_filter.mp hκ).2.2.1, len, ← Set.ncard_coe_finset]
  exact (congrArg Set.ncard (by ext e; simp)).le

lemma fiber_card (e : Sym2 (V d)) : (univ.filter fun f : Flag d => edgeOf f = e).card ≤ 2 := by
  induction e with | _ a b
  have h : (univ.filter fun f : Flag d => edgeOf f = s(a, b)) ⊆
      (univ.filter fun i => bitFlip i a = b).image (Prod.mk a) ∪ (univ.filter fun i => bitFlip i b = a).image (Prod.mk b) := by
    rintro ⟨v, i⟩ hf
    have he : s(v, bitFlip i v) = s(a, b) := (mem_filter.mp hf).2
    rcases Sym2.eq_iff.mp he with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩)
  have h1 (a b : V d) : ((univ.filter fun i => bitFlip i a = b).image (Prod.mk a)).card ≤ 1 := by
    refine card_image_le.trans (card_le_one.mpr fun i hi j hj => ?_)
    exact RuskeySavage.flip_inj_left ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  exact (card_le_card h).trans ((card_union_le _ _).trans (add_le_add (h1 a b) (h1 b a)))

lemma card_le_two_mul_image (F : Finset (Flag d)) : F.card ≤ 2 * (F.image edgeOf).card :=
  card_le_mul_card_image F 2 fun e _ => (card_le_card (filter_subset_filter _ (subset_univ F))).trans (fiber_card e)

lemma fl_card (A : Finset (Marked d)) : (fl A).card ≤ 2 * A.card := by
  refine (card_le_two_mul_image _).trans (Nat.mul_le_mul_left _ ?_)
  refine (card_le_card fun e he => ?_).trans (card_image_le (f := Prod.snd))
  obtain ⟨f, hf, rfl⟩ := mem_image.mp he
  exact (mem_filter.mp hf).2

/-- The sizes of the second and of the third group. -/
def size₁ (d : ℕ) : ℕ := ⌈43 / 100 * T d⌉₊
def size₂ (d : ℕ) : ℕ := ⌈54 / 100 * T d⌉₊

/-- Three disjoint sets of marked cycles; the marks of the second one are predicted by the first one. -/
structure Triple (k : ℕ) (J : Finset (V d)) (P : SimpleGraph (V d)) (A₀ A₁ A₂ : Finset (Marked d)) : Prop where
  sub₀ : A₀ ⊆ markedCls k J P univ
  card₀ : A₀.card ≤ sampleSize d
  sub₁ : A₁ ⊆ markedCls k J P (pred (fl A₀))
  card₁ : A₁.card = size₁ d
  sub₂ : A₂ ⊆ markedCls k J P univ
  card₂ : A₂.card = size₂ d
  disj₁ : Disjoint A₀ A₁
  disj₂ : Disjoint (A₀ ∪ A₁) A₂
  inj : Set.InjOn Prod.fst ((A₀ ∪ A₁ ∪ A₂ : Finset (Marked d)) : Set (Marked d))

/-- The elements of the family with such a triple. -/
def conc (k : ℕ) (J : Finset (V d)) (P : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))) :
    Finset (SimpleGraph (V d)) :=
  𝒳.filter fun X => ∃ A₀ A₁ A₂, Triple k J P A₀ A₁ A₂ ∧ (A₀ ∪ A₁ ∪ A₂).image Prod.fst ⊆ cyc P X

lemma sum_powerset_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ D ∈ S.powerset, ∏ a ∈ D, w a ≤ Real.exp (∑ a ∈ S, w a) := by
  rw [← prod_one_add, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun a _ => by linarith [hw a]) fun a _ => by linarith [Real.add_one_le_exp (w a)]

/-- The union bound over the triples. -/
theorem conc_bound (k : ℕ) {𝒳 : Finset (SimpleGraph (V d))} {w : SimpleGraph (V d) → ℝ} (hw : ∀ κ, 0 ≤ w κ)
    {M x y : ℝ} (hM : 0 ≤ M) (h : ∀ D, ((hits P 𝒳 D).card : ℝ) ≤ M * ∏ κ ∈ D, w κ)
    (hx : ∑ a ∈ markedCls k J P univ, w a.1 ≤ x)
    (hy : ∀ A₀ : Finset (Marked d), A₀.card ≤ sampleSize d → ∑ a ∈ markedCls k J P (pred (fl A₀)), w a.1 ≤ y) :
    ((conc k J P 𝒳).card : ℝ) ≤
      M * (Real.exp x * (y ^ size₁ d / (size₁ d).factorial) * (x ^ size₂ d / (size₂ d).factorial)) := by
  set 𝓜 := markedCls k J P univ
  let S₀ := 𝓜.powerset.filter fun A => A.card ≤ sampleSize d
  have hx0 : 0 ≤ ∑ a ∈ 𝓜, w a.1 := sum_nonneg fun a _ => hw _
  let f (A₀ A₁ A₂ : Finset (Marked d)) : ℝ :=
    if Triple k J P A₀ A₁ A₂ then ((hits P 𝒳 ((A₀ ∪ A₁ ∪ A₂).image Prod.fst)).card : ℝ) else 0
  have h1 : ((conc k J P 𝒳).card : ℝ) ≤ ∑ A₀ ∈ S₀, ∑ A₁ ∈ (markedCls k J P (pred (fl A₀))).powersetCard (size₁ d),
      ∑ A₂ ∈ 𝓜.powersetCard (size₂ d), f A₀ A₁ A₂ := by
    have hsub : conc k J P 𝒳 ⊆ S₀.biUnion fun A₀ => ((markedCls k J P (pred (fl A₀))).powersetCard (size₁ d)).biUnion fun A₁ =>
        (𝓜.powersetCard (size₂ d)).biUnion fun A₂ =>
          if Triple k J P A₀ A₁ A₂ then hits P 𝒳 ((A₀ ∪ A₁ ∪ A₂).image Prod.fst) else ∅ := by
      intro X hX
      obtain ⟨hX, A₀, A₁, A₂, ht, hc⟩ := mem_filter.mp hX
      refine mem_biUnion.mpr ⟨A₀, mem_filter.mpr ⟨mem_powerset.mpr ht.sub₀, ht.card₀⟩, mem_biUnion.mpr
        ⟨A₁, mem_powersetCard.mpr ⟨ht.sub₁, ht.card₁⟩, mem_biUnion.mpr ⟨A₂, mem_powersetCard.mpr ⟨ht.sub₂, ht.card₂⟩, ?_⟩⟩⟩
      rw [ite_eq_left ht]
      exact mem_filter.mpr ⟨hX, hc⟩
    refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
    push_cast
    refine sum_le_sum fun A₀ _ => (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    refine sum_le_sum fun A₁ _ => (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    refine sum_le_sum fun A₂ _ => ?_
    simp only [f]
    split <;> simp
  have h2 (A₀ A₁ A₂ : Finset (Marked d)) : f A₀ A₁ A₂ ≤
      M * ((∏ a ∈ A₀, w a.1) * ((∏ a ∈ A₁, w a.1) * ∏ a ∈ A₂, w a.1)) := by
    simp only [f]
    split
    · next ht =>
      refine (h _).trans_eq ?_
      rw [prod_image ht.inj, prod_union ht.disj₂, prod_union ht.disj₁, mul_assoc]
    · exact mul_nonneg hM (mul_nonneg (prod_nonneg fun a _ => hw _) (mul_nonneg (prod_nonneg fun a _ => hw _)
        (prod_nonneg fun a _ => hw _)))
  have hw' : ∀ a : Marked d, 0 ≤ w a.1 := fun a => hw _
  refine h1.trans ?_
  have h3 : ∀ A₀ ∈ S₀, ∑ A₁ ∈ (markedCls k J P (pred (fl A₀))).powersetCard (size₁ d),
      ∑ A₂ ∈ 𝓜.powersetCard (size₂ d), f A₀ A₁ A₂ ≤
      (∏ a ∈ A₀, w a.1) * (M * ((y ^ size₁ d / (size₁ d).factorial) * (x ^ size₂ d / (size₂ d).factorial))) := by
    intro A₀ hA₀
    have h4 := (sum_powersetCard (markedCls k J P (pred (fl A₀))) (fun a => w a.1) (fun a _ => hw' a) (size₁ d)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun a _ => hw' a) (hy A₀ (mem_filter.mp hA₀).2) _)
        (Nat.cast_nonneg _))
    have h5 := (sum_powersetCard 𝓜 (fun a => w a.1) (fun a _ => hw' a) (size₂ d)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx _) (Nat.cast_nonneg _))
    calc _ ≤ ∑ A₁ ∈ (markedCls k J P (pred (fl A₀))).powersetCard (size₁ d), ∑ A₂ ∈ 𝓜.powersetCard (size₂ d),
          M * ((∏ a ∈ A₀, w a.1) * ((∏ a ∈ A₁, w a.1) * ∏ a ∈ A₂, w a.1)) :=
          sum_le_sum fun A₁ _ => sum_le_sum fun A₂ _ => h2 _ _ _
      _ = (∏ a ∈ A₀, w a.1) * (M * ((∑ A₁ ∈ (markedCls k J P (pred (fl A₀))).powersetCard (size₁ d), ∏ a ∈ A₁, w a.1) *
          ∑ A₂ ∈ 𝓜.powersetCard (size₂ d), ∏ a ∈ A₂, w a.1)) := by
        rw [sum_mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun A₁ _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun A₂ _ => by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM) (prod_nonneg fun a _ => hw' a)
        refine mul_le_mul h4 h5 (sum_nonneg fun _ _ => prod_nonneg fun a _ => hw' a) ?_
        exact (sum_nonneg fun _ _ => prod_nonneg fun a _ => hw' a).trans h4
  refine (sum_le_sum h3).trans ?_
  rw [← sum_mul]
  have h6 : ∑ A₀ ∈ S₀, ∏ a ∈ A₀, w a.1 ≤ Real.exp x :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => prod_nonneg fun a _ => hw' a).trans
      ((sum_powerset_prod_le 𝓜 (fun a => w a.1) hw').trans (Real.exp_le_exp.mpr hx))
  have hx1 : 0 ≤ x := hx0.trans hx
  have hy1 : 0 ≤ y := (sum_nonneg fun a _ => hw' a).trans (hy ∅ (by simp))
  calc _ ≤ Real.exp x * (M * ((y ^ size₁ d / (size₁ d).factorial) * (x ^ size₂ d / (size₂ d).factorial))) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

/-- **Few elements have concentrated marks.** -/
theorem few_conc (hU : HoledUpper) (C : ℝ) (k : ℕ) : ∀ᶠ d : ℕ in atTop,
    ∀ (B H : Finset (V d)) (R π : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))), Fam C B H R π 𝒳 →
    ((conc k (JJ H R) (R ⊔ π) 𝒳).card : ℝ) ≤ 𝒳.card * (1 / 8) := by
  obtain ⟨C₁, K, hC₁, hK, h⟩ := hits_short hU C
  set c : ℝ := (k + 1) ^ 2 * (4 * K) ^ k
  have hc : 0 ≤ c := by positivity
  filter_upwards [h, eventually_ge_atTop 1, short_weight k hK, J_card C,
    ev_const (a := -(1998 / 1000)) (b := -(1997 / 1000)) k (by norm_num),
    ev_const (a := -(272 / 100)) (b := -(2715 / 1000)) (80 * c) (by norm_num),
    ev_const (a := -(1997 / 1000)) (b := -(28 / 25)) 1 (by norm_num),
    term_bound (τ := 43 / 100) (ρ := 159 / 100) (σ := 2715 / 1000) (by norm_num) (by norm_num) (by norm_num),
    term_bound (τ := 54 / 100) (ρ := 876 / 1000) (σ := 1997 / 1000) (by norm_num) (by norm_num) (by norm_num),
    exp_small (ρ := 159 / 100 * (43 / 100) + 876 / 1000 * (54 / 100)) (C₁ := C₁ + 1) (by norm_num),
    T_large, ev_large 1 (b := 2 / 5) (by norm_num)] with d h hd hw hJ e1 e2 e3 t1 t2 hexp eT e4
  intro B H R π 𝒳 hF
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT := T_pos (d := d) hd
  have hV : (0 : ℝ) < 2 ^ d := by positivity
  have hw0 : ∀ l : ℕ, (0 : ℝ) ≤ (K / d) ^ l := fun l => by positivity
  set x := 2 ^ d * (d : ℝ) ^ (-(1997 / 1000) : ℝ) with hxdef
  set y := 2 ^ d * (d : ℝ) ^ (-(2715 / 1000) : ℝ) with hydef
  have hx : ∑ a ∈ markedCls k (JJ H R) (R ⊔ π) univ, (K / d) ^ len a.1 ≤ x := by
    rw [markedCls_sum (w := fun l => (K / (d : ℝ)) ^ l)]
    have h1 := hw _ _ hF.jumps (hJ B H R π 𝒳 hF)
    calc _ ≤ ∑ q ∈ Ishort k, (k : ℝ) * (((pieces (JJ H R) (R ⊔ π) q.1 q.2).card : ℝ) * (K / d) ^ q.1) := by
          refine sum_le_sum fun q hq => ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (hw0 _)
          have h2 := marked_univ_card (J := JJ H R) (P := R ⊔ π) q.1 q.2 univ
          have h3 : q.1 ≤ k := (mem_Icc.mp (mem_product.mp (mem_filter.mp hq).1).1).2
          exact_mod_cast h2.trans (Nat.mul_le_mul_right _ h3)
      _ ≤ k * (2 ^ d * (d : ℝ) ^ (-(1998 / 1000) : ℝ)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = 2 ^ d * (k * (d : ℝ) ^ (-(1998 / 1000) : ℝ)) := by ring
      _ ≤ x := mul_le_mul_of_nonneg_left e1 hV.le
  have hm : (sampleSize d : ℝ) ≤ 2 * (T d * (d : ℝ) ^ (-(3 / 5) : ℝ)) := by
    have h1 : 1 ≤ T d * (d : ℝ) ^ (-(3 / 5) : ℝ) := by
      calc (1 : ℝ) ≤ (d : ℝ) ^ (2 / 5 : ℝ) := e4
        _ = d * (d : ℝ) ^ (-(3 / 5) : ℝ) := by
          nth_rw 2 [← Real.rpow_one (d : ℝ)]
          rw [← Real.rpow_add hdr]
          norm_num
        _ ≤ _ := by gcongr
    have := Nat.ceil_lt_add_one (show 0 ≤ T d * (d : ℝ) ^ (-(3 / 5) : ℝ) by positivity)
    unfold sampleSize
    linarith
  have hy : ∀ A₀ : Finset (Marked d), A₀.card ≤ sampleSize d →
      ∑ a ∈ markedCls k (JJ H R) (R ⊔ π) (pred (fl A₀)), (K / d) ^ len a.1 ≤ y := by
    intro A₀ hA₀
    rw [markedCls_sum (w := fun l => (K / (d : ℝ)) ^ l)]
    have h1 := marked_weight k hK hd hF.jumps (pred (fl A₀))
    have h2 := pred_card hd (fl A₀)
    have h3 : ((fl A₀).card : ℝ) ≤ 2 * sampleSize d := by exact_mod_cast (fl_card A₀).trans (Nat.mul_le_mul_left _ hA₀)
    refine h1.trans ?_
    calc _ ≤ c * (20 * d * (2 * (2 * (T d * (d : ℝ) ^ (-(3 / 5) : ℝ)))) / d ^ 2) := by
          have h4 : ((pred (fl A₀)).card : ℝ) ≤ 20 * d * (2 * (2 * (T d * (d : ℝ) ^ (-(3 / 5) : ℝ)))) := by
            refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            linarith
          gcongr
      _ = 2 ^ d * (80 * c * (d : ℝ) ^ (-(272 / 100) : ℝ)) := by
          have h5 : (d : ℝ) ^ (-(272 / 100) : ℝ) = (d : ℝ) ^ (-(28 / 25) : ℝ) * (d : ℝ) ^ (-(3 / 5) : ℝ) * (d : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hdr, ← Real.rpow_add hdr]; norm_num
          rw [h5, T]
          field_simp
          ring
      _ ≤ y := mul_le_mul_of_nonneg_left e2 hV.le
  have hb := conc_bound (J := JJ H R) (P := R ⊔ π) k (𝒳 := 𝒳) (w := fun κ => (K / d) ^ len κ) (fun κ => hw0 _)
    (M := 𝒳.card * Real.exp (T d * Real.log d + C₁ * T d)) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (fun D => h B H R π 𝒳 hF D) hx hy
  refine hb.trans ?_
  have hxT : x ≤ T d := by
    rw [hxdef, T]
    refine mul_le_mul_of_nonneg_left ?_ hV.le
    simpa using e3
  have b1 := t1 y (size₁ d) (by positivity) le_rfl (Nat.le_ceil _)
  have b2 := t2 x (size₂ d) (by positivity) le_rfl (Nat.le_ceil _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hexp) (Nat.cast_nonneg _)
  set E := Real.exp (T d * Real.log d + C₁ * T d)
  calc _ ≤ E * (Real.exp (T d) * Real.exp (-(159 / 100 * (43 / 100) * (T d * Real.log d))) *
        Real.exp (-(876 / 1000 * (54 / 100) * (T d * Real.log d)))) := by
        have hx0 : 0 ≤ x := by positivity
        have hy0 : 0 ≤ y := by positivity
        gcongr
    _ = _ := by
        simp only [E]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end GrayFine.Cycles
