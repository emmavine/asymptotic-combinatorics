module

public import ArcMarginals.Realization.SlicingTests.Reduction

@[expose] public section

/-!
# Generic tools: products of copies, independence, concentration, coloured sampling
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Filter Topology Matrix ArcMarginals

variable (P : FinProd)

/-! ## Independent copies -/

/-- Independent copies of `P`, indexed by `κ`. -/
noncomputable def copies (κ : Type) [Fintype κ] [DecidableEq κ] : FinProd where
  ι := κ
  Ω := fun _ => P.Outcome
  p := fun _ x => P.weight x
  p_nonneg := fun _ x => P.weight_nonneg x
  p_sum := fun _ => P.sum_weight

/-- Reading variable `i` in copy `σ i` gives the law of `P`. -/
lemma sum_glue {κ : Type} [Fintype κ] [DecidableEq κ] (σ : P.ι → κ) (F : P.Outcome → ℝ) :
    ∑ ω : (copies P κ).Outcome, (copies P κ).weight ω * F (fun i => ω (σ i) i)
      = ∑ x, P.weight x * F x := by
  classical
  have fib : ∀ x : P.Outcome,
      ∑ ω ∈ univ.filter (fun ω : κ → P.Outcome => (fun i => ω (σ i) i) = x),
        ∏ k, ∏ i, P.p i (ω k i) = P.weight x := by
    intro x
    set S : (i : P.ι) → Finset (κ → P.Ω i) := fun i =>
      Fintype.piFinset fun k => if k = σ i then {x i} else univ with hS
    have h1 : ∑ ω ∈ univ.filter (fun ω : κ → P.Outcome => (fun i => ω (σ i) i) = x),
        ∏ k, ∏ i, P.p i (ω k i)
        = ∑ η ∈ Fintype.piFinset S, ∏ i, ∏ k, P.p i (η i k) := by
      refine sum_nbij' (fun ω i k => ω k i) (fun η k i => η i k) (fun ω hω => ?_) (fun η hη => ?_)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun ω _ => prod_comm)
      · have e := (mem_filter.1 hω).2
        refine Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun k => ?_
        split_ifs with h
        · subst h; exact mem_singleton.2 (congrFun e i)
        · exact mem_univ _
      · refine mem_filter.2 ⟨mem_univ _, funext fun i => ?_⟩
        have h := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hη i) (σ i)
        rw [if_pos rfl] at h
        exact mem_singleton.1 h
    rw [h1, ← prod_univ_sum S (fun i (f : κ → P.Ω i) => ∏ k, P.p i (f k))]
    unfold FinProd.weight
    refine prod_congr rfl fun i _ => ?_
    rw [hS]
    simp only
    rw [← prod_univ_sum (fun k => if k = σ i then ({x i} : Finset (P.Ω i)) else univ)
      (fun _ a => P.p i a), prod_eq_single (σ i)]
    · rw [if_pos rfl, sum_singleton]
    · intro k _ hk; rw [if_neg hk, P.p_sum]
    · intro h; exact absurd (mem_univ _) h
  change ∑ ω : κ → P.Outcome, (∏ k, ∏ i, P.p i (ω k i)) * F (fun i => ω (σ i) i) = _
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (κ → P.Outcome)))
    (t := (univ : Finset P.Outcome)) (g := fun ω i => ω (σ i) i) fun _ _ => mem_univ _]
  refine sum_congr rfl fun x _ => ?_
  rw [← fib x, sum_mul]
  exact sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

lemma prob_glue {κ : Type} [Fintype κ] [DecidableEq κ] (σ : P.ι → κ) (A : P.Outcome → Prop) :
    (copies P κ).prob (fun ω => A (fun i => ω (σ i) i)) = P.prob A := by
  classical
  have h := sum_glue P σ (fun x => if A x then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  unfold FinProd.prob
  exact h

/-- Splitting the variables in two independent halves. -/
lemma sum_mix (S : P.ι → Prop) [DecidablePred S] (F : P.Outcome → ℝ) :
    ∑ x, P.weight x * F x
      = ∑ z, P.weight z * ∑ w, P.weight w * F (fun i => if S i then w i else z i) := by
  classical
  have h := sum_glue P (κ := Bool) (fun i => decide (S i)) F
  rw [← h]
  set e : (Bool → P.Outcome) ≃ P.Outcome × P.Outcome :=
    { toFun := fun ω => (ω false, ω true)
      invFun := fun q b => bif b then q.2 else q.1
      left_inv := fun ω => by funext b; cases b <;> rfl
      right_inv := fun q => rfl } with he
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun z w => P.weight z * (P.weight w *
    F (fun i => if S i then w i else z i)))]
  refine Fintype.sum_equiv e _ _ fun ω => ?_
  have hw : (copies P Bool).weight ω = P.weight (ω false) * P.weight (ω true) := by
    change ∏ b : Bool, P.weight (ω b) = _
    rw [Fintype.prod_bool, mul_comm]
  have hf : (fun i => ω (decide (S i)) i) = fun i => if S i then ω true i else ω false i := by
    funext i
    by_cases c : S i <;> simp [c]
  change (copies P Bool).weight ω * F (fun i => ω (decide (S i)) i) = _
  rw [hw, hf, mul_assoc]
  rfl

/-- Independence: `F` reads variables in `S`, `G` variables outside `S`. -/
lemma expect_indep (S : P.ι → Prop) (F G : P.Outcome → ℝ)
    (hF : ∀ x y, (∀ i, S i → x i = y i) → F x = F y)
    (hG : ∀ x y, (∀ i, ¬ S i → x i = y i) → G x = G y) :
    P.expect (fun x => F x * G x) = P.expect F * P.expect G := by
  classical
  unfold FinProd.expect
  rw [sum_mix P S, mul_comm (∑ ω, P.weight ω * F ω), sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_assoc, mul_sum univ _ (G z)]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  have e1 : F (fun i => if S i then w i else z i) = F w := hF _ _ fun i hi => if_pos hi
  have e2 : G (fun i => if S i then w i else z i) = G z := hG _ _ fun i hi => if_neg hi
  rw [e1, e2]; ring

/-! ## Elementary facts on expectations -/

lemma expect_sum {κ : Type*} (s : Finset κ) (f : κ → P.Outcome → ℝ) :
    P.expect (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, P.expect (f k) := by
  unfold FinProd.expect
  simp_rw [mul_sum]
  rw [sum_comm]

lemma expect_cmul (c : ℝ) (f : P.Outcome → ℝ) : P.expect (fun x => c * f x) = c * P.expect f := by
  unfold FinProd.expect
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma expect_sub' (f g : P.Outcome → ℝ) :
    P.expect (fun x => f x - g x) = P.expect f - P.expect g := by
  unfold FinProd.expect
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma expect_const' (c : ℝ) : P.expect (fun _ => c) = c := by
  unfold FinProd.expect
  rw [← sum_mul, P.sum_weight, one_mul]

lemma expect_mono' {f g : P.Outcome → ℝ} (h : ∀ x, f x ≤ g x) : P.expect f ≤ P.expect g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.weight_nonneg x)

lemma prob_mono' {A B : P.Outcome → Prop} (h : ∀ x, A x → B x) : P.prob A ≤ P.prob B := by
  classical
  unfold FinProd.prob
  refine sum_le_sum fun x _ => ?_
  by_cases a : A x
  · rw [if_pos a, if_pos (h x a)]
  · rw [if_neg a]; split_ifs
    exacts [P.weight_nonneg x, le_rfl]

lemma prob_or_le (A B : P.Outcome → Prop) : P.prob (fun x => A x ∨ B x) ≤ P.prob A + P.prob B := by
  classical
  unfold FinProd.prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := P.weight_nonneg x
  by_cases a : A x <;> by_cases b : B x <;> simp [a, b, this]

/-! ## Bounded differences along the groups -/

/-- McDiarmid with any upper bound on the sum of the squares. -/
lemma conc_le {f : P.Outcome → ℝ} {c : P.ι → ℝ} (h : P.BoundedDiff f c) {V t : ℝ} (hV : 0 < V)
    (hc : ∑ i, c i ^ 2 ≤ V) (ht : 0 ≤ t) :
    P.prob (fun ω => t ≤ |f ω - P.expect f|) ≤ 2 * Real.exp (-2 * t ^ 2 / V) := by
  set r := 4 * t / V with hr
  have r0 : 0 ≤ r := div_nonneg (by positivity) hV.le
  have hd : P.DependsOn f ↑(univ : Finset P.ι) :=
    fun ω η he => congrArg f (funext fun i => he i (mem_univ i))
  have key : ∀ s : ℝ, s ^ 2 = r ^ 2 →
      P.expect (fun ω => Real.exp (s * (f ω - P.expect f))) ≤ Real.exp (V * r ^ 2 / 8) := by
    intro s hs
    refine (P.mgf_bound h hd s).trans (Real.exp_le_exp.2 ?_)
    rw [hs]
    gcongr
  have h1 := (P.two_tails f t r r0).trans (add_le_add (key r rfl) (key (-r) (neg_sq r)))
  have e : V * r ^ 2 / 8 = -2 * t ^ 2 / V + r * t := by
    rw [hr]; field_simp; ring
  rw [e, Real.exp_add] at h1
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (r * t))
  linarith

/-- Concentration when changing variable `i` costs at most the weight of the places of group `i`. -/
lemma group_conc {N : Type} [Fintype N] [DecidableEq N] (grp : N → P.ι) (f : P.Outcome → ℝ)
    (cz : N → ℝ) {g mx S V t : ℝ} (cz0 : ∀ z, 0 ≤ cz z)
    (hf : ∀ i ω η, (∀ j, j ≠ i → ω j = η j) → |f ω - f η| ≤ ∑ z ∈ univ.filter (fun z => grp z = i), cz z)
    (hg : ∀ i, ((univ.filter fun z => grp z = i).card : ℝ) ≤ g) (g0 : 0 ≤ g) (hmx : ∀ z, cz z ≤ mx)
    (mx0 : 0 ≤ mx) (hS : ∑ z, cz z ≤ S) (hV : g * mx * S ≤ V) (V0 : 0 < V) (ht : 0 ≤ t) :
    P.prob (fun ω => t ≤ |f ω - P.expect f|) ≤ 2 * Real.exp (-2 * t ^ 2 / V) := by
  set c : P.ι → ℝ := fun i => ∑ z ∈ univ.filter (fun z => grp z = i), cz z with hc
  refine conc_le P (c := c) hf V0 ?_ ht
  have c0 : ∀ i, 0 ≤ c i := fun i => sum_nonneg fun z _ => cz0 z
  have cmx : ∀ i, c i ≤ g * mx := by
    intro i
    refine (sum_le_card_nsmul _ _ mx fun z _ => hmx z).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hg i) mx0
  have csum : ∑ i, c i = ∑ z, cz z := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  calc ∑ i, c i ^ 2 ≤ ∑ i, g * mx * c i := sum_le_sum fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (cmx i) (c0 i)
    _ = g * mx * ∑ z, cz z := by rw [← mul_sum, csum]
    _ ≤ g * mx * S := mul_le_mul_of_nonneg_left hS (mul_nonneg g0 mx0)
    _ ≤ V := hV

/-! ## Greedy colouring -/

lemma greedy {F : Type} [DecidableEq F] (R : F → F → Prop) [DecidableRel R]
    (hR : ∀ a b, R a b → R b a) (d : ℕ) (s : Finset F)
    (hd : ∀ a ∈ s, (s.filter fun b => R a b).card ≤ d) :
    ∃ κ : F → Fin (d + 1), ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → κ a ≠ κ b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun a ha => absurd ha (notMem_empty _)⟩
  | @insert x s hx ih =>
    obtain ⟨κ, hκ⟩ := ih fun a ha => le_trans (card_le_card (filter_subset_filter _ (subset_insert _ _)))
      (hd a (mem_insert_of_mem ha))
    set used := (s.filter fun b => R x b).image κ with hu
    have : used.card < (univ : Finset (Fin (d + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      refine Nat.lt_succ_of_le (le_trans card_image_le (le_trans (card_le_card
        (filter_subset_filter _ (subset_insert _ _))) (hd x (mem_insert_self _ _))))
    obtain ⟨col, -, hcol⟩ := exists_mem_notMem_of_card_lt_card this
    refine ⟨Function.update κ x col, fun a ha b hb ne r => ?_⟩
    have free : ∀ b ∈ s, R x b → col ≠ κ b := fun b hb r e =>
      hcol (by rw [e]; exact mem_image_of_mem κ (mem_filter.2 ⟨hb, r⟩))
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact absurd rfl ne
    · rw [Function.update_self, Function.update_of_ne ne.symm]
      exact free b hb' r
    · rw [Function.update_self, Function.update_of_ne ne]
      exact (free a ha' (hR _ _ r)).symm
    · rw [Function.update_of_ne (fun e : a = x => hx (by rw [← e]; exact ha')), Function.update_of_ne (fun e : b = x => hx (by rw [← e]; exact hb'))]
      exact hκ a ha' b hb' ne r

/-! ## Eventual bounds -/

lemma ev_rpow (c : ℝ) {x y : ℝ} (h : x < y) : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ x ≤ (n : ℝ) ^ y := by
  have ht : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (-(y - x))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (sub_pos.2 h)).comp tendsto_natCast_atTop_atTop).const_mul c
    rwa [mul_zero] at this
  filter_upwards [ht.eventually_le_const one_pos, eventually_ge_atTop 1] with n e hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) ^ x = (n : ℝ) ^ (-(y - x)) * (n : ℝ) ^ y := by
    rw [← Real.rpow_add n0]; congr 1; ring
  rw [this, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg n0.le _) e

lemma ev_exp (c k : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ γ) ≤ 1 := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / γ) 1 one_pos).comp h1).const_mul c
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_le_const one_pos] with n e
  have hk : ((n : ℝ) ^ γ) ^ (k / γ) = (n : ℝ) ^ k := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    field_simp
  simp only [Function.comp, hk, neg_one_mul] at e
  rwa [mul_assoc]

lemma ev_log (C : ℝ) {s : ℝ} (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, Real.log n ^ C ≤ (n : ℝ) ^ s := by
  have h := ((isLittleO_log_rpow_rpow_atTop C hs).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound one_pos
  filter_upwards [h] with n e
  simp only [Function.comp, one_mul] at e
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)] at e
  exact (Real.le_norm_self _).trans e

end Realization.Slicing
