module

public import ArcMarginals.Applications.Products.Paths
public import ArcMarginals.Applications.Products.LocalNorm
public import ArcMarginals.Realization.OneClassMain.Main
public import ArcMarginals.Realization.Families.Main

@[expose] public section

/-!
# The period criterion for products of many small digraphs

`product_hamiltonian_iff`: for `n` large in terms of `b`, the Cartesian product of `n` strongly connected loopless
digraphs of order in `[2, b]` has a Hamiltonian circuit if and only if the classes of the product, modulo the gcd of
the periods, all have the same cardinality.
-/

namespace Applications.Products

open Finset Filter Topology Realization

/-- A Hamiltonian circuit of a digraph: a permutation with a single orbit which follows arcs. -/
def HasHamiltonianCircuit {V : Type*} (R : V → V → Prop) : Prop :=
  ∃ σ : Equiv.Perm V, (∀ x y, σ.SameCycle x y) ∧ ∀ x, R x (σ x)

/-! ## Elementary estimates -/

lemma integral_pow_one_sub (β : ℝ) (hβ : β ≠ 0) (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t * β) ^ m = (1 - (1 - β) ^ (m + 1)) / ((m + 1) * β) := by
  have hm : ((m : ℝ) + 1) * β ≠ 0 := mul_ne_zero (by positivity) hβ
  have hd : ∀ t : ℝ, HasDerivAt (fun t => -((1 - t * β) ^ (m + 1) / (((m : ℝ) + 1) * β))) ((1 - t * β) ^ m) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 1 - t * β) (-β) t := by
      simpa using ((hasDerivAt_id t).mul_const β).const_sub 1
    have h2 := ((h1.pow (m + 1)).div_const (((m : ℝ) + 1) * β)).neg
    refine h2.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => (1 - t * β) ^ m).intervalIntegrable _ _)]
  simp only [one_mul, zero_mul, sub_zero, one_pow]
  ring

lemma eventually_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, K * ((n : ℝ) * ((n : ℝ) + 2) * r ^ n) ≤ β := by
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1
  have h := (h2.add (h1.const_mul 2)).const_mul K
  simp only [mul_zero, add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds hβ)] with n hn
  refine le_of_eq_of_le ?_ hn
  ring

lemma eventually_log_small (K : ℝ) (hK : 0 ≤ K) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * Real.sqrt ((1 + C * Real.logb 2 n) / n) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set L : ℝ := (K ^ 2 + 1) * (1 + C / Real.log 2) with hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL0 : 0 < L := by positivity
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def (inv_pos.2 hL0)
  have h2 := tendsto_natCast_atTop_atTop.eventually h1
  filter_upwards [h2, eventually_ge_atTop 3] with n hn h3
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    exact Real.exp_one_lt_three.le.trans hn3
  have hrp : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn0.le _
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hrp, inv_mul_eq_div, le_div_iff₀ hL0] at hn
  have hlogb : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by linarith)
  have h4 : K ^ 2 * (1 + C * Real.logb 2 n) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    refine le_trans ?_ hn
    have e : Real.log n * L = (K ^ 2 + 1) * (Real.log n + C * Real.logb 2 n) := by
      rw [hL, Real.logb]; ring
    rw [e]
    have : 0 ≤ (C : ℝ) * Real.logb 2 n := mul_nonneg (Nat.cast_nonneg _) hlogb
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have hR : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hn0.le _
  have hR2 : ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) / n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    have h5 := Real.rpow_sub hn0 (1 / 2) 1
    rw [Real.rpow_one] at h5
    rw [← h5]
    norm_num
  have h6 : 0 ≤ (1 + C * Real.logb 2 n) / n := by positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero hR ?_
  rw [mul_pow, Real.sq_sqrt h6, hR2, mul_div_assoc']
  exact div_le_div_of_nonneg_right h4 hn0.le

/-! ## Flows along a path of the departure graph -/

section Flow

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) (yc : V → V → V)

/-- Signed flow on arcs along a path of the departure graph (`yc` chooses the common out-neighbour). -/
def flow : List V → V → V → ℝ
  | z :: z' :: t, a, c => (if a = z ∧ c = yc z z' then 1 else 0) - (if a = z' ∧ c = yc z z' then 1 else 0)
      + flow (z' :: t) a c
  | _, _, _ => 0

variable {A yc}
variable {D : V → V → Prop} (hyc : ∀ z z', D z z' → A z (yc z z') ∧ A z' (yc z z'))
include hyc

lemma flow_supp (l : List V) (hl : l.IsChain D) {a c : V} (h : flow yc l a c ≠ 0) : A a c ∧ a ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons z l ih =>
    cases l with
    | nil => exact absurd rfl h
    | cons z' t =>
      rw [List.isChain_cons_cons] at hl
      by_cases h1 : a = z ∧ c = yc z z'
      · exact ⟨h1.1 ▸ h1.2 ▸ (hyc _ _ hl.1).1, by simp [h1.1]⟩
      by_cases h2 : a = z' ∧ c = yc z z'
      · exact ⟨h2.1 ▸ h2.2 ▸ (hyc _ _ hl.1).2, by simp [h2.1]⟩
      simp only [flow, if_neg h1, if_neg h2, sub_zero, zero_add] at h
      exact ⟨(ih hl.2 h).1, List.mem_cons_of_mem _ (ih hl.2 h).2⟩

omit hyc in
lemma sum_ite_and (a b c : V) : ∑ y, (if a = b ∧ y = c then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
  simp only [ite_and]
  rw [sum_ite_irrel]
  simp

omit hyc in
lemma sum_ite_and' (a b c : V) : ∑ x, (if x = b ∧ a = c then (1 : ℝ) else 0) = if a = c then 1 else 0 := by
  simp only [ite_and]
  rw [sum_ite_eq' univ b fun _ => if a = c then (1 : ℝ) else 0]
  simp

omit hyc in
lemma flow_row (l : List V) (u v : V) (hu : l.head? = some u) (hv : l.getLast? = some v) (a : V) :
    ∑ c, flow yc l a c = (if a = u then 1 else 0) - (if a = v then 1 else 0) := by
  induction l generalizing u with
  | nil => simp at hu
  | cons z l ih =>
    cases l with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hu hv
      simp [flow, ← hu, ← hv]
    | cons z' t =>
      simp only [List.head?_cons, Option.some.injEq] at hu
      rw [List.getLast?_cons_cons] at hv
      simp only [flow, sum_add_distrib, sum_sub_distrib, sum_ite_and]
      rw [ih z' rfl hv, hu]
      ring

omit hyc in
lemma flow_col (l : List V) (c : V) : ∑ a, flow yc l a c = 0 := by
  induction l with
  | nil => simp [flow]
  | cons z l ih =>
    cases l with
    | nil => simp [flow]
    | cons z' t =>
      simp only [flow, sum_add_distrib, sum_sub_distrib, sum_ite_and', ih]
      ring

omit hyc in
lemma flow_abs (l : List V) (a c : V) : |flow yc l a c| ≤ 2 * (l.count a : ℝ) := by
  have key : ∀ l : List V, |flow yc l a c| + (if l.head? = some a then 1 else 0) ≤ 2 * (l.count a : ℝ) := by
    intro l
    induction l with
    | nil => simp [flow]
    | cons z l ih =>
      have hz : (if (z :: l).head? = some a then (1 : ℝ) else 0) = if a = z then 1 else 0 := by
        simp only [List.head?_cons, Option.some.injEq, eq_comm]
      have hc : ((z :: l).count a : ℝ) = l.count a + if a = z then 1 else 0 := by
        by_cases e : a = z
        · simp [e]
        · simp [e, Ne.symm e]
      rw [hz, hc]
      cases l with
      | nil =>
        simp only [flow, abs_zero, List.count_nil, Nat.cast_zero, zero_add]
        split_ifs <;> norm_num
      | cons z' t =>
        have hz' : (if (z' :: t).head? = some a then (1 : ℝ) else 0) = if a = z' then 1 else 0 := by
          simp only [List.head?_cons, Option.some.injEq, eq_comm]
        rw [hz'] at ih
        have h1 : |(if a = z ∧ c = yc z z' then (1 : ℝ) else 0) - (if a = z' ∧ c = yc z z' then 1 else 0)| ≤
            (if a = z then 1 else 0) + if a = z' then 1 else 0 := by
          have e : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
              0 ≤ (if P ∧ Q then (1 : ℝ) else 0) ∧ (if P ∧ Q then (1 : ℝ) else 0) ≤ if P then 1 else 0 := by
            intro P Q _ _
            by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
          have e1 := e (a = z) (c = yc z z')
          have e2 := e (a = z') (c = yc z z')
          rw [abs_le]
          constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
        have h2 := abs_add_le ((if a = z ∧ c = yc z z' then (1 : ℝ) else 0)
          - (if a = z' ∧ c = yc z z' then 1 else 0)) (flow yc (z' :: t) a c)
        simp only [flow]
        linarith
  have := key l
  have : (0 : ℝ) ≤ if l.head? = some a then 1 else 0 := by split_ifs <;> norm_num
  linarith

omit hyc in
lemma sq_sub_le_sum (f E : V → ℝ) (hE : ∀ z, 0 ≤ E z) (hstep : ∀ z z', D z z' → |f z - f z'| ≤ √(E z) + √(E z'))
    (l : List V) (hl : l.IsChain D) (u v : V) (hu : l.head? = some u) (hv : l.getLast? = some v) :
    (f u - f v) ^ 2 ≤ 4 * l.length * (l.map E).sum := by
  have key : ∀ (l : List V), l.IsChain D → ∀ u v, l.head? = some u → l.getLast? = some v →
      |f u - f v| + √(E u) + √(E v) ≤ 2 * (l.map fun z => √(E z)).sum := by
    intro l
    induction l with
    | nil => intro _ u v hu; simp at hu
    | cons z l ih =>
      intro hl u v hu hv
      cases l with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hu hv
        subst hu; subst hv
        simp [two_mul]
      | cons z' t =>
        simp only [List.head?_cons, Option.some.injEq] at hu
        subst hu
        rw [List.getLast?_cons_cons] at hv
        rw [List.isChain_cons_cons] at hl
        have h1 := ih hl.2 z' v rfl hv
        have h2 := hstep _ _ hl.1
        have h3 := abs_sub_le (f z) (f z') (f v)
        rw [List.map_cons, List.sum_cons]
        linarith
  have h1 := key l hl u v hu hv
  have h2 : |f u - f v| ≤ 2 * (l.map fun z => √(E z)).sum := by
    have := Real.sqrt_nonneg (E u)
    have := Real.sqrt_nonneg (E v)
    linarith
  have h3 : ((l.map fun z => √(E z)).sum) ^ 2 ≤ l.length * (l.map E).sum := by
    have e1 : ∀ g : V → ℝ, (l.map g).sum = ∑ i : Fin l.length, g l[i] := fun g => by
      conv_lhs => rw [← List.ofFn_getElem (xs := l)]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    rw [e1, e1]
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin l.length))) (f := fun i => √(E l[i]))
    rw [card_univ, Fintype.card_fin] at this
    refine this.trans_eq ?_
    congr 1
    exact sum_congr rfl fun i _ => Real.sq_sqrt (hE _)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs, mul_pow] at h4
  linarith

end Flow

/-! ## The admissible matrix of a product -/

/-- Constant of the flow bound. -/
def K1 (b : ℕ) : ℕ := 2 * b * (2 * b ^ (2 * (b + 3)) * b + 1)

/-- Constant of the Poincare inequality. -/
def K2 (b : ℕ) : ℕ := 4 * b ^ (b + 3) * b ^ (2 * (b + 3)) * b * (1 + 2 * b) + 2

lemma eventually_threshold (b : ℕ) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, 8 * (b : ℝ) ^ 4 * Real.sqrt ((1 + C * Real.logb 2 n) / n) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  eventually_log_small _ (by positivity) C

/-- The threshold function of the local norm, depending on `b` only. -/
noncomputable def prodNN (b C : ℕ) : ℕ := Classical.choose (eventually_atTop.1 (eventually_threshold b C))

variable {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  {F : ∀ i, α i → α i → Prop} {p : Fin n → ℕ} {h : ∀ i, α i → ZMod (p i)} {b : ℕ}

theorem admissible_product [∀ i, Nontrivial (α i)] (hs : ∀ i, StronglyConnected (F i)) (hl : ∀ i a, ¬ F i a a)
    (hp : ∀ i, IsPeriod (F i) (p i)) (hh : ∀ i, IsClassMap (F i) (h i)) (hb : ∀ i, Fintype.card (α i) ≤ b)
    (hn : 2 ≤ n) (hbn : b ≤ n) (hfloor : 2 * b ^ 3 ≤ n)
    (hflow : 2 * (K1 b : ℝ) * ((n : ℝ) * ((n : ℝ) + 2) * (1 - ((b : ℝ) ^ 3)⁻¹) ^ n) ≤ ((b : ℝ) ^ 3)⁻¹)
    (hgap : 8 * (K2 b : ℝ) * (b : ℝ) ^ 3 ≤ n)
    (heq : ∀ k k' : ZMod (univ.gcd p), (classOf (cls h) k).card = (classOf (cls h) k').card) :
    ∃ W : (∀ i, α i) → (∀ i, α i) → ℝ, Admissible (1 / 4) 4 2 (prodNN b) n W (univ.gcd p) (cls h) ∧
      ∀ x y, W x y ≠ 0 → Arc F x y := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  have hb2 : 2 ≤ b := le_trans (Fintype.one_lt_card (α := α i0)) (hb i0)
  have hb1 : 1 ≤ b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hbR0 : (0 : ℝ) < b := by linarith
  set β : ℝ := ((b : ℝ) ^ 3)⁻¹ with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hbR)
  -- factor weights
  have E : ∀ i, EulerWeight (F i) b := fun i => (exists_eulerWeight (hs i) (hl i) hb1 (hb i)).some
  set Q : ∀ i, α i → α i → ℝ := fun i => (E i).Q with hQ
  set q : ∀ i, α i → ℝ := fun i u => ∑ v, Q i u v with hq
  have hQ0 : ∀ i u v, 0 ≤ Q i u v := fun i => (E i).nonneg
  have hQz : ∀ i u v, ¬ F i u v → Q i u v = 0 := fun i => (E i).zero
  have hQlow : ∀ i u v, F i u v → β ≤ Q i u v := fun i => (E i).low
  have hq1 : ∀ i u, q i u ≤ 1 := fun i => (E i).deg_le
  have hQ1 : ∀ i u v, Q i u v ≤ 1 := fun i u v =>
    (single_le_sum (fun w _ => hQ0 i u w) (mem_univ v)).trans (hq1 i u)
  have hqin : ∀ i u, ∑ v, Q i v u = q i u := fun i u => ((E i).euler u).symm
  have hqβ : ∀ i u, β ≤ q i u := fun i u => by
    obtain ⟨v, hv⟩ := exists_out (hs i) u
    exact (hQlow i u v hv).trans (single_le_sum (fun w _ => hQ0 i u w) (mem_univ v))
  -- coefficients
  set c : Fin n → (∀ i, α i) → ℝ := fun i x => ∫ t in (0 : ℝ)..1, ∏ j ∈ univ.erase i, (1 - t * q j (x j))
    with hc
  have hcont : ∀ (s : Finset (Fin n)) (x : ∀ i, α i),
      Continuous fun t : ℝ => ∏ j ∈ s, (1 - t * q j (x j)) := fun s x => by fun_prop
  have hcupd : ∀ i x u, c i (Function.update x i u) = c i x := fun i x u => by
    simp only [hc]
    refine intervalIntegral.integral_congr fun t _ => prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hfac : ∀ (x : ∀ i, α i) j, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ 1 - t ∧ 1 - t ≤ 1 - t * q j (x j) ∧ 1 - t * q j (x j) ≤ 1 - t * β := by
    intro x j t ht
    have h1 := mul_le_mul_of_nonneg_left (hq1 j (x j)) ht.1
    have h2 := mul_le_mul_of_nonneg_left (hqβ j (x j)) ht.1
    refine ⟨by linarith [ht.2], by linarith, by linarith⟩
  have hcard_erase : ∀ i : Fin n, (univ.erase i).card = n - 1 := fun i => by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hnsub : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub (by omega)]; ring
  have hclow : ∀ i x, (n : ℝ)⁻¹ ≤ c i x := fun i x => by
    have h1 : ∫ t in (0 : ℝ)..1, (1 - t * 1) ^ (n - 1) = (n : ℝ)⁻¹ := by
      rw [integral_pow_one_sub 1 one_ne_zero, hnsub, sub_self, zero_pow (by omega), sub_zero, mul_one,
        one_div]
    rw [← h1]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ => (1 - t * 1) ^ (n - 1)).intervalIntegrable _ _)
      ((hcont _ x).intervalIntegrable _ _) fun t ht => ?_
    rw [mul_one, ← hcard_erase i, ← prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => (hfac x j t ht).1) fun j _ => (hfac x j t ht).2.1
  have hcup : ∀ i x, c i x ≤ ((n : ℝ) * β)⁻¹ := fun i x => by
    have h1 : ∫ t in (0 : ℝ)..1, (1 - t * β) ^ (n - 1) = (1 - (1 - β) ^ (n - 1 + 1)) / ((n : ℝ) * β) := by
      rw [integral_pow_one_sub β hβ0.ne', hnsub]
    have h2 : c i x ≤ ∫ t in (0 : ℝ)..1, (1 - t * β) ^ (n - 1) := by
      refine intervalIntegral.integral_mono_on zero_le_one ((hcont _ x).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => (1 - t * β) ^ (n - 1)).intervalIntegrable _ _)
        fun t ht => ?_
      rw [← hcard_erase i, ← prod_const]
      exact Finset.prod_le_prod₀ (fun j _ => (hfac x j t ht).1.trans (hfac x j t ht).2.1)
        fun j _ => (hfac x j t ht).2.2
    rw [h1] at h2
    refine h2.trans ?_
    rw [inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hn0 hβ0).le
    have : (0 : ℝ) ≤ (1 - β) ^ (n - 1 + 1) := pow_nonneg (by linarith) _
    linarith
  have hc0 : ∀ i x, 0 ≤ c i x := fun i x => (inv_nonneg.2 hn0.le).trans (hclow i x)
  set ε : (∀ i, α i) → ℝ := fun x => ∏ j, (1 - q j (x j)) with hε
  have hε0 : ∀ x, 0 ≤ ε x := fun x => prod_nonneg fun j _ => sub_nonneg.2 (hq1 j _)
  set δ : ℝ := (1 - β) ^ n with hδ
  have hδ0 : 0 ≤ δ := pow_nonneg (by linarith) _
  have hεδ : ∀ x, ε x ≤ δ := fun x => by
    have : ∏ j : Fin n, (1 - β) = δ := by rw [prod_const, card_univ, Fintype.card_fin]
    rw [← this]
    exact Finset.prod_le_prod₀ (fun j _ => sub_nonneg.2 (hq1 j _)) fun j _ => by linarith [hqβ j (x j)]
  have hcsum : ∀ x : ∀ i, α i, ∑ i, q i (x i) * c i x = 1 - ε x := fun x => by
    have hd : ∀ t : ℝ, HasDerivAt (fun t => -∏ j, (1 - t * q j (x j)))
        (∑ i, q i (x i) * ∏ j ∈ univ.erase i, (1 - t * q j (x j))) t := by
      intro t
      have h1 : ∀ j ∈ (univ : Finset (Fin n)), HasDerivAt (fun t : ℝ => 1 - t * q j (x j)) (-q j (x j)) t :=
        fun j _ => by simpa using ((hasDerivAt_id t).mul_const (q j (x j))).const_sub 1
      have h2 := (HasDerivAt.fun_finsetProd h1).neg
      refine h2.congr_deriv ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
    have hci : ∀ i ∈ (univ : Finset (Fin n)), IntervalIntegrable
        (fun t : ℝ => q i (x i) * ∏ j ∈ univ.erase i, (1 - t * q j (x j))) MeasureTheory.volume 0 1 :=
      fun i _ => ((hcont _ x).const_mul _).intervalIntegrable _ _
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t)
      ((continuous_finsetSum _ fun i _ => (hcont _ x).const_mul _).intervalIntegrable _ _)
    rw [intervalIntegral.integral_finsetSum hci] at h3
    simp only [intervalIntegral.integral_const_mul, one_mul, zero_mul, sub_zero, prod_const_one] at h3
    simp only [hc, hε]
    rw [h3]; ring
  -- the Eulerian weight on the product
  set Y : (∀ i, α i) → (∀ i, α i) → ℝ := fun x y =>
    ∑ i, if ∀ j, j ≠ i → y j = x j then Q i (x i) (y i) * c i x else 0 with hY
  have hY0 : ∀ x y, 0 ≤ Y x y := fun x y => sum_nonneg fun i _ => by
    split_ifs
    exacts [mul_nonneg (hQ0 _ _ _) (hc0 _ _), le_rfl]
  have hsumfib : ∀ (x : ∀ i, α i) (i : Fin n) (G : (∀ i, α i) → ℝ),
      ∑ y, (if ∀ j, j ≠ i → y j = x j then G y else 0) = ∑ v, G (Function.update x i v) := by
    intro x i G
    rw [← sum_filter]
    have e : univ.filter (fun y : ∀ i, α i => ∀ j, j ≠ i → y j = x j) =
        univ.image fun v => Function.update x i v := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hy
        exact ⟨y i, (Function.eq_update_iff.2 ⟨rfl, hy⟩).symm⟩
      · rintro ⟨v, rfl⟩ j hj
        rw [Function.update_of_ne hj]
    rw [e, sum_image fun v _ w _ e => Function.update_injective x i e]
  have hYrow : ∀ x, ∑ y, Y x y = 1 - ε x := fun x => by
    rw [← hcsum x]
    simp only [hY]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [hsumfib x i fun y => Q i (x i) (y i) * c i x]
    simp only [Function.update_self, ← sum_mul, hq]
  have hYcol : ∀ y, ∑ x, Y x y = 1 - ε y := fun y => by
    rw [← hcsum y]
    simp only [hY]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have e : ∀ x : ∀ i, α i, (∀ j, j ≠ i → y j = x j) ↔ ∀ j, j ≠ i → x j = y j := fun x =>
      ⟨fun a j hj => (a j hj).symm, fun a j hj => (a j hj).symm⟩
    simp only [e]
    rw [hsumfib y i fun x => Q i (x i) (y i) * c i x]
    simp only [Function.update_self, hcupd, ← sum_mul, hqin]
  have hYarc : ∀ x y i, ArcIn F i x y → Y x y = Q i (x i) (y i) * c i x := by
    intro x y i a
    simp only [hY]
    rw [sum_eq_single i, if_pos a.2]
    · intro j _ hj
      refine if_neg fun hc' => ?_
      have := hc' i hj.symm
      exact hl i (x i) (this ▸ a.1)
    · exact fun c' => absurd (mem_univ i) c'
  have hYsupp : ∀ x y, ¬ Arc F x y → Y x y = 0 := fun x y na => by
    simp only [hY]
    refine sum_eq_zero fun i _ => ?_
    split_ifs with h1
    · rw [hQz i _ _ fun a => na ⟨i, a, h1⟩, zero_mul]
    · rfl
  have hYlow : ∀ x y, Arc F x y → β / n ≤ Y x y := fun x y ⟨i, a⟩ => by
    rw [hYarc x y i a, div_eq_mul_inv]
    exact mul_le_mul (hQlow _ _ _ a.1) (hclow i x) (inv_nonneg.2 hn0.le) (hQ0 _ _ _)
  have hYup : ∀ x y, Y x y ≤ (b : ℝ) ^ 3 / n := fun x y => by
    by_cases a : Arc F x y
    · obtain ⟨i, a⟩ := a
      rw [hYarc x y i a]
      refine (mul_le_mul (hQ1 _ _ _) (hcup i x) (hc0 _ _) zero_le_one).trans_eq ?_
      rw [one_mul, hβ, mul_inv, inv_inv, div_eq_inv_mul]
    · rw [hYsupp x y a]; positivity
  -- classes
  have hNZ : NeZero (univ.gcd p) := ⟨fun e => by
    have := Finset.gcd_eq_zero_iff.1 e i0 (mem_univ _)
    exact absurd this (period_pos (hs i0) (hp i0)).ne'⟩
  set U : ZMod (univ.gcd p) → Finset (∀ i, α i) := fun k => classOf (cls h) k with hU
  have hmemU : ∀ k x, x ∈ U k ↔ cls h x = k := fun k x => by simp [hU, classOf]
  set N := Fintype.card (∀ i, α i) with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hgb : univ.gcd p ≤ b :=
    (Nat.le_of_dvd (period_pos (hs i0) (hp i0)) (Finset.gcd_dvd (mem_univ i0))).trans
      ((period_le_card (hs i0) (hp i0) (hh i0)).trans (hb i0))
  have hNU : ∀ k, N = univ.gcd p * (U k).card := fun k => by
    have h1 : N = ∑ k', (U k').card := by
      rw [hN, ← card_univ]
      exact card_eq_sum_card_fiberwise (f := cls h) (t := univ) fun _ _ => mem_univ _
    rw [h1, sum_congr rfl fun k' _ => heq k' k, sum_const, card_univ, ZMod.card, smul_eq_mul]
  have hUpos : ∀ k, (0 : ℝ) < (U k).card := fun k => by
    have h1 := hNU k
    have : (U k).card ≠ 0 := fun e => by rw [e, mul_zero] at h1; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have hNle : ∀ k, (N : ℝ) ≤ b * (U k).card := fun k => by
    have : N ≤ b * (U k).card := (hNU k).le.trans (Nat.mul_le_mul_right _ hgb)
    exact_mod_cast this
  have harcU : ∀ k a y, a ∈ U k → Arc F a y → y ∈ U (k + 1) := fun k a y ha e => by
    rw [hmemU] at ha ⊢
    rw [cls_arc hh e, ha]
  -- predecessor
  choose pre hpre using fun u : α i0 => exists_in (hs i0) u
  set π : (∀ i, α i) → ∀ i, α i := fun y => Function.update y i0 (pre (y i0)) with hπ
  have hπarc : ∀ y, Arc F (π y) y := fun y => by
    refine ⟨i0, ?_, fun j hj => ?_⟩
    · simp only [hπ, Function.update_self]; exact hpre _
    · simp only [hπ, Function.update_of_ne hj]
  have hπU : ∀ k y, y ∈ U (k + 1) → π y ∈ U k := fun k y hy => by
    rw [hmemU] at hy ⊢
    rw [cls_arc hh (hπarc y)] at hy
    exact add_right_cancel hy
  have hπsum : ∀ k (G : (∀ i, α i) → ℝ), (∀ x, 0 ≤ G x) →
      ∑ y ∈ U (k + 1), G (π y) ≤ b * ∑ x ∈ U k, G x := by
    intro k G hG
    rw [← sum_fiberwise_of_maps_to (g := π) (t := U k) (fun y hy => hπU k y hy), mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sum_congr rfl (g := fun _ => G x) fun y hy => by rw [(mem_filter.1 hy).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hG x)
    have : ((U (k + 1)).filter fun y => π y = x).card ≤ b := by
      refine (card_le_card_of_injOn (fun y => y i0) (t := univ) (fun _ _ => mem_univ _) ?_).trans
        (by rw [card_univ]; exact hb i0)
      intro y hy y' hy' e
      have h1 := (mem_filter.1 hy).2
      have h2 := (mem_filter.1 hy').2
      funext j
      by_cases hj : j = i0
      · subst hj; exact e
      have h3 := congrFun (h1.trans h2.symm) j
      simpa only [hπ, Function.update_of_ne hj] using h3
    exact_mod_cast this
  -- canonical paths
  obtain ⟨P⟩ := exists_pathSystem hs hp hh hb hn
  set len := b ^ (b + 3) with hlen
  set load := b ^ (2 * (b + 3)) with hload
  set D : (∀ i, α i) → (∀ i, α i) → Prop := Dep F univ with hD
  have hDarc : ∀ z z', D z z' → ∃ y, Arc F z y ∧ Arc F z' y := by
    rintro z z' ⟨y, ⟨i, -, h1⟩, j, -, h2⟩
    exact ⟨y, ⟨i, h1⟩, ⟨j, h2⟩⟩
  have : Nonempty (∀ i, α i) := Fintype.card_pos_iff.1 hNpos
  choose! yc hyc using hDarc
  have hsegU : ∀ k x x', x ∈ U k → x' ∈ U k → ∀ t < n + 2, ∀ a ∈ P.seg x x' t, a ∈ U k := by
    intro k x x' hx hx' t ht a ha
    rw [hmemU] at hx hx'
    have hxx : cls h x = cls h x' := hx.trans hx'.symm
    obtain ⟨h1, -, h3, -, -⟩ := P.chain x x' hxx t ht
    have hway : ∀ t ≤ n + 2, cls h (P.way x x' t) = k := by
      intro t
      induction t with
      | zero => intro _; rw [P.start]; exact hx
      | succ t ih =>
        intro ht
        obtain ⟨g1, -, g3, g4, -⟩ := P.chain x x' hxx t (by omega)
        have hstep : ∀ u v, Dep F univ u v → cls h u = k → cls h v = k := fun u v d hu => by
          obtain ⟨a1, a2⟩ := hyc u v d
          have e1 := cls_arc hh a1
          have e2 := cls_arc hh a2
          exact (add_right_cancel (e2.symm.trans e1)).trans hu
        have hall : ∀ z ∈ P.seg x x' t, cls h z = k := fun z hz => by
          refine g1.induction (fun z => cls h z = k) _ (fun u v d hu => hstep u v d hu) (fun hne => ?_) z hz
          rw [List.head?_eq_some_head hne] at g3
          rw [Option.some_injective _ g3]
          exact ih (by omega)
        exact hall _ (List.mem_of_getLast? g4)
    rw [hmemU]
    refine h1.induction (fun z => cls h z = k) _ (fun u v d hu => ?_) (fun hne => ?_) a ha
    · obtain ⟨a1, a2⟩ := hyc u v d
      have e1 := cls_arc hh a1
      have e2 := cls_arc hh a2
      exact (add_right_cancel (e2.symm.trans e1)).trans hu
    · rw [List.head?_eq_some_head hne] at h3
      rw [Option.some_injective _ h3]
      exact hway t (by omega)
  -- number of paths through a vertex
  set hits : ZMod (univ.gcd p) → (∀ i, α i) → ℝ := fun k a =>
    ∑ t ∈ range (n + 2), ∑ x ∈ U k, ∑ x' ∈ U k, if a ∈ P.seg x x' t then 1 else 0 with hhits
  have hhit : ∀ k a, hits k a ≤ ((n : ℝ) + 2) * (load * N) := fun k a => by
    have h1 : ∀ t ∈ range (n + 2), (∑ x ∈ U k, ∑ x' ∈ U k, if a ∈ P.seg x x' t then (1 : ℝ) else 0) ≤
        (load * N : ℕ) := by
      intro t ht
      rw [← sum_product', sum_boole]
      refine Nat.cast_le.2 (le_trans (card_le_card fun q hq => ?_) (P.bound a t (mem_range.1 ht)))
      obtain ⟨hq1', hq2⟩ := mem_filter.1 hq
      obtain ⟨m1, m2⟩ := mem_product.1 hq1'
      rw [hmemU] at m1 m2
      exact mem_filter.2 ⟨mem_univ _, m1.trans m2.symm, hq2⟩
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  -- the correction
  set Pf : (∀ i, α i) → (∀ i, α i) → (∀ i, α i) → (∀ i, α i) → ℝ := fun x y a c' =>
    ∑ t ∈ range (n + 2), flow yc (P.seg x (π y) t) a c' + if a = π y ∧ c' = y then 1 else 0 with hPf
  set S : ZMod (univ.gcd p) → ℝ := fun k => ∑ x ∈ U k, ε x with hSdef
  have hSS : ∀ k, S (k + 1) = S k := fun k => by
    have h1 : ∑ x ∈ U k, ∑ y ∈ U (k + 1), Y x y = (U k).card - S k := by
      rw [hSdef, card_eq_sum_ones]
      push_cast
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [← hYrow x]
      refine sum_subset (subset_univ _) fun y _ hy => hYsupp x y fun e => hy (harcU k x y hx e)
    have h2 : ∑ y ∈ U (k + 1), ∑ x ∈ U k, Y x y = (U (k + 1)).card - S (k + 1) := by
      rw [hSdef, card_eq_sum_ones]
      push_cast
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [← hYcol y]
      refine sum_subset (subset_univ _) fun x _ hx => hYsupp x y fun e => hx ?_
      have := cls_arc hh e
      rw [hmemU] at hy ⊢
      rw [hy] at this
      exact (add_right_cancel this).symm
    rw [sum_comm, h2, show (U (k + 1)).card = (U k).card from heq _ _] at h1
    linarith
  set co : ZMod (univ.gcd p) → (∀ i, α i) → (∀ i, α i) → ℝ := fun k x y =>
    (ε x + ε y - S k / (U k).card) / (U k).card with hco
  set Z : (∀ i, α i) → (∀ i, α i) → ℝ := fun a c' =>
    ∑ x ∈ U (cls h a), ∑ y ∈ U (cls h a + 1), co (cls h a) x y * Pf x y a c' with hZ
  have hπcls : ∀ k x y, x ∈ U k → y ∈ U (k + 1) → cls h x = cls h (π y) := fun k x y hx hy => by
    have := hπU k y hy
    rw [hmemU] at hx this
    rw [hx, this]
  have hPsupp : ∀ k x y, x ∈ U k → y ∈ U (k + 1) → ∀ a c', Pf x y a c' ≠ 0 → Arc F a c' ∧ a ∈ U k := by
    intro k x y hx hy a c' hne
    by_cases e : a = π y ∧ c' = y
    · exact ⟨e.1 ▸ e.2 ▸ hπarc y, e.1 ▸ hπU k y hy⟩
    simp only [hPf, if_neg e, add_zero] at hne
    obtain ⟨t, ht, h1⟩ := exists_ne_zero_of_sum_ne_zero hne
    have h2 := flow_supp (A := Arc F) (yc := yc) (D := D) hyc _
      (P.chain x (π y) (hπcls k x y hx hy) t (mem_range.1 ht)).1 h1
    exact ⟨h2.1, hsegU k x (π y) hx (hπU k y hy) t (mem_range.1 ht) a h2.2⟩
  have hZsupp : ∀ a c', Z a c' ≠ 0 → Arc F a c' := by
    intro a c' hne
    obtain ⟨x, hx, h1⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨y, hy, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    exact (hPsupp _ x y hx hy a c' (right_ne_zero_of_mul h2)).1
  have hProw : ∀ k x y, x ∈ U k → y ∈ U (k + 1) → ∀ a, ∑ c', Pf x y a c' = if a = x then 1 else 0 := by
    intro k x y hx hy a
    simp only [hPf]
    rw [sum_add_distrib, sum_comm]
    have h1 : ∀ t ∈ range (n + 2), ∑ c', flow yc (P.seg x (π y) t) a c' =
        (fun t => if a = P.way x (π y) t then (1 : ℝ) else 0) t -
          (fun t => if a = P.way x (π y) t then (1 : ℝ) else 0) (t + 1) := fun t ht => by
      obtain ⟨-, -, g3, g4, -⟩ := P.chain x (π y) (hπcls k x y hx hy) t (mem_range.1 ht)
      exact flow_row _ _ _ g3 g4 a
    rw [sum_congr rfl h1, sum_range_sub', P.start, P.stop, sum_ite_and]
    ring
  have hPcol : ∀ x y c', ∑ a, Pf x y a c' = if c' = y then 1 else 0 := by
    intro x y c'
    simp only [hPf]
    rw [sum_add_distrib, sum_comm, sum_eq_zero fun t _ => flow_col _ _, zero_add, sum_ite_and']
  have hZrow : ∀ a, ∑ c', Z a c' = ε a := fun a => by
    set k := cls h a with hk
    have haU : a ∈ U k := (hmemU _ _).2 hk.symm
    simp only [hZ, ← hk]
    rw [sum_comm]
    have h1 : ∀ x ∈ U k, ∑ c', ∑ y ∈ U (k + 1), co k x y * Pf x y a c' =
        if a = x then ∑ y ∈ U (k + 1), co k x y else 0 := fun x hx => by
      rw [sum_comm]
      rw [sum_congr rfl (g := fun y => if a = x then co k x y else 0) fun y hy => by
        rw [← mul_sum, hProw k x y hx hy a, mul_ite, mul_one, mul_zero]]
      rw [sum_ite_irrel, sum_const_zero]
    rw [sum_congr rfl h1, sum_ite_eq (U k) a, if_pos haU]
    simp only [hco]
    rw [← sum_div, sum_sub_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      show (U (k + 1)).card = (U k).card from heq _ _, show ∑ y ∈ U (k + 1), ε y = S k from hSS k]
    have := (hUpos k).ne'
    field_simp
    ring
  have hZcol : ∀ c', ∑ a, Z a c' = ε c' := fun c' => by
    set k := cls h c' - 1 with hk
    have hcU : c' ∈ U (k + 1) := (hmemU _ _).2 (by rw [hk]; ring)
    have h1 : ∀ a, Z a c' = ∑ x ∈ U k, ∑ y ∈ U (k + 1), co k x y * Pf x y a c' := by
      intro a
      by_cases ha : cls h a = k
      · simp only [hZ, ha]
      have h2 : ∀ k', a ∉ U k' ∨ c' ∉ U (k' + 1) → ∀ x ∈ U k', ∀ y ∈ U (k' + 1), Arc F a c' → Pf x y a c' = 0 := by
        intro k' hk' x hx y hy e
        by_contra hne
        have h3 := (hPsupp k' x y hx hy a c' hne).2
        rcases hk' with h4 | h4
        exacts [h4 h3, h4 (harcU k' a c' h3 e)]
      by_cases e : Arc F a c'
      · exfalso
        refine ha ?_
        rw [hk, cls_arc hh e]; ring
      have h3 : ∀ x ∈ U k, ∀ y ∈ U (k + 1), Pf x y a c' = 0 := fun x hx y hy => by
        by_contra hne
        exact e (hPsupp k x y hx hy a c' hne).1
      have h4 : Z a c' = 0 := by_contra fun hne => e (hZsupp a c' hne)
      rw [h4]
      exact (sum_eq_zero fun x hx => sum_eq_zero fun y hy => by rw [h3 x hx y hy, mul_zero]).symm
    rw [sum_congr rfl fun a _ => h1 a, sum_comm]
    have h5 : ∀ x ∈ U k, ∑ a, ∑ y ∈ U (k + 1), co k x y * Pf x y a c' = co k x c' := fun x _ => by
      rw [sum_comm]
      rw [sum_congr rfl (g := fun y => if c' = y then co k x y else 0) fun y _ => by
        rw [← mul_sum, hPcol, mul_ite, mul_one, mul_zero]]
      rw [sum_ite_eq (U (k + 1)) c', if_pos hcU]
    rw [sum_congr rfl h5]
    simp only [hco]
    rw [← sum_div, sum_sub_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (S k + (U k).card * ε c' - (U k).card * (S k / (U k).card)) / (U k).card = ε c'
    have := (hUpos k).ne'
    field_simp
    ring
  have hZabs : ∀ a c', |Z a c'| ≤ β / (2 * n) := by
    intro a c'
    set k := cls h a with hk
    have hUk := hUpos k
    have hSk : 0 ≤ S k / (U k).card ∧ S k / (U k).card ≤ δ := by
      refine ⟨div_nonneg (sum_nonneg fun x _ => hε0 x) hUk.le, ?_⟩
      rw [div_le_iff₀ hUk, mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ => hεδ x
    have hcoabs : ∀ x y, |co k x y| ≤ 2 * δ / (U k).card := fun x y => by
      simp only [hco]
      rw [abs_div, abs_of_pos hUk]
      refine div_le_div_of_nonneg_right ?_ hUk.le
      rw [abs_le]
      have := hε0 x
      have := hε0 y
      have := hεδ x
      have := hεδ y
      constructor <;> linarith [hSk.1, hSk.2]
    set G : (∀ i, α i) → (∀ i, α i) → ℝ := fun x x' =>
      2 * (∑ t ∈ range (n + 2), if a ∈ P.seg x x' t then (1 : ℝ) else 0) + if a = x' then 1 else 0 with hG
    have hG0 : ∀ x x', 0 ≤ G x x' := fun x x' => by
      refine add_nonneg (mul_nonneg zero_le_two (sum_nonneg fun _ _ => ?_)) ?_ <;> split_ifs <;> norm_num
    have hPabs : ∀ x ∈ U k, ∀ y ∈ U (k + 1), |Pf x y a c'| ≤ G x (π y) := by
      intro x hx y hy
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun t ht => (flow_abs _ _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        have hnd := (P.chain x (π y) (hπcls k x y hx hy) t (mem_range.1 ht)).2.1
        split_ifs with h1
        · exact_mod_cast List.nodup_iff_count_le_one.1 hnd a
        · rw [List.count_eq_zero.2 h1, Nat.cast_zero]
      · by_cases e1 : a = π y
        · rw [if_pos e1]; split_ifs <;> norm_num
        · rw [if_neg e1, if_neg fun h => e1 h.1, abs_zero]
    have hGsum : ∑ x ∈ U k, ∑ x' ∈ U k, G x x' ≤ 2 * (((n : ℝ) + 2) * (load * N)) + (U k).card := by
      simp only [hG, sum_add_distrib, ← mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) ?_
      · refine le_of_eq_of_le ?_ (hhit k a)
        simp only [hhits]
        rw [sum_comm (s := range (n + 2))]
        exact sum_congr rfl fun x _ => sum_comm
      · have h1 : ∀ x ∈ U k, (∑ x' ∈ U k, if a = x' then (1 : ℝ) else 0) ≤ 1 := fun x _ => by
          rw [sum_ite_eq (U k) a]; split_ifs <;> norm_num
        refine (sum_le_sum h1).trans_eq ?_
        rw [sum_const, nsmul_eq_mul, mul_one]
    have h1 : |Z a c'| ≤ 2 * δ / (U k).card * (b * ∑ x ∈ U k, ∑ x' ∈ U k, G x x') := by
      simp only [hZ, ← hk]
      rw [mul_sum (U k) _ (b : ℝ), mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hπsum k (G x) (hG0 x))
        (div_nonneg (mul_nonneg zero_le_two hδ0) hUk.le))
      rw [mul_sum]
      refine sum_le_sum fun y hy => ?_
      rw [abs_mul]
      exact mul_le_mul (hcoabs x y) (hPabs x hx y hy) (abs_nonneg _)
        (div_nonneg (mul_nonneg zero_le_two hδ0) hUk.le)
    have h2 : |Z a c'| ≤ δ * (((n : ℝ) + 2) * K1 b) := by
      refine h1.trans ?_
      have h3 : ∑ x ∈ U k, ∑ x' ∈ U k, G x x' ≤ (U k).card * (((n : ℝ) + 2) * (2 * load * b + 1)) := by
        refine hGsum.trans ?_
        have h4 := mul_le_mul_of_nonneg_left (hNle k)
          (show (0 : ℝ) ≤ 2 * ((n : ℝ) + 2) * load by positivity)
        have h5 : ((U k).card : ℝ) ≤ ((n : ℝ) + 2) * (U k).card := le_mul_of_one_le_left hUk.le (by linarith)
        nlinarith only [h4, h5]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hbR0.le)
        (div_nonneg (mul_nonneg zero_le_two hδ0) hUk.le)).trans_eq ?_
      have e : (K1 b : ℝ) = 2 * b * (2 * load * b + 1) := by
        rw [hload]; unfold K1; push_cast; ring
      rw [e]
      have := hUk.ne'
      field_simp
    refine h2.trans ?_
    rw [le_div_iff₀ (mul_pos two_pos hn0)]
    refine le_of_eq_of_le ?_ hflow
    ring
  -- the matrix
  set W : (∀ i, α i) → (∀ i, α i) → ℝ := fun x y => Y x y + Z x y with hW
  have hWsupp : ∀ x y, W x y ≠ 0 → Arc F x y := fun x y hne => by
    by_contra na
    exact hne (by simp only [hW]; rw [hYsupp x y na, by_contra fun h => na (hZsupp x y h), add_zero])
  have hsmall : β / (2 * n) ≤ (b : ℝ) ^ 3 / n := by
    have h1 : β / (2 * n) ≤ 1 / n := by
      rw [div_le_div_iff₀ (mul_pos two_pos hn0) hn0]
      have := mul_le_mul_of_nonneg_right hβ1 hn0.le
      linarith
    exact h1.trans (div_le_div_of_nonneg_right (one_le_pow₀ hbR) hn0.le)
  have hβsplit : β / n = β / (2 * n) + β / (2 * n) := by ring
  have hWlow : ∀ x y, Arc F x y → β / (2 * n) ≤ W x y := fun x y e => by
    have h1 := hYlow x y e
    have h2 := (abs_le.1 (hZabs x y)).1
    simp only [hW]
    linarith
  have hW0 : ∀ x y, 0 ≤ W x y := fun x y => by
    by_cases e : Arc F x y
    · exact (div_nonneg hβ0.le (mul_pos two_pos hn0).le).trans (hWlow x y e)
    · have : W x y = 0 := by_contra fun h => e (hWsupp x y h)
      exact this.ge
  have hWup : ∀ x y, W x y ≤ 2 * (b : ℝ) ^ 3 / n := fun x y => by
    have h1 := hYup x y
    have h2 := (abs_le.1 (hZabs x y)).2
    have e : 2 * (b : ℝ) ^ 3 / n = (b : ℝ) ^ 3 / n + (b : ℝ) ^ 3 / n := by ring
    simp only [hW]
    linarith
  refine ⟨W, ?_, hWsupp⟩
  refine
    { bisto := ⟨hW0, fun x => ?_, fun y => ?_⟩, diag := fun x => ?_, size := ?_,
      r_pos := Nat.pos_of_ne_zero hNZ.out, r_le := ?_, card_eq := heq, step := fun x y e => ?_,
      gap := fun k => ?_, floor := fun x y e => ?_, localNorm := fun C hC S' T hS hT => ?_ }
  · simp only [hW]; rw [sum_add_distrib, hYrow, hZrow]; ring
  · simp only [hW]; rw [sum_add_distrib, hYcol, hZcol]; ring
  · by_contra hne
    obtain ⟨i, a, -⟩ := hWsupp x x hne
    exact hl i _ a
  · have h1 : N ≤ b ^ n := by
      rw [hN, Fintype.card_pi]
      exact (prod_le_prod' fun i _ => hb i).trans_eq (by simp)
    have h2 : Real.log N ≤ n * b := by
      have h3 : (N : ℝ) ≤ (b : ℝ) ^ n := by exact_mod_cast h1
      refine (Real.log_le_log (by exact_mod_cast hNpos) h3).trans ?_
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (Real.log_le_self hbR0.le) hn0.le
    refine h2.trans ?_
    rw [Real.rpow_two, sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbn) hn0.le
  · rw [Real.rpow_two, sq]
    have h1 : ((univ.gcd p : ℕ) : ℝ) ≤ n := by exact_mod_cast hgb.trans hbn
    exact h1.trans (le_mul_of_one_le_left hn0.le hn1)
  · exact cls_arc hh (hWsupp x y e)
  · -- spectral gap
    intro f g
    change ∃ m : ℝ, (n : ℝ) ^ (-(4 : ℝ)) * (∑ x ∈ U k, (f x - m) ^ 2 + ∑ y ∈ U (k + 1), (g y - m) ^ 2) ≤
      ∑ x ∈ U k, ∑ y ∈ U (k + 1), W x y * (f x - g y) ^ 2
    have hUk := hUpos k
    set m : ℝ := (∑ x ∈ U k, f x) / (U k).card with hm
    refine ⟨m, ?_⟩
    set En : (∀ i, α i) → ℝ := fun a => ∑ y, if Arc F a y then (f a - g y) ^ 2 else 0 with hEn
    have hEn0 : ∀ a, 0 ≤ En a := fun a => sum_nonneg fun _ _ => by
      split_ifs; exacts [sq_nonneg _, le_rfl]
    have hterm : ∀ a y, Arc F a y → (f a - g y) ^ 2 ≤ En a := fun a y e => by
      have := single_le_sum (f := fun y => if Arc F a y then (f a - g y) ^ 2 else 0)
        (fun _ _ => by split_ifs; exacts [sq_nonneg _, le_rfl]) (mem_univ y)
      rwa [if_pos e] at this
    set Etot := ∑ a ∈ U k, En a with hEtot
    have hE0 : 0 ≤ Etot := sum_nonneg fun a _ => hEn0 a
    have hstep : ∀ z z', D z z' → |f z - f z'| ≤ √(En z) + √(En z') := fun z z' d => by
      obtain ⟨a1, a2⟩ := hyc z z' d
      have h1 := Real.abs_le_sqrt (hterm _ _ a1)
      have h2 := Real.abs_le_sqrt (hterm _ _ a2)
      have h3 := abs_sub_le (f z) (g (yc z z')) (f z')
      rw [abs_sub_comm (g (yc z z'))] at h3
      linarith
    have hpair : ∀ x ∈ U k, ∀ x' ∈ U k, (f x - f x') ^ 2 ≤
        ((n : ℝ) + 2) * (4 * len * ∑ t ∈ range (n + 2), ((P.seg x x' t).map En).sum) := by
      intro x hx x' hx'
      have hxx : cls h x = cls h x' := ((hmemU _ _).1 hx).trans ((hmemU _ _).1 hx').symm
      have htel : f x - f x' = ∑ t ∈ range (n + 2), (f (P.way x x' t) - f (P.way x x' (t + 1))) := by
        rw [sum_range_sub' (fun t => f (P.way x x' t)), P.start, P.stop]
      have h1 := sq_sum_le_card_mul_sum_sq (s := range (n + 2))
        (f := fun t => f (P.way x x' t) - f (P.way x x' (t + 1)))
      rw [← htel, card_range] at h1
      push_cast at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨g1, -, g3, g4, g5⟩ := P.chain x x' hxx t (mem_range.1 ht)
      refine (sq_sub_le_sum (D := D) f En hEn0 hstep _ g1 _ _ g3 g4).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast g5) (by norm_num))
        (List.sum_nonneg fun z hz => ?_)
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
      exact hEn0 w
    have hsumpair : ∑ x ∈ U k, ∑ x' ∈ U k, (f x - f x') ^ 2 ≤
        ((n : ℝ) + 2) * (4 * len * (((n : ℝ) + 2) * (load * N) * Etot)) := by
      refine (sum_le_sum fun x hx => sum_le_sum fun x' hx' => hpair x hx x' hx').trans ?_
      simp only [← mul_sum]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      have h1 : ∀ x ∈ U k, ∀ x' ∈ U k, ∀ t ∈ range (n + 2), ((P.seg x x' t).map En).sum =
          ∑ a ∈ U k, (if a ∈ P.seg x x' t then (1 : ℝ) else 0) * En a := by
        intro x hx x' hx' t ht
        have hxx : cls h x = cls h x' := ((hmemU _ _).1 hx).trans ((hmemU _ _).1 hx').symm
        have hnd := (P.chain x x' hxx t (mem_range.1 ht)).2.1
        rw [← List.sum_toFinset En hnd]
        simp only [ite_mul, one_mul, zero_mul]
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext a
        rw [mem_filter, List.mem_toFinset]
        exact ⟨fun ha => ⟨hsegU k x x' hx hx' t (mem_range.1 ht) a ha, ha⟩, And.right⟩
      rw [sum_congr rfl fun x hx => sum_congr rfl fun x' hx' => sum_congr rfl fun t ht => h1 x hx x' hx' t ht]
      have h2 : ∑ x ∈ U k, ∑ x' ∈ U k, ∑ t ∈ range (n + 2), ∑ a ∈ U k,
          (if a ∈ P.seg x x' t then (1 : ℝ) else 0) * En a = ∑ a ∈ U k, hits k a * En a := by
        rw [sum_congr rfl fun x _ => sum_congr rfl fun x' _ => sum_comm]
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
        refine sum_congr rfl fun a _ => ?_
        simp only [hhits, sum_mul]
        rw [sum_comm (s := range (n + 2))]
        exact sum_congr rfl fun x _ => sum_comm
      rw [h2, hEtot, mul_sum]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hhit k a) (hEn0 a)
    set V0 : ℝ := 4 * len * load * b * ((n : ℝ) + 2) ^ 2 with hV0
    have hV00 : 0 ≤ V0 := by positivity
    have hvar : ∑ x ∈ U k, (f x - m) ^ 2 ≤ V0 * Etot := by
      have h1 : ∀ x ∈ U k, (f x - m) ^ 2 ≤ (∑ x' ∈ U k, (f x - f x') ^ 2) / (U k).card := by
        intro x _
        have e : f x - m = (∑ x' ∈ U k, (f x - f x')) / (U k).card := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm]
          have := hUk.ne'
          field_simp
        rw [e, div_pow, div_le_div_iff₀ (pow_pos hUk 2) hUk]
        have h2 := sq_sum_le_card_mul_sum_sq (s := U k) (f := fun x' => f x - f x')
        have := mul_le_mul_of_nonneg_right h2 hUk.le
        linear_combination this
      refine (sum_le_sum h1).trans ?_
      rw [← sum_div, div_le_iff₀ hUk]
      refine hsumpair.trans ?_
      have h3 := mul_le_mul_of_nonneg_left (hNle k)
        (show (0 : ℝ) ≤ 4 * len * load * ((n : ℝ) + 2) ^ 2 * Etot by positivity)
      rw [hV0]
      linear_combination h3
    have hgvar : ∑ y ∈ U (k + 1), (g y - m) ^ 2 ≤ 2 * Etot + 2 * (b * (V0 * Etot)) := by
      have h1 : ∀ y ∈ U (k + 1), (g y - m) ^ 2 ≤ 2 * (f (π y) - g y) ^ 2 + 2 * (f (π y) - m) ^ 2 :=
        fun y _ => by nlinarith only [sq_nonneg (g y - f (π y) - (f (π y) - m))]
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      · have h2 : ∀ y ∈ U (k + 1), (f (π y) - g y) ^ 2 ≤
            ∑ a ∈ U k, if Arc F a y then (f a - g y) ^ 2 else 0 := fun y hy => by
          have := single_le_sum (f := fun a => if Arc F a y then (f a - g y) ^ 2 else 0)
            (fun _ _ => by split_ifs; exacts [sq_nonneg _, le_rfl]) (hπU k y hy)
          rwa [if_pos (hπarc y)] at this
        refine (sum_le_sum h2).trans ?_
        rw [sum_comm]
        exact sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
          split_ifs; exacts [sq_nonneg _, le_rfl]
      · exact (hπsum k (fun x => (f x - m) ^ 2) fun _ => sq_nonneg _).trans
          (mul_le_mul_of_nonneg_left hvar hbR0.le)
    have htot : ∑ x ∈ U k, (f x - m) ^ 2 + ∑ y ∈ U (k + 1), (g y - m) ^ 2 ≤
        ((n : ℝ) + 2) ^ 2 * K2 b * Etot := by
      refine (add_le_add hvar hgvar).trans ?_
      have e : (K2 b : ℝ) = 4 * len * load * b * (1 + 2 * b) + 2 := by
        rw [hlen, hload]; unfold K2; push_cast; ring
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 hE0
      rw [e, hV0]
      nlinarith only [h2]
    have hW' : β / (2 * n) * Etot ≤ ∑ x ∈ U k, ∑ y ∈ U (k + 1), W x y * (f x - g y) ^ 2 := by
      rw [hEtot, mul_sum]
      refine sum_le_sum fun a ha => ?_
      simp only [hEn]
      rw [mul_sum]
      have h1 : ∑ y ∈ U (k + 1), β / (2 * n) * (if Arc F a y then (f a - g y) ^ 2 else 0) =
          ∑ y, β / (2 * n) * (if Arc F a y then (f a - g y) ^ 2 else 0) :=
        sum_subset (subset_univ _) fun y _ hy => by
          rw [if_neg fun e => hy (harcU k a y ha e), mul_zero]
      rw [← h1]
      refine sum_le_sum fun y _ => ?_
      split_ifs with e
      · exact mul_le_mul_of_nonneg_right (hWlow a y e) (sq_nonneg _)
      · rw [mul_zero]; exact mul_nonneg (hW0 _ _) (sq_nonneg _)
    refine le_trans ?_ hW'
    have h1 : (n : ℝ) ^ (-(4 : ℝ)) * (((n : ℝ) + 2) ^ 2 * K2 b) ≤ β / (2 * n) := by
      have e : (n : ℝ) ^ (-(4 : ℝ)) = ((n : ℝ) ^ 4)⁻¹ := by
        rw [Real.rpow_neg hn0.le]; norm_num
      have h2 : ((n : ℝ) + 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith only [this]
      rw [e, inv_mul_le_iff₀ (pow_pos hn0 4)]
      have h3 : (n : ℝ) ^ 4 * (β / (2 * n)) = β * n * (n : ℝ) ^ 2 / 2 := by
        field_simp
      rw [h3]
      have h4 : 8 * (K2 b : ℝ) ≤ β * n := by
        rw [hβ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact hgap
      have h5 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (K2 b))
      have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (n : ℝ))
      linarith
    refine (mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hn0.le _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hE0
  · have h1 := hWlow x y (hWsupp x y e)
    refine le_trans ?_ h1
    rw [Real.rpow_neg hn0.le, Real.rpow_two, hβ]
    have h2 : (2 : ℝ) * (b : ℝ) ^ 3 ≤ n := by exact_mod_cast hfloor
    rw [inv_eq_one_div, inv_eq_one_div, div_div, div_le_div_iff₀ (pow_pos hn0 2) (by positivity)]
    have := mul_le_mul_of_nonneg_right h2 hn0.le
    nlinarith only [this]
  · -- local norm
    have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two hn1
    have hCl : (0 : ℝ) ≤ C * Real.logb 2 n := mul_nonneg (Nat.cast_nonneg _) hlog
    set d : ℝ := b * (1 + C * Real.logb 2 n) with hd
    have hd0 : 0 < d := mul_pos hbR0 (by linarith)
    have hΔ : (0 : ℝ) < n * b := mul_pos hn0 hbR0
    have harcH : ∀ x y, Arc F x y → Hamming x y := by
      rintro x y ⟨i, a, r⟩
      exact ⟨i, fun e => hl i _ (e ▸ a), r⟩
    have h1 := localNorm_of_degenerate (Hamming (α := α)) (fun _ _ => Hamming.symm) Hamming.irrefl W
      (μ := 2 * (b : ℝ) ^ 3 / n) (d := d) (Δ := n * b) (by positivity) hd0 hΔ hW0 hWup
      (fun x y e => harcH x y (hWsupp x y e)) S' T (fun R hR hne => by
        obtain ⟨v, hv, hdeg⟩ := hamming_degenerate hb1 hb R hne
        refine ⟨v, hv, hdeg.trans ?_⟩
        have hcard : (R.card : ℝ) ≤ 2 * (n : ℝ) ^ C := by
          have h2 : (R.card : ℝ) ≤ S'.card + T.card := by
            exact_mod_cast (card_le_card hR).trans (card_union_le S' T)
          linarith
        have hR0 : (0 : ℝ) < R.card := by exact_mod_cast hne.card_pos
        have h3 : Real.logb 2 R.card ≤ 1 + C * Real.logb 2 n := by
          refine (Real.logb_le_logb_of_le one_lt_two hR0 hcard).trans_eq ?_
          rw [Real.logb_mul two_ne_zero (pow_ne_zero _ hn0.ne'), Real.logb_self_eq_one one_lt_two,
            Real.logb_pow]
        have h4 : 0 ≤ Real.logb 2 R.card := Real.logb_nonneg one_lt_two (by exact_mod_cast hne.card_pos)
        exact mul_le_mul (by linarith) h3 h4 hbR0.le) (fun x => by
        have h2 : (S' ∪ T).filter (fun y => Hamming x y) ⊆
            univ.biUnion fun i => univ.image fun v => Function.update x i v := by
          intro y hy
          obtain ⟨i, -, r⟩ := (mem_filter.1 hy).2
          exact mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨y i, mem_univ _,
            (Function.eq_update_iff.2 ⟨rfl, r⟩).symm⟩⟩
        have h3 : ((S' ∪ T).filter fun y => Hamming x y).card ≤ n * b := by
          refine (card_le_card h2).trans ((card_biUnion_le_card_mul _ _ b fun i _ => ?_).trans_eq (by simp))
          exact card_image_le.trans (by rw [card_univ]; exact hb i)
        exact_mod_cast h3)
    have h2 := Classical.choose_spec (eventually_atTop.1 (eventually_threshold b C)) n hC
    have h3 : 4 * (2 * (b : ℝ) ^ 3 / n) * √(d * (n * b)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      refine le_trans (le_of_eq ?_) h2
      have h4 : 0 ≤ (1 + C * Real.logb 2 n) / n := div_nonneg (by linarith) hn0.le
      have e : d * (n * b) = ((1 + C * Real.logb 2 n) / n) * (b * n) ^ 2 := by
        rw [hd]; field_simp
      rw [e, Real.sqrt_mul h4, Real.sqrt_sq (mul_pos hbR0 hn0).le]
      field_simp
      ring
    intro f g
    refine (h1 f g).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ?_ h3 2) (sum_nonneg fun _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _))
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (Real.sqrt_nonneg _)

/-! ## The theorem -/

/-- **Necessity** (any `n`): a Hamiltonian circuit forces the classes to have the same cardinality. -/
theorem card_classes_eq_of_hamiltonian [NeZero (univ.gcd p)] (hh : ∀ i, IsClassMap (F i) (h i))
    (hc : HasHamiltonianCircuit (Arc F)) (k k' : ZMod (univ.gcd p)) :
    (classOf (cls h) k).card = (classOf (cls h) k').card := by
  obtain ⟨σ, -, hσ⟩ := hc
  have h1 : ∀ k, (classOf (cls h) k).card ≤ (classOf (cls h) (k + 1)).card := fun k =>
    card_le_card_of_injOn σ (fun x hx => by
      simp only [classOf, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      rw [cls_arc hh (hσ x), hx]) σ.injective.injOn
  have h2 : ∀ (m : ℕ) k, (classOf (cls h) k).card ≤ (classOf (cls h) (k + m)).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro k
      refine (ih k).trans ((h1 _).trans_eq ?_)
      rw [Nat.cast_succ, add_assoc]
  have h3 : ∀ k k', (classOf (cls h) k).card ≤ (classOf (cls h) k').card := fun k k' => by
    have := h2 (k' - k).val k
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  exact le_antisymm (h3 k k') (h3 k' k)

/-- **The period criterion.** -/
theorem product_hamiltonian_iff (b : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α : Fin n → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (F : ∀ i, α i → α i → Prop) (p : Fin n → ℕ) (h : ∀ i, α i → ZMod (p i)),
      (∀ i, 2 ≤ Fintype.card (α i)) → (∀ i, Fintype.card (α i) ≤ b) → (∀ i a, ¬ F i a a) →
      (∀ i, StronglyConnected (F i)) → (∀ i, IsPeriod (F i) (p i)) → (∀ i, IsClassMap (F i) (h i)) →
      (HasHamiltonianCircuit (Arc F) ↔
        ∀ k k' : ZMod (univ.gcd p), (classOf (cls h) k).card = (classOf (cls h) k').card) := by
  have hmain : MarginalsTheorem :=
    marginals_of_realization (OneClassMain.realization_of_system Families.stepSystemAssembly)
  obtain ⟨n₁, h1⟩ := exists_circuit_of_marginals hmain (1 / 4) 4 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (prodNN b)
  rcases Nat.lt_or_ge b 2 with hb | hb
  · refine ⟨1, fun n hn α _ _ F p h h2 hb' => ?_⟩
    exact absurd ((h2 ⟨0, hn⟩).trans (hb' ⟨0, hn⟩)) (by omega)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  have hβ0 : (0 : ℝ) < ((b : ℝ) ^ 3)⁻¹ := by positivity
  have hβ1 : ((b : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
  have hev : ∀ᶠ n : ℕ in atTop, n₁ ≤ n ∧ 2 ≤ n ∧ b ≤ n ∧ 2 * b ^ 3 ≤ n ∧
      2 * (K1 b : ℝ) * ((n : ℝ) * ((n : ℝ) + 2) * (1 - ((b : ℝ) ^ 3)⁻¹) ^ n) ≤ ((b : ℝ) ^ 3)⁻¹ ∧
      8 * (K2 b : ℝ) * (b : ℝ) ^ 3 ≤ n :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_geometric (by linarith) (by linarith) _ hβ0).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)))))
  obtain ⟨n₀, h0⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn α _ _ F p h h2 hcard hl hs hp hh => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h0 n hn
  have : ∀ i, Nontrivial (α i) := fun i => Fintype.one_lt_card_iff_nontrivial.1 (h2 i)
  have hNZ : NeZero (univ.gcd p) := ⟨fun e => by
    have := Finset.gcd_eq_zero_iff.1 e ⟨0, by omega⟩ (mem_univ _)
    exact absurd this (period_pos (hs _) (hp _)).ne'⟩
  refine ⟨fun hc k k' => card_classes_eq_of_hamiltonian hh hc k k', fun heq => ?_⟩
  obtain ⟨W, hW, hsupp⟩ := admissible_product hs hl hp hh hcard g2 g3 g4 g5 g6 heq
  obtain ⟨σ, hσ, hon⟩ := h1 n g1 (∀ i, α i) W _ _ hW
  exact ⟨σ, hσ, fun x => hsupp _ _ (hon x)⟩

end Applications.Products
