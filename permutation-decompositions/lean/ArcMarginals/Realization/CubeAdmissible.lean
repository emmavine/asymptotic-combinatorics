module

public import ArcMarginals.Realization.Statement
public import ArcMarginals.Toolbox.CubePoincare
public import ArcMarginals.Toolbox.DispersionSeq

@[expose] public section

/-!
# Non-vacuity: the walk on the hypercube is admissible for every `n ≥ 2`

`W x y = 1/n` if `x, y` are adjacent in `Q_n`, `0` otherwise, with `r = 2` classes (the parity), `a = 1/4`,
`B = D = 1` and an explicit threshold function. Hence the hypotheses of the realization theorem are satisfied for
infinitely many sizes.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Cube

open Finset Filter Topology ArcMarginals Toolbox Toolbox.Proofs SimpleGraph

variable {n : ℕ}

open Classical in
/-- The simple random walk of the hypercube. -/
noncomputable def cubeW (n : ℕ) : V n → V n → ℝ := fun x y => if (Q n).Adj x y then (n : ℝ)⁻¹ else 0

/-- Parity class of a vertex. -/
def cubeCls (x : V n) : ZMod 2 := ∑ i, if x i then 1 else 0

lemma cubeW_nonneg (x y : V n) : 0 ≤ cubeW n x y := by
  unfold cubeW; split_ifs <;> positivity

lemma cubeW_symm (x y : V n) : cubeW n x y = cubeW n y x := by
  unfold cubeW
  by_cases h : (Q n).Adj x y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

lemma fl_invol (j : Fin n) (x : V n) : fl j (fl j x) = x := by
  funext i
  unfold fl ArcMarginals.flip
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma fl_injective (x : V n) : Function.Injective fun j : Fin n => fl j x := by
  intro j k h
  by_contra hne
  have := congrFun h j
  simp only [fl, ArcMarginals.flip, Function.update_self, Function.update_of_ne hne] at this
  cases hx : x j <;> rw [hx] at this <;> exact absurd this (by decide)

lemma cubeCls_fl (j : Fin n) (x : V n) : cubeCls (fl j x) = cubeCls x + 1 := by
  unfold cubeCls
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)]
  have h1 : ∑ i ∈ univ.erase j, (if fl j x i then (1 : ZMod 2) else 0) =
      ∑ i ∈ univ.erase j, if x i then 1 else 0 :=
    sum_congr rfl fun i hi => by
      unfold fl ArcMarginals.flip
      rw [Function.update_of_ne (ne_of_mem_erase hi)]
  have h2 : (if fl j x j then (1 : ZMod 2) else 0) = (if x j then 1 else 0) + 1 := by
    unfold fl ArcMarginals.flip
    rw [Function.update_self]
    cases x j <;> decide
  rw [h1, h2]; ring

lemma adj_fl (j : Fin n) (x : V n) : (Q n).Adj x (fl j x) := adj_iff_flip.2 ⟨j, rfl⟩

/-- Summing a row of `cubeW` amounts to averaging over the `n` directions. -/
lemma sum_cubeW_mul (x : V n) (h : V n → ℝ) :
    ∑ y, cubeW n x y * h y = (n : ℝ)⁻¹ * ∑ j : Fin n, h (fl j x) := by
  classical
  have e : univ.filter (fun y => (Q n).Adj x y) = univ.image fun j : Fin n => fl j x := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rw [adj_iff_flip]
    exact exists_congr fun j => eq_comm
  unfold cubeW
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, e, sum_image fun j _ k _ h => fl_injective x h, mul_sum]

lemma cube_row (hn : 1 ≤ n) (x : V n) : ∑ y, cubeW n x y = 1 := by
  have := sum_cubeW_mul x (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this, inv_mul_cancel₀]
  exact_mod_cast (show n ≠ 0 by omega)

lemma two_cases : ∀ i c : ZMod 2, c = i ∨ c = i + 1 := by decide

lemma add_one_ne : ∀ i : ZMod 2, i + 1 ≠ i := by decide

lemma sum_split (i : ZMod 2) (h : V n → ℝ) :
    ∑ x, h x = ∑ x ∈ classOf cubeCls i, h x + ∑ x ∈ classOf cubeCls (i + 1), h x := by
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_univ, mem_union, classOf, mem_filter, true_and, true_iff]
    exact two_cases i _
  · refine disjoint_left.2 fun x h1 h2 => ?_
    simp only [classOf, mem_filter] at h1 h2
    exact add_one_ne i (h2.2.symm.trans h1.2)

/-- A direction flip is a bijection between the two classes. -/
lemma sum_fl (i : ZMod 2) (j : Fin n) (h : V n → ℝ) :
    ∑ x ∈ classOf cubeCls (i + 1), h x = ∑ x ∈ classOf cubeCls i, h (fl j x) := by
  refine (sum_nbij' (fun x => fl j x) (fun x => fl j x) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => fl_invol j x) (fun x _ => fl_invol j x) fun _ _ => rfl).symm
  · simp only [classOf, mem_filter, mem_univ, true_and] at hx ⊢
    rw [cubeCls_fl, hx]
  · simp only [classOf, mem_filter, mem_univ, true_and] at hx ⊢
    rw [cubeCls_fl, hx]
    exact (by decide : ∀ i : ZMod 2, i + 1 + 1 = i) i

lemma cube_card_eq (hn : 1 ≤ n) (i j : ZMod 2) :
    (classOf (cubeCls (n := n)) i).card = (classOf (cubeCls (n := n)) j).card := by
  have h : ∀ i : ZMod 2, (classOf (cubeCls (n := n)) (i + 1)).card = (classOf cubeCls i).card := fun i => by
    have := sum_fl (n := n) i ⟨0, hn⟩ (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  rcases two_cases i j with rfl | rfl
  · rfl
  · exact (h i).symm

lemma cube_gap (hn : 1 ≤ n) (i : ZMod 2) :
    HasBlockGap (cubeW n) (classOf cubeCls i) (classOf cubeCls (i + 1)) ((n : ℝ) ^ (-(1 : ℝ))) := by
  intro f g
  set F : V n → ℝ := fun v => if cubeCls v = i then f v else g v with hF
  refine ⟨regMean none false F, ?_⟩
  set m := regMean none false F with hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hFf : ∀ x ∈ classOf (cubeCls (n := n)) i, F x = f x := fun x hx => by
    simp only [classOf, mem_filter] at hx
    exact if_pos hx.2
  have hFg : ∀ x ∈ classOf (cubeCls (n := n)) (i + 1), F x = g x := fun x hx => by
    simp only [classOf, mem_filter] at hx
    exact if_neg fun h => add_one_ne i (hx.2.symm.trans h)
  have hreg : region (n := n) none false = univ := by ext; simp [region]
  have hdir : hdirs (n := n) none = univ := by ext; simp [hdirs]
  have hvar : ∑ x ∈ classOf cubeCls i, (f x - m) ^ 2 + ∑ y ∈ classOf cubeCls (i + 1), (g y - m) ^ 2 =
      ∑ x, (F x - m) ^ 2 := by
    rw [sum_split i]
    congr 1
    · exact sum_congr rfl fun x hx => by rw [hFf x hx]
    · exact sum_congr rfl fun x hx => by rw [hFg x hx]
  set E : ℝ := ∑ x ∈ classOf cubeCls i, ∑ j : Fin n, (F x - F (fl j x)) ^ 2 with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hcube : cubeE none false F = 2 * E := by
    unfold cubeE
    rw [hreg, hdir, hE]
    rw [sum_comm (s := classOf cubeCls i), two_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_split i, sum_fl i j]
    congr 1
    exact sum_congr rfl fun x _ => by rw [fl_invol]; ring
  have henergy : ∑ x ∈ classOf cubeCls i, ∑ y, cubeW n x y * (f x - g y) ^ 2 = (n : ℝ)⁻¹ * E := by
    rw [hE, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_cubeW_mul x fun y => (f x - g y) ^ 2]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have h1 : fl j x ∈ classOf (cubeCls (n := n)) (i + 1) := by
      simp only [classOf, mem_filter, mem_univ, true_and] at hx ⊢
      rw [cubeCls_fl, hx]
    rw [hFf x hx, hFg _ h1]
  have hP := cube_poincare none false F
  rw [hreg, ← hm, hcube] at hP
  have hsupp : ∑ x ∈ classOf cubeCls i, ∑ y ∈ classOf cubeCls (i + 1), cubeW n x y * (f x - g y) ^ 2 =
      ∑ x ∈ classOf cubeCls i, ∑ y, cubeW n x y * (f x - g y) ^ 2 := by
    refine sum_congr rfl fun x hx => sum_subset (subset_univ _) fun y _ hy => ?_
    have h1 : ¬ (Q n).Adj x y := fun ha => by
      obtain ⟨j, rfl⟩ := adj_iff_flip.1 ha
      refine hy ?_
      simp only [classOf, mem_filter, mem_univ, true_and] at hx ⊢
      change cubeCls (fl j x) = i + 1
      rw [cubeCls_fl, hx]
    rw [show cubeW n x y = 0 from if_neg h1, zero_mul]
  rw [hvar, hsupp, henergy, Real.rpow_neg_one]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn0.le)
  linarith

/-! ## Local norm: a degeneracy argument -/

/-- In a small set of vertices, some vertex has few neighbours inside the set. -/
lemma exists_low_degree (U : Finset (V n)) (hU : U.Nonempty) :
    ∃ v ∈ U, ((U.filter fun y => (Q n).Adj v y).card : ℝ) ≤ Real.logb 2 U.card := by
  classical
  by_contra h
  push Not at h
  have h1 := card_adj_inside_le U
  have h2 : (univ.filter fun q : V n × V n => q.1 ∈ U ∧ q.2 ∈ U ∧ (Q n).Adj q.1 q.2).card =
      ∑ v ∈ U, (U.filter fun y => (Q n).Adj v y).card := by
    simp only [card_filter]
    rw [Fintype.sum_prod_type]
    simp only [ite_and, Finset.sum_ite_irrel, sum_const_zero]
    rw [sum_ite_mem, univ_inter]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_ite_mem, univ_inter]
  rw [h2] at h1
  push_cast at h1
  have h3 : (U.card : ℝ) * Real.logb 2 U.card < ∑ v ∈ U, ((U.filter fun y => (Q n).Adj v y).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hU fun v hv => h v hv
  exact absurd h1 (not_le.2 h3)

open Classical in
/-- Quadratic form of the adjacency matrix on a small set, by peeling vertices of low degree. -/
lemma adj_form_le (U : Finset (V n)) (h : V n → ℝ) {d l : ℝ} (hl : 0 < l)
    (hd : ∀ T ⊆ U, T.Nonempty → ∃ v ∈ T, ((T.filter fun y => (Q n).Adj v y).card : ℝ) ≤ d)
    (hd0 : 0 ≤ d) :
    ∑ x ∈ U, ∑ y ∈ U, (if (Q n).Adj x y then h x * h y else 0) ≤
      l * d * ∑ x ∈ U, h x ^ 2 + l⁻¹ * ∑ x ∈ U, ((U.filter fun y => (Q n).Adj x y).card : ℝ) * h x ^ 2 := by
  classical
  induction U using Finset.strongInduction with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨v, hv, hvd⟩ := hd U subset_rfl hne
    set T := U.erase v with hT
    have hTU : T ⊆ U := erase_subset _ _
    have hih := ih T (erase_ssubset hv) fun S hS hSne => hd S (hS.trans hTU) hSne
    have hsplit : ∀ F : V n → ℝ, ∑ x ∈ U, F x = F v + ∑ x ∈ T, F x := fun F =>
      (add_sum_erase U F hv).symm
    have hNT : (T.filter fun y => (Q n).Adj v y) = U.filter fun y => (Q n).Adj v y := by
      ext y
      simp only [hT, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2.ne', h1⟩, h2⟩
    set N := T.filter fun y => (Q n).Adj v y with hN
    have hlhs : ∑ x ∈ U, ∑ y ∈ U, (if (Q n).Adj x y then h x * h y else 0) =
        (∑ x ∈ T, ∑ y ∈ T, if (Q n).Adj x y then h x * h y else 0) + ∑ y ∈ N, 2 * h v * h y := by
      rw [hsplit]
      simp only [hsplit fun y => if (Q n).Adj _ y then h _ * h y else 0]
      rw [if_neg (SimpleGraph.irrefl _), zero_add, sum_add_distrib]
      have h1 : ∑ y ∈ T, (if (Q n).Adj v y then h v * h y else 0) = ∑ y ∈ N, h v * h y := by
        rw [hN, sum_filter]
      have h2 : ∑ x ∈ T, (if (Q n).Adj x v then h x * h v else 0) = ∑ y ∈ N, h v * h y := by
        rw [hN, sum_filter]
        refine sum_congr rfl fun x _ => ?_
        by_cases ha : (Q n).Adj v x
        · rw [if_pos ha, if_pos ha.symm, mul_comm]
        · rw [if_neg ha, if_neg fun h' => ha h'.symm]
      rw [h1, h2]
      have h3 : ∑ y ∈ N, 2 * h v * h y = ∑ y ∈ N, h v * h y + ∑ y ∈ N, h v * h y := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [h3]; ring
    have hpair : ∑ y ∈ N, 2 * h v * h y ≤ l * d * h v ^ 2 + l⁻¹ * ∑ y ∈ N, h y ^ 2 := by
      have h1 : ∀ y ∈ N, 2 * h v * h y ≤ l * h v ^ 2 + l⁻¹ * h y ^ 2 := fun y _ => by
        have h2 : 0 ≤ l⁻¹ * (l * h v - h y) ^ 2 := mul_nonneg (inv_nonneg.2 hl.le) (sq_nonneg _)
        have e : l⁻¹ * (l * h v - h y) ^ 2 = l * h v ^ 2 + l⁻¹ * h y ^ 2 - 2 * h v * h y := by
          field_simp
          ring
        linarith
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      have hNd : (N.card : ℝ) ≤ d := by rw [hNT]; exact hvd
      have := mul_le_mul_of_nonneg_right hNd (mul_nonneg hl.le (sq_nonneg (h v)))
      linarith
    have hdeg : (∑ x ∈ T, ((T.filter fun y => (Q n).Adj x y).card : ℝ) * h x ^ 2) + ∑ y ∈ N, h y ^ 2 ≤
        ∑ x ∈ U, ((U.filter fun y => (Q n).Adj x y).card : ℝ) * h x ^ 2 := by
      rw [hN, sum_filter, ← sum_add_distrib, hsplit]
      refine le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (sum_le_sum fun x hx => ?_)
      split_ifs with ha
      · have h1 : (T.filter fun y => (Q n).Adj x y).card + 1 ≤ (U.filter fun y => (Q n).Adj x y).card := by
          have h2 : insert v (T.filter fun y => (Q n).Adj x y) ⊆ U.filter fun y => (Q n).Adj x y := by
            refine insert_subset (mem_filter.2 ⟨hv, ha.symm⟩) (filter_subset_filter _ hTU)
          have h3 : v ∉ T.filter fun y => (Q n).Adj x y := fun hm =>
            (mem_erase.1 (mem_filter.1 hm).1).1 rfl
          have := card_le_card h2
          rwa [card_insert_of_notMem h3] at this
        have h4 : ((T.filter fun y => (Q n).Adj x y).card : ℝ) + 1 ≤
            ((U.filter fun y => (Q n).Adj x y).card : ℝ) := by exact_mod_cast h1
        have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (h x))
        linarith
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset_filter _ hTU))
          (sq_nonneg _)
    rw [hlhs, hsplit (fun x => h x ^ 2)]
    have h5 := mul_le_mul_of_nonneg_left hdeg (inv_nonneg.2 hl.le)
    rw [mul_add] at h5
    rw [mul_add]
    linarith

open Classical in
/-- `‖W_{S,T}‖ ≤ 4 √(d/n)` with `d = 1 + C log₂ n`. -/
lemma cube_localNorm (hn : 1 ≤ n) (C : ℕ) (S T : Finset (V n)) (hS : (S.card : ℝ) ≤ (n : ℝ) ^ C)
    (hT : (T.card : ℝ) ≤ (n : ℝ) ^ C) :
    LocalNormLE (cubeW n) S T (4 * Real.sqrt ((1 + C * Real.logb 2 n) / n)) := by
  intro f g
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set d : ℝ := 1 + C * Real.logb 2 n with hd
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two hn1
  have hd1 : 1 ≤ d := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hlog)
  have hd0 : 0 < d := by linarith
  set U := S ∪ T with hU
  have hcard : (U.card : ℝ) ≤ 2 * (n : ℝ) ^ C := by
    have h1 : (U.card : ℝ) ≤ S.card + T.card := by exact_mod_cast card_union_le S T
    linarith
  have hdeg : ∀ R ⊆ U, R.Nonempty → ∃ v ∈ R, ((R.filter fun y => (Q n).Adj v y).card : ℝ) ≤ d := by
    intro R hR hne
    obtain ⟨v, hv, h⟩ := exists_low_degree R hne
    refine ⟨v, hv, h.trans ?_⟩
    have h1 : (0 : ℝ) < R.card := by exact_mod_cast hne.card_pos
    have h2 : (R.card : ℝ) ≤ 2 * (n : ℝ) ^ C := le_trans (by exact_mod_cast card_le_card hR) hcard
    refine (Real.logb_le_logb_of_le one_lt_two h1 h2).trans_eq ?_
    rw [Real.logb_mul two_ne_zero (pow_ne_zero _ hn0.ne'), Real.logb_self_eq_one one_lt_two, Real.logb_pow]
  set A := ∑ x ∈ S, f x ^ 2 with hA
  set Bs := ∑ y ∈ T, g y ^ 2 with hB
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ Bs := sum_nonneg fun _ _ => sq_nonneg _
  have hsq0 : 0 ≤ Real.sqrt (d / n) := Real.sqrt_nonneg _
  have hb2 : (4 * Real.sqrt (d / n)) ^ 2 = 16 * (d / n) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hd0.le hn0.le)]; norm_num
  -- the normalized case
  have key : ∀ a b : V n → ℝ, ∑ x ∈ S, a x ^ 2 ≤ 1 → ∑ y ∈ T, b y ^ 2 ≤ 1 →
      |∑ x ∈ S, ∑ y ∈ T, cubeW n x y * a x * b y| ≤ 4 * Real.sqrt (d / n) := by
    intro a b ha hb
    set h : V n → ℝ := fun v => Real.sqrt ((if v ∈ S then a v ^ 2 else 0) + if v ∈ T then b v ^ 2 else 0)
      with hh
    have hh0 : ∀ v, 0 ≤ h v := fun v => Real.sqrt_nonneg _
    have hin : ∀ v, 0 ≤ ((if v ∈ S then a v ^ 2 else 0) + if v ∈ T then b v ^ 2 else 0) := fun v =>
      add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    have hha : ∀ x ∈ S, |a x| ≤ h x := fun x hx => by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [if_pos hx]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    have hhb : ∀ y ∈ T, |b y| ≤ h y := fun y hy => by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [if_pos hy]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    have hsum : ∑ v ∈ U, h v ^ 2 ≤ 2 := by
      have h1 : ∀ v, h v ^ 2 = (if v ∈ S then a v ^ 2 else 0) + if v ∈ T then b v ^ 2 else 0 := fun v =>
        Real.sq_sqrt (hin v)
      simp only [h1, sum_add_distrib, sum_ite_mem]
      rw [inter_eq_right.2 (by rw [hU]; exact subset_union_left),
        inter_eq_right.2 (by rw [hU]; exact subset_union_right)]
      linarith
    set l : ℝ := Real.sqrt (n / d) with hl
    have hl0 : 0 < l := Real.sqrt_pos.2 (div_pos hn0 hd0)
    have hform := adj_form_le U h hl0 hdeg hd0.le
    have hdegn : ∑ x ∈ U, ((U.filter fun y => (Q n).Adj x y).card : ℝ) * h x ^ 2 ≤
        n * ∑ x ∈ U, h x ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : (U.filter fun y => (Q n).Adj x y) ⊆ univ.image fun j : Fin n => fl j x := by
        intro y hy
        obtain ⟨j, hj⟩ := adj_iff_flip.1 (mem_filter.1 hy).2
        exact mem_image.2 ⟨j, mem_univ _, hj.symm⟩
      have h2 := (card_le_card h1).trans card_image_le
      rw [card_univ, Fintype.card_fin] at h2
      exact_mod_cast h2
    have hlnd : l * d = Real.sqrt (d * n) ∧ l⁻¹ * n = Real.sqrt (d * n) := by
      have h1 : l = Real.sqrt n / Real.sqrt d := by rw [hl, Real.sqrt_div hn0.le]
      have h2 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
      have h3 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
      have h4 := Real.mul_self_sqrt hd0.le
      have h5 := Real.mul_self_sqrt hn0.le
      rw [Real.sqrt_mul hd0.le, h1]
      constructor
      · rw [div_mul_eq_mul_div, div_eq_iff h2]; linear_combination -Real.sqrt n * h4
      · rw [inv_div, div_mul_eq_mul_div, div_eq_iff h3]; linear_combination -Real.sqrt d * h5
    have hQ : ∑ x ∈ U, ∑ y ∈ U, (if (Q n).Adj x y then h x * h y else 0) ≤ 4 * Real.sqrt (d * n) := by
      refine hform.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hdegn (inv_nonneg.2 hl0.le)
      rw [← mul_assoc, hlnd.2] at h1
      rw [hlnd.1]
      have h2 := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg (d * n))
      linarith
    have hb1 : |∑ x ∈ S, ∑ y ∈ T, cubeW n x y * a x * b y| ≤
        (n : ℝ)⁻¹ * ∑ x ∈ U, ∑ y ∈ U, (if (Q n).Adj x y then h x * h y else 0) := by
      have h1 : ∀ x ∈ S, ∀ y ∈ T, |cubeW n x y * a x * b y| ≤
          (n : ℝ)⁻¹ * (if (Q n).Adj x y then h x * h y else 0) := by
        intro x hx y hy
        rw [abs_mul, abs_mul, abs_of_nonneg (cubeW_nonneg x y)]
        unfold cubeW
        split_ifs with h2
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hha x hx) (hhb y hy) (abs_nonneg _) (hh0 _))
            (inv_nonneg.2 hn0.le)
        · simp
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      have h3 : ∀ x y : V n, 0 ≤ (n : ℝ)⁻¹ * (if (Q n).Adj x y then h x * h y else 0) := fun x y =>
        mul_nonneg (inv_nonneg.2 hn0.le) (by split_ifs; exacts [mul_nonneg (hh0 _) (hh0 _), le_rfl])
      refine (sum_le_sum fun x hx => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (by rw [hU]; exact subset_union_left) fun x _ _ => ?_)
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [mul_sum]
        exact (sum_le_sum fun y hy => h1 x hx y hy).trans
          (sum_le_sum_of_subset_of_nonneg (by rw [hU]; exact subset_union_right) fun y _ _ => h3 x y)
      · rw [mul_sum]; exact sum_nonneg fun y _ => h3 x y
    refine hb1.trans ((mul_le_mul_of_nonneg_left hQ (inv_nonneg.2 hn0.le)).trans_eq ?_)
    have h4 : Real.sqrt (d * n) = Real.sqrt (d / n) * n := by
      have e : d * n = d / n * n ^ 2 := by field_simp
      rw [e, Real.sqrt_mul (div_nonneg hd0.le hn0.le), Real.sqrt_sq hn0.le]
    rw [h4]
    field_simp
  rw [hb2]
  -- reduction to the normalized case
  rcases hA0.eq_or_lt with hA1 | hApos
  · have hf : ∀ x ∈ S, f x = 0 := fun x hx => by
      have := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (f x)).1 (hA.symm.trans hA1.symm) x hx
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [sum_eq_zero fun x hx => sum_eq_zero fun y _ => by rw [hf x hx, mul_zero, zero_mul], ← hA1]
    simp
  rcases hB0.eq_or_lt with hB1 | hBpos
  · have hg : ∀ y ∈ T, g y = 0 := fun y hy => by
      have := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (g y)).1 (hB.symm.trans hB1.symm) y hy
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [sum_eq_zero fun x _ => sum_eq_zero fun y hy => by rw [hg y hy, mul_zero], ← hB1]
    simp
  set sa := Real.sqrt A with hsa
  set sb := Real.sqrt Bs with hsb
  have hsa0 : 0 < sa := Real.sqrt_pos.2 hApos
  have hsb0 : 0 < sb := Real.sqrt_pos.2 hBpos
  have hk := key (fun x => f x / sa) (fun y => g y / sb)
    (by simp only [div_pow, ← sum_div]; rw [← hA, hsa, Real.sq_sqrt hA0, div_self hApos.ne'])
    (by simp only [div_pow, ← sum_div]; rw [← hB, hsb, Real.sq_sqrt hB0, div_self hBpos.ne'])
  have e : ∑ x ∈ S, ∑ y ∈ T, cubeW n x y * (f x / sa) * (g y / sb) =
      (∑ x ∈ S, ∑ y ∈ T, cubeW n x y * f x * g y) / (sa * sb) := by
    simp only [sum_div]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e, abs_div, abs_of_pos (mul_pos hsa0 hsb0), div_le_iff₀ (mul_pos hsa0 hsb0)] at hk
  have h5 := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs, mul_pow _ (sa * sb), hb2, mul_pow, hsa, hsb, Real.sq_sqrt hA0, Real.sq_sqrt hB0] at h5
  exact h5.trans_eq (by ring)

/-! ## The threshold function -/

lemma eventually_small (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4 * Real.sqrt ((1 + C * Real.logb 2 n) / n) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set K : ℝ := 16 * (1 + C / Real.log 2) with hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK0 : 0 < K := by positivity
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def (inv_pos.2 hK0)
  have h2 := tendsto_natCast_atTop_atTop.eventually h1
  filter_upwards [h2, eventually_ge_atTop 3] with n hn h3
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    exact Real.exp_one_lt_three.le.trans hn3
  have hrp : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn0.le _
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hrp, inv_mul_eq_div, le_div_iff₀ hK0] at hn
  have h4 : 16 * (1 + C * Real.logb 2 n) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    refine le_trans ?_ hn
    have e : Real.log n * K = 16 * (Real.log n + C * Real.logb 2 n) := by
      rw [hK, Real.logb]; ring
    rw [e]
    linarith
  have hR : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hn0.le _
  have hR2 : ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) / n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    have h5 := Real.rpow_sub hn0 (1 / 2) 1
    rw [Real.rpow_one] at h5
    rw [← h5]
    norm_num
  have hlogb : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by linarith)
  have h6 : 0 ≤ (1 + C * Real.logb 2 n) / n := by positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero hR ?_
  rw [mul_pow, Real.sq_sqrt h6, hR2, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) hn0.le

/-- The threshold function: beyond `cubeNN C`, the local norm on sets of size `n^C` is at most `n^{-1/4}`. -/
noncomputable def cubeNN (C : ℕ) : ℕ := Classical.choose (eventually_atTop.1 (eventually_small C))

/-- **Non-vacuity.** For every `n ≥ 2` the walk of the hypercube `Q_n` is admissible at rank `n`. -/
theorem cube_admissible (hn : 2 ≤ n) : Admissible (1 / 4) 1 1 cubeNN n (cubeW n) 2 cubeCls := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  refine
    { bisto := ⟨cubeW_nonneg, cube_row hn1, fun y => ?_⟩, diag := fun x => ?_, size := ?_,
      r_pos := by norm_num, r_le := ?_, card_eq := cube_card_eq hn1, step := fun x y h => ?_,
      gap := cube_gap hn1, floor := fun x y h => ?_, localNorm := fun C hC S T hS hT f g => ?_ }
  · simp only [fun x => cubeW_symm x y]
    exact cube_row hn1 y
  · exact if_neg (SimpleGraph.irrefl _)
  · have h1 : Fintype.card (V n) = 2 ^ n := by simp [V]
    rw [h1, Real.rpow_one]
    push_cast
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos two_pos; linarith
    calc (n : ℝ) * Real.log 2 ≤ n * 1 := mul_le_mul_of_nonneg_left h2 hn0.le
      _ = n := mul_one _
  · rw [Real.rpow_one]; exact_mod_cast hn
  · have ha : (Q n).Adj x y := by
      by_contra hc
      exact h (if_neg hc)
    obtain ⟨j, rfl⟩ := adj_iff_flip.1 ha
    exact cubeCls_fl j x
  · have ha : (Q n).Adj x y := by
      by_contra hc
      exact h (if_neg hc)
    rw [Real.rpow_neg_one]
    exact (if_pos ha).ge
  · have h1 := cube_localNorm hn1 C S T hS hT f g
    have h2 := Classical.choose_spec (eventually_atTop.1 (eventually_small C)) n hC
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h2 2)
      (sum_nonneg fun _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Consequence of the theorem on the example: for large `n` there is a law on the Hamiltonian cycles of
`Q_n` (as oriented circuits) using every oriented edge with probability exactly `1/n`. -/
theorem cube_consequence (h : MarginalsTheorem) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ ν : Equiv.Perm (V n) → ℝ, CircuitLaw (cubeW n) ν ∧ ∀ x y, marg ν x y = cubeW n x y := by
  obtain ⟨n₀, h⟩ := h (1 / 4) 1 1 (by norm_num) (by norm_num) le_rfl le_rfl cubeNN
  exact ⟨max n₀ 2, fun n hn => h n ((le_max_left _ _).trans hn) (V n) (cubeW n) 2 cubeCls
    (cube_admissible ((le_max_right _ _).trans hn))⟩

end Realization.Cube
