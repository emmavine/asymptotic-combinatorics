module

public import ArcMarginals.Realization.Slicing.Final

@[expose] public section

/-!
# Correcting the degrees by transport with two colours
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Filter Topology

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Degree towards active places not of colour `i`. -/
noncomputable def bdeg (W : α → β → ℝ) (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (i : Bool) (u : α ⊕ β) : ℝ :=
  ∑ v, if col v ≠ i then placeWalk W u v * ξ v else 0

/-- Degree defect carried by colour `i`. -/
noncomputable def defect (W : α → β → ℝ) (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (p : ℝ) (i : Bool)
    (u : α ⊕ β) : ℝ :=
  ∑ v, if col v = i then placeWalk W u v * (1 - ξ v / p) else 0

/-- The transport arcs for colour `i`. -/
noncomputable def arc (W : α → β → ℝ) (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (i : Bool)
    (u v : α ⊕ β) : ℝ :=
  if col v ≠ i then placeWalk W u v * ξ v / bdeg W ξ col i u else 0

/-- `σ`: `1` on rows, `-1` on columns. -/
def side : α ⊕ β → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- `e^i T^j`. -/
noncomputable def moved (W : α → β → ℝ) (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (p : ℝ) (i : Bool) :
    ℕ → α ⊕ β → ℝ
  | 0 => fun u => side u * ξ u * defect W ξ col p i u
  | j + 1 => fun v => ∑ u, moved W ξ col p i j u * arc W ξ col i u v

/-- The degree tests of one copy, for one colouring `col` and `J` transport steps. -/
def TransportTests (W : α → β → ℝ) (ξ : α ⊕ β → ℝ) (col : α ⊕ β → Bool) (a B D p K : ℝ)
    (J n : ℕ) : Prop :=
  (∀ (i : Bool) u, ξ u = 1 → p / 4 ≤ bdeg W ξ col i u) ∧
  (∀ (i : Bool) u, ξ u = 1 → |defect W ξ col p i u| ≤ K * (n : ℝ) ^ (-a / 4)) ∧
  (∀ (i : Bool) v, |moved W ξ col p i J v| ≤ (n : ℝ) ^ (-(B + 2 * D + 3)))

/-- **Transport.** The tests give the approximately balancing correction of the certificate. -/
theorem balancing_of_tests {W : α → β → ℝ} (hW : Bistochastic₂ W) (I : Finset α) (J' : Finset β)
    (col : α ⊕ β → Bool) {a B D p K : ℝ} {J n : ℕ} (hp : 0 < p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hn : 2 ≤ n)
    (h : TransportTests W (ind I J') col a B D p K J n) :
    ∃ F : α → β → ℝ, (∀ x y, F x y ≠ 0 → x ∈ I ∧ y ∈ J') ∧
      (∀ x y, |F x y| ≤ 4 * J * (4 / p) ^ (J + 1) * K * (n : ℝ) ^ (-a / 4) * (W x y / p)) ∧
      (∀ x ∈ I, |∑ y ∈ J', (W x y / p + F x y) - 1| ≤ (n : ℝ) ^ (-(B + 2 * D + 2))) ∧
      (∀ y ∈ J', |∑ x ∈ I, (W x y / p + F x y) - 1| ≤ (n : ℝ) ^ (-(B + 2 * D + 2))) := by
  obtain ⟨hb, he, hfin⟩ := h
  set ξ := ind I J' with hξdef
  set c : ℝ := 4 / p with hc
  have hc0 : 0 < c := by positivity
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ hp]; linarith
  set t : ℝ := K * (n : ℝ) ^ (-a / 4) with ht
  have ht0 : 0 ≤ t := mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hξ : ∀ u, ξ u = 0 ∨ ξ u = 1 := by
    rintro (x | y) <;> simp only [hξdef, ind, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
  have hξ0 : ∀ u, 0 ≤ ξ u := fun u => by rcases hξ u with h | h <;> rw [h]; norm_num
  have hPs : ∀ u v, placeWalk W u v = placeWalk W v u := fun u v => by
    unfold placeWalk; rw [Sym2.eq_swap]
  have hP0 : ∀ u v, 0 ≤ placeWalk W u v := fun u v => by
    cases u <;> cases v <;> simp [placeWalk, hW.nonneg]
  have hP1 : ∀ u, ∑ v, placeWalk W u v = 1 := by
    rintro (x | y)
    · simp only [placeWalk, Fintype.sum_sum_type, symW_ll, symW_lr, sum_const_zero, zero_add]
      exact hW.row x
    · simp only [placeWalk, Fintype.sum_sum_type, symW_rr, symW_rl, sum_const_zero, add_zero]
      exact hW.col y
  -- the arcs
  have harc0 : ∀ i u v, ξ u = 1 → 0 ≤ arc W ξ col i u v := by
    intro i u v hu
    unfold arc
    split_ifs
    · exact div_nonneg (mul_nonneg (hP0 _ _) (hξ0 _)) (le_trans (by positivity) (hb i u hu))
    · exact le_rfl
  have harcle : ∀ i u v, ξ u = 1 → arc W ξ col i u v ≤ c * (placeWalk W u v * ξ v) := by
    intro i u v hu
    have h0 : 0 ≤ placeWalk W u v * ξ v := mul_nonneg (hP0 _ _) (hξ0 _)
    unfold arc
    split_ifs
    · have hbp : 0 < bdeg W ξ col i u := lt_of_lt_of_le (by positivity) (hb i u hu)
      rw [div_le_iff₀ hbp]
      have h1 := mul_le_mul_of_nonneg_left (hb i u hu) (mul_nonneg hc0.le h0)
      have e : c * (placeWalk W u v * ξ v) * (p / 4) = placeWalk W u v * ξ v := by
        rw [hc]; field_simp
      linarith
    · exact mul_nonneg hc0.le h0
  have harcrow : ∀ i u, ξ u = 1 → ∑ v, arc W ξ col i u v = 1 := by
    intro i u hu
    have hbp : 0 < bdeg W ξ col i u := lt_of_lt_of_le (by positivity) (hb i u hu)
    have : ∑ v, arc W ξ col i u v = bdeg W ξ col i u / bdeg W ξ col i u := by
      conv_rhs => arg 1; unfold bdeg
      rw [sum_div]
      refine sum_congr rfl fun v _ => ?_
      unfold arc
      split_ifs <;> simp
    rw [this, div_self hbp.ne']
  have harcξ : ∀ i u v, arc W ξ col i u v ≠ 0 → ξ v = 1 := by
    intro i u v hne
    rcases hξ v with h | h
    · exact absurd (by unfold arc; rw [h, mul_zero, zero_div, ite_self]) hne
    · exact h
  have harcP : ∀ i u v, placeWalk W u v = 0 → arc W ξ col i u v = 0 := by
    intro i u v h
    unfold arc
    rw [h, zero_mul, zero_div, ite_self]
  -- the moved defects
  have hsupp : ∀ i j u, ξ u ≠ 1 → moved W ξ col p i j u = 0 := by
    intro i j u hu
    cases j with
    | zero => simp only [moved, (hξ u).resolve_right hu, mul_zero, zero_mul]
    | succ j =>
      refine sum_eq_zero fun w _ => ?_
      have : arc W ξ col i w u = 0 := by
        by_contra h; exact hu (harcξ i w u h)
      rw [this, mul_zero]
  have hbound : ∀ i j u, |moved W ξ col p i j u| ≤ c ^ j * t := by
    intro i j
    induction j with
    | zero =>
      intro u
      rw [pow_zero, one_mul]
      simp only [moved]
      rcases hξ u with h | h
      · rw [h, mul_zero, zero_mul, abs_zero]; exact ht0
      · have hs : |side u| = 1 := by cases u <;> simp [side]
        rw [h, mul_one, abs_mul, hs, one_mul]; exact he i u h
    | succ j ih =>
      intro v
      have h1 : |moved W ξ col p i (j + 1) v| ≤ ∑ u, c ^ j * t * (c * placeWalk W u v) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
        rcases eq_or_ne (ξ u) 1 with hu | hu
        · rw [abs_mul, abs_of_nonneg (harc0 i u v hu)]
          refine mul_le_mul (ih u) ((harcle i u v hu).trans ?_) (harc0 i u v hu)
            (mul_nonneg (pow_nonneg hc0.le _) ht0)
          refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hP0 _ _) ?_) hc0.le
          rcases hξ v with h | h <;> rw [h]; norm_num
        · rw [hsupp i j u hu, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg (pow_nonneg hc0.le _) ht0) (mul_nonneg hc0.le (hP0 _ _))
      refine h1.trans (le_of_eq ?_)
      have e : ∑ u, placeWalk W u v = 1 := by
        simp only [fun u => hPs u v]; exact hP1 v
      rw [← mul_sum, ← mul_sum, e, pow_succ]; ring
  -- the flux
  set f : Bool → α ⊕ β → α ⊕ β → ℝ :=
    fun i u v => ∑ j ∈ range J, moved W ξ col p i j u * arc W ξ col i u v with hf
  have hfξ : ∀ i u v, f i u v ≠ 0 → ξ u = 1 ∧ ξ v = 1 := by
    intro i u v hne
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hne
    refine ⟨?_, harcξ i u v (right_ne_zero_of_mul hj)⟩
    by_contra h
    exact left_ne_zero_of_mul hj (hsupp i j u h)
  have hfP : ∀ i u v, placeWalk W u v = 0 → f i u v = 0 := fun i u v h =>
    sum_eq_zero fun j _ => by rw [harcP i u v h, mul_zero]
  have hfb : ∀ i u v, |f i u v| ≤ J * (c ^ J * t) * (c * placeWalk W u v) := by
    intro i u v
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ range J, |moved W ξ col p i j u * arc W ξ col i u v| ≤
        c ^ J * t * (c * placeWalk W u v) := by
      intro j hj
      rcases eq_or_ne (ξ u) 1 with hu | hu
      · rw [abs_mul, abs_of_nonneg (harc0 i u v hu)]
        refine mul_le_mul ((hbound i j u).trans ?_) ((harcle i u v hu).trans ?_) (harc0 i u v hu)
          (mul_nonneg (pow_nonneg hc0.le _) ht0)
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (mem_range.1 hj).le) ht0
        · refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hP0 _ _) ?_) hc0.le
          rcases hξ v with h | h <;> rw [h]; norm_num
      · rw [hsupp i j u hu, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg hc0.le _) ht0) (mul_nonneg hc0.le (hP0 _ _))
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- divergence
  have hdiv : ∀ i u, ∑ v, (f i u v - f i v u) = moved W ξ col p i 0 u - moved W ξ col p i J u := by
    intro i u
    have hout : ∑ v, f i u v = ∑ j ∈ range J, moved W ξ col p i j u := by
      simp only [hf]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rcases eq_or_ne (ξ u) 1 with hu | hu
      · rw [← mul_sum, harcrow i u hu, mul_one]
      · rw [hsupp i j u hu]; simp
    have hin : ∑ v, f i v u = ∑ j ∈ range J, moved W ξ col p i (j + 1) u := by
      simp only [hf]
      rw [sum_comm]
      rfl
    rw [sum_sub_distrib, hout, hin, ← sum_sub_distrib]
    exact sum_range_sub' (fun j => moved W ξ col p i j u) J
  set F : α → β → ℝ := fun x y => ∑ i : Bool, (f i (Sum.inl x) (Sum.inr y) - f i (Sum.inr y) (Sum.inl x))
    with hF
  have hIξ : ∀ x, ξ (Sum.inl x) = 1 ↔ x ∈ I := fun x => by simp [hξdef, ind]
  have hJξ : ∀ y, ξ (Sum.inr y) = 1 ↔ y ∈ J' := fun y => by simp [hξdef, ind]
  have hFsupp : ∀ x y, F x y ≠ 0 → x ∈ I ∧ y ∈ J' := by
    intro x y hne
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hne
    by_cases h1 : f i (Sum.inl x) (Sum.inr y) = 0
    · have h2 : f i (Sum.inr y) (Sum.inl x) ≠ 0 := fun h2 => hi (by rw [h1, h2, sub_zero])
      have := hfξ i _ _ h2
      exact ⟨(hIξ x).1 this.2, (hJξ y).1 this.1⟩
    · have := hfξ i _ _ h1
      exact ⟨(hIξ x).1 this.1, (hJξ y).1 this.2⟩
  -- the defect splits over the two colours
  have hsplit : ∀ u, ξ u = 1 → ∑ i : Bool, moved W ξ col p i 0 u =
      side u * (1 - (∑ v, placeWalk W u v * ξ v) / p) := by
    intro u hu
    have : ∑ i : Bool, defect W ξ col p i u = 1 - (∑ v, placeWalk W u v * ξ v) / p := by
      unfold defect
      rw [sum_comm]
      have inner : ∀ v, (∑ i : Bool, if col v = i then placeWalk W u v * (1 - ξ v / p) else 0) =
          placeWalk W u v - placeWalk W u v * ξ v / p := fun v => by
        rw [sum_ite_eq univ (col v) (fun _ => placeWalk W u v * (1 - ξ v / p)), if_pos (mem_univ _)]
        ring
      rw [sum_congr rfl fun v _ => inner v, sum_sub_distrib, hP1, sum_div]
    simp only [moved, hu, mul_one, ← mul_sum, this]
  have hres : ∀ u, |∑ i : Bool, moved W ξ col p i J u| ≤ (n : ℝ) ^ (-(B + 2 * D + 2)) := by
    intro u
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_bool]
    have h1 : (n : ℝ) ^ (-(B + 2 * D + 2)) = (n : ℝ) ^ (-(B + 2 * D + 3)) * n := by
      conv_rhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn0.le (-(B + 2 * D + 3)))
    have h4 := hfin true u
    have h5 := hfin false u
    linarith
  refine ⟨F, hFsupp, fun x y => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · have h1 : |F x y| ≤ ∑ i : Bool, 2 * (J * (c ^ J * t) * (c * W x y)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sub _ _).trans ?_
      have a1 := hfb i (Sum.inl x) (Sum.inr y)
      have a2 := hfb i (Sum.inr y) (Sum.inl x)
      have e1 : placeWalk W (Sum.inl x) (Sum.inr y) = W x y := rfl
      have e2 : placeWalk W (Sum.inr y) (Sum.inl x) = W x y := rfl
      rw [e1] at a1
      rw [e2] at a2
      linarith
    refine h1.trans ?_
    rw [Fintype.sum_bool]
    have h2 : W x y ≤ W x y / p := by
      rw [le_div_iff₀ hp]; exact mul_le_of_le_one_right (hW.nonneg x y) hp1
    have h3 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 4 * J * c ^ (J + 1) * t by positivity)
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · rw [pow_succ]; ring
    · rw [ht]; ring
  · have hu : ξ (Sum.inl x) = 1 := (hIξ x).2 hx
    have hsum : ∑ y ∈ J', F x y = ∑ y, F x y :=
      sum_subset (subset_univ _) fun y _ hy => by
        by_contra h; exact hy (hFsupp x y h).2
    have hdivF : ∑ y, F x y = ∑ i : Bool, (moved W ξ col p i 0 (Sum.inl x) -
        moved W ξ col p i J (Sum.inl x)) := by
      simp only [hF]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← hdiv i (Sum.inl x), Fintype.sum_sum_type]
      have h0 : ∑ x', (f i (Sum.inl x) (Sum.inl x') - f i (Sum.inl x') (Sum.inl x)) = 0 :=
        sum_eq_zero fun x' _ => by
          rw [hfP i (Sum.inl x) (Sum.inl x') rfl, hfP i (Sum.inl x') (Sum.inl x) rfl, sub_zero]
      rw [h0, zero_add]
    have hdeg : ∑ v, placeWalk W (Sum.inl x) v * ξ v = ∑ y ∈ J', W x y := by
      rw [Fintype.sum_sum_type]
      have h0 : ∑ x', placeWalk W (Sum.inl x) (Sum.inl x') * ξ (Sum.inl x') = 0 :=
        sum_eq_zero fun x' _ => by
          rw [show placeWalk W (Sum.inl x) (Sum.inl x') = 0 from rfl, zero_mul]
      rw [h0, zero_add]
      simp only [hξdef, ind, Sum.elim_inr, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      rfl
    have e : ∑ y ∈ J', (W x y / p + F x y) - 1 = -(∑ i : Bool, moved W ξ col p i J (Sum.inl x)) := by
      rw [sum_add_distrib, hsum, hdivF, sum_sub_distrib, hsplit _ hu, hdeg,
        show side (Sum.inl x : α ⊕ β) = 1 from rfl, one_mul, ← sum_div]
      ring
    rw [e, abs_neg]; exact hres _
  · have hu : ξ (Sum.inr y) = 1 := (hJξ y).2 hy
    have hsum : ∑ x ∈ I, F x y = ∑ x, F x y :=
      sum_subset (subset_univ _) fun x _ hx => by
        by_contra h; exact hx (hFsupp x y h).1
    have hdivF : ∑ x, F x y = - ∑ i : Bool, (moved W ξ col p i 0 (Sum.inr y) -
        moved W ξ col p i J (Sum.inr y)) := by
      simp only [hF]
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← hdiv i (Sum.inr y), Fintype.sum_sum_type]
      have h0 : ∑ y', (f i (Sum.inr y) (Sum.inr y') - f i (Sum.inr y') (Sum.inr y)) = 0 :=
        sum_eq_zero fun y' _ => by
          rw [hfP i (Sum.inr y) (Sum.inr y') rfl, hfP i (Sum.inr y') (Sum.inr y) rfl, sub_zero]
      rw [h0, add_zero, ← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by ring
    have hdeg : ∑ v, placeWalk W (Sum.inr y) v * ξ v = ∑ x ∈ I, W x y := by
      rw [Fintype.sum_sum_type]
      have h0 : ∑ y', placeWalk W (Sum.inr y) (Sum.inr y') * ξ (Sum.inr y') = 0 :=
        sum_eq_zero fun y' _ => by
          rw [show placeWalk W (Sum.inr y) (Sum.inr y') = 0 from rfl, zero_mul]
      rw [h0, add_zero]
      simp only [hξdef, ind, Sum.elim_inl, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      rfl
    have e : ∑ x ∈ I, (W x y / p + F x y) - 1 = ∑ i : Bool, moved W ξ col p i J (Sum.inr y) := by
      rw [sum_add_distrib, hsum, hdivF, sum_sub_distrib, hsplit _ hu, hdeg,
        show side (Sum.inr y : α ⊕ β) = -1 from rfl, ← sum_div]
      ring
    rw [e]; exact hres _

/-! ## The final reduction -/

/-- The tests on one copy. -/
def CopyTests (W : α → β → ℝ) (I : Finset α) (J' : Finset β) (a B D p K : ℝ) (J n : ℕ) : Prop :=
  (∀ u, ind I J' u = 1 → p / 2 ≤ ∑ v, placeWalk W u v * ind I J' v) ∧
  (∀ g ∈ slowSpace (placeWalk W) (p / 4),
    p ^ 2 / 2 * Qf (placeWalk W) 1 g ≤ Qf (placeWalk W) (ind I J') g ∧
    ∑ u, Rf (placeWalk W) (ind I J') p g u ^ 2 ≤ p ^ 3 / 32 * Qf (placeWalk W) 1 g) ∧
  ∃ col : α ⊕ β → Bool, TransportTests W (ind I J') col a B D p K J n

/-- The existence of a law passing the tests. -/
def SlicingTests : Prop :=
  ∀ (a B D C cd p : ℝ) (k : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < p → p ≤ 1 →
  ∀ nn : ℕ → ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ J : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ nv : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (W : α → β → ℝ)
      (P : ArcMarginals.FinProd) (grp : α ⊕ β → P.ι) (act : P.Outcome → Fin k → α ⊕ β → Bool),
      Bistochastic₂ W → Dispersed a D cd nn n W → HasBlockGap W univ univ ((n : ℝ) ^ (-B) / 2) →
      Real.log (Fintype.card α) ≤ (n : ℝ) ^ D →
      (∀ g, ((univ.filter fun z => grp z = g).card : ℝ) ≤ (Real.log n) ^ C) →
      (∀ x y, W x y ≠ 0 → grp (Sum.inl x) ≠ grp (Sum.inr y)) →
      (∀ ω ω' j z, ω (grp z) = ω' (grp z) → act ω j z = act ω' j z) →
      (∀ j z, P.prob (fun ω => act ω j z = true) = p) →
      (∀ ω j, (activeSet act ω j Sum.inl).card = (activeSet act ω j Sum.inr).card) →
      ∃ q : P.Outcome → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
        (∀ ω, q ω ≠ 0 → ∀ j : Fin k,
          CopyTests W (activeSet act ω j Sum.inl) (activeSet act ω j Sum.inr) a B D p K J n) ∧
        (∀ ω, q ω ≤ Real.exp (ε n * (k * (Fintype.card α + Fintype.card β))) * P.weight ω) ∧
        (∀ e L : ℝ, nv e L ≤ n → ∀ (F : Finset P.ι) (E : P.Outcome → Prop), (F.card : ℝ) ≤ (n : ℝ) ^ e →
          (∀ ω ω', (∀ i ∈ F, ω i = ω' i) → (E ω ↔ E ω')) →
          |prob q E - P.prob E| ≤ (n : ℝ) ^ (-L))

theorem slicingEnergies_of_tests (h : SlicingTests) : SlicingEnergies := by
  intro a B D C cd p k ha ha1 hB hD hcd hp hp1 nn
  obtain ⟨K, hK, J, ε, hε, nv, n₀, h⟩ := h a B D C cd p k ha ha1 hB hD hcd hp hp1 nn
  refine ⟨4 * J * (4 / p) ^ (J + 1) * K, by positivity, ε, hε, nv, max n₀ 2, fun n hn => ?_⟩
  intro α β _ _ _ _ W P grp act hW hdisp hgap hsize hgrp hedge hdet hprob hbal
  obtain ⟨q, hq0, hq1, ht, hdens, htv⟩ :=
    h n (le_trans (le_max_left _ _) hn) α β W P grp act hW hdisp hgap hsize hgrp hedge hdet hprob hbal
  refine ⟨q, hq0, hq1, fun ω hω j => ?_, hdens, htv⟩
  obtain ⟨h1, h2, col, h3⟩ := ht ω hω j
  exact ⟨h1, h2, balancing_of_tests hW _ _ col hp hp1 hK (le_trans (le_max_right _ _) hn) h3⟩

/-- **`StepSlicing`**, from the existence of a law passing the tests. -/
theorem stepSlicing_of_tests (h : SlicingTests) : StepSlicing :=
  stepSlicing_of_energies (slicingEnergies_of_tests h)

end Realization.Slicing
