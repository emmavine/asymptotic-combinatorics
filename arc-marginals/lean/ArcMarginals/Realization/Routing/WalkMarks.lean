module

public import ArcMarginals.Realization.Routing.Corrected
public import ArcMarginals.Realization.CubeAdmissible
public import ArcMarginals.Realization.Network.Routed
public import ArcMarginals.Realization.Steps
public import ArcMarginals.Realization.Routing.Marks
public import ArcMarginals.Toolbox.Paths.MixCore

@[expose] public section

/-!
# Marks for the walk
-/

set_option linter.unusedSectionVars false

namespace Realization.Routing

open Finset Toolbox Realization.Network

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The points reached from `u` in exactly `j` steps are at most `m^j`, `m` a bound for the rows. -/
lemma card_fwd {P : ι → ι → ℝ} {m : ℕ} (hrow : ∀ x, (univ.filter fun y => P x y ≠ 0).card ≤ m) :
    ∀ (j : ℕ) (u : ι), (univ.filter fun y => iterP P j (ind {y}) u ≠ 0).card ≤ m ^ j
  | 0, u => by
    refine le_trans (card_le_card (t := {u}) fun y hy => ?_) (by simp)
    have h := (mem_filter.1 hy).2
    change ind {y} u ≠ 0 at h
    unfold ind at h
    split_ifs at h with c
    · exact mem_singleton.2 (mem_singleton.1 c).symm
    · exact absurd rfl h
  | j + 1, u => by
    have sub : (univ.filter fun y => iterP P (j + 1) (ind {y}) u ≠ 0) ⊆
        (univ.filter fun z => P u z ≠ 0).biUnion fun z => univ.filter fun y => iterP P j (ind {y}) z ≠ 0 := by
      intro y hy
      obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 hy).2
      exact mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hz⟩,
        mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul hz⟩⟩
    refine le_trans (card_le_card sub) (le_trans (card_biUnion_le_card_mul _ _ (m ^ j)
      fun z _ => card_fwd hrow j z) ?_)
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (hrow u)

/-- Points which are reached from a common point together with `x`. -/
noncomputable def near (P : ι → ι → ℝ) (J : ℕ) (x : ι) : Finset ι :=
  (univ.filter fun u => iterP P J (ind {x}) u ≠ 0).biUnion fun u =>
    univ.filter fun y => iterP P J (ind {y}) u ≠ 0

lemma mem_near {P : ι → ι → ℝ} {J : ℕ} {x y : ι} :
    y ∈ near P J x ↔ ∃ u, iterP P J (ind {x}) u ≠ 0 ∧ iterP P J (ind {y}) u ≠ 0 := by
  simp [near]

lemma self_near {P : ι → ι → ℝ} (col : ∀ y, ∑ x, P x y = 1) (J : ℕ) (x : ι) : x ∈ near P J x := by
  have h : ∑ u, iterP P J (ind {x}) u = 1 := by
    rw [sum_iter col]; simp [ind]
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  exact mem_near.2 ⟨u, hu, hu⟩

lemma card_near {P : ι → ι → ℝ} {m J : ℕ} (hcol : ∀ y, (univ.filter fun x => P x y ≠ 0).card ≤ m)
    (hrow : ∀ x, (univ.filter fun y => P x y ≠ 0).card ≤ m) (x : ι) : (near P J x).card ≤ m ^ J * m ^ J :=
  (card_biUnion_le_card_mul _ _ (m ^ J) fun u _ => card_fwd hrow J u).trans
    (Nat.mul_le_mul_right _ (card_back hcol x J))

/-- All points have total mass one after `j` steps. -/
lemma sum_ind_one {P : ι → ι → ℝ} (h : Stoch P) (j : ℕ) (v : ι) : ∑ x, iterP P j (ind {x}) v = 1 := by
  rw [← iter_ind univ j v]
  have e : ind (univ : Finset ι) = fun _ => (1 : ℝ) := funext fun x => if_pos (mem_univ x)
  rw [e]
  have : ∀ i u, iterP P i (fun _ => (1 : ℝ)) u = 1 := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro u
      change ∑ y, P u y * iterP P i (fun _ => (1 : ℝ)) y = 1
      simp only [ih, mul_one]
      exact h.row u
  exact this j v

/-- Entries of the powers of the transpose. -/
lemma iter_transpose (P : ι → ι → ℝ) (j : ℕ) (x y : ι) :
    iterP (fun x y => P y x) j (ind {y}) x = iterP P j (ind {x}) y := by
  have same : ∀ S : Finset ι, ind S = Toolbox.indS S := fun S => funext fun z => by
    unfold ind Toolbox.indS
    split_ifs <;> rfl
  rw [same, same]
  have h := Toolbox.Mix.powM_rev P j x y
  unfold Toolbox.powM at h
  convert h using 3

open Classical in
theorem walk_marks {P : ι → ι → ℝ} (hP : Stoch P) (col : ∀ y, ∑ x, P x y = 1) {m J t : ℕ} {χ η : ℝ}
    (hcol : ∀ y, (univ.filter fun x => P x y ≠ 0).card ≤ m)
    (hrow : ∀ x, (univ.filter fun y => P x y ≠ 0).card ≤ m)
    (χ0 : 0 ≤ χ) (χ1 : χ ≤ 1) (η0 : 0 < η)
    (entry : ∀ j, t ≤ 2 * j → j ≤ t → ∀ x y, iterP P j (ind {y}) x ≤ η)
    (hb : ((4 * (m ^ J * m ^ J) : ℕ) : ℝ) * χ ≤ 1 / 4)
    (small : (2 * (t + 1) * Fintype.card ι : ℝ) *
      (((4 * (m ^ J * m ^ J)) * (4 * (m ^ J * m ^ J)) + 2 : ℕ) *
        Real.exp (-(χ / (8 * (((4 * (m ^ J * m ^ J)) * (4 * (m ^ J * m ^ J)) + 1 : ℕ) : ℝ) * η)))) ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℝ) (A Z : Ω → Finset ι),
      (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
      (∀ x, Realization.prob q (fun ω => x ∈ A ω) ≤ 2 * χ) ∧
      (∀ x, Realization.prob q (fun ω => x ∈ Z ω) ≤ 2 * χ) ∧
      ∀ ω, q ω ≠ 0 → Disjoint (A ω) (Z ω) ∧
        (∀ j, t ≤ 2 * j → j ≤ t → ∀ v, χ / 4 ≤ iterP P j (ind (A ω)) v ∧ iterP P j (ind (A ω)) v ≤ 3 * χ ∧
          χ / 4 ≤ iterP (fun x y => P y x) j (ind (Z ω)) v ∧
          iterP (fun x y => P y x) j (ind (Z ω)) v ≤ 3 * χ) ∧
        (∀ u, ∀ a ∈ A ω, ∀ a' ∈ A ω, iterP P J (ind {a}) u ≠ 0 → iterP P J (ind {a'}) u ≠ 0 → a = a') ∧
        (∀ u, ∀ z ∈ Z ω, ∀ z' ∈ Z ω, iterP (fun x y => P y x) J (ind {z}) u ≠ 0 →
          iterP (fun x y => P y x) J (ind {z'}) u ≠ 0 → z = z') := by
  set T : ι → ι → ℝ := fun x y => P y x with hT
  have hTs : Stoch T := ⟨fun x y => hP.nonneg y x, col⟩
  have Tcol : ∀ y, ∑ x, T x y = 1 := hP.row
  set M : Bool → ι → ι → ℝ := fun e => if e then P else T with hM
  have Ms : ∀ e, Stoch (M e) := fun e => by cases e <;> assumption
  -- the neighbourhoods, for the two kinds of candidates
  set N : ι × Bool → Finset (ι × Bool) := fun p => (near P J p.1 ∪ near T J p.1) ×ˢ univ with hN
  have memN : ∀ p p' : ι × Bool, p' ∈ N p ↔ p'.1 ∈ near P J p.1 ∨ p'.1 ∈ near T J p.1 := fun p p' => by
    simp [hN]
  have self : ∀ p, p ∈ N p := fun p => (memN p p).2 (Or.inl (self_near col J p.1))
  have swap : ∀ (U : ι → ι → ℝ) (x y : ι), y ∈ near U J x → x ∈ near U J y := fun U x y h => by
    obtain ⟨u, h1, h2⟩ := mem_near.1 h
    exact mem_near.2 ⟨u, h2, h1⟩
  have sym : ∀ p p', p' ∈ N p → p ∈ N p' := fun p p' h =>
    (memN p' p).2 (((memN p p').1 h).imp (swap P _ _) (swap T _ _))
  have card : ∀ p, (N p).card ≤ 4 * (m ^ J * m ^ J) := fun p => by
    have h1 := card_near (J := J) hcol hrow p.1
    have h2 := card_near (P := T) (m := m) (J := J) hrow hcol p.1
    have h3 := card_union_le (near P J p.1) (near T J p.1)
    rw [hN]
    dsimp only
    rw [card_product, card_univ, Fintype.card_bool]
    omega
  -- the tests: one for each time of the window, each point, each kind
  set ρ := {r : Fin (t + 1) × ι × Bool // t ≤ 2 * r.1.val}
  set w : ρ → ι × Bool → ℝ := fun r p =>
    if p.2 = r.1.2.2 then iterP (M r.1.2.2) r.1.1.val (ind {p.1}) r.1.2.1 else 0 with hw
  have wsum : ∀ (r : ρ) (f : ι × Bool → ℝ), ∑ p, w r p * f p =
      ∑ x, iterP (M r.1.2.2) r.1.1.val (ind {x}) r.1.2.1 * f (x, r.1.2.2) := by
    intro r f
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [hw, ite_mul, zero_mul]
    rw [sum_ite_eq' univ r.1.2.2, if_pos (mem_univ _)]
  have wone : ∀ r : ρ, ∑ p, w r p = 1 := fun r => by
    have h := wsum r fun _ => 1
    simp only [mul_one] at h
    rw [h, sum_ind_one (Ms _)]
  have w0 : ∀ r p, 0 ≤ w r p := fun r p => by
    simp only [hw]
    split_ifs
    exacts [iter_nonneg (Ms _).nonneg (ind_nonneg _) _ _, le_rfl]
  have wη : ∀ r p, w r p ≤ η := by
    intro r p
    simp only [hw]
    split_ifs with h
    swap
    · exact η0.le
    have j1 : r.1.1.val ≤ t := Nat.lt_succ_iff.1 r.1.1.isLt
    cases he : r.1.2.2
    · have e : iterP T r.1.1.val (ind {p.1}) r.1.2.1 = iterP P r.1.1.val (ind {r.1.2.1}) p.1 :=
        iter_transpose P _ _ _
      change iterP T _ _ _ ≤ η
      rw [e]
      exact entry _ r.2 j1 _ _
    · exact entry _ r.2 j1 _ _
  have small' : ∑ r : ρ, ((4 * (m ^ J * m ^ J) * (4 * (m ^ J * m ^ J)) + 2 : ℕ) : ℝ) *
      Real.exp (-(χ * (∑ p, w r p) / (8 * ((4 * (m ^ J * m ^ J) * (4 * (m ^ J * m ^ J)) + 1 : ℕ) : ℝ) * η))) ≤
      1 / 2 := by
    simp only [wone, mul_one]
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) small
    have h := Fintype.card_subtype_le fun r : Fin (t + 1) × ι × Bool => t ≤ 2 * r.1.val
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    refine le_trans (Nat.cast_le.2 h) (le_of_eq ?_)
    push_cast; ring
  obtain ⟨q, q0, q1, qp, Q⟩ := marks_law (N := N) χ0 χ1 self sym card hb w (fun _ => η) (fun _ => η0)
    w0 wη small'
  set S : Bool → (ι × Bool → Bool) → Finset ι := fun e ω => univ.filter fun x => Kept N ω (x, e) with hS
  have qx : ∀ (e : Bool) x, Realization.prob q (fun ω => x ∈ S e ω) ≤ 2 * χ := by
    intro e x
    refine le_trans ?_ (qp (x, e))
    unfold Realization.prob
    refine sum_le_sum fun ω _ => ?_
    by_cases h : x ∈ S e ω
    · rw [if_pos h, if_pos ((mem_filter.1 h).2.1)]
    · rw [if_neg h]; split_ifs; exacts [q0 ω, le_rfl]
  refine ⟨_, inferInstance, q, S true, S false, q0, q1, qx true, qx false, fun ω hω => ?_⟩
  -- one kept candidate in a neighbourhood
  have alone : ∀ p p' : ι × Bool, Kept N ω p → Kept N ω p' → p' ∈ N p → p' = p := by
    intro p p' h h' mem
    by_contra ne
    have := h.2 p' mem ne
    rw [h'.1] at this
    exact Bool.noConfusion this
  have sepG : ∀ (e : Bool) (U : ι → ι → ℝ), U = P ∨ U = T → ∀ u, ∀ a ∈ S e ω, ∀ a' ∈ S e ω,
      iterP U J (ind {a}) u ≠ 0 → iterP U J (ind {a'}) u ≠ 0 → a = a' := by
    intro e U hU u a ha a' ha' h h'
    have mem : (a', e) ∈ N (a, e) := by
      refine (memN _ _).2 ?_
      rcases hU with rfl | rfl
      · exact Or.inl (mem_near.2 ⟨u, h, h'⟩)
      · exact Or.inr (mem_near.2 ⟨u, h, h'⟩)
    exact (congrArg Prod.fst (alone _ _ (mem_filter.1 ha).2 (mem_filter.1 ha').2 mem)).symm
  refine ⟨?_, fun j j2 jt v => ?_, sepG true P (Or.inl rfl), sepG false T (Or.inr rfl)⟩
  · rw [disjoint_left]
    intro x h h'
    have := alone (x, true) (x, false) (mem_filter.1 h).2 (mem_filter.1 h').2
      ((memN _ _).2 (Or.inl (self_near col J x)))
    exact Bool.noConfusion (congrArg Prod.snd this)
  have test : ∀ e : Bool, χ / 4 ≤ iterP (M e) j (ind (S e ω)) v ∧ iterP (M e) j (ind (S e ω)) v ≤ 3 * χ := by
    intro e
    set r : ρ := ⟨(⟨j, by omega⟩, v, e), j2⟩ with hr
    have h := Q ω hω r
    rw [wone, mul_one, mul_one, wsum r, wsum r] at h
    have val : iterP (M e) j (ind (S e ω)) v = ∑ x, iterP (M e) j (ind {x}) v * one (Kept N ω (x, e)) := by
      rw [iter_ind, hS]
      dsimp only
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by unfold one; split_ifs <;> simp
    rw [val]
    refine ⟨h.1, le_trans (sum_le_sum fun x _ => ?_) h.2⟩
    refine mul_le_mul_of_nonneg_left ?_ (iter_nonneg (Ms e).nonneg (ind_nonneg _) _ _)
    unfold one
    by_cases k : Kept N ω (x, e)
    · rw [if_pos k, if_pos k.1]
    · rw [if_neg k]; split_ifs <;> norm_num
  exact ⟨(test true).1, (test true).2, (test false).1, (test false).2⟩

end Realization.Routing
