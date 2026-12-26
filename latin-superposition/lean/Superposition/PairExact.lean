module

public import Superposition.Prescribe

/-!
# The exact probability of avoiding two permutations

`avoid2 P Q = ∑_{A, Z} (-1)^|Z| am (|A| + 2 |Z|)`, where `A` runs over the sets of common points of `P` and `Q`, and `Z`
over the sets of columns disjoint from their image under `κ = Q⁻¹ P`.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The coefficient `(1 / (n)_m) ∑_{k ≤ n - m} (-2)^k / k!`, as a sum of probabilities. -/
noncomputable def am (n m : ℕ) : ℝ :=
  ∑ k ∈ range (n - m + 1), ((n - m).choose k : ℝ) * ((-2) ^ k * (1 / (n.descFactorial (m + k) : ℝ)))

/-- Prescribed values on a finite set. -/
theorem av_on (S : Finset (Fin n)) (φ : Fin n → Fin n) : av (fun V => if ∀ y ∈ S, V y = φ y then (1 : ℝ) else 0) =
    if Set.InjOn φ S then 1 / (n.descFactorial S.card : ℝ) else 0 := by
  classical
  let e : Fin S.card ≃ S := S.equivFin.symm
  have h : av (fun V => if ∀ y ∈ S, V y = φ y then (1 : ℝ) else 0) =
      pre (fun i => (e i : Fin n)) fun i => φ (e i) := by
    unfold pre
    congr 1; funext V
    refine if_congr ⟨fun h i => h _ (e i).2, fun h y hy => ?_⟩ rfl rfl
    have := h (e.symm ⟨y, hy⟩)
    simpa only [apply_symm_apply] using this
  have pi : Function.Injective fun i => (e i : Fin n) := Subtype.val_injective.comp e.injective
  rw [h]
  split_ifs with inj
  · exact pre_eq pi fun i j q => e.injective (Subtype.ext (inj (e i).2 (e j).2 q))
  · refine pre_eq_zero pi fun q => inj fun y hy z hz yz => ?_
    have := @q (e.symm ⟨y, hy⟩) (e.symm ⟨z, hz⟩) (by simpa using yz)
    have := e.symm.injective this
    exact congrArg Subtype.val this

variable (P Q : Perm (Fin n))

/-- The common points. -/
def com : Finset (Fin n) := univ.filter fun y => P y = Q y

/-- The columns of `p` whose successor is in `B \ p`: conflicts. -/
def conf (B p : Finset (Fin n)) : Finset (Fin n) := p.filter fun y => (Q⁻¹ * P) y ∈ B \ p

/-- The expansion of the indicator. -/
theorem indicator_eq (V : Perm (Fin n)) : (if (∀ y, V y ≠ P y) ∧ ∀ y, V y ≠ Q y then (1 : ℝ) else 0) =
    ∑ A ∈ (com P Q).powerset, ∑ B ∈ Aᶜ.powerset, ∑ p ∈ B.powerset,
      (-1 : ℝ) ^ B.card * if ∀ y ∈ A ∪ B, V y = (if y ∈ B \ p then Q y else P y) then 1 else 0 := by
  classical
  set X : Fin n → ℝ := fun y => if V y = P y then 1 else 0 with hX
  set Y : Fin n → ℝ := fun y => if V y = Q y then 1 else 0 with hY
  set D : Fin n → ℝ := fun y => if P y = Q y then 1 else 0 with hD
  have one : (if (∀ y, V y ≠ P y) ∧ ∀ y, V y ≠ Q y then (1 : ℝ) else 0) =
      ∏ y, (D y * X y + ((-1) * (X y + Y y) + 1)) := by
    have t : ∀ y, D y * X y + ((-1) * (X y + Y y) + 1) = if V y ≠ P y ∧ V y ≠ Q y then 1 else 0 := by
      intro y
      simp only [hX, hY, hD]
      by_cases a : V y = P y <;> by_cases b : V y = Q y <;> by_cases c : P y = Q y
      · simp [a, c]
      · exact absurd (a.symm.trans b) c
      · exact absurd (a.trans c) b
      · simp [a, b, c]
      · exact absurd (b.trans c.symm) a
      · simp [b, Ne.symm c]
      · simp [a, b, c]
      · simp [a, b, c]
    simp only [t]
    rw [prod_ite_zero]
    simp only [mem_univ, true_implies, prod_const_one]
    exact if_congr forall_and.symm rfl rfl
  rw [one, prod_add]
  have split : ∀ A : Finset (Fin n), ((∏ y ∈ A, D y * X y) * ∏ y ∈ univ \ A, ((-1) * (X y + Y y) + 1)) =
      if A ⊆ com P Q then ∑ B ∈ Aᶜ.powerset, ∑ p ∈ B.powerset,
        (-1 : ℝ) ^ B.card * (if ∀ y ∈ A ∪ B, V y = (if y ∈ B \ p then Q y else P y) then 1 else 0) else 0 := by
    intro A
    split_ifs with hA
    swap
    · obtain ⟨y, yA, yc⟩ := not_subset.1 hA
      have : D y = 0 := if_neg fun h => yc (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [prod_eq_zero yA (by rw [this, zero_mul]), zero_mul]
    rw [prod_add, mul_sum, ← compl_eq_univ_sdiff]
    refine sum_congr rfl fun B hB => ?_
    have dAB : Disjoint A B := by
      rw [disjoint_comm]; exact disjoint_left.2 fun y yB yA => mem_compl.1 (mem_powerset.1 hB yB) yA
    have neg : ∏ y ∈ B, (-1) * (X y + Y y) = (-1) ^ B.card * ∏ y ∈ B, (X y + Y y) := by
      rw [prod_mul_distrib, prod_const]
    rw [prod_const_one, mul_one, neg, prod_add, mul_sum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have pB := mem_powerset.1 hp
    rw [mul_left_comm]
    congr 1
    have a1 : ∏ y ∈ A, D y * X y = if ∀ y ∈ A, V y = P y then 1 else 0 := by
      have : ∀ y ∈ A, D y * X y = if V y = P y then 1 else 0 := fun y yA => by
        have : D y = 1 := if_pos (mem_filter.1 (hA yA)).2
        rw [this, one_mul]
      rw [prod_congr rfl this, prod_ite_zero, prod_const_one]
      split_ifs <;> rfl
    have a2 : ∏ y ∈ p, X y = if ∀ y ∈ p, V y = P y then 1 else 0 := by
      simp only [hX]; rw [prod_ite_zero, prod_const_one]
      split_ifs <;> rfl
    have a3 : ∏ y ∈ B \ p, Y y = if ∀ y ∈ B \ p, V y = Q y then 1 else 0 := by
      simp only [hY]; rw [prod_ite_zero, prod_const_one]
      split_ifs <;> rfl
    rw [a1, a2, a3, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, one_mul, one_mul]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3⟩ y hy
      by_cases yb : y ∈ B \ p
      · rw [if_pos yb]; exact h3 y yb
      rw [if_neg yb]
      rcases mem_union.1 hy with yA | yB
      · exact h1 y yA
      · exact h2 y (by by_contra q; exact yb (mem_sdiff.2 ⟨yB, q⟩))
    · intro h
      refine ⟨fun y yA => ?_, fun y yp => ?_, fun y yb => ?_⟩
      · have := h y (mem_union_left _ yA)
        rwa [if_neg fun q => disjoint_left.1 dAB yA (mem_sdiff.1 q).1] at this
      · have := h y (mem_union_right _ (pB yp))
        rwa [if_neg fun q => (mem_sdiff.1 q).2 yp] at this
      · have := h y (mem_union_right _ (mem_sdiff.1 yb).1)
        rwa [if_pos yb] at this
  simp only [split]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [mem_filter, mem_powerset, subset_univ, true_and]

/-- The average of one term. -/
theorem av_term {A B p : Finset (Fin n)} (hA : A ⊆ com P Q) (hB : B ⊆ Aᶜ) (hp : p ⊆ B) :
    av (fun V => if ∀ y ∈ A ∪ B, V y = (if y ∈ B \ p then Q y else P y) then (1 : ℝ) else 0) =
      if conf P Q B p = ∅ then 1 / (n.descFactorial (A.card + B.card) : ℝ) else 0 := by
  classical
  have dAB : Disjoint A B := by
    rw [disjoint_comm]; exact disjoint_left.2 fun y yB yA => mem_compl.1 (hB yB) yA
  rw [av_on, card_union_of_disjoint dAB]
  refine if_congr ?_ rfl rfl
  have ka : ∀ y z, (Q⁻¹ * P) y = z ↔ P y = Q z := fun y z => by rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
  constructor
  · intro inj
    refine filter_eq_empty_iff.2 fun y yp hz => ?_
    obtain ⟨zB, zp⟩ := mem_sdiff.1 hz
    have h := inj (mem_coe.2 (mem_union_right A (hp yp))) (mem_coe.2 (mem_union_right A zB)) (by
      simp only
      rw [if_neg fun q => (mem_sdiff.1 q).2 yp, if_pos hz]
      exact (ka _ _).1 rfl)
    exact zp (h ▸ yp)
  · intro emp y hy z hz e
    simp only at e
    have key : ∀ y z, y ∈ A ∪ B → y ∉ B \ p → z ∈ B \ p → P y = Q z → y = z := by
      intro y z hy yb zb e
      rcases mem_union.1 hy with yA | yB
      · exact Q.injective ((mem_filter.1 (hA yA)).2.symm.trans e)
      · have yp : y ∈ p := by by_contra q; exact yb (mem_sdiff.2 ⟨yB, q⟩)
        have : y ∈ conf P Q B p := mem_filter.2 ⟨yp, by rw [(ka y z).2 e]; exact zb⟩
        rw [emp] at this; exact absurd this (notMem_empty y)
    by_cases yb : y ∈ B \ p <;> by_cases zb : z ∈ B \ p
    · rw [if_pos yb, if_pos zb] at e; exact Q.injective e
    · rw [if_pos yb, if_neg zb] at e; exact (key z y hz zb yb e.symm).symm
    · rw [if_neg yb, if_pos zb] at e; exact key y z hy yb zb e
    · rw [if_neg yb, if_neg zb] at e; exact P.injective e

/-- The sets of columns disjoint from their image. -/
def sep : Finset (Finset (Fin n)) := univ.filter fun Z => Disjoint Z (Z.map (Q⁻¹ * P).toEmbedding)

/-- **The exact formula.** -/
theorem avoid2_eq : avoid2 P Q = ∑ A ∈ (com P Q).powerset, ∑ Z ∈ sep P Q,
    (-1 : ℝ) ^ Z.card * am n (A.card + 2 * Z.card) := by
  classical
  set κ := (Q⁻¹ * P).toEmbedding with hκ
  unfold avoid2
  simp only [indicator_eq P Q]
  rw [av_sum]
  refine sum_congr rfl fun A hA => ?_
  have hA := mem_powerset.1 hA
  -- average, then expand the condition of no conflict
  have s1 : av (fun V => ∑ B ∈ Aᶜ.powerset, ∑ p ∈ B.powerset, (-1 : ℝ) ^ B.card *
      if ∀ y ∈ A ∪ B, V y = (if y ∈ B \ p then Q y else P y) then 1 else 0) =
      ∑ B ∈ Aᶜ.powerset, ∑ p ∈ B.powerset, ∑ Z, if Z ⊆ conf P Q B p then
        (-1 : ℝ) ^ Z.card * ((-1 : ℝ) ^ B.card * (1 / (n.descFactorial (A.card + B.card) : ℝ))) else 0 := by
    rw [av_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [av_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [av_mul, av_term P Q hA (mem_powerset.1 hB) (mem_powerset.1 hp), ← sum_filter]
    have pw : univ.filter (fun Z => Z ⊆ conf P Q B p) = (conf P Q B p).powerset := by ext Z; simp
    have alt : ∑ Z ∈ (conf P Q B p).powerset, (-1 : ℝ) ^ Z.card = if conf P Q B p = ∅ then 1 else 0 := by
      have := sum_powerset_neg_one_pow_card (x := conf P Q B p)
      have h : ((∑ Z ∈ (conf P Q B p).powerset, (-1 : ℤ) ^ Z.card : ℤ) : ℝ) =
        ((if conf P Q B p = ∅ then 1 else 0 : ℤ) : ℝ) := by rw [this]
      push_cast at h; exact h
    rw [pw, ← sum_mul, alt]
    split_ifs <;> simp
  rw [s1]
  have s2 : ∑ B ∈ Aᶜ.powerset, ∑ p ∈ B.powerset, ∑ Z, (if Z ⊆ conf P Q B p then
      (-1 : ℝ) ^ Z.card * ((-1 : ℝ) ^ B.card * (1 / (n.descFactorial (A.card + B.card) : ℝ))) else 0) =
      ∑ Z, (-1 : ℝ) ^ Z.card * ∑ B ∈ Aᶜ.powerset, ∑ p ∈ B.powerset, if Z ⊆ conf P Q B p then
        (-1 : ℝ) ^ B.card * (1 / (n.descFactorial (A.card + B.card) : ℝ)) else 0 := by
    have c1 : ∀ B ∈ Aᶜ.powerset, ∑ p ∈ B.powerset, ∑ Z, (if Z ⊆ conf P Q B p then
        (-1 : ℝ) ^ Z.card * ((-1 : ℝ) ^ B.card * (1 / (n.descFactorial (A.card + B.card) : ℝ))) else 0) =
        ∑ Z, ∑ p ∈ B.powerset, (if Z ⊆ conf P Q B p then
          (-1 : ℝ) ^ Z.card * ((-1 : ℝ) ^ B.card * (1 / (n.descFactorial (A.card + B.card) : ℝ))) else 0) :=
      fun B _ => sum_comm
    rw [sum_congr rfl c1, sum_comm]
    refine sum_congr rfl fun Z _ => ?_
    simp only [mul_sum, mul_ite, mul_zero]
  rw [s2]
  unfold sep
  rw [sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  -- a set which meets its image is never a set of conflicts
  split_ifs with dis
  swap
  · refine (mul_eq_zero_of_right _ (sum_eq_zero fun B _ => sum_eq_zero fun p _ => if_neg fun h => dis ?_))
    refine disjoint_left.2 fun y yZ yK => ?_
    obtain ⟨z, zZ, e⟩ := mem_map.1 yK
    have h1 := (mem_filter.1 (h yZ)).1
    have h2 := (mem_filter.1 (h zZ)).2
    rw [show (Q⁻¹ * P) z = y from e] at h2
    exact (mem_sdiff.1 h2).2 h1
  congr 1
  set K := Z.map κ with hK
  have cK : K.card = Z.card := card_map _
  have kmem : ∀ B p : Finset (Fin n), p ⊆ B → (Z ⊆ conf P Q B p ↔ Z ⊆ p ∧ p ⊆ B \ K ∧ K ⊆ B) := by
    intro B p pB
    constructor
    · intro h
      refine ⟨fun y yZ => (mem_filter.1 (h yZ)).1, fun y yp => mem_sdiff.2 ⟨pB yp, fun yK => ?_⟩, fun y yK => ?_⟩
      · obtain ⟨z, zZ, e⟩ := mem_map.1 yK
        have := (mem_filter.1 (h zZ)).2
        rw [show (Q⁻¹ * P) z = y from e] at this
        exact (mem_sdiff.1 this).2 yp
      · obtain ⟨z, zZ, e⟩ := mem_map.1 yK
        have := (mem_filter.1 (h zZ)).2
        rw [show (Q⁻¹ * P) z = y from e] at this
        exact (mem_sdiff.1 this).1
    · rintro ⟨h1, h2, h3⟩ y yZ
      have yK : (Q⁻¹ * P) y ∈ K := mem_map.2 ⟨y, yZ, rfl⟩
      exact mem_filter.2 ⟨h1 yZ, mem_sdiff.2 ⟨h3 yK, fun q => (mem_sdiff.1 (h2 q)).2 yK⟩⟩
  -- the sum over `p`
  set φ : ℕ → ℝ := fun b => (-1 : ℝ) ^ b * (1 / (n.descFactorial (A.card + b) : ℝ)) with hφ
  have inner : ∀ B, ∑ p ∈ B.powerset, (if Z ⊆ conf P Q B p then φ B.card else 0) =
      if Z ∪ K ⊆ B then 2 ^ (B.card - 2 * Z.card) * φ B.card else 0 := by
    intro B
    rw [← sum_filter]
    split_ifs with h
    · have ZB : Z ⊆ B \ K := fun y yZ =>
        mem_sdiff.2 ⟨h (mem_union_left _ yZ), fun yK => disjoint_left.1 dis yZ yK⟩
      have KB : K ⊆ B := fun y yK => h (mem_union_right _ yK)
      have e : B.powerset.filter (fun p => Z ⊆ conf P Q B p) = Icc Z (B \ K) := by
        ext p
        rw [mem_filter, mem_powerset, mem_Icc]
        constructor
        · rintro ⟨pB, q⟩
          obtain ⟨a, b, _⟩ := (kmem B p pB).1 q
          exact ⟨a, b⟩
        · rintro ⟨a, b⟩
          have pB : p ⊆ B := fun y yp => (mem_sdiff.1 (b yp)).1
          exact ⟨pB, (kmem B p pB).2 ⟨a, b, KB⟩⟩
      rw [e, sum_const, card_Icc_finset ZB, card_sdiff_of_subset KB, cK, nsmul_eq_mul]
      push_cast
      rw [show B.card - Z.card - Z.card = B.card - 2 * Z.card by omega]
    · have e : B.powerset.filter (fun p => Z ⊆ conf P Q B p) = ∅ := by
        refine filter_eq_empty_iff.2 fun p hp q => h ?_
        obtain ⟨a, b, c⟩ := (kmem B p (mem_powerset.1 hp)).1 q
        exact union_subset (a.trans (mem_powerset.1 hp)) c
      rw [e, sum_empty]
  change ∑ B ∈ Aᶜ.powerset, ∑ p ∈ B.powerset, (if Z ⊆ conf P Q B p then φ B.card else 0) = _
  rw [sum_congr rfl fun B _ => inner B, ← sum_filter]
  -- `Z` and `K` have no common point
  have fixK : ∀ y ∈ A, (Q⁻¹ * P) y = y := fun y yA => by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq]; exact (mem_filter.1 (hA yA)).2
  have ZKA : Z ∪ K ⊆ Aᶜ := by
    intro y hy
    refine mem_compl.2 fun yA => ?_
    rcases mem_union.1 hy with yZ | yK
    · exact disjoint_left.1 dis yZ (mem_map.2 ⟨y, yZ, fixK y yA⟩)
    · obtain ⟨z, zZ, e⟩ := mem_map.1 yK
      have : z = y := (Q⁻¹ * P).injective (e.trans (fixK y yA).symm)
      exact disjoint_left.1 dis zZ (this ▸ yK)
  have ce : Aᶜ.powerset.filter (fun B => Z ∪ K ⊆ B) = Icc (Z ∪ K) Aᶜ := by
    ext B; rw [mem_filter, mem_powerset, mem_Icc]; exact and_comm
  have cZK : (Z ∪ K).card = 2 * Z.card := by rw [card_union_of_disjoint dis, cK]; ring
  rw [ce, Icc_eq_image_powerset ZKA, sum_image]
  swap
  · intro B hB B' hB' e
    have d : ∀ {X : Finset (Fin n)}, X ∈ (Aᶜ \ (Z ∪ K)).powerset → Disjoint (Z ∪ K) X := fun {X} hX =>
      disjoint_left.2 fun y y1 y2 => (mem_sdiff.1 (mem_powerset.1 hX y2)).2 y1
    have h1 := union_sdiff_cancel_left (d (mem_coe.1 hB))
    have h2 := union_sdiff_cancel_left (d (mem_coe.1 hB'))
    simp only at e
    rw [← h1, e, h2]
  have cT : (Aᶜ \ (Z ∪ K)).card = n - (A.card + 2 * Z.card) := by
    rw [card_sdiff_of_subset ZKA, card_compl, Fintype.card_fin, cZK]; omega
  have val : ∀ B ∈ (Aᶜ \ (Z ∪ K)).powerset, (2 : ℝ) ^ ((Z ∪ K ∪ B).card - 2 * Z.card) * φ (Z ∪ K ∪ B).card =
      (fun k => (-2 : ℝ) ^ k * (1 / (n.descFactorial (A.card + 2 * Z.card + k) : ℝ))) B.card := by
    intro B hB
    have d : Disjoint (Z ∪ K) B :=
      disjoint_left.2 fun y y1 y2 => (mem_sdiff.1 (mem_powerset.1 hB y2)).2 y1
    rw [card_union_of_disjoint d, cZK, Nat.add_sub_cancel_left]
    simp only [hφ]
    rw [pow_add, pow_mul, show (-2 : ℝ) = 2 * (-1) by norm_num, mul_pow, add_assoc]
    norm_num
    ring
  rw [sum_congr rfl val, sum_powerset_apply_card fun k => (-2 : ℝ) ^ k *
    (1 / (n.descFactorial (A.card + 2 * Z.card + k) : ℝ)), cT]
  unfold am
  refine sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul]

end Superposition
