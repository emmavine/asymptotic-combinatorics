module

public import RuskeySavage.Selection.BoundaryConcentration
public import RuskeySavage.Selection.RevealingBits
public import RuskeySavage.Selection.Assembly

@[expose] public section

/-!
# The tree law of a selection datum, and the fields of `Readings` it provides

At every vertex `v` of the support of `x` the local law takes at most one edge if `deg_x v ≤ 1`, and at a
regular hole (`deg_x v > 1`) a chosen parent edge `par v` and at most one other one. Any choice of `par` is
allowed (rooting every tree gives the law of the article). This law has the marginals `x`, degrees at most `b`,
the concentration of the degrees and the concentration by the boundary.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset RuskeySavage Combined

section Gen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Laws given by atoms -/

/-- The weight carried by the sets `A i` with the masses `r i`. -/
def atoms {ι : Type*} (J : Finset ι) (A : ι → Finset (Sym2 V)) (r : ι → ℝ) (T : Finset (Sym2 V)) : ℝ :=
  ∑ i ∈ J, if T = A i then r i else 0

lemma sum_atoms {ι : Type*} {J : Finset ι} {A : ι → Finset (Sym2 V)} {r : ι → ℝ} {I : Finset (Sym2 V)}
    (hA : ∀ i ∈ J, A i ⊆ I) (h : Finset (Sym2 V) → ℝ) :
    ∑ T ∈ I.powerset, atoms J A r T * h T = ∑ i ∈ J, r i * h (A i) := by
  unfold atoms
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_eq' I.powerset (A i), if_pos (mem_powerset.2 (hA i hi))]

lemma atoms_nonneg {ι : Type*} {J : Finset ι} {A : ι → Finset (Sym2 V)} {r : ι → ℝ}
    (h : ∀ i ∈ J, 0 ≤ r i) (T : Finset (Sym2 V)) : 0 ≤ atoms J A r T :=
  sum_nonneg fun i hi => by split_ifs; exacts [h i hi, le_rfl]

lemma atoms_ne {ι : Type*} {J : Finset ι} {A : ι → Finset (Sym2 V)} {r : ι → ℝ} {T : Finset (Sym2 V)}
    (h : atoms J A r T ≠ 0) : ∃ i ∈ J, T = A i := by
  obtain ⟨i, hi, q⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, hi, by by_contra c; exact q (if_neg c)⟩

/-! ## The two local laws -/

section Ordinary

variable (I : Finset (Sym2 V)) (x : Sym2 V → ℝ)

/-- At most one edge: `∅` or `{e}`. -/
def ordA : Option (Sym2 V) → Finset (Sym2 V)
  | none => ∅
  | some e => {e}

/-- Masses of the ordinary local law. -/
def ordR : Option (Sym2 V) → ℝ
  | none => 1 - ∑ e ∈ I, x e
  | some e => x e

def ordLaw : Finset (Sym2 V) → ℝ := atoms (insertNone I) ordA (ordR I x)

lemma ordA_sub : ∀ i ∈ insertNone I, ordA i ⊆ I := by
  rintro (_ | e) h
  · exact empty_subset _
  · exact singleton_subset_iff.2 (by simpa using h)

lemma ord_sum : ∑ T ∈ I.powerset, ordLaw I x T = 1 := by
  have := sum_atoms (r := ordR I x) (ordA_sub I) (fun _ => (1 : ℝ))
  simp only [mul_one] at this
  rw [ordLaw, this, sum_insertNone]
  simp [ordR]

lemma ord_marg {e : Sym2 V} (he : e ∈ I) :
    ∑ T ∈ I.powerset, (if e ∈ T then ordLaw I x T else 0) = x e := by
  have := sum_atoms (r := ordR I x) (ordA_sub I) (fun T => if e ∈ T then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [ordLaw, this, sum_insertNone]
  simp [ordA, ordR, he]

lemma ord_nonneg (h0 : ∀ e ∈ I, 0 ≤ x e) (h1 : ∑ e ∈ I, x e ≤ 1) (T : Finset (Sym2 V)) :
    0 ≤ ordLaw I x T := by
  refine atoms_nonneg (fun i hi => ?_) T
  rcases i with _ | e
  · simp only [ordR]; linarith
  · exact h0 e (by simpa using hi)

lemma ord_card {T : Finset (Sym2 V)} (h : ordLaw I x T ≠ 0) : T.card ≤ 1 := by
  obtain ⟨i, -, rfl⟩ := atoms_ne h
  rcases i with _ | e <;> simp [ordA]

end Ordinary

/-- A law on sets of at most one edge is `GoodLocal`. -/
lemma good_ordinary (I : Finset (Sym2 V)) (φ : Finset (Sym2 V) → ℝ) (hφ : ∀ T, 0 ≤ φ T)
    (h1 : ∀ T, φ T ≠ 0 → T.card ≤ 1) : GoodLocal I φ := by
  intro m g hm hg
  set ψ := tilt I φ m g with hψ
  have ψ0 : ∀ T, 0 ≤ ψ T := fun T =>
    mul_nonneg (mul_nonneg (hφ T) (prod_nonneg fun _ _ => hm _ _)) (hg _)
  have ψ1 : ∀ T, ψ T ≠ 0 → T.card ≤ 1 := fun T h => h1 T fun c => h (by simp [hψ, tilt, c])
  have S0 : ∀ f : Finset (Sym2 V) → ℝ, (∀ T, 0 ≤ f T) → 0 ≤ ∑ T ∈ I.powerset, ψ T * f T :=
    fun f hf => sum_nonneg fun T _ => mul_nonneg (ψ0 T) (hf T)
  have ie0 : ∀ (e : Sym2 V) T, 0 ≤ ie e T := fun e T => by unfold ie; split_ifs <;> norm_num
  constructor
  · intro e _ f _ hef
    have z : ∑ T ∈ I.powerset, ψ T * (ie e T * ie f T) = 0 := by
      refine sum_eq_zero fun T _ => ?_
      by_cases h : ψ T = 0
      · rw [h, zero_mul]
      unfold ie
      split_ifs with a b <;> try ring
      exact absurd (card_le_one.1 (ψ1 T h) e a f b) hef
    unfold wcov
    rw [z, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg (S0 _ (ie0 e)) (S0 _ (ie0 f))
  · intro e _
    have a : ∑ T ∈ I.powerset, ψ T * (ie e T * (T.card : ℝ)) = ∑ T ∈ I.powerset, ψ T * ie e T := by
      refine sum_congr rfl fun T _ => ?_
      by_cases h : ψ T = 0
      · rw [h, zero_mul, zero_mul]
      unfold ie
      split_ifs with q
      · have : T.card = 1 := le_antisymm (ψ1 T h) (card_pos.2 ⟨e, q⟩)
        rw [this]; simp
      · simp
    have b : ∑ T ∈ I.powerset, ψ T * (T.card : ℝ) ≤ ∑ T ∈ I.powerset, ψ T := by
      refine sum_le_sum fun T _ => ?_
      by_cases h : ψ T = 0
      · rw [h, zero_mul]
      exact mul_le_of_le_one_right (ψ0 T) (by exact_mod_cast ψ1 T h)
    unfold wcov
    rw [a, mul_comm (∑ x ∈ I.powerset, ψ x * ie e x), ← sub_mul]
    exact mul_nonneg (sub_nonneg.2 b) (S0 _ (ie0 e))

section Regular

variable (I : Finset (Sym2 V)) (p : Sym2 V) (x : Sym2 V → ℝ)

/-- The parent alone, a child alone, or the parent and a child. -/
def regA : Unit ⊕ (Sym2 V ⊕ Sym2 V) → Finset (Sym2 V)
  | .inl _ => {p}
  | .inr (.inl y) => {y}
  | .inr (.inr y) => {p, y}

def regJ : Finset (Unit ⊕ (Sym2 V ⊕ Sym2 V)) := univ.disjSum ((I.erase p).disjSum (I.erase p))

/-- Masses: `ex` is the excess of the degree over one, `c` the mass of the children. -/
noncomputable def regR : Unit ⊕ (Sym2 V ⊕ Sym2 V) → ℝ
  | .inl _ => x p - ((∑ e ∈ I, x e) - 1)
  | .inr (.inl y) => (1 - x p) * x y / ∑ e ∈ I.erase p, x e
  | .inr (.inr y) => ((∑ e ∈ I, x e) - 1) * x y / ∑ e ∈ I.erase p, x e

noncomputable def regLaw : Finset (Sym2 V) → ℝ := atoms (regJ I p) (regA p) (regR I p x)

variable (hp : p ∈ I)
include hp

lemma regA_sub : ∀ i ∈ regJ I p, regA p i ⊆ I := by
  rintro (_ | (y | y)) h
  · exact singleton_subset_iff.2 hp
  · have : y ∈ I.erase p := by simpa [regJ] using h
    exact singleton_subset_iff.2 (mem_of_mem_erase this)
  · have : y ∈ I.erase p := by simpa [regJ] using h
    exact insert_subset hp (singleton_subset_iff.2 (mem_of_mem_erase this))

lemma reg_expand (h : Finset (Sym2 V) → ℝ) :
    ∑ T ∈ I.powerset, regLaw I p x T * h T =
      regR I p x (.inl ()) * h {p} +
        (∑ y ∈ I.erase p, (1 - x p) * x y / (∑ e ∈ I.erase p, x e) * h {y} +
          ∑ y ∈ I.erase p, ((∑ e ∈ I, x e) - 1) * x y / (∑ e ∈ I.erase p, x e) * h {p, y}) := by
  rw [regLaw, sum_atoms (regA_sub I p hp), regJ, sum_disjSum, sum_disjSum,
    Fintype.sum_unique]
  rfl

variable (h0 : ∀ e ∈ I, 0 ≤ x e) (h1 : x p ≤ 1) (hex : 1 < ∑ e ∈ I, x e)
  (hpar : (∑ e ∈ I, x e) - 1 ≤ x p)
include h1 hex

lemma reg_children : (∑ e ∈ I.erase p, x e) = (∑ e ∈ I, x e) - x p ∧ 0 < ∑ e ∈ I.erase p, x e := by
  have := sum_erase_add I x hp
  constructor <;> linarith

lemma reg_sum : ∑ T ∈ I.powerset, regLaw I p x T = 1 := by
  have := reg_expand I p x hp (fun _ => 1)
  simp only [mul_one] at this
  rw [this, ← sum_add_distrib]
  obtain ⟨c, cpos⟩ := reg_children I p x hp h1 hex
  have : ∑ y ∈ I.erase p, ((1 - x p) * x y / (∑ e ∈ I.erase p, x e) +
      ((∑ e ∈ I, x e) - 1) * x y / (∑ e ∈ I.erase p, x e)) = ∑ e ∈ I.erase p, x e := by
    have e : ∀ y, (1 - x p) * x y / (∑ e ∈ I.erase p, x e) +
        ((∑ e ∈ I, x e) - 1) * x y / (∑ e ∈ I.erase p, x e) = x y := by
      intro y
      rw [← add_div, div_eq_iff cpos.ne', c]; ring
    rw [sum_congr rfl fun y _ => e y]
  rw [this]
  simp only [regR]
  linarith

lemma reg_marg {e : Sym2 V} (he : e ∈ I) :
    ∑ T ∈ I.powerset, (if e ∈ T then regLaw I p x T else 0) = x e := by
  have := reg_expand I p x hp (fun T => if e ∈ T then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]
  obtain ⟨c, cpos⟩ := reg_children I p x hp h1 hex
  rcases eq_or_ne e p with rfl | hep
  · have a : ∀ y ∈ I.erase e, e ∉ ({y} : Finset (Sym2 V)) := fun y hy => by
      rw [mem_singleton]; exact (mem_erase.1 hy).1.symm
    rw [if_pos (mem_singleton_self e), sum_eq_zero fun y hy => if_neg (a y hy), zero_add,
      sum_congr rfl fun y _ => if_pos (mem_insert_self e {y}), ← sum_div, ← mul_sum,
      mul_div_cancel_right₀ _ cpos.ne']
    simp only [regR]
    ring
  · have ee : e ∈ I.erase p := mem_erase.2 ⟨hep, he⟩
    rw [if_neg (by rw [mem_singleton]; exact hep), zero_add]
    have a : ∀ y, (e ∈ ({y} : Finset (Sym2 V))) = (e = y) := fun y => by rw [mem_singleton]
    have b : ∀ y, (e ∈ ({p, y} : Finset (Sym2 V))) = (e = y) := fun y => by
      rw [mem_insert, mem_singleton, or_iff_right hep]
    simp only [a, b]
    rw [sum_ite_eq (I.erase p) e, sum_ite_eq (I.erase p) e, if_pos ee, if_pos ee, ← add_div,
      div_eq_iff cpos.ne', c]
    ring

include h0 hpar

lemma reg_nonneg (T : Finset (Sym2 V)) : 0 ≤ regLaw I p x T := by
  obtain ⟨c, cpos⟩ := reg_children I p x hp h1 hex
  refine atoms_nonneg (fun i hi => ?_) T
  rcases i with _ | (y | y)
  · simp only [regR]; linarith
  · have : y ∈ I.erase p := by simpa [regJ] using hi
    exact div_nonneg (mul_nonneg (by linarith) (h0 y (mem_of_mem_erase this))) cpos.le
  · have : y ∈ I.erase p := by simpa [regJ] using hi
    exact div_nonneg (mul_nonneg (by linarith) (h0 y (mem_of_mem_erase this))) cpos.le

omit h0 h1 hex hpar in
lemma reg_card {T : Finset (Sym2 V)} (h : regLaw I p x T ≠ 0) : 1 ≤ T.card ∧ T.card ≤ 2 := by
  obtain ⟨i, hi, rfl⟩ := atoms_ne h
  rcases i with _ | (y | y)
  · simp [regA]
  · simp [regA]
  · have : y ∈ I.erase p := by simpa [regJ] using hi
    have ne : p ≠ y := (mem_erase.1 this).1.symm
    simp [regA, card_pair ne]

omit hpar
lemma good_regular (hpar : (∑ e ∈ I, x e) - 1 ≤ x p) : GoodLocal I (regLaw I p x) := by
  intro m g hm hg
  obtain ⟨c, cpos⟩ := reg_children I p x hp h1 hex
  set ex := (∑ e ∈ I, x e) - 1 with hexd
  set C := ∑ e ∈ I.erase p, x e with hC
  set M : Finset (Sym2 V) → ℝ := fun T => ∏ e ∈ I, m e (decide (e ∈ T)) with hM
  set R : Sym2 V → ℝ := fun y => ∏ e ∈ (I.erase p).erase y, m e false with hR
  have Ms : ∀ y ∈ I.erase p, M {y} = m p false * (m y true * R y) ∧
      M {p, y} = m p true * (m y true * R y) := by
    intro y hy
    have hyp : y ≠ p := (mem_erase.1 hy).1
    have sp : ∀ T : Finset (Sym2 V), (∀ e, e ≠ p → e ≠ y → e ∉ T) → y ∈ T →
        M T = m p (decide (p ∈ T)) * (m y true * R y) := by
      intro T hT hyT
      simp only [hM, hR]
      rw [← mul_prod_erase I _ hp, ← mul_prod_erase (I.erase p) _ hy, decide_eq_true hyT]
      congr 2
      refine prod_congr rfl fun e he => ?_
      rw [mem_erase, mem_erase] at he
      rw [decide_eq_false (hT e he.2.1 he.1)]
    constructor
    · rw [sp {y} (fun e _ h => by rwa [mem_singleton]) (mem_singleton_self y),
        decide_eq_false (by rw [mem_singleton]; exact hyp.symm)]
    · rw [sp {p, y} (fun e a b => by rw [mem_insert, mem_singleton]; exact not_or.2 ⟨a, b⟩)
        (mem_insert_of_mem (mem_singleton_self y)), decide_eq_true (mem_insert_self _ _)]
  have R0 : ∀ y, 0 ≤ R y := fun y => prod_nonneg fun _ _ => hm _ _
  have M0 : ∀ T, 0 ≤ M T := fun T => prod_nonneg fun _ _ => hm _ _
  -- the three weights
  set α := regR I p x (.inl ()) * M {p} * g 1 with hα
  set β : Sym2 V → ℝ := fun y => x y / C * (m y true * R y) with hβ
  set γ1 := (1 - x p) * m p false * g 1 with hγ1
  set γ2 := ex * m p true * g 2 with hγ2
  have α0 : 0 ≤ α := by
    refine mul_nonneg (mul_nonneg ?_ (M0 _)) (hg _)
    simp only [regR]; linarith
  have β0 : ∀ y ∈ I.erase p, 0 ≤ β y := fun y hy =>
    mul_nonneg (div_nonneg (h0 y (mem_of_mem_erase hy)) cpos.le) (mul_nonneg (hm _ _) (R0 _))
  have γ10 : 0 ≤ γ1 := mul_nonneg (mul_nonneg (by linarith) (hm _ _)) (hg _)
  have γ20 : 0 ≤ γ2 := mul_nonneg (mul_nonneg (by linarith) (hm _ _)) (hg _)
  set B := ∑ y ∈ I.erase p, β y with hB
  have B0 : 0 ≤ B := sum_nonneg β0
  have expand : ∀ f : Finset (Sym2 V) → ℝ, ∑ T ∈ I.powerset, tilt I (regLaw I p x) m g T * f T =
      α * f {p} + (γ1 * ∑ y ∈ I.erase p, β y * f {y} + γ2 * ∑ y ∈ I.erase p, β y * f {p, y}) := by
    intro f
    have e : ∀ T, tilt I (regLaw I p x) m g T * f T = regLaw I p x T * (M T * g T.card * f T) := by
      intro T; simp only [tilt, hM]; ring
    rw [sum_congr rfl fun T _ => e T, reg_expand I p x hp, card_singleton, hα]
    congr 1
    · ring
    rw [mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun y hy => ?_
      rw [(Ms y hy).1, card_singleton, hβ, hγ1]; ring
    · refine sum_congr rfl fun y hy => ?_
      rw [(Ms y hy).2, card_pair (mem_erase.1 hy).1.symm, hβ, hγ2]; ring
  have ie1 : ∀ e T, ie (V := V) e T = if e ∈ T then 1 else 0 := fun _ _ => rfl
  -- totals
  have Z : ∑ T ∈ I.powerset, tilt I (regLaw I p x) m g T = α + B * (γ1 + γ2) := by
    have := expand (fun _ => 1)
    simp only [mul_one, ← hB] at this
    rw [this]; ring
  have Sp : ∑ T ∈ I.powerset, tilt I (regLaw I p x) m g T * ie p T = α + B * γ2 := by
    rw [expand]
    have a : ∀ y ∈ I.erase p, β y * ie p {y} = 0 := fun y hy => by
      rw [ie1, if_neg (by rw [mem_singleton]; exact (mem_erase.1 hy).1.symm), mul_zero]
    have b : ∀ y ∈ I.erase p, β y * ie p {p, y} = β y := fun y _ => by
      rw [ie1, if_pos (mem_insert_self _ _), mul_one]
    rw [sum_eq_zero a, sum_congr rfl b, ie1, if_pos (mem_singleton_self p), ← hB]; ring
  have card1 : ∀ y ∈ I.erase p, β y * (({y} : Finset (Sym2 V)).card : ℝ) = β y := fun y _ => by
    rw [card_singleton]; simp
  have card2 : ∀ y ∈ I.erase p, β y * (({p, y} : Finset (Sym2 V)).card : ℝ) = β y * 2 := fun y hy => by
    rw [card_pair (mem_erase.1 hy).1.symm]; simp
  have Sc : ∑ T ∈ I.powerset, tilt I (regLaw I p x) m g T * (T.card : ℝ) =
      α + B * γ1 + 2 * B * γ2 := by
    rw [expand, sum_congr rfl card1, sum_congr rfl card2, ← sum_mul, ← hB, card_singleton]
    push_cast; ring
  have Spc : ∑ T ∈ I.powerset, tilt I (regLaw I p x) m g T * (ie p T * (T.card : ℝ)) =
      α + 2 * B * γ2 := by
    rw [expand]
    have a : ∀ y ∈ I.erase p, β y * (ie p {y} * (({y} : Finset (Sym2 V)).card : ℝ)) = 0 := fun y hy => by
      rw [ie1, if_neg (by rw [mem_singleton]; exact (mem_erase.1 hy).1.symm), zero_mul, mul_zero]
    have b : ∀ y ∈ I.erase p, β y * (ie p {p, y} * (({p, y} : Finset (Sym2 V)).card : ℝ)) = β y * 2 :=
      fun y hy => by
        rw [ie1, if_pos (mem_insert_self _ _), one_mul, card2 y hy]
    rw [sum_eq_zero a, sum_congr rfl b, ← sum_mul, ← hB, ie1, if_pos (mem_singleton_self p),
      card_singleton]
    push_cast; ring
  -- one child
  have child : ∀ y ∈ I.erase p,
      (∑ T ∈ I.powerset, tilt I (regLaw I p x) m g T * ie y T = β y * (γ1 + γ2)) ∧
      (∑ T ∈ I.powerset, tilt I (regLaw I p x) m g T * (ie p T * ie y T) = β y * γ2) ∧
      (∑ T ∈ I.powerset, tilt I (regLaw I p x) m g T * (ie y T * (T.card : ℝ)) =
        β y * (γ1 + 2 * γ2)) := by
    intro y hy
    have yp : y ≠ p := (mem_erase.1 hy).1
    have ynp : y ∉ ({p} : Finset (Sym2 V)) := by rwa [mem_singleton]
    have i1 : ∀ z, ie y {z} = if y = z then (1 : ℝ) else 0 := fun z => by
      rw [ie1]; simp only [mem_singleton]
    have i2 : ∀ z, ie y {p, z} = if y = z then (1 : ℝ) else 0 := fun z => by
      rw [ie1]; simp only [mem_insert, mem_singleton, yp, false_or]
    have pick : ∀ f : Sym2 V → ℝ, ∑ z ∈ I.erase p, β z * ((if y = z then (1 : ℝ) else 0) * f z) =
        β y * f y := by
      intro f
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      rw [sum_ite_eq (I.erase p) y, if_pos hy]
    have pp : ∀ z ∈ I.erase p, ie p {z} = 0 := fun z hz => by
      rw [ie1, if_neg (by rw [mem_singleton]; exact (mem_erase.1 hz).1.symm)]
    have pq : ∀ z : Sym2 V, ie p {p, z} = 1 := fun z => by rw [ie1, if_pos (mem_insert_self _ _)]
    have iyp : ie y {p} = 0 := by rw [ie1, if_neg ynp]
    refine ⟨?_, ?_, ?_⟩
    · rw [expand]
      have a := pick (fun _ => 1)
      simp only [mul_one] at a
      simp only [i1, i2, if_neg yp, mul_zero, zero_add, a]; ring
    · rw [expand]
      have a : ∀ z ∈ I.erase p, β z * (ie p {z} * ie y {z}) = 0 := fun z hz => by
        rw [pp z hz, zero_mul, mul_zero]
      have b := pick (fun _ => 1)
      simp only [mul_one] at b
      rw [sum_eq_zero a, iyp, mul_zero, mul_zero, mul_zero, zero_add, zero_add]
      simp only [pq, one_mul, i2, b]; ring
    · rw [expand, iyp, zero_mul, mul_zero, zero_add]
      have a := pick (fun z => (({z} : Finset (Sym2 V)).card : ℝ))
      have b := pick (fun z => (({p, z} : Finset (Sym2 V)).card : ℝ))
      simp only [i1, i2]
      rw [a, b, card_singleton, card_pair yp.symm]
      push_cast; ring
  have cp : wcov I.powerset (tilt I (regLaw I p x) m g) (ie p) (fun T => (T.card : ℝ)) =
      B * γ2 * (B * γ1) := by
    unfold wcov; rw [Z, Spc, Sp, Sc]; ring
  have cy : ∀ y ∈ I.erase p,
      wcov I.powerset (tilt I (regLaw I p x) m g) (ie y) (fun T => (T.card : ℝ)) = β y * γ2 * α := by
    intro y hy
    unfold wcov; rw [Z, (child y hy).2.2, (child y hy).1, Sc]; ring
  have cpy : ∀ y ∈ I.erase p,
      wcov I.powerset (tilt I (regLaw I p x) m g) (ie p) (ie y) = -(β y * α * γ1) := by
    intro y hy
    unfold wcov; rw [Z, (child y hy).2.1, Sp, (child y hy).1]; ring
  constructor
  · intro e he f hf hef
    rcases eq_or_ne e p with h | h
    · rw [h]
      have fm : f ∈ I.erase p := mem_erase.2 ⟨fun q => hef (h.trans q.symm), hf⟩
      rw [cpy f fm, neg_nonpos]
      exact mul_nonneg (mul_nonneg (β0 f fm) α0) γ10
    have em : e ∈ I.erase p := mem_erase.2 ⟨h, he⟩
    rcases eq_or_ne f p with h' | h'
    · rw [h', wcov_comm, cpy e em, neg_nonpos]
      exact mul_nonneg (mul_nonneg (β0 e em) α0) γ10
    have fm : f ∈ I.erase p := mem_erase.2 ⟨h', hf⟩
    have z : ∑ T ∈ I.powerset, tilt I (regLaw I p x) m g T * (ie e T * ie f T) = 0 := by
      rw [expand]
      have a : ∀ T : Finset (Sym2 V), (∀ u ∈ T, ∀ w ∈ T, u ≠ p → w ≠ p → u = w) →
          ie e T * ie f T = 0 := by
        intro T hT
        rw [ie1, ie1]
        split_ifs with a b <;> try ring
        exact absurd (hT e a f b h h') hef
      have s1 : ∀ y : Sym2 V, ie e {y} * ie f {y} = 0 := fun y => a _ fun u hu w hw _ _ => by
        rw [mem_singleton] at hu hw; rw [hu, hw]
      have s2 : ∀ y : Sym2 V, ie e {p, y} * ie f {p, y} = 0 := fun y => a _ fun u hu w hw hu' hw' => by
        rw [mem_insert, mem_singleton] at hu hw
        rw [hu.resolve_left hu', hw.resolve_left hw']
      simp only [s1, s2, mul_zero, sum_const_zero, add_zero]
    unfold wcov
    rw [z, (child e em).1, (child f fm).1, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg (mul_nonneg (β0 e em) (add_nonneg γ10 γ20))
      (mul_nonneg (β0 f fm) (add_nonneg γ10 γ20))
  · intro e he
    rcases eq_or_ne e p with h | h
    · rw [h, cp]
      exact mul_nonneg (mul_nonneg B0 γ20) (mul_nonneg B0 γ10)
    have em : e ∈ I.erase p := mem_erase.2 ⟨h, he⟩
    rw [cy e em]
    exact mul_nonneg (mul_nonneg (β0 e em) γ20) α0

end Regular

end Gen

/-! ## The law of a selection datum -/

section Datum

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

/-- A choice of parent edge at every regular vertex. -/
def ParentOK (x : Sym2 (V n) → ℝ) (par : V n → Sym2 (V n)) : Prop :=
  ∀ v, 1 < wdeg x v → par v ∈ inc (wsupp x) v

open Classical in
/-- The local law at `v`. -/
noncomputable def treeLocal (x : Sym2 (V n) → ℝ) (par : V n → Sym2 (V n)) (v : V n) :
    Finset (Sym2 (V n)) → ℝ :=
  if 1 < wdeg x v then regLaw (inc (wsupp x) v) (par v) x else ordLaw (inc (wsupp x) v) x

/-- The tree law. -/
noncomputable def treeW (x : Sym2 (V n) → ℝ) (par : V n → Sym2 (V n)) (S : Finset (Sym2 (V n))) : ℝ :=
  fweight (wsupp x) x (treeLocal x par) S

lemma wdeg_inc (v : V n) : wdeg x v = ∑ e ∈ inc (wsupp x) v, x e := by
  have a : wdeg x v = ∑ u ∈ univ.filter (fun u => s(v, u) ∈ wsupp x), x s(v, u) := by
    unfold wdeg
    refine (sum_filter_of_ne (p := fun u => s(v, u) ∈ wsupp x) fun u _ h => mem_wsupp.2 h).symm
  rw [a]
  refine sum_bij (fun u _ => s(v, u)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    exact mem_inc.2 ⟨(mem_filter.1 hu).2, Sym2.mem_mk_left _ _⟩
  · intro u _ w _ h
    exact Sym2.congr_right.1 h
  · intro e he
    obtain ⟨h1, h2⟩ := mem_inc.1 he
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 h2
    exact ⟨u, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩

variable (hD : DrawData B₀ M o k x Y BB)
include hD

lemma supp_free : wsupp x ⊆ freeE M := fun e he => hD.x_weight.mem_of_ne (mem_wsupp.1 he)

lemma supp_loopless : IsLoopless (wsupp x) := fun e he =>
  (Q n).not_isDiag_of_mem_edgeSet (mem_freeE.1 (supp_free hD he)).1

/-- Two holes are not joined by a free edge. -/
lemma holes_indep {u v : V n} (h : s(u, v) ∈ freeE M) (hu : u ∈ holes M) (hv : v ∈ holes M) : False := by
  obtain ⟨hQ, hM⟩ := mem_freeE.1 h
  have du : deg M u = 0 := (mem_filter.1 hu).2
  have dv : deg M v = 0 := (mem_filter.1 hv).2
  refine hD.maximal.2 _ hQ hM ⟨fun e he => ?_, fun w => ?_⟩
  · rcases mem_insert.1 he with rfl | he
    exacts [hQ, hD.maximal.1.1 e he]
  · rw [deg_insert hM]
    split_ifs with c
    · have : deg M w = 0 := by
        rcases Sym2.mem_iff.1 c with rfl | rfl
        exacts [du, dv]
      omega
    · exact (Nat.add_zero _).le.trans (hD.maximal.1.2 w)

/-- Every weight is at most one. -/
lemma x_le_one {e : Sym2 (V n)} (he : e ∈ wsupp x) : x e ≤ 1 := by
  induction e using Sym2.ind with
  | h u v =>
    have hf := supp_free hD he
    by_cases hu : u ∈ holes M
    · have hv : v ∉ holes M := fun hv => holes_indep hD hf hu hv
      have := (hD.x_weight.le_wdeg v u).trans (hD.x_covered v hv)
      rwa [Sym2.eq_swap] at this
    · exact (hD.x_weight.le_wdeg u v).trans (hD.x_covered u hu)

/-- The grid: the excess of a degree over one is at most any weight of the support. -/
lemma excess_le {v : V n} (h : 1 < wdeg x v) {e : Sym2 (V n)} (he : e ∈ wsupp x) :
    wdeg x v - 1 ≤ x e := by
  have hv : v ∈ holes M := by
    by_contra c
    exact absurd (hD.x_covered v c) (not_le.2 h)
  have a := hD.x_hole v hv
  obtain ⟨j, hj⟩ := hD.x_grid e
  have j1 : 1 ≤ j := by
    by_contra c
    obtain rfl : j = 0 := by omega
    exact (mem_wsupp.1 he) (by rw [hj]; simp)
  have : qP n ≤ x e := by
    rw [hj]
    exact le_mul_of_one_le_left (qP_pos n).le (by exact_mod_cast j1)
  linarith

/-- A parent exists. -/
lemma parent_exists : ∃ par : V n → Sym2 (V n), ParentOK x par := by
  classical
  have : ∀ v, 1 < wdeg x v → ∃ e, e ∈ inc (wsupp x) v := by
    intro v h
    rw [wdeg_inc] at h
    exact nonempty_of_sum_ne_zero (by linarith : ∑ e ∈ inc (wsupp x) v, x e ≠ 0)
  choose! par h using this
  exact ⟨par, h⟩

variable {par : V n → Sym2 (V n)} (hpar : ParentOK x par)
include hpar

lemma local_props (v : V n) :
    (∀ T, 0 ≤ treeLocal x par v T) ∧ ∑ T ∈ (inc (wsupp x) v).powerset, treeLocal x par v T = 1 ∧
      (∀ e ∈ inc (wsupp x) v,
        ∑ T ∈ (inc (wsupp x) v).powerset, (if e ∈ T then treeLocal x par v T else 0) = x e) ∧
      GoodLocal (inc (wsupp x) v) (treeLocal x par v) ∧
      (∀ T, treeLocal x par v T ≠ 0 →
        (1 < wdeg x v → 1 ≤ T.card ∧ T.card ≤ 2) ∧ (¬ 1 < wdeg x v → T.card ≤ 1)) := by
  have x0 : ∀ e ∈ inc (wsupp x) v, 0 ≤ x e := fun e _ => hD.x_weight.nonneg e
  by_cases h : 1 < wdeg x v
  · have hp := hpar v h
    have h1 : x (par v) ≤ 1 := x_le_one hD (mem_inc.1 hp).1
    have hex : 1 < ∑ e ∈ inc (wsupp x) v, x e := by rwa [← wdeg_inc]
    have hle : (∑ e ∈ inc (wsupp x) v, x e) - 1 ≤ x (par v) := by
      rw [← wdeg_inc]; exact excess_le hD h (mem_inc.1 hp).1
    simp only [treeLocal, if_pos h]
    exact ⟨reg_nonneg _ _ _ hp x0 h1 hex hle, reg_sum _ _ _ hp h1 hex,
      fun e he => reg_marg _ _ _ hp h1 hex he, good_regular _ _ _ hp x0 h1 hex hle,
      fun T hT => ⟨fun _ => reg_card _ _ _ hp hT, fun c => absurd h c⟩⟩
  · have h1 : ∑ e ∈ inc (wsupp x) v, x e ≤ 1 := by rw [← wdeg_inc]; exact not_lt.1 h
    simp only [treeLocal, if_neg h]
    exact ⟨ord_nonneg _ _ x0 h1, ord_sum _ _, fun e he => ord_marg _ _ he,
      good_ordinary _ _ (ord_nonneg _ _ x0 h1) (fun T hT => ord_card _ _ hT),
      fun T hT => ⟨fun c => absurd c h, fun _ => ord_card _ _ hT⟩⟩

lemma tree_family : LocalFamily (wsupp x) x (treeLocal x par) :=
  ⟨fun v T => (local_props hD hpar v).1 T, fun v => (local_props hD hpar v).2.1,
    fun v => (local_props hD hpar v).2.2.1⟩

lemma treeW_nonneg (S : Finset (Sym2 (V n))) : 0 ≤ treeW x par S := by
  refine div_nonneg (prod_nonneg fun v _ => (local_props hD hpar v).1 _) (prod_nonneg fun e he => ?_)
  unfold edgeP
  split_ifs
  · exact hD.x_weight.nonneg e
  · exact sub_nonneg.2 (x_le_one hD he)

lemma treeW_sum : ∑ S ∈ (wsupp x).powerset, treeW x par S = 1 :=
  fweight_sum (supp_loopless hD) hD.x_forest (tree_family hD hpar)

/-- **Marginals** (the lemma on the selection law). -/
lemma treeW_marg (e : Sym2 (V n)) :
    ∑ S ∈ (wsupp x).powerset, treeW x par S * (if e ∈ S then (1 : ℝ) else 0) = x e := by
  by_cases he : e ∈ wsupp x
  · induction e using Sym2.ind with
    | h a b =>
      have m : s(a, b) ∈ inc (wsupp x) a := mem_inc.2 ⟨he, Sym2.mem_mk_left _ _⟩
      have := forest_local (wsupp x) (supp_loopless hD) hD.x_forest (treeLocal x par)
        (tree_family hD hpar) a (fun T => if s(a, b) ∈ T then (1 : ℝ) else 0)
      simp only [mem_inter, m, and_true, mul_ite, mul_one, mul_zero] at this
      simp only [treeW, mul_ite, mul_one, mul_zero]
      rw [this]
      exact (local_props hD hpar a).2.2.1 _ m
  · have : x e = 0 := by
      by_contra c
      exact he (mem_wsupp.2 c)
    rw [this]
    refine sum_eq_zero fun S hS => ?_
    rw [if_neg fun c => he (mem_powerset.1 hS c), mul_zero]

lemma dg_deg {S : Finset (Sym2 (V n))} (hS : S ⊆ wsupp x) (v : V n) :
    dg (wsupp x) v S = (deg S v : ℝ) := by
  unfold dg deg inc
  congr 2
  ext e
  simp only [mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hS h.1, h.2⟩⟩

lemma support_local {S : Finset (Sym2 (V n))} (h : treeW x par S ≠ 0) (v : V n) :
    treeLocal x par v (S ∩ inc (wsupp x) v) ≠ 0 := by
  intro c
  apply h
  unfold treeW fweight
  rw [prod_eq_zero (mem_univ v) c, zero_div]

/-- **Degrees** (the lemma on the selection law). -/
lemma treeW_deg {S : Finset (Sym2 (V n))} (hS : S ⊆ wsupp x) (h : treeW x par S ≠ 0) (v : V n) :
    deg S v ≤ bdem M v := by
  have c := (local_props hD hpar v).2.2.2.2 _ (support_local hD hpar h v)
  have d : (S ∩ inc (wsupp x) v).card = deg S v := by
    have := dg_deg hD hpar hS v
    unfold dg at this
    exact_mod_cast this
  rw [d] at c
  have m := hD.maximal.1.2 v
  unfold bdem
  by_cases r : 1 < wdeg x v
  · have hv : v ∈ holes M := by
      by_contra q
      exact absurd (hD.x_covered v q) (not_le.2 r)
    have : deg M v = 0 := (mem_filter.1 hv).2
    have := (c.1 r).2
    omega
  · have := c.2 r
    omega

lemma tree_mean (v : V n) : ∑ S ∈ (wsupp x).powerset, treeW x par S * dg (wsupp x) v S = wdeg x v := by
  have : ∀ S, dg (wsupp x) v S = ∑ e ∈ inc (wsupp x) v, if e ∈ S then (1 : ℝ) else 0 := by
    intro S
    unfold dg
    rw [sum_boole, inter_comm, ← filter_mem_eq_inter]
  simp_rw [this, mul_sum]
  rw [sum_comm, wdeg_inc]
  exact sum_congr rfl fun e _ => treeW_marg hD hpar e

/-- The tree law in Gibbs form: the edge factors are given to one of the ends. -/
lemma gibbs : ∃ φ : V n → Finset (Sym2 (V n)) → ℝ, (∀ v T, 0 ≤ φ v T) ∧
    (∀ v, GoodLocal (inc (wsupp x) v) (φ v)) ∧ ∀ S, gw (wsupp x) φ S = treeW x par S := by
  classical
  set F := wsupp x with hF
  set own : Sym2 (V n) → V n := fun e => e.out.1 with hown
  have own_mem : ∀ e, own e ∈ e := fun e => Sym2.out_fst_mem e
  set fac : V n → Sym2 (V n) → Bool → ℝ := fun v e b =>
    if e ∈ F ∧ own e = v then (edgeP x e (b = true))⁻¹ else 1 with hfac
  have fac0 : ∀ v e b, 0 ≤ fac v e b := by
    intro v e b
    simp only [hfac]
    split_ifs with c
    · refine inv_nonneg.2 ?_
      unfold edgeP
      split_ifs
      · exact hD.x_weight.nonneg e
      · exact sub_nonneg.2 (x_le_one hD c.1)
    · exact zero_le_one
  set φ : V n → Finset (Sym2 (V n)) → ℝ := fun v T =>
    treeLocal x par v T * ∏ e ∈ inc F v, fac v e (decide (e ∈ T)) with hφ
  refine ⟨φ, fun v T => mul_nonneg ((local_props hD hpar v).1 T) (prod_nonneg fun _ _ => fac0 _ _ _),
    fun v m g hm hg => ?_, fun S => ?_⟩
  · have e : tilt (inc F v) (φ v) m g =
        tilt (inc F v) (treeLocal x par v) (fun e b => fac v e b * m e b) g := by
      funext T
      unfold tilt
      simp only [hφ, prod_mul_distrib]
      ring
    rw [e]
    exact (local_props hD hpar v).2.2.2.1 _ g (fun e b => mul_nonneg (fac0 _ _ _) (hm e b)) hg
  · unfold gw treeW fweight
    simp only [hφ, prod_mul_distrib, ← hF]
    rw [div_eq_mul_inv]
    congr 1
    rw [← prod_inv_distrib, ← prod_fiberwise_of_maps_to (s := F) (t := univ) (g := own)
      (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun v _ => ?_
    have sub : F.filter (fun e => own e = v) ⊆ inc F v := by
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      exact mem_inc.2 ⟨h1, h2 ▸ own_mem e⟩
    rw [← prod_subset sub]
    · refine prod_congr rfl fun e he => ?_
      have me := sub he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      simp only [hfac, if_pos (And.intro h1 h2), mem_inter, me, and_true, decide_eq_true_eq]
    · intro e he hn
      have : ¬ (e ∈ F ∧ own e = v) := fun c => hn (mem_filter.2 c)
      simp only [hfac, if_neg this]

/-- **The concentration lemma for one rank** for the tree law: concentration of the degrees. -/
theorem treeW_mgf (a : V n → ℝ) :
    ∑ S ∈ (wsupp x).powerset, treeW x par S *
        Real.exp (∑ v, a v * (dg (wsupp x) v S - wdeg x v)) ≤
      Real.exp (∑ v, a v ^ 2 / 2) := by
  classical
  set F := wsupp x with hF
  obtain ⟨φ, φ0, φg, φw⟩ := gibbs hD hpar
  have hl := supp_loopless hD
  have ha := hD.x_forest
  set reg : V n → ℝ := fun v => if 1 < wdeg x v then 1 else 0 with hreg
  have s2 : ∀ v : V n, sgn v = 1 ∨ sgn v = -1 := fun v => by
    unfold sgn; split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  have σ1 : ∀ v : V n, sgn v * sgn v = 1 := fun v => by
    rcases s2 v with h | h <;> rw [h] <;> ring
  have σa : ∀ u v : V n, s(u, v) ∈ F → sgn v = -sgn u := fun u v h => by
    have := Combined.sgn_adj (mem_freeE.1 (supp_free hD h)).1
    rw [this, neg_neg]
  set X : V n → Finset (Sym2 (V n)) → ℝ := fun v S =>
    (1 - sgn v) / 2 + sgn v * (dg F v S - reg v) with hX
  set s := F.powerset.filter (fun S => treeW x par S ≠ 0) with hs
  have sums : ∀ f : Finset (Sym2 (V n)) → ℝ,
      ∑ S ∈ s, treeW x par S * f S = ∑ S ∈ F.powerset, treeW x par S * f S := by
    intro f
    exact sum_filter_of_ne fun S _ h c => h (by rw [c, zero_mul])
  have total : ∑ S ∈ s, treeW x par S = 1 := by
    have := sums (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; exact treeW_sum hD hpar
  have bit : ∀ v, ∀ S ∈ s, X v S = 0 ∨ X v S = 1 := by
    intro v S hS
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    have c := (local_props hD hpar v).2.2.2.2 _ (support_local hD hpar hS2 v)
    rw [← hF] at c
    have d : dg F v S = ((S ∩ inc F v).card : ℝ) := rfl
    have two : dg F v S - reg v = 0 ∨ dg F v S - reg v = 1 := by
      rw [d]
      simp only [hreg]
      by_cases r : 1 < wdeg x v
      · rw [if_pos r]
        obtain ⟨c1, c2⟩ := c.1 r
        have : (S ∩ inc F v).card = 1 ∨ (S ∩ inc F v).card = 2 := by omega
        rcases this with q | q <;> rw [q] <;> norm_num
      · rw [if_neg r]
        have c1 := c.2 r
        have : (S ∩ inc F v).card = 0 ∨ (S ∩ inc F v).card = 1 := by omega
        rcases this with q | q <;> rw [q] <;> norm_num
    simp only [hX]
    rcases s2 v with h | h <;> rcases two with q | q <;> rw [h, q] <;> norm_num
  have signed : ∀ S ∈ F.powerset, ∑ v, sgn v * dg F v S = 0 := by
    intro S hS
    rw [mem_powerset] at hS
    rw [signed_dg hS hl]
    refine sum_eq_zero fun e he => ?_
    have heF := hS he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun c => hl _ heF (Sym2.mk_isDiag_iff.2 c)
      rw [signed_edge hab univ (σa a b heF)]
      simp
  have csum : ∀ S ∈ s, treeW x par S ≠ 0 →
      ∑ v, X v S = ∑ v : V n, ((1 - sgn v) / 2 - sgn v * reg v) := by
    intro S hS _
    have e : ∀ v, X v S = ((1 - sgn v) / 2 - sgn v * reg v) + sgn v * dg F v S := fun v => by
      simp only [hX]; ring
    rw [sum_congr rfl fun v _ => e v, sum_add_distrib, signed S (mem_filter.1 hS).1, add_zero]
  have nc : ∀ (U : Finset (V n)) (β : V n → ℝ) (u v : V n), u ≠ v →
      wcov s (cw (treeW x par) X U β) (X u) (X v) ≤ 0 := by
    intro U β u v huv
    set g0 : V n → ℕ → ℝ := fun w c =>
      if w ∉ U → (1 - sgn w) / 2 + sgn w * ((c : ℝ) - reg w) = β w then 1 else 0 with hg0
    have g00 : ∀ w c, 0 ≤ g0 w c := fun w c => by simp only [hg0]; split_ifs <;> norm_num
    set φ' : V n → Finset (Sym2 (V n)) → ℝ := fun w T => φ w T * g0 w T.card with hφ'
    have gw' : ∀ S, gw F φ' S = cw (treeW x par) X U β S := by
      intro S
      have a : gw F φ' S = treeW x par S * ∏ w, g0 w (S ∩ inc F w).card := by
        rw [← φw S]
        simp only [gw, hφ', prod_mul_distrib, hF]
      have b : ∏ w, g0 w (S ∩ inc F w).card = if (∀ w ∉ U, X w S = β w) then 1 else 0 := by
        simp only [hg0]
        rw [prod_boole]
        simp only [mem_univ, forall_true_left]
        rfl
      rw [a, b]
      unfold cw
      split_ifs <;> ring
    have vanish : ∀ S ∈ F.powerset, S ∉ s → cw (treeW x par) X U β S = 0 := by
      intro S hS hn
      have : treeW x par S = 0 := by
        by_contra c
        exact hn (mem_filter.2 ⟨hS, c⟩)
      unfold cw
      rw [this, ite_self]
    have ext : ∀ f g : Finset (Sym2 (V n)) → ℝ,
        wcov s (cw (treeW x par) X U β) f g = wcov F.powerset (gw F φ') f g := by
      intro f g
      have e : ∀ h : Finset (Sym2 (V n)) → ℝ, ∑ S ∈ s, cw (treeW x par) X U β S * h S =
          ∑ S ∈ F.powerset, gw F φ' S * h S := by
        intro h
        rw [sum_congr rfl fun S (_ : S ∈ F.powerset) => by rw [gw' S]]
        exact sum_subset (filter_subset _ _) fun S hS hn => by rw [vanish S hS hn, zero_mul]
      have e1 := e (fun _ => 1)
      simp only [mul_one] at e1
      unfold wcov
      rw [e1, e f, e g, e (fun S => f S * g S)]
    have shift : wcov F.powerset (gw F φ') (X u) (X v) =
        sgn u * sgn v * wcov F.powerset (gw F φ') (dg F u) (dg F v) := by
      set cu := (1 - sgn u) / 2 - sgn u * reg u with hcu
      set cv := (1 - sgn v) / 2 - sgn v * reg v with hcv
      have eu : X u = fun S => sgn u * dg F u S + cu := by
        funext S; simp only [hX, hcu]; ring
      have ev : X v = fun S => sgn v * dg F v S + cv := by
        funext S; simp only [hX, hcv]; ring
      rw [← wcov_mul_mul, eu, ev]
      unfold wcov
      have a1 : ∀ (f : Finset (Sym2 (V n)) → ℝ) (c : ℝ), ∑ S ∈ F.powerset, gw F φ' S * (f S + c) =
          (∑ S ∈ F.powerset, gw F φ' S * f S) + c * ∑ S ∈ F.powerset, gw F φ' S := by
        intro f c
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      have a2 : ∀ (f g : Finset (Sym2 (V n)) → ℝ) (c d : ℝ),
          ∑ S ∈ F.powerset, gw F φ' S * ((f S + c) * (g S + d)) =
          (∑ S ∈ F.powerset, gw F φ' S * (f S * g S)) + d * (∑ S ∈ F.powerset, gw F φ' S * f S) +
            c * (∑ S ∈ F.powerset, gw F φ' S * g S) + c * d * ∑ S ∈ F.powerset, gw F φ' S := by
        intro f g c d
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [a1, a1, a2]; ring
    rw [ext, shift]
    exact deg_cov_nonpos hl ha (fun w T => mul_nonneg (φ0 w T) (g00 _ _))
      (fun w => (φg w).degFactor (g0 w) (g00 w)) sgn σ1 σa huv
  have key := reveal (s := s) (w := treeW x par) (X := X) (fun S _ => treeW_nonneg hD hpar S) bit
    csum nc (fun v => a v * sgn v)
  rw [total, one_mul, sums] at key
  have mean : ∀ v, ∑ S ∈ s, treeW x par S * X v S = (1 - sgn v) / 2 + sgn v * (wdeg x v - reg v) := by
    intro v
    rw [sums]
    have : ∀ S, treeW x par S * X v S =
        ((1 - sgn v) / 2 - sgn v * reg v) * treeW x par S + sgn v * (treeW x par S * dg F v S) :=
      fun S => by simp only [hX]; ring
    rw [sum_congr rfl fun S _ => this S, sum_add_distrib, ← mul_sum, ← mul_sum, treeW_sum hD hpar,
      tree_mean hD hpar]
    ring
  have term : ∀ S v, a v * sgn v * (X v S - (∑ S ∈ s, treeW x par S * X v S) / 1) =
      a v * (dg F v S - wdeg x v) := by
    intro S v
    rw [mean, div_one]
    simp only [hX]
    linear_combination (a v * (dg F v S - wdeg x v)) * σ1 v
  have sq : ∀ v, (a v * sgn v) ^ 2 = a v ^ 2 := fun v => by rw [mul_pow, sq (sgn v), σ1, mul_one]
  simp only [term, sq] at key
  exact key

/-- **The boundary concentration lemma** for the tree law. -/
theorem treeW_bal (S0 : Finset (V n)) (t : ℝ) :
    ∑ S ∈ (wsupp x).powerset, treeW x par S *
        Real.exp (t * ∑ v ∈ S0, sgn v * (dg (wsupp x) v S - wdeg x v)) ≤
      Real.exp (t ^ 2 * (bdry (wsupp x) S0).card / 8) := by
  obtain ⟨φ, φ0, φg, φw⟩ := gibbs hD hpar
  have σ1 : ∀ v : V n, sgn v * sgn v = 1 := fun v => by unfold sgn; split_ifs <;> ring
  have σa : ∀ u v : V n, s(u, v) ∈ wsupp x → sgn v = -sgn u := fun u v h => by
    have := Combined.sgn_adj (mem_freeE.1 (supp_free hD h)).1
    rw [this, neg_neg]
  have := mgf_boundary (supp_loopless hD) hD.x_forest φ0 φg sgn σ1 σa S0
    (by simp only [φw]; exact treeW_sum hD hpar) (fun v => wdeg x v)
    (fun v => by simp only [φw]; exact tree_mean hD hpar v) t
  simpa only [φw] using this

end Datum

end Combined.Draw
