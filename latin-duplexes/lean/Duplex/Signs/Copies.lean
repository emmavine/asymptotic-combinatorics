module

public import Duplex.Signs.Points

@[expose] public section

/-!
# Copies of letters

`letter i x` is the letter of which `x` is a copy. Every letter has at most two copies and the weight of a triple of
copies depends on the three letters only. The involution and the signs of `Twins` are constructed from `letter`.
-/

namespace Duplex.Signs
open Finset Function Duplex
open scoped BigOperators Classical

noncomputable section

structure Copies (m : ℕ) (β : Type) where
  letter : Fin 3 → Fin m → β
  few : ∀ i b, #{x | letter i x = b} ≤ 2
  weight : Triple m → ℝ
  flat : ∀ e f, (∀ i, letter i (e i) = letter i (f i)) → weight e = weight f

variable {m : ℕ} {β : Type}

namespace Copies
variable (C : Copies m β)

theorem unique {i : Fin 3} {x y z : Fin m} (hy : C.letter i y = C.letter i x) (hz : C.letter i z = C.letter i x)
    (h1 : y ≠ x) (h2 : z ≠ x) : y = z := by
  by_contra h
  have h3 : ({x, y, z} : Finset (Fin m)) ⊆ ({w | C.letter i w = C.letter i x} : Finset (Fin m)) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [*]
  have h4 := (card_le_card h3).trans (C.few i _)
  rw [card_eq_three.mpr ⟨x, y, z, h1.symm, h2.symm, h, rfl⟩] at h4
  omega

def other (i : Fin 3) (x : Fin m) : Fin m :=
  if h : ∃ y, C.letter i y = C.letter i x ∧ y ≠ x then h.choose else x

theorem letter_other (i : Fin 3) (x : Fin m) : C.letter i (C.other i x) = C.letter i x := by
  unfold other
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

theorem other_eq {i : Fin 3} {x y : Fin m} (h : C.letter i y = C.letter i x) (hy : y ≠ x) : C.other i x = y := by
  have h1 : ∃ y, C.letter i y = C.letter i x ∧ y ≠ x := ⟨y, h, hy⟩
  unfold other
  rw [dif_pos h1]
  exact C.unique h1.choose_spec.1 h h1.choose_spec.2 hy

theorem other_other (i : Fin 3) (x : Fin m) : C.other i (C.other i x) = x := by
  by_cases h : C.other i x = x
  · rw [h, h]
  · exact C.other_eq (C.letter_other i x).symm (Ne.symm h)

def twins : Twins m where
  twin := C.other
  invol := C.other_other
  sign i x := if C.other i x = x then 0 else if x < C.other i x then 1 else -1
  sign_twin i x := by
    rw [C.other_other]
    by_cases h : C.other i x = x
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h)]
      rcases lt_or_gt_of_ne h with h1 | h1
      · rw [if_pos h1, if_neg (not_lt.mpr h1.le)]; norm_num
      · rw [if_neg (not_lt.mpr h1.le), if_pos h1]
  sign_sq i x := by split_ifs <;> norm_num

/-- The cell under a triple of copies. -/
def cell (e : Triple m) : Fin 3 → β := fun i => C.letter i (e i)

theorem cell_flip (i : Fin 3) (e : Triple m) : C.cell (C.twins.flip i e) = C.cell e := by
  funext j
  by_cases h : j = i
  · subst h; exact (congrArg _ (C.twins.flip_same j e)).trans (C.letter_other j (e j))
  · exact congrArg _ (C.twins.flip_other h e)

def value (b : Bool) : ℝ := if b then 1 else -1

/-- The law painted with one sign on each cell. -/
def color (η : ℝ) (s : (Fin 3 → β) → Bool) : Triple m → ℝ :=
  paint C.twins η (fun e => value (s (C.cell e))) C.weight

theorem colored {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4) (hw : ∀ e, 0 ≤ C.weight e) (s : (Fin 3 → β) → Bool) :
    Colored C.twins η (fun e => value (s (C.cell e))) C.weight where
  flat i e := C.flat _ _ fun j => congrFun (C.cell_flip i e) j
  colors i e := by
    change value _ = value _
    rw [C.cell_flip]
  sign e := by unfold value; split_ifs <;> simp
  nonneg := h0
  small := h1
  weight := hw

/-- Two triples with no common copy over the same cell have opposite signs. -/
theorem signs_opposite {e f : Triple m} (h : C.cell e = C.cell f) (hd : ∀ i, e i ≠ f i) :
    signs C.twins f = -signs C.twins e ∧ signs C.twins e ^ 2 = 1 := by
  have h1 : ∀ i, f i = C.twins.twin i (e i) := fun i => (C.other_eq (congrFun h i).symm (hd i).symm).symm
  have h2 : ∀ i, C.twins.twin i (e i) ≠ e i := fun i => by rw [← h1]; exact (hd i).symm
  constructor
  · rw [signs, signs]
    simp only [h1, C.twins.sign_twin, Fin.prod_univ_three]
    ring
  · rw [signs, ← prod_pow]
    exact prod_eq_one fun i _ => by rw [C.twins.sign_sq, if_neg (h2 i)]

/-- Three triples of one diagonal. -/
def entry (σ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) (a : Fin m) : Triple m := ![a, σ.1 a, σ.2 a]

theorem entry_ne (σ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) {a b : Fin m} (h : a ≠ b) (i : Fin 3) :
    entry σ a i ≠ entry σ b i := by
  fin_cases i
  · exact h
  · exact fun h1 => h (σ.1.injective h1)
  · exact fun h1 => h (σ.2.injective h1)

/-- Mean over the sign of one cell. -/
theorem cell_sum {η : ℝ} (σ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) (x : Fin 3 → β) :
    (∑ b : Bool, ∏ a : Fin m with C.cell (entry σ a) = x, (1 + η * (value b * signs C.twins (entry σ a)))) =
      if ∃ a b, a ≠ b ∧ C.cell (entry σ a) = x ∧ C.cell (entry σ b) = x then 2 * (1 - η ^ 2) else 2 := by
  have hc : #{a : Fin m | C.cell (entry σ a) = x} ≤ 2 := by
    refine (card_le_card fun a ha => ?_).trans (C.few 0 (x 0))
    rw [mem_filter] at ha ⊢
    exact ⟨mem_univ _, congrFun ha.2 0⟩
  split_ifs with h
  · obtain ⟨a, b, hab, ha, hb⟩ := h
    have hp : #({a, b} : Finset (Fin m)) = 2 := card_pair hab
    have hs : ({a, b} : Finset (Fin m)) = ({a | C.cell (entry σ a) = x} : Finset (Fin m)) := by
      refine eq_of_subset_of_card_le (fun c hc => ?_) (by rw [hp]; exact hc)
      rw [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [*]
    obtain ⟨h1, h2⟩ := C.signs_opposite (ha.trans hb.symm) fun i => entry_ne σ hab i
    simp only [← hs, prod_pair hab, h1, Fintype.sum_bool, value]
    norm_num
    linear_combination (-2 * η ^ 2) * h2
  · push Not at h
    have h1 : #{a : Fin m | C.cell (entry σ a) = x} ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      exact h a b hab (mem_filter.mp ha).2 (mem_filter.mp hb).2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1
    · rw [card_eq_zero.mp h1]; simp
    · obtain ⟨a, ha⟩ := card_eq_one.mp h1
      simp only [ha, prod_singleton, Fintype.sum_bool, value]
      norm_num; ring

variable [Fintype β]

/-- Mean of a product over the signs of all the cells. -/
theorem sign_sum (η : ℝ) (σ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :
    (∑ s : (Fin 3 → β) → Bool, ∏ a, (1 + η * (value (s (C.cell (entry σ a))) * signs C.twins (entry σ a)))) =
      ∏ x : Fin 3 → β, if ∃ a b, a ≠ b ∧ C.cell (entry σ a) = x ∧ C.cell (entry σ b) = x
        then 2 * (1 - η ^ 2) else 2 := by
  simp only [← C.cell_sum]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [← prod_fiberwise univ (fun a => C.cell (entry σ a))]
  refine prod_congr rfl fun x _ => prod_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

/-- Without a simple diagonal the mean of the painted sums is at most `1 - η²` times the original sum. -/
theorem mean_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4) (hw : ∀ e, 0 ≤ C.weight e)
    (hno : ∀ σ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), (∀ a, C.weight (entry σ a) ≠ 0) →
      ¬Injective fun a => C.cell (entry σ a)) :
    ∑ s : (Fin 3 → β) → Bool, diagonals (C.color η s) ≤
      Fintype.card ((Fin 3 → β) → Bool) * ((1 - η ^ 2) * diagonals C.weight) := by
  have hη : 0 ≤ 1 - η ^ 2 := by nlinarith
  have hcard : (Fintype.card ((Fin 3 → β) → Bool) : ℝ) = ∏ _x : Fin 3 → β, (2 : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, prod_const, card_univ]; push_cast; rfl
  have key : ∀ σ : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
      ∑ s : (Fin 3 → β) → Bool, ∏ a, C.color η s (entry σ a) ≤
        Fintype.card ((Fin 3 → β) → Bool) * ((1 - η ^ 2) * ∏ a, C.weight (entry σ a)) := by
    intro σ
    have h2 : ∑ s : (Fin 3 → β) → Bool, ∏ a, C.color η s (entry σ a) = (∏ a, C.weight (entry σ a)) *
        ∑ s : (Fin 3 → β) → Bool, ∏ a, (1 + η * (value (s (C.cell (entry σ a))) * signs C.twins (entry σ a))) := by
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by rw [← prod_mul_distrib]; rfl
    rw [h2, sign_sum]
    by_cases hz : ∃ a, C.weight (entry σ a) = 0
    · obtain ⟨a, ha⟩ := hz
      rw [prod_eq_zero (mem_univ a) ha]; simp
    push Not at hz
    have h3 := hno σ hz
    simp only [Injective, not_forall] at h3
    obtain ⟨a, b, hab, hne⟩ := h3
    have h4 : (∏ x : Fin 3 → β, if ∃ a b, a ≠ b ∧ C.cell (entry σ a) = x ∧ C.cell (entry σ b) = x
        then 2 * (1 - η ^ 2) else 2) ≤ Fintype.card ((Fin 3 → β) → Bool) * (1 - η ^ 2) := by
      rw [hcard, ← mul_prod_erase _ _ (mem_univ (C.cell (entry σ a))), if_pos ⟨a, b, hne, rfl, hab.symm⟩,
        ← mul_prod_erase (univ : Finset (Fin 3 → β)) _ (mem_univ (C.cell (entry σ a)))]
      have h5 : (∏ x ∈ univ.erase (C.cell (entry σ a)),
          if ∃ a b, a ≠ b ∧ C.cell (entry σ a) = x ∧ C.cell (entry σ b) = x then 2 * (1 - η ^ 2) else 2) ≤
          ∏ x ∈ univ.erase (C.cell (entry σ a)), (2 : ℝ) := by
        refine prod_le_prod₀ (fun x _ => by split_ifs <;> positivity) fun x _ => ?_
        split_ifs
        · nlinarith [sq_nonneg η]
        · exact le_rfl
      nlinarith [mul_le_mul_of_nonneg_left h5 hη]
    calc _ ≤ (∏ a, C.weight (entry σ a)) * (Fintype.card ((Fin 3 → β) → Bool) * (1 - η ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (prod_nonneg fun a _ => hw _)
      _ = _ := by ring
  simp only [diagonals]
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_le_sum fun σ _ => key σ

end Copies

end

end Duplex.Signs
