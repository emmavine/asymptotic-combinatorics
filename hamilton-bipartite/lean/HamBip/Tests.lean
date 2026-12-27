module

public import HamBip.Relation
public import Intercalates.Tests

/-!
# Exact values, `n = 2, 3, 4, 5`

`numHamDecomp n = 1, 6, 36, 5760`, computed in the kernel of Lean (`decide +kernel`) through `numHamPairs_std`: the first row of the
squares may be the identity. The same values are given by the independent program of the article (`program/exact_count.cpp`).
-/

@[expose] public section

namespace HamBip

open Finset Equiv LatinSeq
open OneFactorizations (Apart)
open scoped Classical

variable {n : ℕ}

/-! ## A decidable form -/

/-- The orbit of one column is everything. -/
def Orb (z : Fin n) (σ τ : Perm (Fin n)) : Prop := ∀ d, ∃ i : Fin n, (fun c => σ.symm (τ c))^[i] z = d

instance decOrb (z : Fin n) (σ τ : Perm (Fin n)) : Decidable (Orb z σ τ) := by unfold Orb; infer_instance

theorem isHam_iff (z : Fin n) (σ τ : Perm (Fin n)) : IsHam σ τ ↔ Orb z σ τ := by
  have it : ∀ i : ℕ, ((σ⁻¹ * τ) ^ i : Perm (Fin n)) z = (fun c => σ.symm (τ c))^[i] z := fun i => by
    rw [← Perm.iterate_eq_pow]; rfl
  constructor
  · intro h d
    obtain ⟨i, hi⟩ := (h z d).exists_nat_pow_eq
    rw [it] at hi
    set f : Fin n → Fin n := fun c => σ.symm (τ c) with hf
    have per : 0 < Function.minimalPeriod f z := by
      refine Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf (σ⁻¹ * τ), orderOf_pos _, ?_⟩
      change f^[orderOf (σ⁻¹ * τ)] z = z
      rw [← it, pow_orderOf_eq_one]; rfl
    have small : Function.minimalPeriod f z ≤ n := by
      have := Function.minimalPeriod_le_card (f := f) (x := z)
      rwa [Fintype.card_fin] at this
    refine ⟨⟨i % Function.minimalPeriod f z, (Nat.mod_lt _ per).trans_le small⟩, ?_⟩
    change f^[i % Function.minimalPeriod f z] z = d
    rw [Function.iterate_mod_minimalPeriod_eq]; exact hi
  · intro h
    have reach : ∀ d, (σ⁻¹ * τ).SameCycle z d := fun d => by
      obtain ⟨i, hi⟩ := h d
      exact ⟨(i : ℕ), by rw [zpow_natCast, it]; exact hi⟩
    exact fun c d => (reach c).symm.trans (reach d)

theorem isHam_mul (a σ τ : Perm (Fin n)) : IsHam (a * σ) (a * τ) ↔ IsHam σ τ := by
  unfold IsHam
  rw [show (a * σ)⁻¹ * (a * τ) = σ⁻¹ * τ by group]

theorem apart_mul (a σ τ : Perm (Fin n)) : Apart (a * σ) (a * τ) ↔ Apart σ τ := by simp [Apart]

/-! ## One pair (`n = 2, 3`) -/

theorem card_lists_one (z : Fin n) : (lists n 1).card = ((univ : Finset (Perm (Fin n) × Perm (Fin n))).filter fun p => Orb z p.1 p.2).card := by
  refine card_bij' (fun P _ => P 0) (fun p _ => fun _ => p) (fun P hP => ?_) (fun p hp => ?_) (fun P _ => ?_) fun _ _ => rfl
  · exact mem_filter.2 ⟨mem_univ _, (isHam_iff z _ _).1 ((mem_filter.1 hP).2.1 0)⟩
  · exact mem_filter.2 ⟨mem_univ _, fun _ => (isHam_iff z _ _).2 (mem_filter.1 hp).2, fun i j ij => absurd (Subsingleton.elim i j) ij⟩
  · funext i; rw [Subsingleton.elim i 0]

theorem numHamPairs_two : numHamPairs 2 (std 2) = 2 := by
  rw [card_lists_latin le_rfl]; refine (card_lists_one 0).trans ?_; decide +kernel

theorem numHamPairs_three : numHamPairs 3 (std 3) = 12 := by
  rw [card_lists_latin (by norm_num)]; refine (card_lists_one 0).trans ?_; decide +kernel

/-! ## Two pairs (`n = 4, 5`): the first row is the identity, the other rows are in a table -/

/-- The value of three rows which follow the identity. -/
def ok (z : Fin n) (τ σ' τ' : Perm (Fin n)) : Prop := Orb z 1 τ ∧ (Apart 1 σ' ∧ Apart τ σ') ∧ (Apart 1 τ' ∧ Apart τ τ') ∧ Orb z σ' τ'

theorem card_lists_two (z : Fin n) (hn : 2 ≤ n) :
    (lists n 2).card = n.factorial * ((univ : Finset (Perm (Fin n) × Perm (Fin n) × Perm (Fin n))).filter fun t => ok z t.1 t.2.1 t.2.2).card := by
  have c : n.factorial = (univ : Finset (Perm (Fin n))).card := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [c, ← card_product]
  refine card_bij' (fun P _ => ((P 0).1, (P 0).1⁻¹ * (P 0).2, (P 0).1⁻¹ * (P 1).1, (P 0).1⁻¹ * (P 1).2))
    (fun q _ => ![(q.1, q.1 * q.2.1), (q.1 * q.2.2.1, q.1 * q.2.2.2)]) (fun P hP => ?_) (fun q hq => ?_) (fun P _ => ?_) fun q _ => ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hP).2
    refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have d := disjoint_gr.1 (h2 0 1 (by decide))
    have one : (1 : Perm (Fin n)) = (P 0).1⁻¹ * (P 0).1 := (inv_mul_cancel _).symm
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [← isHam_iff, one, isHam_mul]; exact h1 0
    · rw [one, apart_mul]; exact d.1.1
    · rw [apart_mul]; exact d.2.1
    · rw [one, apart_mul]; exact d.1.2
    · rw [apart_mul]; exact d.2.2
    · rw [← isHam_iff, isHam_mul]; exact h1 1
  · obtain ⟨a, τ, σ', τ'⟩ := q
    obtain ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ := (mem_filter.1 (mem_product.1 hq).2).2
    have dis : Disjoint (gr a (a * τ)) (gr (a * σ') (a * τ')) := by
      rw [disjoint_gr]
      nth_rewrite 1 [← mul_one a]; nth_rewrite 3 [← mul_one a]
      simp only [apart_mul]; exact ⟨⟨h2, h4⟩, h3, h5⟩
    refine mem_filter.2 ⟨mem_univ _, fun i => ?_, fun i j ij => ?_⟩
    · fin_cases i
      · change IsHam a (a * τ); nth_rewrite 1 [← mul_one a]; rw [isHam_mul]; exact (isHam_iff z _ _).2 h1
      · change IsHam (a * σ') (a * τ'); rw [isHam_mul]; exact (isHam_iff z _ _).2 h6
    · fin_cases i <;> fin_cases j
      exacts [absurd rfl ij, dis, dis.symm, absurd rfl ij]
  · funext i
    fin_cases i
    · exact Prod.ext rfl (mul_inv_cancel_left _ _)
    · exact Prod.ext (mul_inv_cancel_left _ _) (mul_inv_cancel_left _ _)
  · obtain ⟨a, τ, σ', τ'⟩ := q
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> exact inv_mul_cancel_left _ _

/-- The same number, with the rows in a table. -/
def tab {d : ℕ} (z : Fin n) (P : Fin d → Perm (Fin n)) : ℕ :=
  ∑ a, if Orb z 1 (P a) then ∑ b, if Apart (P a) (P b) then ∑ c, if Apart (P a) (P c) ∧ Orb z (P b) (P c) then 1 else 0 else 0 else 0

theorem card_table (z : Fin n) (hn : 2 ≤ n) {d : ℕ} (P : Fin d → Perm (Fin n)) (inj : Function.Injective P) (far : ∀ i, Apart 1 (P i))
    (all : ∀ b, Apart 1 b → ∃ i, P i = b) :
    ((univ : Finset (Perm (Fin n) × Perm (Fin n) × Perm (Fin n))).filter fun t => ok z t.1 t.2.1 t.2.2).card = tab z P := by
  have e : tab z P = ((univ : Finset (Fin d × Fin d × Fin d)).filter fun t => ok z (P t.1) (P t.2.1) (P t.2.2)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases h1 : Orb z 1 (P a)
    · rw [if_pos h1]
      refine sum_congr rfl fun b _ => ?_
      by_cases h2 : Apart (P a) (P b)
      · rw [if_pos h2]
        refine sum_congr rfl fun c _ => if_congr ?_ rfl rfl
        exact ⟨fun h => ⟨h1, ⟨far b, h2⟩, ⟨far c, h.1⟩, h.2⟩, fun h => ⟨h.2.2.1.2, h.2.2.2⟩⟩
      · rw [if_neg h2]; exact (sum_eq_zero fun c _ => if_neg fun h => h2 h.2.1.2).symm
    · rw [if_neg h1]; exact (sum_eq_zero fun b _ => sum_eq_zero fun c _ => if_neg fun h => h1 h.1).symm
  rw [e]
  refine (card_bij (fun t _ => (P t.1, P t.2.1, P t.2.2)) (fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩)
    (fun s _ t _ h => ?_) fun t ht => ?_).symm
  · obtain ⟨h1, h⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    exact Prod.ext (inj h1) (Prod.ext (inj h2) (inj h3))
  · have h := (mem_filter.1 ht).2
    obtain ⟨a, ha⟩ := all t.1 (((isHam_iff z _ _).2 h.1).apart hn)
    obtain ⟨b, hb⟩ := all t.2.1 h.2.1.1
    obtain ⟨c, hc⟩ := all t.2.2 h.2.2.1.1
    refine ⟨(a, b, c), mem_filter.2 ⟨mem_univ _, ?_⟩, Prod.ext ha (Prod.ext hb hc)⟩
    change ok z (P a) (P b) (P c); rw [ha, hb, hc]; exact h

/-- A permutation given by the digits of a number. -/
def dig (n : ℕ) [NeZero n] (x : ℕ) (c : Fin n) : Fin n := ⟨x / n ^ (c : ℕ) % n, Nat.mod_lt _ (NeZero.pos n)⟩

def P4 (i : Fin 9) : Perm (Fin 4) where
  toFun := dig 4 (([177, 57, 141, 114, 78, 30, 147, 75, 27] : List ℕ).getD i 0)
  invFun := dig 4 (([177, 147, 114, 141, 78, 75, 57, 30, 27] : List ℕ).getD i 0)
  left_inv := by revert i; decide +kernel
  right_inv := by revert i; decide +kernel

/-- The permutations of 5 points without fixed point. -/
def L5 : List ℕ := [
  586, 1986, 1766, 366, 2146, 1346, 1202, 2102, 542, 742, 1922, 222, 1778, 978, 1138, 238, 1398, 298, 2154, 1454, 
  2014, 714, 894, 1294, 1826, 2226, 2386, 1366, 346, 2402, 1142, 242, 2022, 722, 1478, 538, 738, 898, 1298, 954, 
  1914, 214, 1394, 294]

/-- Their inverses. -/
def J5 : List ℕ := [
  2154, 1778, 2102, 1454, 1202, 978, 2146, 1766, 2014, 1398, 1138, 894, 1986, 1346, 1922, 1294, 742, 714, 586, 
  366, 542, 298, 222, 238, 2226, 1826, 2402, 1478, 954, 2386, 2022, 1394, 1142, 898, 1366, 1914, 1298, 722, 738, 
  346, 538, 294, 242, 214]

def P5 (i : Fin 44) : Perm (Fin 5) where
  toFun := dig 5 (L5.getD i 0)
  invFun := dig 5 (J5.getD i 0)
  left_inv := by revert i; decide +kernel
  right_inv := by revert i; decide +kernel

theorem numHamPairs_four : numHamPairs 4 (std 4) = 288 := by
  rw [card_lists_latin (by norm_num)]
  refine (card_lists_two 0 (by norm_num)).trans ?_
  rw [card_table 0 (by norm_num) P4 (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- The number of pairs `(b, c)` of rows for a given second row. -/
def inner (a : Fin 44) : ℕ :=
  if Orb 0 1 (P5 a) then ∑ b, if Apart (P5 a) (P5 b) then ∑ c, if Apart (P5 a) (P5 c) ∧ Orb 0 (P5 b) (P5 c) then 1 else 0 else 0 else 0

/-- One evaluation for each row, so that the memory is released. -/
theorem inner_eq (a : Fin 44) : inner a = if (a : ℕ) < 24 then 16 else 0 := by
  fin_cases a <;> decide +kernel

theorem numHamPairs_five : numHamPairs 5 (std 5) = 46080 := by
  rw [card_lists_latin (by norm_num)]
  refine (card_lists_two 0 (by norm_num)).trans ?_
  rw [card_table 0 (by norm_num) P5 (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)]
  have e : tab 0 P5 = ∑ a : Fin 44, if (a : ℕ) < 24 then 16 else 0 := sum_congr rfl fun a _ => inner_eq a
  rw [e]
  decide +kernel

/-! ## The number of decompositions -/

theorem numHamDecomp_small : numHamDecomp 2 = 1 ∧ numHamDecomp 3 = 6 ∧ numHamDecomp 4 = 36 ∧ numHamDecomp 5 = 5760 := by
  have h2 := numHamPairs_std (n := 2) le_rfl
  have h3 := numHamPairs_std (n := 3) (by norm_num)
  have h4 := numHamPairs_std (n := 4) (by norm_num)
  have h5 := numHamPairs_std (n := 5) (by norm_num)
  rw [numHamPairs_two] at h2; rw [numHamPairs_three] at h3; rw [numHamPairs_four] at h4; rw [numHamPairs_five] at h5
  norm_num [Nat.factorial] at h2 h3 h4 h5
  omega

/-- `n = 4`: the pairs `{0, 1}`, `{2, 3}` of rows are Hamiltonian for one half of the 576 squares. -/
theorem half_four : numHamPairs 4 (std 4) = 288 ∧ numLatin 4 = 576 := by
  refine ⟨numHamPairs_four, ?_⟩
  have h := Intercalates.distribution_four.1
  unfold Intercalates.latinSquares at h
  unfold numLatin
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert h

end HamBip
