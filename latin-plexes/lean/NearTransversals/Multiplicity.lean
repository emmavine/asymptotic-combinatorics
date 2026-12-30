module

public import NearTransversals.PushLaw
public import NearTransversals.Histogram

@[expose] public section

/-! Recovering the complete histogram and the isolated letters from row supports. -/

namespace NearTransversals.Reveal

open Finset Words
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

def copies (k : ℕ) (S : Finset L) := if Repeated k S then k else 1

def multiplicity (k : I → ℕ) (A : I → Finset L) (x : L) :=
  ∑ i ∈ owners A x, copies (k i) (A i)

variable {A : I → Finset L} {k : I → ℕ} {x : L} {i : I}

theorem copies_pos (k : ℕ) (S : Finset L) : 1 ≤ copies k S := by
  rw [copies]
  split
  · exact (‹Repeated k S›.1).le
  · exact le_rfl

theorem copies_one {v : ℕ} {S : Finset L} : copies v S = 1 ↔ ¬ Repeated v S := by
  by_cases h : Repeated v S
  · simp [copies,h,h.1.ne']
  · simp [copies,h]

theorem Shape.card_mul_copies {v : ℕ} {S : Finset L} (h : Shape v S) : S.card * copies v S = v := by
  by_cases hr : Repeated v S
  · simp [copies, hr, hr.2]
  · rw [copies_one.mpr hr, mul_one]
    exact h.2.2.resolve_right hr

theorem multiplicity_ge (k : I → ℕ) (A : I → Finset L) (x : L) :
    (owners A x).card ≤ multiplicity k A x := by
  simpa only [multiplicity, sum_const, smul_eq_mul, mul_one] using sum_le_sum
    (s := owners A x) fun i _ => copies_pos (k i) (A i)

theorem multiplicity_one :
    multiplicity k A x = 1 ↔ ∃ i, x ∈ isolated (k i) A i := by
  constructor
  · intro he
    have hc : (owners A x).card = 1 := by
      have hh := multiplicity_ge k A x
      have hn : (owners A x).card ≠ 0 := by
        intro hz
        simp [multiplicity,card_eq_zero.mp hz] at he
      omega
    obtain ⟨i,hi⟩ := card_eq_one.mp hc
    have hm : i ∈ owners A x := by rw [hi]; simp
    rw [multiplicity,hi,sum_singleton,copies_one] at he
    exact ⟨i,by rw [isolated,if_neg he]; exact mem_lone.mpr ⟨mem_owners.mp hm,hc⟩⟩
  · rintro ⟨i,hi⟩
    rw [isolated] at hi
    split at hi
    · simp at hi
    · rwa [multiplicity,lone_owner hi,sum_singleton,copies_one]

theorem isolated_lone (hx : x ∈ isolated (k i) A i) : x ∈ lone A i := by
  unfold isolated at hx
  split at hx
  · simp at hx
  · exact hx

theorem isolated_disjoint (k : I → ℕ) (A : I → Finset L) :
    Set.PairwiseDisjoint (↑(univ : Finset I) : Set I) (fun i => isolated (k i) A i) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro x hi hj
  have he := (lone_owner (isolated_lone hi)).symm.trans (lone_owner (isolated_lone hj))
  exact hij (singleton_inj.mp he)

theorem isolated_union (k : I → ℕ) (A : I → Finset L) :
    singles (multiplicity k A) = univ.biUnion (fun i => isolated (k i) A i) := by
  ext x
  simp only [mem_singles,multiplicity_one,mem_biUnion,mem_univ,true_and]

theorem charge_eq (β : ℝ) (D : L → ℝ) (k : I → ℕ) (A : I → Finset L) :
    chargeProduct β D k A = ∏ x ∈ singles (multiplicity k A), (β+D x) := by
  rw [isolated_union,prod_biUnion (isolated_disjoint k A)]
  rfl

theorem single_card (k : I → ℕ) (A : I → Finset L) :
    (singles (multiplicity k A)).card = ∑ i, (isolated (k i) A i).card := by
  rw [isolated_union,card_biUnion (isolated_disjoint k A)]

theorem Ordinary.length (h : Ordinary k A) : Words.length (multiplicity k A) = ∑ i, k i := by
  simp only [Words.length, multiplicity, owners, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show univ.filter (fun x => x ∈ A i) = A i by ext; simp,
    sum_const, smul_eq_mul]
  exact (h i).card_mul_copies

theorem Ordinary.total (h : Ordinary k A) :
    Words.length (multiplicity k A) ≤ 3 * Fintype.card I := by
  rw [h.length]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => (h i).2.1)

end

end NearTransversals.Reveal
