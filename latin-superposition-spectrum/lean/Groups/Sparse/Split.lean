module

public import Mathlib

/-!
# Random partitions (by counting functions), and the distribution of sums over formal rows
-/

@[expose] public section

namespace Groups.Lists

open Finset

section Count

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

/-- The functions with the value `k` on `Q`. -/
lemma card_const (Q : Finset V) (k : Fin m) :
    (univ.filter fun f : V → Fin m => ∀ v ∈ Q, f v = k).card * m ^ Q.card = m ^ Fintype.card V := by
  have e : (univ.filter fun f : V → Fin m => ∀ v ∈ Q, f v = k) =
      Fintype.piFinset fun v => if v ∈ Q then {k} else univ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun v => ?_
    by_cases h : v ∈ Q <;> simp [h]
  rw [e, Fintype.card_piFinset]
  have e2 : ∀ v, (if v ∈ Q then ({k} : Finset (Fin m)) else univ).card = if v ∈ Q then 1 else m := by
    intro v; split_ifs <;> simp
  rw [prod_congr rfl fun v _ => e2 v, prod_ite, prod_const_one, one_mul, prod_const, ← pow_add]
  congr 1
  have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => v ∈ Q)
  rw [filter_mem_eq_inter, univ_inter, card_univ] at this
  omega

/-- Few functions take the value `k` at least `q` times on `A`. -/
lemma card_bad (hm : 0 < m) (A : Finset V) (q : ℕ) (k : Fin m) :
    ((univ.filter fun f : V → Fin m => q ≤ (A.filter fun v => f v = k).card).card : ℝ) ≤
      (A.card.choose q : ℝ) / (m : ℝ) ^ q * (m : ℝ) ^ Fintype.card V := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have cov : (univ.filter fun f : V → Fin m => q ≤ (A.filter fun v => f v = k).card) ⊆
      (A.powersetCard q).biUnion fun Q => univ.filter fun f : V → Fin m => ∀ v ∈ Q, f v = k := by
    intro f hf
    obtain ⟨Q, h1, h2⟩ := exists_subset_card_eq (mem_filter.1 hf).2
    refine mem_biUnion.2 ⟨Q, mem_powersetCard.2 ⟨h1.trans (filter_subset _ _), h2⟩, mem_filter.2 ⟨mem_univ _, fun v hv => ?_⟩⟩
    exact (mem_filter.1 (h1 hv)).2
  have one : ∀ Q ∈ A.powersetCard q, ((univ.filter fun f : V → Fin m => ∀ v ∈ Q, f v = k).card : ℝ) =
      (m : ℝ) ^ Fintype.card V / (m : ℝ) ^ q := by
    intro Q hQ
    rw [eq_div_iff (pow_pos m0 _).ne', ← (mem_powersetCard.1 hQ).2]
    exact_mod_cast card_const Q k
  refine (Nat.cast_le.2 ((card_le_card cov).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, sum_congr rfl one, sum_const, card_powersetCard, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- **Random partition** of `V` into `m` parts: small parts, which meet each set `S a` in few points. -/
theorem exists_split {T : Type} (s : Finset T) (S : T → Finset V) {t l σ : ℕ} (hm : 0 < m) (hS : ∀ a ∈ s, (S a).card ≤ σ)
    (h : (m : ℝ) * (((Fintype.card V).choose t : ℝ) / (m : ℝ) ^ t) + s.card * (m * ((σ.choose l : ℝ) / (m : ℝ) ^ l)) < 1) :
    ∃ f : V → Fin m, (∀ k, (univ.filter fun v => f v = k).card < t) ∧
      ∀ a ∈ s, ∀ k, ((S a).filter fun v => f v = k).card < l := by
  classical
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have M0 : (0 : ℝ) < (m : ℝ) ^ Fintype.card V := pow_pos m0 _
  by_contra hc
  set B1 := (univ : Finset (Fin m)).biUnion fun k => univ.filter fun f : V → Fin m =>
    t ≤ ((univ : Finset V).filter fun v => f v = k).card with hB1
  set B2 := s.biUnion fun a => (univ : Finset (Fin m)).biUnion fun k => univ.filter fun f : V → Fin m =>
    l ≤ ((S a).filter fun v => f v = k).card with hB2
  have cov : (univ : Finset (V → Fin m)) ⊆ B1 ∪ B2 := by
    intro f _
    by_contra hf
    rw [mem_union, not_or] at hf
    refine hc ⟨f, fun k => ?_, fun a ha k => ?_⟩ <;> by_contra h'
    · exact hf.1 (mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨mem_univ _, not_lt.1 h'⟩⟩)
    · exact hf.2 (mem_biUnion.2 ⟨a, ha, mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨mem_univ _, not_lt.1 h'⟩⟩⟩)
  have c1 : (B1.card : ℝ) ≤ m * (((Fintype.card V).choose t : ℝ) / (m : ℝ) ^ t) * (m : ℝ) ^ Fintype.card V := by
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum fun k _ => card_bad hm univ t k).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, card_univ]
    exact le_of_eq (by ring)
  have c2 : (B2.card : ℝ) ≤ s.card * (m * ((σ.choose l : ℝ) / (m : ℝ) ^ l)) * (m : ℝ) ^ Fintype.card V := by
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    have : ∀ a ∈ s, (((univ : Finset (Fin m)).biUnion fun k => univ.filter fun f : V → Fin m =>
        l ≤ ((S a).filter fun v => f v = k).card).card : ℝ) ≤
        (m * ((σ.choose l : ℝ) / (m : ℝ) ^ l)) * (m : ℝ) ^ Fintype.card V := by
      intro a ha
      refine (Nat.cast_le.2 card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      have h1 : ∀ k ∈ (univ : Finset (Fin m)), ((univ.filter fun f : V → Fin m =>
          l ≤ ((S a).filter fun v => f v = k).card).card : ℝ) ≤ (σ.choose l : ℝ) / (m : ℝ) ^ l * (m : ℝ) ^ Fintype.card V := by
        intro k _
        refine (card_bad hm (S a) l k).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) M0.le)
        exact_mod_cast Nat.choose_le_choose l (hS a ha)
      refine (sum_le_sum h1).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have c3 := (Nat.cast_le (α := ℝ)).2 ((card_le_card cov).trans (card_union_le _ _))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at c3
  push_cast at c3
  have := mul_lt_mul_of_pos_right h M0
  linarith

end Count

/-! ## Distribution of integers over `κ` rows -/

/-- Hermite's identity. -/
lemma hermite (κ : ℕ) (hκ : 0 < κ) (n : ℤ) : ∑ ν ∈ range κ, (n + ν) / (κ : ℤ) = n := by
  have κ0 : (κ : ℤ) ≠ 0 := by exact_mod_cast hκ.ne'
  have step : ∀ n : ℤ, ∑ ν ∈ range κ, (n + 1 + ν) / (κ : ℤ) = ∑ ν ∈ range κ, (n + ν) / (κ : ℤ) + 1 := by
    intro n
    have h1 := sum_range_succ (fun ν : ℕ => (n + ν) / (κ : ℤ)) κ
    have h2 := sum_range_succ' (fun ν : ℕ => (n + ν) / (κ : ℤ)) κ
    have h3 : (n + (κ : ℕ)) / (κ : ℤ) = n / κ + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self κ0]
    have h4 : ∑ ν ∈ range κ, (n + 1 + ν) / (κ : ℤ) = ∑ ν ∈ range κ, (n + ((ν + 1 : ℕ) : ℤ)) / (κ : ℤ) :=
      sum_congr rfl fun ν _ => by push_cast; ring_nf
    rw [h4]
    simp only [Nat.cast_zero, add_zero] at h2
    linarith
  have zero : ∑ ν ∈ range κ, ((0 : ℤ) + ν) / (κ : ℤ) = 0 :=
    sum_eq_zero fun ν hν => by
      rw [zero_add]
      exact Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast mem_range.1 hν)
  induction n using Int.induction_on with
  | zero => exact zero
  | succ i ih => rw [step, ih]
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    linarith

/-- Integers `s x` with sum zero and absolute values at most `κ` are the column sums of a table with `κ` rows, entries in
`{-1, 0, 1}`, and row sums zero. -/
theorem distribute {T : Type} [Fintype T] (κ : ℕ) (hκ : 0 < κ) (s : T → ℤ) (hs : ∀ x, |s x| ≤ κ) (h0 : ∑ x, s x = 0) :
    ∃ P : Fin κ → T → ℤ, (∀ ν x, P ν x = -1 ∨ P ν x = 0 ∨ P ν x = 1) ∧ (∀ x, ∑ ν, P ν x = s x) ∧
      (∀ ν, ∑ x, P ν x = 0) ∧ ∀ ν x, P ν x ≠ 0 → s x ≠ 0 := by
  have κ0 : (0 : ℤ) < κ := by exact_mod_cast hκ
  set N := Fintype.card T
  let e : T ≃ Fin N := Fintype.equivFin T
  let s' : ℕ → ℤ := fun j => if h : j < N then s (e.symm ⟨j, h⟩) else 0
  let S : ℕ → ℤ := fun j => ∑ i ∈ range j, s' i
  have s'e : ∀ x, s' (e x) = s x := fun x => by
    simp only [s', (e x).isLt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
  have Ss : ∀ x, S (e x + 1) = S (e x) + s x := fun x => by
    simp only [S]; rw [sum_range_succ, s'e]
  have SN : S N = 0 := by
    simp only [S]
    rw [← h0, ← Equiv.sum_comp e.symm, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp only [s', i.isLt, dif_pos, Fin.eta]
  let g : ℕ → ℤ → ℤ := fun ν z => (z + ν) / (κ : ℤ)
  refine ⟨fun ν x => g ν (S (e x + 1)) - g ν (S (e x)), fun ν x => ?_, fun x => ?_, fun ν => ?_, fun ν x hP hx => ?_⟩
  · have b := abs_le.1 (hs x)
    have h1 : g ν (S (e x + 1)) ≤ g ν (S (e x)) + 1 := by
      simp only [g]
      have : (S (e x) + (ν : ℕ) + κ) / (κ : ℤ) = (S (e x) + (ν : ℕ)) / κ + 1 := by
        rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self κ0.ne']
      rw [← this, Ss]
      exact Int.ediv_le_ediv κ0 (by linarith [b.2])
    have h2 : g ν (S (e x)) ≤ g ν (S (e x + 1)) + 1 := by
      simp only [g]
      have : (S (e x + 1) + (ν : ℕ) + κ) / (κ : ℤ) = (S (e x + 1) + (ν : ℕ)) / κ + 1 := by
        rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self κ0.ne']
      rw [← this, Ss]
      exact Int.ediv_le_ediv κ0 (by linarith [b.1])
    dsimp only
    omega
  · have h1 : ∀ z : ℤ, ∑ ν : Fin κ, g ν z = z := fun z => by
      rw [Fin.sum_univ_eq_sum_range (fun ν => g ν z) κ]
      exact hermite κ hκ z
    dsimp only
    rw [sum_sub_distrib, h1, h1, Ss]; ring
  · have h1 : ∑ x, (g ν (S (e x + 1)) - g ν (S (e x))) = ∑ i : Fin N, (g ν (S (i + 1)) - g ν (S i)) :=
      Equiv.sum_comp e fun i : Fin N => g ν (S (i + 1)) - g ν (S i)
    dsimp only
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => g ν (S (i + 1)) - g ν (S i)) N, sum_range_sub (fun i => g ν (S i)), SN]
    simp [S]
  · refine hP ?_
    dsimp only
    rw [Ss, hx, add_zero, sub_self]

end Groups.Lists
