module

public import Marginals.LatinSquares
public import Marginals.OneFactorizations

@[expose] public section

/-!
# Checks of the statements

* the definitions are the usual ones (third family of bijections, colour classes = perfect matchings,
  edges = edges of the complete graph of Mathlib);
* the sum hypotheses are necessary;
* the hypotheses are consistent, also away from the constant array;
* for `n = 2` the distribution is forced: `P(L) = w 0 0 (L 0 0)`.
-/

namespace Marginals
open Finset

/-! ## The definitions -/

/-- Third family of bijections: the cells of a given symbol form a permutation. -/
theorem IsLatin.symbol {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L) (k : Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, L i j = k ↔ σ i = j := by
  choose f hf using fun i => (h.1 i).2 k
  have hinj : Function.Injective f := fun i i' e => by
    refine (h.2 (f i)).1 ?_
    change L i (f i) = L i' (f i)
    have h1 : L i (f i) = k := hf i
    have h2 : L i' (f i') = k := hf i'
    rw [h1, e, h2]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun i j => ⟨fun e => ?_, ?_⟩⟩
  · exact (h.1 i).1 ((hf i).trans e.symm)
  · rintro rfl; exact hf i

/-- `Edge N` is the edge set of the complete graph of Mathlib. -/
theorem edge_iff {N : ℕ} (e : Sym2 (Fin N)) :
    ¬ e.IsDiag ↔ e ∈ (⊤ : SimpleGraph (Fin N)).edgeSet := by
  induction e with
  | _ a b => simp

/-- In a proper colouring with `N - 1` colours, each colour is a perfect matching. -/
theorem IsProper.perfect {N : ℕ} {C : Edge N → Fin (N - 1)} (h : IsProper C) (v : Fin N)
    (c : Fin (N - 1)) : ∃! e : Edge N, v ∈ e.1 ∧ C e = c := by
  classical
  let f : {y : Fin N // y ≠ v} → Fin (N - 1) := fun y => C ⟨s(v, y.1), by simpa using y.2.symm⟩
  have hinj : Function.Injective f := by
    intro y y' e
    by_contra hne
    refine h _ _ (fun e' => hne (Subtype.ext ?_)) ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ e
    exact Sym2.congr_right.1 (congrArg Subtype.val e')
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [Fintype.card_subtype_compl]⟩
  obtain ⟨y, hy⟩ := hbij.2 c
  refine ⟨_, ⟨Sym2.mem_mk_left _ _, hy⟩, ?_⟩
  rintro e ⟨hv, he⟩
  by_contra hne
  exact h _ _ hne ⟨v, hv, Sym2.mem_mk_left _ _⟩ (he.trans hy.symm)

/-! ## The sum hypotheses are necessary -/

theorem latin_necessary {n : ℕ} (p : LatinSquare n → ℝ) (h1 : ∑ L, p L = 1)
    (w : Fin n → Fin n → Fin n → ℝ) (hp : ∀ i j k, ∑ L with L.1 i j = k, p L = w i j k) :
    (∀ i j, ∑ k, w i j k = 1) ∧ (∀ i k, ∑ j, w i j k = 1) ∧ (∀ j k, ∑ i, w i j k = 1) := by
  refine ⟨fun i j => ?_, fun i k => ?_, fun j k => ?_⟩ <;>
    simp only [← hp, sum_filter] <;> rw [sum_comm, ← h1] <;> refine sum_congr rfl fun L _ => ?_
  · simp
  · obtain ⟨j, hj, hu⟩ := (L.2.1 i).existsUnique k
    rw [sum_eq_single j (fun j' _ h => if_neg fun e => h (hu _ e)) (by simp)]
    exact if_pos hj
  · obtain ⟨i, hi, hu⟩ := (L.2.2 j).existsUnique k
    rw [sum_eq_single i (fun j' _ h => if_neg fun e => h (hu _ e)) (by simp)]
    exact if_pos hi

theorem factorization_necessary {N : ℕ} (p : OneFactorization N → ℝ) (h1 : ∑ C, p C = 1)
    (w : Edge N → Fin (N - 1) → ℝ) (hp : ∀ e c, ∑ C with C.1 e = c, p C = w e c) :
    (∀ e, ∑ c, w e c = 1) ∧ (∀ v c, ∑ e with v ∈ e.1, w e c = 1) := by
  refine ⟨fun e => ?_, fun v c => ?_⟩
  · simp only [← hp, sum_filter]
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun C _ => by simp
  · simp only [← hp, sum_filter (fun C : OneFactorization N => _)]
    rw [sum_comm, ← h1]
    refine sum_congr rfl fun C _ => ?_
    obtain ⟨e, ⟨he, hc⟩, hu⟩ := C.2.perfect v c
    rw [sum_eq_single e]
    · exact if_pos hc
    · intro e' he' hne
      exact if_neg fun h => hne (hu e' ⟨(mem_filter.1 he').2, h⟩)
    · intro h; exact absurd (by simpa using he) h

/-! ## The hypotheses are consistent -/

/-- There are Latin squares of every even order, and one-factorizations of `K_N` for `4 ∣ N`
(consequences of the theorems applied to the constant arrays). -/
theorem exists_latin {n : ℕ} (hn : Even n) : Nonempty (LatinSquare n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have key := latin_marginals hn (fun _ _ _ => 1 / n)
    (fun i j => by have := i.pos; simp; field_simp) (fun i j => by have := i.pos; simp; field_simp)
    (fun i j => by have := i.pos; simp; field_simp) (fun i j k => by simp)
  obtain ⟨p, -, h1, -⟩ := key
  simp at h1

/-- Every array `(1 - ε)/n + ε 1[L i j = k]` satisfies the hypotheses, for `0 ≤ ε ≤ 1/(8n)`;
it is not constant if `ε > 0` and `n ≥ 2`. -/
theorem latin_hypotheses {n : ℕ} (L : LatinSquare n) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / (8 * n)) :
    let w : Fin n → Fin n → Fin n → ℝ := fun i j k => (1 - ε) / n + ε * if L.1 i j = k then 1 else 0
    (∀ i j, ∑ k, w i j k = 1) ∧ (∀ i k, ∑ j, w i j k = 1) ∧ (∀ j k, ∑ i, w i j k = 1) ∧
      ∀ i j k, |w i j k - 1 / n| ≤ 1 / (8 * n) := by
  classical
  intro w
  have hL := latin_necessary (fun L' => if L' = L then (1 : ℝ) else 0) (by simp)
    (fun i j k => if L.1 i j = k then 1 else 0) (fun i j k => by
      rw [sum_filter, sum_eq_single L (fun L' _ h => by simp [h]) (by simp)]; simp)
  have hc : ∀ i : Fin n, (n : ℝ) * ((1 - ε) / n) + ε * 1 = 1 := fun i => by
    have : (n : ℝ) ≠ 0 := by have := i.pos; positivity
    field_simp; ring
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j k => ?_⟩
  · simp only [w, sum_add_distrib, ← mul_sum, hL.1, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact hc i
  · simp only [w, sum_add_distrib, ← mul_sum, hL.2.1, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact hc i
  · simp only [w, sum_add_distrib, ← mul_sum, hL.2.2, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact hc i
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
    have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hn
    have h4 : 0 ≤ 1 / (n : ℝ) := by positivity
    have : w i j k - 1 / n = ε * ((if L.1 i j = k then 1 else 0) - 1 / n) := by
      simp only [w]; ring
    rw [this, abs_mul, abs_of_nonneg h0]
    refine le_trans (mul_le_of_le_one_right h0 ?_) h1
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- The constant weight satisfies the hypotheses of `factorization_marginals`. -/
theorem factorization_hypotheses_const {N : ℕ} (hN : 2 ≤ N) :
    let w : Edge N → Fin (N - 1) → ℝ := fun _ _ => 1 / ((N : ℝ) - 1)
    (∀ e, ∑ c, w e c = 1) ∧ (∀ v c, ∑ e with v ∈ e.1, w e c = 1) ∧
      ∀ e c, |w e c - 1 / ((N : ℝ) - 1)| ≤ 1 / (8 * ((N : ℝ) - 1)) := by
  intro w
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hc1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ N)]; ring
  have p2 : (0 : ℝ) < N - 1 := by linarith
  refine ⟨fun e => ?_, fun v c => ?_, fun e c => ?_⟩
  · simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc1]
    field_simp
  · rw [sum_star (fun _ => 1 / ((N : ℝ) - 1))]
    have : ∀ y, pairs (fun _ : Edge N => 1 / ((N : ℝ) - 1)) v y =
        1 / ((N : ℝ) - 1) - if v = y then 1 / ((N : ℝ) - 1) else 0 := by
      intro y
      by_cases h : v = y
      · subst h; simp [pairs_self]
      · rw [pairs_of_ne _ h]; simp [h]
    simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq, mem_univ, if_true]
    field_simp
  · simp only [w, sub_self, abs_zero]; positivity

theorem exists_factorization {N : ℕ} (hN : 4 ∣ N) (h2 : 2 ≤ N) : Nonempty (OneFactorization N) := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨h1, h3, h4⟩ := factorization_hypotheses_const h2
  obtain ⟨p, -, h5, -⟩ := factorization_marginals hN _ h1 h3 h4
  simp at h5

/-! ## Order two: the only possible distribution -/

/-- For `n = 2` a Latin square is determined by its first entry, so the distribution given by the
theorem is forced. -/
theorem latin_two_unique (w : Fin 2 → Fin 2 → Fin 2 → ℝ) (p : LatinSquare 2 → ℝ)
    (hp : ∀ i j k, ∑ L with L.1 i j = k, p L = w i j k) (L : LatinSquare 2) :
    p L = w 0 0 (L.1 0 0) := by
  have h : ∀ L L' : LatinSquare 2, L'.1 0 0 = L.1 0 0 ↔ L' = L := by decide
  rw [← hp 0 0 (L.1 0 0)]
  simp only [h, sum_filter, sum_ite_eq', mem_univ, if_true]

example : Fintype.card (LatinSquare 2) = 2 := by decide

/-- A concrete array of order `2`, at the boundary of the allowed region: the two squares have
probabilities `9/16` and `7/16`. -/
example : ∃ p : LatinSquare 2 → ℝ, (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧
    ∀ i j k : Fin 2, ∑ L with L.1 i j = k, p L = if i + j + k = 0 then 9 / 16 else 7 / 16 := by
  refine latin_marginals (by decide) _ ?_ ?_ ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  · intro i j k; split_ifs <;> norm_num [abs_le]

end Marginals
