module

public import Decomp.Count.Upper

@[expose] public section

/-!
# Sequences of oriented two-factors

`IsFac L Φ`: the graphs of the permutations `Φ i` are regular of degree two, have no common edge, and their union is `L`. `nFac ι L` is the number of these
families. Working with permutations (oriented two-factors) is essential: a two-factor with many cycles comes from many permutations.
* `nFac_le`: at most `exp (N upSum (2 t))` families for a `2 t`-regular graph, by Brégman's inequality;
* `nFac_le_pow`: the trivial bound `(N!) ^ t`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.CountLarge

open Finset Decomp Decomp.Count

variable {V : Type} [Fintype V] [DecidableEq V] {ι κ : Type}

/-- The permutations `Φ i` give a partition of the edges of `L` in graphs of degree two. -/
structure IsFac (L : SimpleGraph V) (Φ : ι → Equiv.Perm V) : Prop where
  two : ∀ i, IsRegular (cycleGraph (Φ i)) 2
  disj : ∀ i j x y, (cycleGraph (Φ i)).Adj x y → (cycleGraph (Φ j)).Adj x y → i = j
  cover : ∀ x y, L.Adj x y ↔ ∃ i, (cycleGraph (Φ i)).Adj x y

/-- The number of factorizations in oriented two-factors. -/
noncomputable def nFac (ι : Type) (L : SimpleGraph V) : ℕ := Nat.card {Φ : ι → Equiv.Perm V // IsFac L Φ}

lemma cycleGraph_nbr (σ : Equiv.Perm V) (x : V) : (cycleGraph σ).neighborSet x = {y | y ≠ x ∧ (y = σ x ∨ y = σ.symm x)} := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, cycleGraph, Set.mem_setOf_eq, Equiv.eq_symm_apply]
  exact and_congr ne_comm (or_congr eq_comm Iff.rfl)

/-- The graph of a permutation is regular of degree two when there is no orbit of size one or two. -/
lemma two_iff {σ : Equiv.Perm V} : IsRegular (cycleGraph σ) 2 ↔ ∀ x, σ x ≠ x ∧ σ (σ x) ≠ x := by
  refine forall_congr' fun x => ?_
  rw [cycleGraph_nbr]
  constructor
  · intro h
    have h1 : {y | y ≠ x ∧ (y = σ x ∨ y = σ.symm x)} ⊆ {σ x, σ.symm x} := fun y hy => hy.2
    by_contra c
    have c' : σ x = x ∨ σ x = σ.symm x := by
      by_cases c1 : σ x = x
      · exact .inl c1
      · right
        rw [Equiv.eq_symm_apply]
        by_contra c2; exact c ⟨c1, c2⟩
    have h2 : {y | y ≠ x ∧ (y = σ x ∨ y = σ.symm x)} ⊆ {σ x} := by
      rcases c' with c' | c'
      · have c3 : σ.symm x = x := by rw [Equiv.symm_apply_eq, c']
        rintro y ⟨h3, h4 | h4⟩
        · exact h4
        · exact absurd (h4.trans c3) h3
      · rintro y ⟨h3, h4 | h4⟩
        · exact h4
        · exact h4.trans c'.symm
    have := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [h, Set.ncard_singleton] at this
    omega
  · rintro ⟨h1, h2⟩
    have h3 : σ.symm x ≠ x := fun c => h1 (by rw [Equiv.symm_apply_eq] at c; exact c.symm)
    have e : {y | y ≠ x ∧ (y = σ x ∨ y = σ.symm x)} = {σ x, σ.symm x} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact and_iff_right_of_imp fun h => h.elim (fun h => h ▸ h1) fun h => h ▸ h3
    rw [e, Set.ncard_pair]
    intro c
    rw [Equiv.eq_symm_apply] at c
    exact h2 c

lemma IsFac.adj {L : SimpleGraph V} {Φ : ι → Equiv.Perm V} (h : IsFac L Φ) (i : ι) (x : V) : L.Adj x (Φ i x) :=
  (h.cover _ _).2 ⟨i, ((two_iff.1 (h.two i) x).1).symm, .inl rfl⟩

lemma IsFac.le {L : SimpleGraph V} {Φ : ι → Equiv.Perm V} (h : IsFac L Φ) (i : ι) : cycleGraph (Φ i) ≤ L := fun x y hxy => (h.cover x y).2 ⟨i, hxy⟩

lemma IsFac.comp {L : SimpleGraph V} {Φ : ι → Equiv.Perm V} (h : IsFac L Φ) (e : κ ≃ ι) : IsFac L (Φ ∘ e) :=
  ⟨fun i => h.two _, fun i j x y h1 h2 => e.injective (h.disj _ _ x y h1 h2), fun x y => (h.cover x y).trans ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩,
    fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩⟩

lemma nFac_congr (e : ι ≃ κ) (L : SimpleGraph V) : nFac ι L = nFac κ L := by
  refine Nat.card_congr ⟨fun Φ => ⟨Φ.1 ∘ e.symm, Φ.2.comp e.symm⟩, fun Φ => ⟨Φ.1 ∘ e, Φ.2.comp e⟩, fun Φ => ?_, fun Φ => ?_⟩
  · exact Subtype.ext (funext fun i => by simp)
  · exact Subtype.ext (funext fun i => by simp)

lemma nFac_le_pow [Fintype ι] (L : SimpleGraph V) : nFac ι L ≤ (Fintype.card V).factorial ^ Fintype.card ι := by
  classical
  refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm]

/-- The factorization without its first element. -/
lemma IsFac.tail {t : ℕ} {L : SimpleGraph V} {Φ : Fin (t + 1) → Equiv.Perm V} (h : IsFac L Φ) : IsFac (L \ cycleGraph (Φ 0)) fun i : Fin t => Φ i.succ := by
  refine ⟨fun i => h.two _, fun i j x y h1 h2 => Fin.succ_injective _ (h.disj _ _ x y h1 h2), fun x y => ?_⟩
  rw [SimpleGraph.sdiff_adj, h.cover, Fin.exists_fin_succ]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    exacts [absurd h1 h2, h1]
  · rintro ⟨i, hi⟩
    exact ⟨.inr ⟨i, hi⟩, fun c => absurd (h.disj _ _ x y c hi) (Fin.succ_ne_zero i).symm⟩

lemma IsFac.cons {t : ℕ} {L : SimpleGraph V} {σ : Equiv.Perm V} {Ψ : Fin t → Equiv.Perm V} (h2 : IsRegular (cycleGraph σ) 2) (hle : cycleGraph σ ≤ L)
    (h : IsFac (L \ cycleGraph σ) Ψ) : IsFac L (Fin.cons σ Ψ : Fin (t + 1) → Equiv.Perm V) := by
  have no : ∀ i x y, (cycleGraph (Ψ i)).Adj x y → ¬ (cycleGraph σ).Adj x y := fun i x y hh => (h.le i hh).2
  refine ⟨Fin.cases h2 h.two, ?_, fun x y => ?_⟩
  · intro i j x y
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact fun _ _ => trivial
    · exact fun a b => absurd a (no _ x y b)
    · exact fun a b => absurd b (no _ x y a)
    · exact fun a b => congrArg _ (h.disj _ _ x y a b)
  · rw [Fin.exists_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← h.cover, SimpleGraph.sdiff_adj]
    have := @hle x y
    tauto

/-- The number of permutations supported by a regular graph, by Brégman's inequality. -/
lemma card_perm_le {u : ℕ} {H : SimpleGraph V} (hH : IsRegular H u) :
    (Nat.card {σ : Equiv.Perm V // ∀ x, H.Adj x (σ x)} : ℝ) ≤ Real.exp (Nat.card V * (Real.log u.factorial / u)) := by
  classical
  have e : Nat.card {σ : Equiv.Perm V // ∀ x, H.Adj x (σ x)} = (Bregman.good H.Adj).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ fun σ => Bregman.mem_good _ _
  rw [e]
  rcases Nat.eq_zero_or_pos (Bregman.good H.Adj).card with h0 | hp
  · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
  have h2 := Bregman.log_card_perm_le H.Adj (u := u) (fun x => by
    rw [Bregman.deg, ← Set.ncard_coe_finset, ← hH x]; congr 1; ext y; simp) hp
  rwa [Real.log_le_iff_le_exp (by exact_mod_cast hp), ← Nat.card_eq_fintype_card] at h2

lemma nFac_fin_le : ∀ (t : ℕ) (L : SimpleGraph V), IsRegular L (2 * t) → (nFac (Fin t) L : ℝ) ≤ Real.exp (Nat.card V * upSum (2 * t))
  | 0, L, _ => by
    rw [mul_zero, upSum, mul_zero, Real.exp_zero]
    exact_mod_cast (nFac_le_pow L).trans (by simp)
  | t + 1, L, hL => by
    classical
    let A := {σ : Equiv.Perm V // ∀ x, L.Adj x (σ x)}
    let B : A → Type := fun σ => {Ψ : Fin t → Equiv.Perm V // IsRegular (cycleGraph σ.1) 2 ∧ IsFac (L \ cycleGraph σ.1) Ψ}
    let φ : {Φ : Fin (t + 1) → Equiv.Perm V // IsFac L Φ} → Σ σ : A, B σ := fun Φ => ⟨⟨Φ.1 0, Φ.2.adj 0⟩, ⟨fun i => Φ.1 i.succ, Φ.2.two 0, Φ.2.tail⟩⟩
    have hφ : Function.Injective φ := by
      intro Φ Φ' h
      have h1 : Φ.1 0 = Φ'.1 0 := congrArg (fun z : Σ σ : A, B σ => z.1.1) h
      have h2 : (fun i : Fin t => Φ.1 i.succ) = fun i => Φ'.1 i.succ := congrArg (fun z : Σ σ : A, B σ => z.2.1) h
      exact Subtype.ext (funext (Fin.cases h1 fun i => congrFun h2 i))
    have hB : ∀ σ : A, (Nat.card (B σ) : ℝ) ≤ Real.exp (Nat.card V * upSum (2 * t)) := by
      intro σ
      by_cases c : IsRegular (cycleGraph σ.1) 2
      · have hle : cycleGraph σ.1 ≤ L := by
          rintro x y ⟨-, h | h⟩
          exacts [h ▸ σ.2 x, (h ▸ σ.2 y).symm]
        refine le_trans ?_ (nFac_fin_le t (L \ cycleGraph σ.1) (sdiff_regular (u := 2 * t) (by rwa [mul_add, mul_one] at hL) c hle))
        exact_mod_cast Nat.card_le_card_of_injective (fun Ψ : B σ => (⟨Ψ.1, Ψ.2.2⟩ : {Ψ : Fin t → Equiv.Perm V // IsFac (L \ cycleGraph σ.1) Ψ}))
          fun Ψ Ψ' h => Subtype.ext (Subtype.mk.inj h)
      · have : IsEmpty (B σ) := ⟨fun Ψ => c Ψ.2.1⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero]; exact (Real.exp_pos _).le
    have h1 : (nFac (Fin (t + 1)) L : ℝ) ≤ Nat.card A * Real.exp (Nat.card V * upSum (2 * t)) := by
      refine (Nat.cast_le.2 ((Nat.card_le_card_of_injective φ hφ).trans_eq Nat.card_sigma)).trans ?_
      rw [Nat.cast_sum, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun σ _ => hB σ
    refine h1.trans ((mul_le_mul_of_nonneg_right (card_perm_le hL) (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add, ← mul_add, show 2 * (t + 1) = 2 * t + 2 by ring, upSum, add_comm (upSum _)]

/-- **The upper bound.** -/
theorem nFac_le [Fintype ι] {t : ℕ} {L : SimpleGraph V} (hL : IsRegular L (2 * t)) (ht : Fintype.card ι = t) :
    (nFac ι L : ℝ) ≤ Real.exp (Nat.card V * upSum (2 * t)) := by
  rw [nFac_congr (Fintype.equivFinOfCardEq ht)]; exact nFac_fin_le t L hL

end Decomp.CountLarge
