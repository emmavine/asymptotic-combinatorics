module

public import Audit.Statement
public import OneFactorizations.Final

/-!
# The statements of `Audit/Statement.lean`, proved from the library

The library encodes a perfect matching as a fixed point free involution. This file shows that both encodings count the
same objects, and that dividing by `(2n-1)!` passes from numbered to unnumbered matchings.
-/

@[expose] public section

namespace Statement

open SimpleGraph Filter Equiv OneFactorizations
open scoped Classical

/-- The graph of a matching permutation. -/
def graphOf {V : Type*} (σ : Perm V) (h : IsMatching σ) : SimpleGraph V where
  Adj u v := σ u = v
  symm := ⟨fun u v (e : σ u = v) => show σ v = u by rw [← e, h.2]⟩
  loopless := ⟨fun u (e : σ u = u) => h.1 u e⟩

lemma graphOf_pm {V : Type*} (σ : Perm V) (h : IsMatching σ) :
    IsPerfectMatchingGraph (graphOf σ h) :=
  fun v => ⟨σ v, rfl, fun _ e => Eq.symm e⟩

noncomputable def permOf {V : Type*} (M : SimpleGraph V) (h : IsPerfectMatchingGraph M) : Perm V :=
  Function.Involutive.toPerm (fun v => (h v).choose) fun v =>
    ((h _).choose_spec.2 v (h v).choose_spec.1.symm).symm

lemma permOf_adj {V : Type*} (M : SimpleGraph V) (h : IsPerfectMatchingGraph M) (u v : V) :
    permOf M h u = v ↔ M.Adj u v := by
  constructor
  · rintro rfl; exact (h u).choose_spec.1
  · intro e; exact ((h u).choose_spec.2 v e).symm

lemma permOf_matching {V : Type*} (M : SimpleGraph V) (h : IsPerfectMatchingGraph M) :
    IsMatching (permOf M h) :=
  ⟨fun v e => M.loopless.irrefl v ((permOf_adj M h v v).1 e),
    fun v => (permOf_adj M h _ v).2 ((permOf_adj M h v _).1 rfl).symm⟩

noncomputable def matchingEquiv (V : Type*) :
    {σ : Perm V // IsMatching σ} ≃ {M : SimpleGraph V // IsPerfectMatchingGraph M} where
  toFun σ := ⟨graphOf σ.1 σ.2, graphOf_pm σ.1 σ.2⟩
  invFun M := ⟨permOf M.1 M.2, permOf_matching M.1 M.2⟩
  left_inv σ := Subtype.ext (Equiv.ext fun u => (permOf_adj _ _ _ _).2 rfl)
  right_inv M := Subtype.ext (by ext u v; exact permOf_adj M.1 M.2 u v)

/-- The ordered count of the stand-alone file is the count of the project. -/
theorem numOrdered_eq (n : ℕ) : numOrdered n = numOneFactorizations (2 * n) := by
  symm
  unfold numOrdered numOneFactorizations
  refine Nat.card_congr
    { toFun := fun F => ⟨fun i => graphOf (F.1 i) (F.2.1 i),
        fun i => graphOf_pm _ _, fun u v huv => F.2.2 u v huv⟩
      invFun := fun G => ⟨fun i => permOf (G.1 i) (G.2.1 i),
        fun i => permOf_matching _ _, fun u v huv => by
          simp only [permOf_adj]; exact G.2.2 u v huv⟩
      left_inv := fun F => Subtype.ext (funext fun i =>
        Equiv.ext fun u => (permOf_adj _ _ _ _).2 rfl)
      right_inv := fun G => Subtype.ext (funext fun i => by
        ext u v; exact permOf_adj _ (G.2.1 i) u v) }

/-- Numbering the matchings multiplies the count by `(2n-1)!`. -/
theorem numOrdered_eq_mul {n : ℕ} (hn : 0 < n) :
    numOrdered n = (2 * n - 1).factorial * numUnordered n := by
  let V := Fin (2 * n)
  let P : Finset (SimpleGraph V) → Prop := fun S =>
    (∀ M ∈ S, IsPerfectMatchingGraph M) ∧
      ∀ u v : V, (completeGraph V).Adj u v → ∃! M, M ∈ S ∧ M.Adj u v
  have v0 : V := ⟨0, by omega⟩
  have hcard : ∀ S, P S → S.card = 2 * n - 1 := by
    intro S hS
    have key : S.card = (Finset.univ.erase v0).card := by
      refine Finset.card_bij (fun M hM => (hS.1 M hM v0).choose) (fun M hM => ?_)
        (fun M hM M' hM' e => ?_) (fun w hw => ?_)
      · exact Finset.mem_erase.2 ⟨((hS.1 M hM v0).choose_spec.1.ne).symm, Finset.mem_univ _⟩
      · have h1 := (hS.1 M hM v0).choose_spec.1
        have h2 := (hS.1 M' hM' v0).choose_spec.1
        rw [← e] at h2
        exact (hS.2 v0 _ h1.ne).unique ⟨hM, h1⟩ ⟨hM', h2⟩
      · obtain ⟨M, ⟨hM, ha⟩, _⟩ := hS.2 v0 w (Finset.mem_erase.1 hw).1.symm
        exact ⟨M, hM, ((hS.1 M hM v0).choose_spec.2 w ha).symm⟩
    rw [key, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  -- an ordered factorization is injective and its image is an unordered one
  have hinj : ∀ F : Fin (2 * n - 1) → SimpleGraph V, (∀ i, IsPerfectMatchingGraph (F i)) →
      (∀ u v : V, (completeGraph V).Adj u v → ∃! i, (F i).Adj u v) → Function.Injective F := by
    intro F h1 h2 i j e
    obtain ⟨w, hw, _⟩ := h1 i v0
    exact (h2 v0 w hw.ne).unique hw (e ▸ hw)
  have himg : ∀ F : Fin (2 * n - 1) → SimpleGraph V, (∀ i, IsPerfectMatchingGraph (F i)) →
      (∀ u v : V, (completeGraph V).Adj u v → ∃! i, (F i).Adj u v) →
      P (Finset.univ.image F) := by
    intro F h1 h2
    refine ⟨fun M hM => ?_, fun u v huv => ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hM
      exact h1 i
    · obtain ⟨i, hi, hu⟩ := h2 u v huv
      refine ⟨F i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩, ?_⟩
      rintro M ⟨hM, ha⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hM
      rw [hu j ha]
  let e : {F : Fin (2 * n - 1) → SimpleGraph V //
      (∀ i, IsPerfectMatchingGraph (F i)) ∧
        ∀ u v : V, (completeGraph V).Adj u v → ∃! i, (F i).Adj u v} ≃
      Σ S : {S : Finset (SimpleGraph V) // P S}, (Fin (2 * n - 1) ≃ S.1) := by
    refine (Equiv.ofBijective
      (fun x : Σ S : {S : Finset (SimpleGraph V) // P S}, (Fin (2 * n - 1) ≃ S.1) =>
        (⟨fun i => (x.2 i).1, fun i => x.1.2.1 _ (x.2 i).2, fun u v huv => ?_⟩ :
          {F : Fin (2 * n - 1) → SimpleGraph V //
            (∀ i, IsPerfectMatchingGraph (F i)) ∧
              ∀ u v : V, (completeGraph V).Adj u v → ∃! i, (F i).Adj u v})) ⟨?_, ?_⟩).symm
    · obtain ⟨M, ⟨hM, ha⟩, hu⟩ := x.1.2.2 u v huv
      refine ⟨x.2.symm ⟨M, hM⟩, by simpa using ha, fun i hi => ?_⟩
      have : (x.2 i).1 = M := hu _ ⟨(x.2 i).2, hi⟩
      exact x.2.injective (Subtype.ext (by simpa using this))
    · rintro ⟨⟨S, hS⟩, f⟩ ⟨⟨T, hT⟩, g⟩ h
      have hf : ∀ i, (f i).1 = (g i).1 := fun i => congrFun (congrArg Subtype.val h) i
      have hST : S = T := by
        ext M
        constructor
        · intro hM
          have h1 := hf (f.symm ⟨M, hM⟩)
          rw [f.apply_symm_apply] at h1
          have h2 : M = (g (f.symm ⟨M, hM⟩)).1 := h1
          exact h2 ▸ (g _).2
        · intro hM
          have h1 := hf (g.symm ⟨M, hM⟩)
          rw [g.apply_symm_apply] at h1
          have h2 : (f (g.symm ⟨M, hM⟩)).1 = M := h1
          exact h2 ▸ (f _).2
      subst hST
      have : f = g := Equiv.ext fun i => Subtype.ext (hf i)
      subst this
      rfl
    · rintro ⟨F, h1, h2⟩
      have hF := hinj F h1 h2
      refine ⟨⟨⟨Finset.univ.image F, himg F h1 h2⟩,
        Equiv.ofBijective (fun i => ⟨F i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          ⟨fun i j h => hF (congrArg Subtype.val h), ?_⟩⟩, rfl⟩
      rintro ⟨M, hM⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hM
      exact ⟨i, rfl⟩
  have hfib : ∀ S : {S : Finset (SimpleGraph V) // P S},
      Nat.card (Fin (2 * n - 1) ≃ S.1) = (2 * n - 1).factorial := by
    intro S
    have f : Fin (2 * n - 1) ≃ S.1 := (S.1.equivFinOfCardEq (hcard S.1 S.2)).symm
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv f, Fintype.card_fin]
  unfold numOrdered numUnordered
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm, Nat.card_eq_fintype_card]

/-! ## The statements -/

lemma regCount_eq (N d : ℕ) : regCount N d = (regs N d).card := by
  unfold regCount regs
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  refine Finset.filter_congr fun G _ => forall_congr' fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

/-- The stand-alone hypothesis is equivalent to the one of the project. -/
theorem regularEnumeration_iff : RegularEnumeration ↔ RegularGraphs.LiebenauWormald := by
  unfold RegularEnumeration RegularGraphs.LiebenauWormald
  simp only [regCount_eq]
  rfl

theorem orderedStatement : OrderedStatement := by
  intro h
  have := mainTheorem_iff_tendsto.1
    (oneFactorizations_asymptotic (regularEnumeration_iff.1 h))
  simp only [numOrdered_eq]
  exact this

theorem unorderedStatement : UnorderedStatement := by
  intro h
  refine (orderedStatement h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : ((2 * n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [numOrdered_eq_mul hn]
  push_cast
  rw [div_div_eq_mul_div, mul_comm]

end Statement
