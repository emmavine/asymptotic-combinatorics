module

public import GrayCodes.Definitions

@[expose] public section

/-!
# From classes of permutations to Hamiltonian cycles
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GrayCodes

open Equiv SimpleGraph CycleLists Splicing

section Aux

/-- Edges of a path, by indices. -/
lemma mem_pE_iff_getElem {W : Type*} {l : List W} {e : Sym2 W} :
    e ∈ pE l ↔ ∃ (i : ℕ) (h : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [pE_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => left; rfl
        | succ i => right; exact ⟨i, by simpa using hi, rfl⟩

lemma card_le_image_card {α β γ : Type*} [Fintype β] {inst : DecidableEq γ} (s : Finset α)
    (g : β → γ) (h : α → β) (hinj : ∀ a ∈ s, ∀ b ∈ s, g (h a) = g (h b) → a = b) :
    s.card ≤ (Finset.univ.image g).card :=
  Finset.card_le_card_of_injOn (fun a => g (h a))
    (fun _ _ => Finset.mem_image_of_mem g (Finset.mem_univ _))
    (fun a ha b hb hab => hinj a ha b hb hab)

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma pinv_apply_self (π : Perm V) (x : V) : π⁻¹ (π x) = x := by simp

lemma papply_inv_self (π : Perm V) (x : V) : π (π⁻¹ x) = x := by simp

lemma mem_support_of_adj (X : SimpleGraph V) {π : Perm V} (hall : ∀ v, X.Adj v (π v))
    (v : V) : v ∈ π.support := by
  rw [Perm.mem_support]
  intro h
  have := hall v
  rw [h] at this
  exact X.irrefl this

lemma pow_card_pred_apply (π : Perm V) (u : V) (hu : u ∈ π.support) :
    (π ^ ((π.cycleOf u).support.card - 1)) u = π⁻¹ u := by
  have hpos : 0 < (π.cycleOf u).support.card := by
    have := Equiv.Perm.length_toList_pos_of_mem_support π u hu
    simpa using this
  have h1 : (π ^ (π.cycleOf u).support.card) u = u := by
    rw [← Equiv.Perm.pow_mod_card_support_cycleOf_self_apply, Nat.mod_self, pow_zero,
      Perm.one_apply]
  apply Perm.eq_inv_iff_eq.mpr
  rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, h1]

section Order

variable [LinearOrder V]

open PermutationInjectivity

lemma cycleMin_eq {π : Perm V} {a b : V} (ha : IsCycleMin π a) (hb : IsCycleMin π b)
    (hab : π.SameCycle a b) : a = b :=
  le_antisymm (ha b hab) (hb a hab.symm)

lemma exists_cycleMin (π : Perm V) (x : V) : ∃ m, IsCycleMin π m ∧ π.SameCycle m x := by
  classical
  let S : Finset V := Finset.univ.filter (fun y => π.SameCycle x y)
  have hS : S.Nonempty := ⟨x, by simp [S, Equiv.Perm.SameCycle.refl]⟩
  have hm : π.SameCycle x (S.min' hS) := by
    have := S.min'_mem hS
    simpa [S] using this
  refine ⟨S.min' hS, ?_, hm.symm⟩
  intro w hw
  exact S.min'_le w (by simpa [S] using hm.trans hw)

/-- The deleted arcs, as a `Finset`. -/
noncomputable def dArcs (π : Perm V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun a => IsCycleMin π a.1 ∧ a.2 = π a.1)

lemma mem_dArcs {π : Perm V} {a : V × V} : a ∈ dArcs π ↔ IsCycleMin π a.1 ∧ a.2 = π a.1 := by
  unfold dArcs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma coe_dArcs (π : Perm V) : (↑(dArcs π) : Set (V × V)) = deletedArcs π := by
  ext a
  simp only [Finset.mem_coe, mem_dArcs]
  rfl

lemma card_dArcs_le (π : Perm V) : (dArcs π).card ≤ numCycles π := by
  unfold numCycles
  apply card_le_image_card (dArcs π) _ Prod.fst
  intro a ha b hb hab
  rw [mem_dArcs] at ha hb
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  have hs : π.SameCycle a.1 b.1 := (hab b.1).mpr (Equiv.Perm.SameCycle.refl _ _)
  have h1 : a.1 = b.1 := cycleMin_eq ha.1 hb.1 hs
  exact Prod.ext h1 (by rw [ha.2, hb.2, h1])

variable (X : SimpleGraph V)

/-- The path cover associated with an allowed permutation: the path starting at `u = π m` (`m` the minimum of its cycle) follows
the cycle up to `m`. -/
def mkCover (π : Perm V) (U : Finset V) (pt : V → V) (hall : ∀ v, X.Adj v (π v))
    (hU : ∀ u, u ∈ U ↔ IsCycleMin π (π⁻¹ u)) (hpt : ∀ u ∈ U, pt u = π⁻¹ u) :
    PathCover X U pt where
  path u := π.toList u
  nodup u _ := Equiv.Perm.nodup_toList π u
  chain u _ := by
    unfold Equiv.Perm.toList
    exact List.IsChain.iterate hall
  head u _ := by
    have hlen := Equiv.Perm.length_toList_pos_of_mem_support π u (mem_support_of_adj X hall u)
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, Equiv.Perm.getElem_toList,
      pow_zero, Perm.one_apply]
  last u hu := by
    have hlen := Equiv.Perm.length_toList_pos_of_mem_support π u (mem_support_of_adj X hall u)
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      Equiv.Perm.getElem_toList, Equiv.Perm.length_toList,
      pow_card_pred_apply π u (mem_support_of_adj X hall u), hpt u hu]
  disj u hu u' hu' hne x hx hx' := by
    rw [Equiv.Perm.mem_toList_iff] at hx hx'
    apply hne
    have h1 := (hU u).mp hu
    have h2 := (hU u').mp hu'
    have hs : π.SameCycle (π⁻¹ u) (π⁻¹ u') := by
      have h3 : π.SameCycle u u' := hx.1.trans hx'.1.symm
      have h4 : π.SameCycle (π (π⁻¹ u)) (π (π⁻¹ u')) := by
        rw [papply_inv_self, papply_inv_self]; exact h3
      exact Equiv.Perm.sameCycle_apply_left.mp (Equiv.Perm.sameCycle_apply_right.mp h4)
    have h5 := cycleMin_eq h1 h2 hs
    have h6 := congrArg π h5
    rwa [papply_inv_self, papply_inv_self] at h6
  cover x := by
    obtain ⟨m, hm, hmx⟩ := exists_cycleMin π x
    refine ⟨π m, (hU _).mpr (by rw [pinv_apply_self]; exact hm), ?_⟩
    rw [Equiv.Perm.mem_toList_iff]
    exact ⟨Equiv.Perm.sameCycle_apply_left.mpr hmx, mem_support_of_adj X hall _⟩

lemma mkCover_path (π : Perm V) (U : Finset V) (pt : V → V) (hall : ∀ v, X.Adj v (π v))
    (hU : ∀ u, u ∈ U ↔ IsCycleMin π (π⁻¹ u)) (hpt : ∀ u ∈ U, pt u = π⁻¹ u) (u : V) :
    (mkCover X π U pt hall hU hpt).path u = π.toList u := rfl

lemma mem_mkCover_edges (π : Perm V) (U : Finset V) (pt : V → V) (hall : ∀ v, X.Adj v (π v))
    (hU : ∀ u, u ∈ U ↔ IsCycleMin π (π⁻¹ u)) (hpt : ∀ u ∈ U, pt u = π⁻¹ u) (e : Sym2 V) :
    e ∈ (mkCover X π U pt hall hU hpt).edges ↔ e ∈ pathEdges π := by
  unfold PathCover.edges
  simp only [Finset.mem_biUnion, List.mem_toFinset, mkCover_path]
  have hsupp := mem_support_of_adj X hall
  constructor
  · rintro ⟨u, hu, he⟩
    rw [mem_pE_iff_getElem] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [Equiv.Perm.getElem_toList, Equiv.Perm.getElem_toList]
    refine ⟨(π ^ i) u, ?_, by rw [pow_succ', Perm.mul_apply]⟩
    intro hmin
    have hm := (hU u).mp hu
    have hs : π.SameCycle (π⁻¹ u) ((π ^ i) u) := by
      have h3 : π.SameCycle u ((π ^ i) u) := ⟨(i : ℤ), by rw [zpow_natCast]⟩
      have h4 : π.SameCycle (π (π⁻¹ u)) ((π ^ i) u) := by rw [papply_inv_self]; exact h3
      exact Equiv.Perm.sameCycle_apply_left.mp h4
    have heq := cycleMin_eq hm hmin hs
    have h2 : (π ^ (i + 1)) u = u := by
      rw [pow_succ', Perm.mul_apply, ← heq, papply_inv_self]
    have hnd := Equiv.Perm.nodup_toList π u
    have h0 : 0 < (π.toList u).length := by omega
    have := (hnd.getElem_inj_iff (i := 0) (j := i + 1) (hi := h0) (hj := hi)).mp
      (by rw [Equiv.Perm.getElem_toList, Equiv.Perm.getElem_toList, h2, pow_zero,
        Perm.one_apply])
    omega
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨m, hm, hmv⟩ := exists_cycleMin π v
    have hu : π m ∈ U := (hU _).mpr (by rw [pinv_apply_self]; exact hm)
    refine ⟨π m, hu, ?_⟩
    have hs : π.SameCycle (π m) v := Equiv.Perm.sameCycle_apply_left.mpr hmv
    obtain ⟨i, hi, hiv⟩ := hs.exists_pow_eq_of_mem_support (hsupp _)
    rw [mem_pE_iff_getElem]
    have hlen : (π.toList (π m)).length = (π.cycleOf (π m)).support.card :=
      Equiv.Perm.length_toList _ _
    have hi1 : i + 1 < (π.toList (π m)).length := by
      rw [hlen]
      rcases Nat.lt_or_ge (i + 1) (π.cycleOf (π m)).support.card with h | h
      · exact h
      · exfalso
        have hieq : i = (π.cycleOf (π m)).support.card - 1 := by omega
        apply hv
        rw [← hiv, hieq, pow_card_pred_apply π _ (hsupp _), pinv_apply_self]
        exact hm
    refine ⟨i, hi1, ?_⟩
    rw [Equiv.Perm.getElem_toList, Equiv.Perm.getElem_toList, hiv, pow_succ', Perm.mul_apply, hiv]

/-- **One class.** Allowed permutations with the same deleted arcs number at most `H^(1/L)`. -/
lemma class_bound {Yt : Type*} [Fintype Yt] [DecidableEq Yt] (Ygr : SimpleGraph Yt)
    (Q : Finset (Perm V)) (hall : ∀ π ∈ Q, ∀ v, X.Adj v (π v))
    (hD : ∀ π ∈ Q, ∀ π' ∈ Q, deletedArcs π = deletedArcs π')
    (tX : List V) (htX : tX ≠ []) (htXnd : tX.Nodup) (htXch : tX.IsChain X.Adj)
    (htXcov : ∀ x, x ∈ tX)
    (y0 : Yt) (ty : List Yt) (hty : ty ≠ []) (hYnd : (y0 :: ty).Nodup)
    (hYch : (y0 :: ty).IsChain Ygr.Adj) (hYcov : ∀ y, y ∈ y0 :: ty) :
    Q.card ^ (4 * ty.length) ≤ (hamCycleSet (X □ (Ygr □ cycleGraph 4))).ncard := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | ⟨π0, hπ0⟩
  · have : 0 < 4 * ty.length := by
      have := List.length_pos_iff.mpr hty
      omega
    rw [Finset.card_empty, Nat.zero_pow this]
    exact Nat.zero_le _
  set U : Finset V := Finset.univ.filter (fun u => IsCycleMin π0 (π0⁻¹ u)) with hUdef
  set pt : V → V := fun u => π0⁻¹ u with hptdef
  have key : ∀ π ∈ Q, ∀ π' ∈ Q, ∀ m, IsCycleMin π m → IsCycleMin π' m ∧ π' m = π m := by
    intro π hπ π' hπ' m hm
    have h : (m, π m) ∈ deletedArcs π' :=
      hD π hπ π' hπ' ▸ (⟨hm, rfl⟩ : (m, π m) ∈ deletedArcs π)
    exact ⟨h.1, h.2.symm⟩
  have hU : ∀ π ∈ Q, ∀ u, u ∈ U ↔ IsCycleMin π (π⁻¹ u) := by
    intro π hπ u
    simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := key π0 hπ0 π hπ _ h
      rw [papply_inv_self] at h2
      have : π0⁻¹ u = π⁻¹ u := Perm.eq_inv_iff_eq.mpr h2
      rwa [← this]
    · intro h
      obtain ⟨h1, h2⟩ := key π hπ π0 hπ0 _ h
      rw [papply_inv_self] at h2
      have : π⁻¹ u = π0⁻¹ u := Perm.eq_inv_iff_eq.mpr h2
      rwa [← this]
  have hpt : ∀ π ∈ Q, ∀ u ∈ U, pt u = π⁻¹ u := by
    intro π hπ u hu
    have h := (Finset.mem_filter.mp hu).2
    obtain ⟨-, h2⟩ := key π0 hπ0 π hπ _ h
    rw [papply_inv_self] at h2
    exact Perm.eq_inv_iff_eq.mpr h2
  let f : Q → PathCover X U pt := fun π =>
    mkCover X π.1 U pt (hall π.1 π.2) (hU π.1 π.2) (hpt π.1 π.2)
  have hf : ∀ a b : Q, (f a).edges = (f b).edges → a = b := by
    intro a b hab
    apply Subtype.ext
    apply PermutationInjectivity.eq_of_same_class (hD a.1 a.2 b.1 b.2)
    ext e
    rw [← mem_mkCover_edges X a.1 U pt (hall a.1 a.2) (hU a.1 a.2) (hpt a.1 a.2),
      ← mem_mkCover_edges X b.1 U pt (hall b.1 b.2) (hU b.1 b.2) (hpt b.1 b.2)]
    change e ∈ (f a).edges ↔ e ∈ (f b).edges
    rw [hab]
  let A : Finset (PathCover X U pt) := Q.attach.image f
  have hAcard : A.card = Q.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => hf a b (congrArg PathCover.edges h)),
      Finset.card_attach]
  have hA : Set.InjOn PathCover.edges (A : Set (PathCover X U pt)) := by
    intro c hc c' hc' h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    rw [hf a b h]
  have := ProductBound.product_bound X Ygr A hA tX htX htXnd htXch htXcov y0 ty hty hYnd hYch hYcov
  rwa [hAcard] at this

variable [DecidableRel X.Adj]

theorem classes_bound_aux {Yt : Type*} [Fintype Yt] [DecidableEq Yt] (Ygr : SimpleGraph Yt)
    (tX : List V) (htX : tX ≠ []) (htXnd : tX.Nodup) (htXch : tX.IsChain X.Adj)
    (htXcov : ∀ x, x ∈ tX)
    (y0 : Yt) (ty : List Yt) (hty : ty ≠ []) (hYnd : (y0 :: ty).Nodup)
    (hYch : (y0 :: ty).IsChain Ygr.Adj) (hYcov : ∀ y, y ∈ y0 :: ty) (t : ℕ) :
    (allowedLe X t).card ^ (4 * ty.length) ≤
      (∑ j ∈ Finset.range (t + 1), (arcs X).card.choose j) ^ (4 * ty.length) *
        (hamCycleSet (X □ (Ygr □ cycleGraph 4))).ncard := by
  classical
  have hLpos : 0 < 4 * ty.length := by
    have := List.length_pos_iff.mpr hty
    omega
  set L := 4 * ty.length with hL
  set H := (hamCycleSet (X □ (Ygr □ cycleGraph 4))).ncard with hH
  set P := allowedLe X t with hP
  set T : Finset (Finset (V × V)) :=
    (Finset.range (t + 1)).biUnion (fun j => (arcs X).powersetCard j) with hT
  have hTcard : T.card ≤ ∑ j ∈ Finset.range (t + 1), (arcs X).card.choose j := by
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.card_powersetCard _ _
  have hPall : ∀ π ∈ P, (∀ v, X.Adj v (π v)) ∧ numCycles π ≤ t := by
    intro π hπ
    simpa [hP, allowedLe, allowed] using hπ
  have hmaps : ∀ π ∈ P, dArcs π ∈ T := by
    intro π hπ
    obtain ⟨hall, hnum⟩ := hPall π hπ
    rw [Finset.mem_biUnion]
    refine ⟨(dArcs π).card, Finset.mem_range.mpr (by have := card_dArcs_le π; omega),
      Finset.mem_powersetCard.mpr ⟨?_, rfl⟩⟩
    intro a ha
    rw [mem_dArcs] at ha
    simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ha.2]
    exact hall a.1
  set I := P.image dArcs with hI
  have hIT : I ⊆ T := by
    intro y hy
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hy
    exact hmaps π hπ
  set g : Finset (V × V) → ℕ := fun y => (P.filter (fun π => dArcs π = y)).card with hg
  set n := I.sup g with hn
  have hPn : P.card ≤ n * I.card :=
    Finset.card_le_mul_card_image P n (fun y hy => Finset.le_sup (f := g) hy)
  have hnH : n ^ L ≤ H := by
    rcases I.eq_empty_or_nonempty with hIe | hIne
    · rw [hn, hIe, Finset.sup_empty]
      simp [Nat.zero_pow hLpos]
    · obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup I hIne g
      rw [hn, hyeq]
      apply class_bound X Ygr _ _ _ tX htX htXnd htXch htXcov y0 ty hty hYnd hYch hYcov
      · intro π hπ
        exact (hPall π (Finset.mem_filter.mp hπ).1).1
      · intro π hπ π' hπ'
        rw [← coe_dArcs, ← coe_dArcs, (Finset.mem_filter.mp hπ).2, (Finset.mem_filter.mp hπ').2]
  calc P.card ^ L ≤ (n * I.card) ^ L := Nat.pow_le_pow_left hPn L
    _ = I.card ^ L * n ^ L := by rw [mul_pow, mul_comm]
    _ ≤ (∑ j ∈ Finset.range (t + 1), (arcs X).card.choose j) ^ L * H :=
        Nat.mul_le_mul (Nat.pow_le_pow_left ((Finset.card_le_card hIT).trans hTcard) L) hnH

end Order

end Aux

/-- If `X` has a Hamiltonian path, the number of allowed permutations of `X` with at most `t` cycles, raised to the power
`L = 4 |ty|`, is at most `S^L` times the number of Hamiltonian cycles of `X □ (Y □ C₄)`, where `S = ∑_{j ≤ t} C(N, j)` and `N`
is the number of arcs of `X`. -/
theorem classes_bound {V Yt : Type*} [Fintype V] [DecidableEq V] [Fintype Yt] [DecidableEq Yt]
    (X : SimpleGraph V) [DecidableRel X.Adj] (Ygr : SimpleGraph Yt)
    (tX : List V) (htX : tX ≠ []) (htXnd : tX.Nodup) (htXch : tX.IsChain X.Adj)
    (htXcov : ∀ x, x ∈ tX)
    (y0 : Yt) (ty : List Yt) (hty : ty ≠ []) (hYnd : (y0 :: ty).Nodup)
    (hYch : (y0 :: ty).IsChain Ygr.Adj) (hYcov : ∀ y, y ∈ y0 :: ty) (t : ℕ) :
    (allowedLe X t).card ^ (4 * ty.length) ≤
      (∑ j ∈ Finset.range (t + 1), (arcs X).card.choose j) ^ (4 * ty.length) *
        (hamCycleSet (X □ (Ygr □ cycleGraph 4))).ncard := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact classes_bound_aux X Ygr tX htX htXnd htXch htXcov y0 ty hty hYnd hYch hYcov t

end GrayCodes
