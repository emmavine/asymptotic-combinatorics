module

public import HamiltonDecompositions.HamZeroReduction
public import TwoFactorizations.ZeroDiscStepA

/-!
# `identityStep` and `remainderStep`

The expansion of `W_G` over the linear forests (`card_forest`), and the bound of the sum over the Hamilton cycles by
inclusion-exclusion over the maps of the positions into the vertices.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Equiv Polynomial Matrix
open OneFactorizations (regs Ymat)
open TwoFactorizations (mem_regs edgePairs NormBound pdens Ym norm_Ym)
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : Finset (Fin N × Fin N)}

/-! ## The graph of a set of pairs -/

lemma mem_top {q : Fin N × Fin N} : q ∈ edgePairs (⊤ : SimpleGraph (Fin N)) ↔ q.1 < q.2 := by
  simp only [edgePairs, mem_filter, mem_univ, true_and, SimpleGraph.top_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩

lemma grS_adj (hS : S ⊆ edgePairs (⊤ : SimpleGraph (Fin N))) (u v : Fin N) :
    (grS S).Adj u v ↔ (u, v) ∈ S ∨ (v, u) ∈ S := by
  unfold grS
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> exact lt_irrefl _ (mem_top.1 (hS h))

lemma edgePairs_grS (hS : S ⊆ edgePairs (⊤ : SimpleGraph (Fin N))) : edgePairs (grS S) = S := by
  ext ⟨u, v⟩
  simp only [edgePairs, mem_filter, mem_univ, true_and, grS_adj hS]
  refine ⟨fun ⟨h1, h2⟩ => h2.resolve_right fun h => ?_, fun h => ⟨mem_top.1 (hS h), Or.inl h⟩⟩
  exact lt_asymm h1 (mem_top.1 (hS h))

lemma edgePairs_sub (F : SimpleGraph (Fin N)) : edgePairs F ⊆ edgePairs (⊤ : SimpleGraph (Fin N)) := by
  intro q hq
  exact mem_top.2 (mem_filter.1 hq).2.1

lemma grS_edgePairs (F : SimpleGraph (Fin N)) : grS (edgePairs F) = F := by
  ext u v
  rw [grS_adj (edgePairs_sub F)]
  simp only [edgePairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro (h | h)
    exacts [h.2, h.2.symm]
  · intro h
    rcases lt_or_gt_of_ne h.ne with h' | h'
    exacts [Or.inl ⟨h', h⟩, Or.inr ⟨h', h.symm⟩]

lemma sub_edgePairs_iff (hS : S ⊆ edgePairs (⊤ : SimpleGraph (Fin N))) (F : SimpleGraph (Fin N)) :
    S ⊆ edgePairs F ↔ grS S ≤ F := by
  constructor
  · intro h u v huv
    rcases (grS_adj hS u v).1 huv with h' | h'
    · exact (mem_filter.1 (h h')).2.2
    · exact ((mem_filter.1 (h h')).2.2).symm
  · intro h q hq
    simp only [edgePairs, mem_filter, mem_univ, true_and]
    exact ⟨mem_top.1 (hS hq), h ((grS_adj hS _ _).2 (Or.inl hq))⟩

lemma edgeFinset_card (H : SimpleGraph (Fin N)) : H.edgeFinset.card = (edgePairs H).card := by
  symm
  refine card_bij (fun q _ => s(q.1, q.2)) (fun q hq => ?_) (fun a ha b hb hab => ?_) fun e he => ?_
  · simpa using (mem_filter.1 hq).2.2
  · have ha' := (mem_filter.1 ha).2.1
    have hb' := (mem_filter.1 hb).2.1
    rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1, h2] at ha'
      exact absurd (ha'.trans hb') (lt_irrefl _)
  · induction e using Sym2.ind with
    | _ u v =>
      have h : H.Adj u v := by simpa using he
      rcases lt_or_gt_of_ne h.ne with h' | h'
      · exact ⟨(u, v), mem_filter.2 ⟨mem_univ _, h', h⟩, rfl⟩
      · exact ⟨(v, u), mem_filter.2 ⟨mem_univ _, h', h.symm⟩, Sym2.eq_swap⟩

lemma sum_dg (H : SimpleGraph (Fin N)) : ∑ v, Forest.dg H v = 2 * (edgePairs H).card := by
  rw [← edgeFinset_card, ← H.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  unfold Forest.dg
  congr

lemma card_edgePairs_ham {F : SimpleGraph (Fin N)} (hF : F ∈ hams N) : (edgePairs F).card = N := by
  have h := sum_dg F
  simp only [Forest.dg_ham hF, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-! ## The linear forests -/

lemma mem_LF : S ∈ LF N ↔ S ⊆ edgePairs (⊤ : SimpleGraph (Fin N)) ∧ (grS S).IsAcyclic ∧
    ∀ v, Forest.dg (grS S) v ≤ 2 := by
  unfold LF
  rw [mem_filter, mem_powerset]

lemma card_LF (hN : 0 < N) (h : S ∈ LF N) : S.card + 1 ≤ N := by
  obtain ⟨hS, hac, -⟩ := mem_LF.1 h
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 := hac.ncard_edgeSet_add_one_le_card
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, edgeFinset_card, edgePairs_grS hS,
    Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  exact h1

/-- A linear forest is contained in `2^P (N-1-|S|)!/2` Hamilton cycles. -/
lemma two_cH (hN : 3 ≤ N) (h : S ∈ LF N) :
    2 * Forest.cH (grS S) = 2 ^ pathsS S * (N - 1 - S.card).factorial := by
  obtain ⟨hS, hac, h2⟩ := mem_LF.1 h
  have hc := card_LF (by omega) h
  have hsum : ∑ v, Forest.dg (grS S) v = 2 * S.card := by rw [sum_dg, edgePairs_grS hS]
  have h1 := (Forest.counts h2).2
  have hV : (Forest.V (grS S) 1).card = 2 * pathsS S := by
    unfold pathsS
    omega
  exact Forest.card_forest hN (N - 1 - S.card) S.card (pathsS S) (grS S) hac h2 hsum (by omega) hV

/-- A set of fewer than `N` edges of a Hamilton cycle is a linear forest. -/
lemma mem_LF_of_sub {F : SimpleGraph (Fin N)} (hF : F ∈ hams N) (hS : S ⊆ edgePairs (⊤ : SimpleGraph (Fin N)))
    (hle : grS S ≤ F) (hc : S.card < N) : S ∈ LF N := by
  have h2 : ∀ v, Forest.dg (grS S) v ≤ 2 := fun v => (Forest.dg_mono hle v).trans_eq (Forest.dg_ham hF v)
  refine mem_LF.2 ⟨hS, ?_, h2⟩
  intro u c hcyc
  -- all the vertices of the cycle have degree two
  have hdeg : ∀ v ∈ c.support, Forest.dg (grS S) v = 2 := by
    intro v hv
    have h3 := hcyc.ncard_neighborSet_toSubgraph_eq_two hv
    have h4 : c.toSubgraph.neighborSet v ⊆ (univ.filter ((grS S).Adj v) : Set (Fin N)) := by
      intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact c.toSubgraph.adj_sub hw
    have h5 := Set.ncard_le_ncard h4 (finite_toSet _)
    rw [h3, Set.ncard_coe_finset] at h5
    exact le_antisymm (h2 v) h5
  have hcl : ∀ v ∈ c.support, ∀ w, F.Adj v w → w ∈ c.support := by
    intro v hv w hw
    have h6 : (grS S).Adj v w := Forest.adj_of_dg hle (by rw [Forest.dg_ham hF, hdeg v hv]) hw
    have h7 : c.toSubgraph.neighborSet v = (univ.filter ((grS S).Adj v) : Set (Fin N)) := by
      refine Set.eq_of_subset_of_ncard_le (fun w hw => ?_) ?_ (finite_toSet _)
      · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
        exact c.toSubgraph.adj_sub hw
      · rw [hcyc.ncard_neighborSet_toSubgraph_eq_two hv, Set.ncard_coe_finset]
        exact h2 v
    have h8 : w ∈ c.toSubgraph.neighborSet v := by
      rw [h7]
      simpa using h6
    have h9 : c.toSubgraph.Adj v w := h8
    exact c.mem_verts_toSubgraph.1 (c.toSubgraph.edge_vert h9.symm)
  have hall : ∀ w, w ∈ c.support := by
    intro w
    have hr : F.Reachable u w := (mem_hams.1 hF).2.preconnected u w
    have key : ∀ {a b : Fin N} (q : F.Walk a b), a ∈ c.support → b ∈ c.support := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hab _ ih => exact fun ha => ih (hcl _ ha _ hab)
    exact hr.elim fun q => key q c.start_mem_support
  have h10 := sum_dg (grS S)
  rw [sum_congr rfl fun v _ => hdeg v (hall v), edgePairs_grS hS, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h10
  omega

/-! ## The identity -/

/-- The sum over the pairs (cycle, proper set of edges of it). -/
lemma sum_sub_ham (hN : 3 ≤ N) (f : Finset (Fin N × Fin N) → ℂ) :
    ∑ F ∈ hams N, ∑ S ∈ (edgePairs F).powerset, f S =
      (∑ F ∈ hams N, f (edgePairs F)) + ∑ S ∈ LF N, (Forest.cH (grS S) : ℂ) * f S := by
  set A := (edgePairs (⊤ : SimpleGraph (Fin N))).powerset.filter fun S => S.card < N with hA
  have h1 : ∀ F ∈ hams N, ∑ S ∈ (edgePairs F).powerset, f S =
      f (edgePairs F) + ∑ S ∈ A, if grS S ≤ F then f S else 0 := by
    intro F hF
    have h2 : (edgePairs F).powerset.erase (edgePairs F) = A.filter fun S => grS S ≤ F := by
      ext S
      rw [mem_erase, mem_powerset, hA, mem_filter, mem_filter, mem_powerset]
      constructor
      · rintro ⟨hne, hsub⟩
        have hS := hsub.trans (edgePairs_sub F)
        refine ⟨⟨hS, ?_⟩, (sub_edgePairs_iff hS F).1 hsub⟩
        have := card_lt_card (hsub.ssubset_of_ne hne)
        rwa [card_edgePairs_ham hF] at this
      · rintro ⟨⟨hS, hc⟩, hle⟩
        refine ⟨?_, (sub_edgePairs_iff hS F).2 hle⟩
        rintro rfl
        rw [card_edgePairs_ham hF] at hc
        exact lt_irrefl _ hc
    rw [← add_sum_erase _ _ (mem_powerset_self (edgePairs F)), h2, sum_filter]
  rw [sum_congr rfl h1, sum_add_distrib, sum_comm]
  congr 1
  have h3 : ∀ S ∈ A, (∑ F ∈ hams N, if grS S ≤ F then f S else 0) = (Forest.cH (grS S) : ℂ) * f S := by
    intro S _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [sum_congr rfl h3]
  symm
  refine sum_subset (fun S hS => ?_) fun S hS hn => ?_
  · have := card_LF (by omega) hS
    rw [hA, mem_filter, mem_powerset]
    exact ⟨(mem_LF.1 hS).1, by omega⟩
  · rw [hA, mem_filter, mem_powerset] at hS
    have : Forest.cH (grS S) = 0 := by
      unfold Forest.cH
      rw [card_eq_zero, filter_eq_empty_iff]
      intro F hF hle
      exact hn (mem_LF_of_sub hF hS.1 hle hS.2)
    rw [this, Nat.cast_zero, zero_mul]

theorem identityStep : IdentityStep := by
  intro N hN G p
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hdeg : (Lpoly (Bm G p)).natDegree ≤ N - 1 := by
    unfold Lpoly
    refine natDegree_sum_le_of_forall_le _ _ fun S hS => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := card_LF (by omega) hS
    omega
  refine ⟨hdeg, fun t => ?_⟩
  set y : Fin N × Fin N → ℂ := fun q => (Ymat G p q.1 q.2 : ℂ) with hy
  set f : Finset (Fin N × Fin N) → ℂ := fun S => (∏ q ∈ S, y q) * t ^ S.card with hf
  have hW : aeval t (Wpoly G p) = ((hams N).card : ℂ)⁻¹ *
      ∑ F ∈ hams N, ∑ S ∈ (edgePairs F).powerset, f S := by
    unfold Wpoly
    rw [map_mul, map_sum, aeval_C, map_inv₀, map_natCast]
    congr 1
    refine sum_congr rfl fun F _ => ?_
    have h : ∀ q : Fin N × Fin N, aeval t (1 + C (Ymat G p q.1 q.2) * X) = 1 + y q * t := fun q => by
      rw [map_add, map_one, map_mul, aeval_C, aeval_X]
      rfl
    rw [map_prod, prod_congr rfl fun q _ => h q, prod_one_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const]
  -- the linear forests
  have hL : ∑ s ∈ range N, (Lpoly (Bm G p)).coeff s * ((N : ℂ) * t) ^ s * ((N - 1 - s).factorial : ℂ) /
        ((N - 1).factorial : ℂ) =
      ∑ S ∈ LF N, ((hams N).card : ℂ)⁻¹ * ((Forest.cH (grS S) : ℂ) * f S) := by
    have hc : ∀ s, (Lpoly (Bm G p)).coeff s =
        ∑ S ∈ LF N, if S.card = s then 2 ^ pathsS S * ∏ q ∈ S, Bm G p q.1 q.2 else 0 := by
      intro s
      unfold Lpoly
      rw [finsetSum_coeff]
      refine sum_congr rfl fun S _ => ?_
      rw [coeff_C_mul_X_pow]
      by_cases h : S.card = s
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    simp only [hc, sum_mul, sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun S hS => ?_
    have hcard := card_LF (by omega) hS
    rw [sum_eq_single S.card]
    · rw [if_pos rfl]
      have hB : ∏ q ∈ S, Bm G p q.1 q.2 = (∏ q ∈ S, y q) / (N : ℂ) ^ S.card := by
        rw [← prod_const, ← prod_div_distrib]
        refine prod_congr rfl fun q _ => ?_
        unfold Bm
        push_cast
        rfl
      have h2 : (2 : ℂ) * (Forest.cH (grS S) : ℂ) = 2 ^ pathsS S * ((N - 1 - S.card).factorial : ℂ) := by
        have := congrArg (fun m : ℕ => (m : ℂ)) (two_cH hN hS)
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
      have h3 : (2 : ℂ) * ((hams N).card : ℂ) = ((N - 1).factorial : ℂ) := by
        have := congrArg (fun m : ℕ => (m : ℂ)) (hamCount N hN)
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
      have h4 : ((N - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have h5 : ((hams N).card : ℂ) ≠ 0 := fun h => h4 (by rw [← h3, h, mul_zero])
      have h6 : (N : ℂ) ^ S.card ≠ 0 := pow_ne_zero _ hNc
      simp only [hf]
      rw [hB, mul_pow]
      field_simp
      linear_combination ((∏ q ∈ S, y q) * t ^ S.card * (Forest.cH (grS S) : ℂ)) * h3 -
        ((∏ q ∈ S, y q) * t ^ S.card * ((hams N).card : ℂ)) * h2
    · intro s _ hs
      rw [if_neg (Ne.symm hs), zero_mul, zero_mul, zero_div]
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  have hT : ∑ F ∈ hams N, f (edgePairs F) = t ^ N * ∑ F ∈ hams N, ∏ q ∈ edgePairs F, y q := by
    rw [mul_sum]
    refine sum_congr rfl fun F hF => ?_
    simp only [hf, card_edgePairs_ham hF, mul_comm]
  rw [hW, sum_sub_ham hN, hL, hT, mul_add, add_comm]
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · rw [mul_sum]
  · simp only [hy]
    ring

/-! ## The bound of the sum over the Hamilton cycles -/

/-- A sum over walks is an entry of a power. -/
lemma sum_walk {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ) (c : V → ℂ) :
    ∀ (n : ℕ) (a : V), ∑ f : Fin (n + 1) → V,
      (if f 0 = a then (∏ i : Fin n, A (f i.castSucc) (f i.succ)) * c (f (Fin.last n)) else 0) =
        ((A ^ n) *ᵥ c) a := by
  intro n
  induction n with
  | zero =>
    intro a
    rw [pow_zero, one_mulVec]
    rw [sum_eq_single (fun _ => a)]
    · simp
    · intro f _ hf
      rw [if_neg fun h => hf (funext fun i => by rw [Fin.fin_one_eq_zero i, h])]
    · simp
  | succ n ih =>
    intro a
    have e : ∑ f : Fin (n + 1 + 1) → V,
        (if f 0 = a then (∏ i : Fin (n + 1), A (f i.castSucc) (f i.succ)) * c (f (Fin.last (n + 1))) else 0) =
        ∑ x : V × (Fin (n + 1) → V), if x.1 = a then A x.1 (x.2 0) *
          ((∏ i : Fin n, A (x.2 i.castSucc) (x.2 i.succ)) * c (x.2 (Fin.last n))) else 0 := by
      symm
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => V) _ _ fun x => ?_
      have h0 : (Fin.consEquiv fun _ => V) x = Fin.cons x.1 x.2 := rfl
      rw [h0, Fin.cons_zero, Fin.prod_univ_succ]
      have h1 : ∀ i : Fin n, (i.succ).castSucc = (i.castSucc).succ := fun i => rfl
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h1]
      have h2 : Fin.last (n + 1) = (Fin.last n).succ := rfl
      rw [h2, Fin.cons_succ, mul_assoc]
    rw [e, Fintype.sum_prod_type, sum_eq_single a]
    · simp only [if_true]
      rw [pow_succ', ← mulVec_mulVec]
      simp only [mulVec, dotProduct]
      rw [← sum_fiberwise_of_maps_to (g := fun f : Fin (n + 1) → V => f 0) (t := univ) fun _ _ => mem_univ _]
      refine sum_congr rfl fun b _ => ?_
      have h := ih b
      simp only [mulVec, dotProduct] at h
      rw [← h, mul_sum, sum_filter]
      refine sum_congr rfl fun f _ => ?_
      by_cases hf : f 0 = b
      · rw [if_pos hf, if_pos hf, hf]
      · rw [if_neg hf, if_neg hf, mul_zero]
    · intro x _ hx
      simp only [if_neg hx, sum_const_zero]
    · simp

/-- The sum over the closed walks is the trace. -/
lemma sum_closed {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ) (n : ℕ) :
    ∑ f : Fin (n + 1) → V, ∏ i : Fin (n + 1), A (f i) (f (i + 1)) = (A ^ (n + 1)).trace := by
  unfold Matrix.trace
  have e : ∀ f : Fin (n + 1) → V, ∏ i : Fin (n + 1), A (f i) (f (i + 1)) =
      ∑ a, if f 0 = a then (∏ i : Fin n, A (f i.castSucc) (f i.succ)) * A (f (Fin.last n)) a else 0 := by
    intro f
    rw [sum_ite_eq univ (f 0), if_pos (mem_univ _), Fin.prod_univ_castSucc]
    simp only [Fin.coeSucc_eq_succ, Fin.last_add_one]
  rw [sum_congr rfl fun f _ => e f, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_walk A (fun x => A x a) n a, diag_apply, pow_succ, Matrix.mul_apply]
  rfl

lemma norm_trace_le {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ) :
    ‖A.trace‖ ≤ Fintype.card V * ‖A‖ := by
  have h : ∀ a, ‖A a a‖ ≤ ‖A‖ := by
    intro a
    have h1 := l2_opNorm_mulVec A (EuclideanSpace.single a (1 : ℂ))
    rw [PiLp.norm_single, norm_one, mul_one] at h1
    refine le_trans ?_ h1
    refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ a)
    simp
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => h a).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- The sum over the permutations, by inclusion-exclusion. -/
lemma norm_sum_perm (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a : ℝ) (ha : ‖A‖ ≤ a) :
    ‖∑ σ : Perm (Fin (n + 1)), ∏ i : Fin (n + 1), A (σ i) (σ (i + 1))‖ ≤ (n + 1) * (2 * a) ^ (n + 1) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  set g : (Fin (n + 1) → Fin (n + 1)) → ℂ := fun f => ∏ i, A (f i) (f (i + 1)) with hg
  set χ : Finset (Fin (n + 1)) → (Fin (n + 1) → Fin (n + 1)) → ℂ :=
    fun S f => if ∀ i, f i ∈ S then g f else 0 with hχ
  -- inclusion-exclusion
  have h1 : ∀ f : Fin (n + 1) → Fin (n + 1),
      ∑ S : Finset (Fin (n + 1)), (-1 : ℂ) ^ (Sᶜ).card * χ S f = if Function.Bijective f then g f else 0 := by
    intro f
    set I : Finset (Fin (n + 1)) := univ.image f with hI
    have e : ∑ S : Finset (Fin (n + 1)), (-1 : ℂ) ^ (Sᶜ).card * χ S f =
        (∑ T ∈ (Iᶜ).powerset, (-1 : ℂ) ^ T.card) * g f := by
      have e1 : ∑ S : Finset (Fin (n + 1)), (-1 : ℂ) ^ (Sᶜ).card * χ S f =
          ∑ T : Finset (Fin (n + 1)), (-1 : ℂ) ^ T.card * χ Tᶜ f := by
        refine Fintype.sum_equiv ((compl_involutive (α := Finset (Fin (n + 1)))).toPerm _) _ _ fun S => ?_
        rw [Function.Involutive.coe_toPerm, compl_compl]
      have e2 : (Iᶜ).powerset = univ.filter fun T => ∀ i, f i ∈ Tᶜ := by
        ext T
        rw [mem_powerset, mem_filter]
        simp only [mem_univ, true_and, mem_compl]
        constructor
        · intro h i hi
          exact mem_compl.1 (h hi) (mem_image_of_mem _ (mem_univ _))
        · intro h x hx
          rw [mem_compl, hI, mem_image]
          rintro ⟨i, -, rfl⟩
          exact h i hx
      rw [e1, e2, sum_filter, sum_mul]
      refine sum_congr rfl fun T _ => ?_
      simp only [hχ]
      split_ifs
      · rfl
      · rw [mul_zero, zero_mul]
    have h2 : ∑ T ∈ (Iᶜ).powerset, (-1 : ℂ) ^ T.card = if Iᶜ = ∅ then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : ℂ)) (sum_powerset_neg_one_pow_card (x := Iᶜ))
      simpa [apply_ite (fun z : ℤ => (z : ℂ))] using this
    have h3 : Iᶜ = ∅ ↔ Function.Bijective f := by
      rw [compl_eq_empty_iff, ← Finite.surjective_iff_bijective, eq_univ_iff_forall]
      simp only [hI, mem_image, mem_univ, true_and]
      rfl
    rw [e, h2]
    by_cases h : Function.Bijective f
    · rw [if_pos (h3.2 h), if_pos h, one_mul]
    · rw [if_neg (fun h' => h (h3.1 h')), if_neg h, zero_mul]
  have h4 : ∑ σ : Perm (Fin (n + 1)), g σ =
      ∑ S : Finset (Fin (n + 1)), (-1 : ℂ) ^ (Sᶜ).card * ∑ f, χ S f := by
    simp only [mul_sum]
    rw [sum_comm, sum_congr rfl fun f _ => h1 f, ← sum_filter]
    refine sum_bij (fun σ _ => ⇑σ) (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.bijective⟩)
      (fun _ _ _ _ h => Equiv.coe_fn_injective h) (fun f hf => ?_) fun _ _ => rfl
    exact ⟨Equiv.ofBijective f (mem_filter.1 hf).2, mem_univ _, rfl⟩
  -- each term is the trace of a power of a compression
  have h5 : ∀ S : Finset (Fin (n + 1)), ‖∑ f, χ S f‖ ≤ (n + 1) * a ^ (n + 1) := by
    intro S
    set D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := diagonal fun i => if i ∈ S then 1 else 0 with hD
    set M := D * A * D with hM
    have hMa : ∀ u v, M u v = if u ∈ S ∧ v ∈ S then A u v else 0 := by
      intro u v
      rw [hM, hD, mul_diagonal, diagonal_mul]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
    have e : ∑ f, χ S f = (M ^ (n + 1)).trace := by
      rw [← sum_closed]
      refine sum_congr rfl fun f _ => ?_
      simp only [hχ, hg, hMa]
      split_ifs with h
      · exact prod_congr rfl fun i _ => (if_pos ⟨h i, h (i + 1)⟩).symm
      · obtain ⟨i, hi⟩ := not_forall.1 h
        exact (prod_eq_zero (mem_univ i) (if_neg fun h' => hi h'.1)).symm
    have hDn : ‖D‖ ≤ 1 := by
      rw [hD, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      split_ifs <;> simp
    have hMn : ‖M‖ ≤ a := by
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hDn ha (norm_nonneg _) zero_le_one)) hDn
        (norm_nonneg _) (by rw [one_mul]; exact ha0)).trans_eq ?_
      ring
    rw [e]
    refine (norm_trace_le _).trans ?_
    rw [Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_left ((norm_pow_le' M (Nat.succ_pos n)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hMn _)) (by positivity)
  have h6 : ‖∑ σ : Perm (Fin (n + 1)), g σ‖ ≤ ∑ _S : Finset (Fin (n + 1)), ((n : ℝ) + 1) * a ^ (n + 1) := by
    rw [h4]
    refine (norm_sum_le _ _).trans (sum_le_sum fun S _ => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact h5 S
  refine h6.trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  push_cast
  ring

/-- The successor on the positions of a cycle. -/
lemma val_succ_iff {n : ℕ} (a b : Fin (n + 1)) :
    (b.val = a.val + 1 ∨ (a.val + 1 = n + 1 ∧ b.val = 0)) ↔ b = a + 1 := by
  rw [Fin.ext_iff, Fin.val_add_one]
  have := a.isLt
  have := b.isLt
  split_ifs with h
  · have := congrArg Fin.val h
    rw [Fin.val_last] at this
    omega
  · have : a.val ≠ n := fun h' => h (Fin.ext (by rw [Fin.val_last]; exact h'))
    omega

/-- The weight of a cycle is the product along its numbering. -/
lemma prod_cycG {n : ℕ} (hn : 2 ≤ n) (e : Perm (Fin (n + 1))) (y : Fin (n + 1) → Fin (n + 1) → ℂ)
    (hy : ∀ u v, y u v = y v u) :
    ∏ q ∈ edgePairs (cycG e), y q.1 q.2 = ∏ i : Fin (n + 1), y (e.symm i) (e.symm (i + 1)) := by
  have hN : 3 ≤ n + 1 := by omega
  have h1 : (1 : Fin (n + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hadj : ∀ i : Fin (n + 1), (cycG e).Adj (e.symm i) (e.symm (i + 1)) := by
    intro i
    rw [cycG_adj hN, e.apply_symm_apply, e.apply_symm_apply]
    rcases (val_succ_iff i (i + 1)).2 rfl with h | h
    exacts [Or.inl h, Or.inr (Or.inr (Or.inr h))]
  set pairOf : Fin (n + 1) → Fin (n + 1) × Fin (n + 1) := fun i =>
    if e.symm i < e.symm (i + 1) then (e.symm i, e.symm (i + 1)) else (e.symm (i + 1), e.symm i) with hp
  have hmem : ∀ i, pairOf i ∈ edgePairs (cycG e) := by
    intro i
    have h := hadj i
    simp only [hp, edgePairs, mem_filter, mem_univ, true_and]
    split_ifs with h'
    · exact ⟨h', h⟩
    · exact ⟨lt_of_le_of_ne (not_lt.1 h') h.ne', h.symm⟩
  have hinj : Function.Injective pairOf := by
    intro i k h
    have h' : (e.symm i = e.symm k ∧ e.symm (i + 1) = e.symm (k + 1)) ∨
        (e.symm i = e.symm (k + 1) ∧ e.symm (i + 1) = e.symm k) := by
      simp only [hp] at h
      split_ifs at h <;> rw [Prod.mk.injEq] at h <;> tauto
    rcases h' with ⟨h2, -⟩ | ⟨h2, h3⟩
    · exact e.symm.injective h2
    · have a1 := e.symm.injective h2
      have a2 := e.symm.injective h3
      have a3 : k + (1 + 1) = k := by rw [← add_assoc, ← a1, a2]
      have a4 : (1 : Fin (n + 1)) + 1 = 0 := by
        have := congrArg (fun z => z - k) a3
        simpa using this
      have := congrArg Fin.val a4
      rw [Fin.val_add, h1, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
      omega
  have himg : univ.image pairOf = edgePairs (cycG e) := by
    refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hq
      exact hmem i
    · rw [card_edgePairs_ham (cycG_mem hN e), card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  rw [← himg, prod_image fun _ _ _ _ h => hinj h]
  refine prod_congr rfl fun i _ => ?_
  simp only [hp]
  split_ifs
  · rfl
  · exact hy _ _

/-- The permutations are the pointed oriented Hamilton cycles. -/
lemma sum_perm_cyc (hN : 3 ≤ N) (w : SimpleGraph (Fin N) → ℂ) :
    ∑ e : Perm (Fin N), w (cycG e) = (2 * N : ℕ) * ∑ F ∈ hams N, w F := by
  set A : Finset (Σ _ : SimpleGraph (Fin N), Fin N × Fin N) :=
    (hams N).sigma fun F => univ.filter fun d => F.Adj d.1 d.2 with hA
  have h1 : ∑ x ∈ A, w x.1 = (2 * N : ℕ) * ∑ F ∈ hams N, w F := by
    rw [hA, sum_sigma, mul_sum]
    refine sum_congr rfl fun F hF => ?_
    have h := TwoFactorizations.SmallDeg.card_darts (hams_sub hF) univ
    have h' : (univ.filter fun d : Fin N × Fin N => F.Adj d.1 d.2).card = 2 * N := by simpa using h
    simp only [sum_const, h', nsmul_eq_mul]
  rw [← h1]
  refine sum_bij (fun e _ => ⟨cycG e, (e.symm ⟨N - 1, by omega⟩, e.symm ⟨0, by omega⟩)⟩) (fun e _ => ?_)
    (fun e _ e' _ h => ?_) (fun ⟨F, p, q⟩ h => ?_) fun _ _ => rfl
  · rw [hA, mem_sigma]
    refine ⟨cycG_mem hN e, mem_filter.2 ⟨mem_univ _, (cycG_adj hN e _ _).2 ?_⟩⟩
    simp; omega
  · rw [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨g1, g2, g3⟩ := h
    have I := cycG_idx hN e
    have J := cycG_idx hN e'
    rw [← g1, ← g2, ← g3] at J
    have := I.unique hN J
    ext z
    exact congrFun this z
  · rw [hA, mem_sigma] at h
    obtain ⟨hF, hadj⟩ := h
    obtain ⟨f, I⟩ := exists_idx hF (mem_filter.1 hadj).2
    let g : Fin N → Fin N := fun z => ⟨f z, I.lt z⟩
    have hg : Function.Injective g := fun z w h => I.inj z w (congrArg Fin.val h)
    let e : Perm (Fin N) := Equiv.ofBijective g ⟨hg, Finite.injective_iff_surjective.1 hg⟩
    have he : ∀ z, (e z).val = f z := fun z => rfl
    refine ⟨e, mem_univ _, ?_⟩
    have c1 : cycG e = F := by
      ext z w
      rw [cycG_adj hN, I.adj, he, he]
    have c2 : e.symm ⟨N - 1, by omega⟩ = p := by
      rw [symm_apply_eq]; apply Fin.ext; rw [he]; have h5 : f p + 1 = N := I.fp; change N - 1 = f p; omega
    have c3 : e.symm ⟨0, by omega⟩ = q := by
      rw [symm_apply_eq]; apply Fin.ext; rw [he]; exact I.fq.symm
    rw [c1, c2, c3]

theorem remainderStep : RemainderStep := by
  intro n j hn G hNB
  set p := pdens n j with hp
  set a : ℝ := 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * n + 1 : ℕ) with ha
  have hA : ‖Ym G p‖ ≤ a := norm_Ym G hNB
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hA
  have hN : 3 ≤ 2 * n + 1 := by omega
  set y : Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ := fun u v => (Ymat G p u v : ℂ) with hy
  have hys : ∀ u v, y u v = y v u := fun u v => by
    simp only [hy, OneFactorizations.ClusterExpansion.Ymat_symm G p u v]
  set w : SimpleGraph (Fin (2 * n + 1)) → ℂ := fun F => ∏ q ∈ edgePairs F, y q.1 q.2 with hw
  have h1 := sum_perm_cyc hN w
  have h2 : ∑ e : Perm (Fin (2 * n + 1)), w (cycG e) =
      ∑ σ : Perm (Fin (2 * n + 1)), ∏ i, Ym G p (σ i) (σ (i + 1)) := by
    refine Fintype.sum_equiv (Equiv.inv (Perm (Fin (2 * n + 1)))) _ _ fun e => ?_
    exact prod_cycG (by omega) e y hys
  have h3 := norm_sum_perm (2 * n) (Ym G p) a hA
  rw [← h2, h1, norm_mul, Complex.norm_natCast] at h3
  have e : ∑ F ∈ hams (2 * n + 1), w F =
      ((∑ F ∈ hams (2 * n + 1), ∏ q ∈ edgePairs F, Ymat G p q.1 q.2 : ℝ) : ℂ) := by
    simp only [hw, hy]
    push_cast
    rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h3
  have hM : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n + 1)
  have e2 : (((2 * (2 * n + 1) : ℕ)) : ℝ) = 2 * ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
  have e3 : ((2 * n : ℕ) : ℝ) + 1 = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e2, e3] at h3
  have h4 : ((2 * n + 1 : ℕ) : ℝ) * (2 * |∑ F ∈ hams (2 * n + 1), ∏ q ∈ edgePairs F, Ymat G p q.1 q.2|) ≤
      ((2 * n + 1 : ℕ) : ℝ) * (2 * a) ^ (2 * n + 1) := by
    refine le_trans (le_of_eq ?_) h3
    ring
  exact le_of_mul_le_mul_left h4 hM

end

end HamiltonDecompositions
