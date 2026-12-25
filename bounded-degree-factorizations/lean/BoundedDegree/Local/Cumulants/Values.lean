module

public import BoundedDegree.Local.Cumulants.Trees

@[expose] public section

/-!
# The local polynomial and its derivatives: shapes, support and single terms
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

variable {N j a n r v Δ L : ℕ}

/-! ## Shapes in the support -/

/-- A connected shape has at least `v - 1` distinct non-loop pairs. -/
lemma conn_card {s : Fin n × Fin 2 → Fin v} (hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)))
    (hv : 0 < v) : v ≤ ((univ.image (qof s)).filter fun e => ¬e.IsDiag).card + 1 := by
  have : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  set E : Finset (Sym2 (Fin v)) := (univ.image (qof s)).filter fun e => ¬e.IsDiag with hE
  set H : SimpleGraph (Fin v) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin v))) with hH
  have hHc : H.Connected := by
    refine ⟨fun x y => ?_⟩
    refine hc (fun z => H.Reachable x z) (fun i => ?_) ⟨x, .refl x⟩ y
    change H.Reachable x (s (i, 0)) ↔ H.Reachable x (s (i, 1))
    rcases eq_or_ne (s (i, 0)) (s (i, 1)) with he | hne
    · rw [he]
    have hadj : H.Adj (s (i, 0)) (s (i, 1)) := by
      rw [hH, SimpleGraph.fromEdgeSet_adj, mem_coe, hE, mem_filter, mem_image]
      exact ⟨⟨⟨i, mem_univ _, rfl⟩, fun h => hne (Sym2.mk_isDiag_iff.1 h)⟩, hne⟩
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  have h2 := hHc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h2
  refine h2.trans (Nat.add_le_add_right ?_ 1)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (finite_toSet _)
  rw [hH, SimpleGraph.edgeSet_fromEdgeSet]
  exact Set.sdiff_subset

lemma conn_le {s : Fin n × Fin 2 → Fin v} (hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)))
    (hv : 0 < v) : v ≤ n + 1 :=
  (conn_card hc hv).trans (Nat.add_le_add_right
    ((card_filter_le _ _).trans (card_image_le.trans (by simp))) 1)

/-- A connected shape with `v = n + 1` is a tree: distinct non-loop links. -/
lemma tree_distinct {s : Fin n × Fin 2 → Fin v} (hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)))
    (hv : v = n + 1) : Function.Injective (qof s) ∧ ∀ i, ¬(qof s i).IsDiag := by
  have h := conn_card hc (by omega)
  have h1 := card_filter_le (univ.image (qof s)) fun e => ¬e.IsDiag
  have h2 : (univ.image (qof s)).card ≤ n := card_image_le.trans (by simp)
  have h3 : (univ.image (qof s)).card = n := by omega
  have h4 : ((univ.image (qof s)).filter fun e => ¬e.IsDiag) = univ.image (qof s) :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  refine ⟨fun x y hxy => ?_, fun i => ?_⟩
  · have h5 : Set.InjOn (qof s) (univ : Finset (Fin n)) :=
      card_image_iff.1 (by rw [h3, card_univ, Fintype.card_fin])
    exact h5 (mem_univ x) (mem_univ y) hxy
  · have : qof s i ∈ univ.image (qof s) := mem_image_of_mem _ (mem_univ i)
    rw [← h4] at this
    exact (mem_filter.1 this).2

lemma conn_of_kap {m : ℕ → ℂ} (h0 : m 0 = 1) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v}
    (hs : Function.Surjective s) {b : Fin r → Fin v} (hk : kap m (items τ s b) ≠ 0) :
    Conn (fun i => s (i, 0)) (fun i => s (i, 1)) :=
  fun P hP hne => closed_eq_univ h0 hs hk P hP hne

/-- For distinct non-loop links the adjacency constraint is empty. -/
lemma valid_items {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v} (hinj : Function.Injective (qof s))
    (hd : ∀ i, ¬(qof s i).IsDiag) (b : Fin r → Fin v) (B : Finset (Fin n ⊕ Fin r)) :
    Valid (B.val.map (items τ s b)) := by
  have key : ∀ (x : Fin n ⊕ Fin r) (e : Sym2 (Fin v)), e ∈ apair (items τ s b x) →
      ∃ i, x = Sum.inl i ∧ qof s i = e := by
    intro x e he
    rcases x with i | k
    · have := (apair_items τ s b i e).1 he
      exact ⟨i, rfl, this.2.symm⟩
    · simp [items, apair] at he
  unfold Valid
  rw [Multiset.bind_map]
  refine ⟨Multiset.nodup_iff_count_le_one.2 fun e => ?_, fun e he => ?_⟩
  · rw [Multiset.count_bind]
    change ∑ x ∈ B, (apair (items τ s b x)).count e ≤ 1
    by_cases h : ∃ i, qof s i = e
    · obtain ⟨i0, hi0⟩ := h
      have hle : ∀ x ∈ B, (apair (items τ s b x)).count e ≤ if x = Sum.inl i0 then 1 else 0 := by
        intro x _
        split_ifs with hx
        · subst hx
          refine (Multiset.count_le_card _ _).trans ?_
          cases hτ : τ i0 <;> simp [items, apair, lk, hτ]
        · refine le_of_eq (Multiset.count_eq_zero.2 fun hm => ?_)
          obtain ⟨i, rfl, hi⟩ := key x e hm
          exact hx (congrArg _ (hinj (hi.trans hi0.symm)))
      refine (sum_le_sum hle).trans ?_
      rw [sum_ite_eq']
      split_ifs <;> omega
    · rw [sum_eq_zero fun x _ => Multiset.count_eq_zero.2 fun hm => ?_]
      · exact zero_le_one
      obtain ⟨i, _, hi⟩ := key x e hm
      exact h ⟨i, hi⟩
  · obtain ⟨x, _, hx⟩ := Multiset.mem_bind.1 he
    obtain ⟨i, _, hi⟩ := key x e hx
    exact hi ▸ hd i

/-- For distinct non-loop links the cumulant does not depend on the orientations `τ`. -/
lemma kap_indep {m : ℕ → ℂ} (h0 : m 0 = 1) {s : Fin n × Fin 2 → Fin v}
    (hinj : Function.Injective (qof s)) (hd : ∀ i, ¬(qof s i).IsDiag) (τ τ' : Fin n → Bool)
    (b : Fin r → Fin v) : kap m (items τ s b) = kap m (items τ' s b) := by
  have e : ∀ (σ : Fin n → Bool) (B : Finset (Fin n ⊕ Fin r)),
      Mf (momS m) (items σ s b) B = ∏ u, m (dg (items σ s b) B u) := fun σ B => by
    rw [Mf_momS, if_pos (valid_items hinj hd b B)]
  have e2 : ∀ (B : Finset (Fin n ⊕ Fin r)) (u), dg (items τ s b) B u = dg (items τ' s b) B u := by
    intro B u
    refine sum_congr rfl fun x _ => ?_
    rcases x with i | k <;> rfl
  unfold kap
  refine cum_congr ?_ ?_ _ fun B _ => by rw [e, e]; simp only [e2]
  · rw [e]; exact prod_eq_one fun u _ => by simp [dg, h0]
  · rw [e]; exact prod_eq_one fun u _ => by simp [dg, h0]

/-- A repeated link pair needs surplus four: the adjacency pairs are distinct. -/
lemma adjInj_of_kap {m : ℕ → ℂ} (h1 : m 1 = 0) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v}
    (hs : Function.Surjective s) {b : Fin r → Fin v} (hk : kap m (items τ s b) ≠ 0)
    (hsur : 2 * n + r ≤ 2 * v + 3) : AdjInj τ s := by
  intro x hx y hy hxy
  by_contra hne
  rw [coe_filter] at hx hy
  have hdup : Dup (items τ s b) univ s(s (x, 0), s (x, 1)) := by
    refine ⟨Sum.inl x, mem_univ _, Sum.inl y, mem_univ _, fun h => hne (Sum.inl.inj h), ?_, ?_⟩
    · exact (apair_items τ s b x _).2 ⟨hx.2, rfl⟩
    · exact (apair_items τ s b y _).2 ⟨hy.2, hxy⟩
  obtain ⟨hd, h4⟩ := kap_dup h1 _ hk hdup
  have h2 : ∀ u, 2 ≤ dg (items τ s b) univ u := fun u => by
    have a1 := dg_pos τ hs b u
    have a2 := kap_dg_ne_one h1 _ hk u
    omega
  have hne' : s (x, 0) ≠ s (x, 1) := fun h => hd (Sym2.mk_isDiag_iff.2 h)
  have h5 : ∑ u, (2 + if u ∈ ({s (x, 0), s (x, 1)} : Finset (Fin v)) then 2 else 0)
      ≤ ∑ u, dg (items τ s b) univ u := by
    refine sum_le_sum fun u _ => ?_
    split_ifs with h
    · refine h4 u ?_
      rw [mem_insert, mem_singleton] at h
      exact Sym2.mem_iff.2 h
    · exact h2 u
  rw [sum_dg, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_mem, univ_inter,
    sum_const, card_pair hne', smul_eq_mul, smul_eq_mul] at h5
  omega

/-- `2v = 2n`, `n ≥ 3`, connected and all degrees two: a simple cycle. -/
lemma cycle_distinct {m : ℕ → ℂ} (h1 : m 1 = 0) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin n}
    (hs : Function.Surjective s) (hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)))
    (hk : kap m (items τ s (Fin.elim0 : Fin 0 → Fin n)) ≠ 0) (hn : 3 ≤ n) :
    Function.Injective (qof s) ∧ ∀ i, ¬(qof s i).IsDiag := by
  set d : Fin n → ℕ := fun u => dg (items τ s (Fin.elim0 : Fin 0 → Fin n)) univ u with hd
  have h2 : ∀ u, d u = 2 := by
    have a1 : ∀ u, 2 ≤ d u := fun u => by
      have x1 := dg_pos τ hs (Fin.elim0 : Fin 0 → Fin n) u
      have x2 := kap_dg_ne_one h1 _ hk u
      simp only [hd]; omega
    have a2 : ∑ u, d u = 2 * n := by simp only [hd]; rw [sum_dg]; rfl
    intro u
    by_contra h
    have : ∑ _u : Fin n, 2 < ∑ u, d u :=
      sum_lt_sum (fun u _ => a1 u) ⟨u, mem_univ _, lt_of_le_of_ne (a1 u) (Ne.symm h)⟩
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, a2] at this
    omega
  have hsum : ∀ u, ∑ i, ((if u = s (i, 0) then 1 else 0) + if u = s (i, 1) then 1 else 0) = 2 := by
    intro u
    refine Eq.trans ?_ (h2 u)
    simp only [hd]
    unfold dg
    rw [Fintype.sum_sum_type]
    simp only [univ_eq_empty, sum_empty, add_zero]
    refine sum_congr rfl fun i _ => ?_
    have : vtx (items τ s (Fin.elim0 : Fin 0 → Fin n) (Sum.inl i)) = {s (i, 0), s (i, 1)} := rfl
    rw [this, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm]
  -- a set of links using up the degrees of its vertices is closed
  have closed : ∀ (I : Finset (Fin n)) (V : Finset (Fin n)), V.Nonempty →
      (∀ i ∈ I, s (i, 0) ∈ V ∧ s (i, 1) ∈ V) →
      (∀ u ∈ V, 2 ≤ ∑ i ∈ I, ((if u = s (i, 0) then 1 else 0) + if u = s (i, 1) then 1 else 0)) →
      V = univ := by
    intro I V hV hI hfull
    have hclosed : ∀ i, s (i, 0) ∈ V ↔ s (i, 1) ∈ V := by
      intro i
      by_cases hi : i ∈ I
      · exact ⟨fun _ => (hI i hi).2, fun _ => (hI i hi).1⟩
      have out : ∀ u ∈ V, u ≠ s (i, 0) ∧ u ≠ s (i, 1) := by
        intro u hu
        have a1 := hfull u hu
        have a2 := hsum u
        rw [← sum_add_sum_compl I] at a2
        have a3 : ((if u = s (i, 0) then 1 else 0) + if u = s (i, 1) then 1 else 0)
            ≤ ∑ i ∈ Iᶜ, ((if u = s (i, 0) then 1 else 0) + if u = s (i, 1) then 1 else 0) :=
          single_le_sum (f := fun i => (if u = s (i, 0) then 1 else 0) + if u = s (i, 1) then 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_compl.2 hi)
        constructor <;> intro h <;> rw [if_pos h] at a3 <;> omega
      exact ⟨fun h => ((out _ h).1 rfl).elim, fun h => ((out _ h).2 rfl).elim⟩
    exact eq_univ_of_forall (hc (· ∈ V) hclosed hV)
  have hloop : ∀ i, ¬(qof s i).IsDiag := by
    intro i hi
    have he : s (i, 0) = s (i, 1) := Sym2.mk_isDiag_iff.1 hi
    have := closed {i} {s (i, 0)} (singleton_nonempty _) (fun k hk => by
      rw [mem_singleton] at hk ⊢; subst hk; simp [he]) (fun u hu => by
      rw [mem_singleton] at hu; subst hu; rw [sum_singleton, if_pos rfl, if_pos he])
    have := congrArg Finset.card this
    rw [card_singleton, card_univ, Fintype.card_fin] at this
    omega
  refine ⟨fun x y hxy => ?_, hloop⟩
  by_contra hne
  have hx' : s (x, 0) ≠ s (x, 1) := fun h => hloop x (Sym2.mk_isDiag_iff.2 h)
  have := closed {x, y} {s (x, 0), s (x, 1)} (insert_nonempty _ _) (fun k hk => by
    rw [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp
    · rcases Sym2.eq_iff.1 hxy with ⟨p, q⟩ | ⟨p, q⟩
      · rw [← p, ← q]; simp
      · rw [← p, ← q]; simp) (fun u hu => by
    rw [sum_pair hne]
    rw [mem_insert, mem_singleton] at hu
    have hy : (u = s (y, 0) ∨ u = s (y, 1)) := by
      rcases Sym2.eq_iff.1 hxy with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [← p, ← q]
      exacts [hu, hu.symm]
    have e1 : 1 ≤ (if u = s (x, 0) then 1 else 0) + if u = s (x, 1) then 1 else 0 := by
      rcases hu with h | h <;> rw [if_pos h] <;> omega
    have e2 : 1 ≤ (if u = s (y, 0) then 1 else 0) + if u = s (y, 1) then 1 else 0 := by
      rcases hy with h | h <;> rw [if_pos h] <;> omega
    omega)
  have := congrArg Finset.card this
  rw [card_pair hx', card_univ, Fintype.card_fin] at this
  omega

/-! ## Sums over shapes with a constant or `τ`-independent weight -/

/-- Constant weight: the merged cumulants. -/
lemma Tv_const {x : ℂ} (h0 : psi j a x ≠ 0) (hn : 0 < n) (c : ℂ) :
    Tv j a N n 0 v x (fun _ _ => c)
      = c * (v.factorial : ℂ)⁻¹ * (1 / 2 : ℂ) ^ n * Emg (mu j a x) n v := by
  rw [Tv_zero h0]
  unfold Emg
  rw [sum_comm]
  have : ∀ s ∈ shapes n v, ∑ τ : Fin n → Bool,
        kap (mu j a x) (fun i => Sum.inl (lk τ s i)) * cst' τ * c
      = c * (1 / 2 : ℂ) ^ n * cum (mq (mu j a x) (qof s)) univ := by
    intro s _
    rw [← merged (mu_zero h0) s hn, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    unfold cst'
    ring
  rw [sum_congr rfl this, ← mul_sum]
  ring

/-- Trees and cycles: the sum factors through the alternating sum. -/
lemma Tv_indep {x : ℂ} (h0 : psi j a x ≠ 0) (U : (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ) :
    Tv j a N n r v x U = (v.factorial : ℂ)⁻¹ * (1 / 2 : ℂ) ^ n * ∑ s ∈ shapes n v,
      ∑ τ : Fin n → Bool, (∑ b : Fin r → Fin v, kap (mu j a x) (items τ s b)) * ((-1) ^ ncst τ * U τ s) := by
  unfold Tv
  rw [sum_comm, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  unfold cst'
  ring

lemma sum_indep {m : ℕ → ℂ} (h0 : m 0 = 1) {s : Fin n × Fin 2 → Fin v}
    (hinj : Function.Injective (qof s)) (hd : ∀ i, ¬(qof s i).IsDiag) (V : (Fin n → Bool) → ℂ) :
    ∑ τ : Fin n → Bool, (∑ b : Fin r → Fin v, kap m (items τ s b)) * V τ
      = (∑ b : Fin r → Fin v, kap m (items (fun _ => false) s b)) * ∑ τ, V τ := by
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  congr 1
  exact sum_congr rfl fun b _ => kap_indep h0 hinj hd _ _ b

end

end BoundedDegree.Local
