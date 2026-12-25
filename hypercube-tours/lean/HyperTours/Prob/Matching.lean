module

public import Mathlib

/-!
# Optimal degree-constrained subgraphs of a bipartite graph and their prices

This replaces the linear programming duality of Section 5 of the article: an optimal
fractional solution can be chosen integral (cycle cancelling), and the absence of negative
cycles in the residual graph gives the prices.
-/

@[expose] public section

open Finset

namespace HyperTours.Bip

/-! ## Potentials without negative cycles (as in the assignment project) -/

section Potential

variable {α : Type*} [Fintype α] [DecidableEq α] (ℓ : α → α → ℝ) (adj : α → α → Prop)

/-- Length of a path. -/
def plen : List α → ℝ
  | a :: b :: l => ℓ a b + plen (b :: l)
  | _ => 0

lemma plen_append (p : List α) (i : α) (q : List α) :
    plen ℓ (p ++ i :: q) = plen ℓ (p ++ [i]) + plen ℓ (i :: q) := by
  induction p with
  | nil => simp [plen]
  | cons a p ih =>
    cases p with
    | nil => simp [plen]
    | cons b p =>
      simp only [List.cons_append, plen] at ih ⊢
      rw [ih]; ring

lemma plen_eq_zipWith : ∀ l : List α, plen ℓ l = (List.zipWith ℓ l l.tail).sum
  | [] => by simp [plen]
  | [_] => by simp [plen]
  | a :: b :: l => by
    have := plen_eq_zipWith (b :: l)
    simp only [List.tail_cons] at this ⊢
    simp [plen, this]

/-- If there is no negative cycle then there are potentials. -/
lemma exists_potential
    (hcyc : ∀ a t, (a :: t).Nodup → (a :: t ++ [a]).IsChain adj → 0 ≤ plen ℓ (a :: t ++ [a])) :
    ∃ f : α → ℝ, ∀ k i, adj k i → f i ≤ f k + ℓ k i := by
  classical
  set paths : α → Finset {l : List α // l.Nodup} := fun i =>
    {l | l.1.IsChain adj ∧ l.1.getLast? = some i} with hpaths
  have hne : ∀ i, (paths i).Nonempty := fun i =>
    ⟨⟨[i], List.nodup_singleton i⟩, by simp [hpaths]⟩
  set f : α → ℝ := fun i => (paths i).inf' (hne i) fun l => plen ℓ l.1 with hf
  refine ⟨f, fun k i hki => ?_⟩
  obtain ⟨⟨p, hp⟩, hpk, hmin⟩ := exists_mem_eq_inf' (hne k) fun l => plen ℓ l.1
  simp only [hpaths, mem_filter, mem_univ, true_and] at hpk
  have hfk : f k = plen ℓ p := hmin
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 hpk.2
  have hle : ∀ l : List α, l.Nodup → l.IsChain adj → l.getLast? = some i → f i ≤ plen ℓ l :=
    fun l h1 h2 h3 => inf'_le (fun l : {l : List α // l.Nodup} => plen ℓ l.1)
      (b := ⟨l, h1⟩) (by simp [hpaths, h2, h3])
  by_cases hi : i ∈ q ++ [k]
  · obtain ⟨p1, p2, hsplit⟩ := List.append_of_mem hi
    have hchain : (p1 ++ i :: p2).IsChain adj := hsplit ▸ hpk.1
    have hnd : (p1 ++ i :: p2).Nodup := hsplit ▸ hp
    have hpre : p1 ++ i :: p2 = (p1 ++ [i]) ++ p2 := by simp
    have h1 : f i ≤ plen ℓ (p1 ++ [i]) := by
      refine hle _ ?_ ?_ (by simp)
      · rw [hpre] at hnd; exact hnd.of_append_left
      · rw [hpre] at hchain; exact hchain.left_of_append
    have hlast : (i :: p2).getLast? = some k := by
      have : (p1 ++ i :: p2).getLast? = some k := by rw [← hsplit]; simp
      rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
    have h2 : 0 ≤ plen ℓ (i :: p2 ++ [i]) := by
      refine hcyc i p2 hnd.of_append_right ?_
      refine List.IsChain.append hchain.right_of_append (List.isChain_singleton _) ?_
      intro x hx y hy
      rw [hlast] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx hy
      exact hki
    have h3 : plen ℓ (i :: p2 ++ [i]) = plen ℓ (i :: p2) + ℓ k i := by
      obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.1 hlast
      rw [hr, List.append_assoc, List.singleton_append, plen_append]
      simp [plen]
    have h4 : plen ℓ (q ++ [k]) = plen ℓ (p1 ++ [i]) + plen ℓ (i :: p2) := by
      rw [hsplit, plen_append]
    linarith
  · have h1 : f i ≤ plen ℓ (q ++ [k] ++ [i]) := by
      refine hle _ ?_ ?_ (by rw [List.getLast?_concat])
      · refine List.Nodup.append hp (List.nodup_singleton i) ?_
        exact List.disjoint_singleton.2 hi
      · refine List.IsChain.append hpk.1 (List.isChain_singleton _) ?_
        intro x hx y hy
        rw [List.getLast?_concat] at hx
        simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
        subst hx hy
        exact hki
    have h2 : plen ℓ (q ++ [k] ++ [i]) = plen ℓ (q ++ [k]) + ℓ k i := by
      rw [List.append_assoc, List.singleton_append, plen_append]
      simp [plen]
    linarith

end Potential

/-! ## The bipartite graph -/

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] (src : E → A) (tgt : E → B)

/-- The two arcs of an edge. -/
def fwd (e : E) : (A ⊕ B) × (A ⊕ B) := (Sum.inl (src e), Sum.inr (tgt e))
def bwd (e : E) : (A ⊕ B) × (A ⊕ B) := (Sum.inr (tgt e), Sum.inl (src e))

/-- The signed number of passages of a list of arcs through an edge. -/
def zed (L : List ((A ⊕ B) × (A ⊕ B))) (e : E) : ℝ :=
  (L.count (fwd src tgt e) : ℝ) - (L.count (bwd src tgt e) : ℝ)

structure Feasible (rA : A → ℕ) (rB : B → ℕ) (x : E → ℝ) : Prop where
  bounds : ∀ e, 0 ≤ x e ∧ x e ≤ 1
  degA : ∀ a, ∑ e ∈ univ.filter (fun e => src e = a), x e = rA a
  degB : ∀ b, ∑ e ∈ univ.filter (fun e => tgt e = b), x e = rB b

variable {src tgt}

lemma arcs_sum (hinj : Function.Injective fun e => (src e, tgt e))
    (h : (A ⊕ B) × (A ⊕ B) → ℝ) (c c' : E → ℝ) (L : List ((A ⊕ B) × (A ⊕ B)))
    (hL : ∀ p ∈ L, ∃ e, p = fwd src tgt e ∨ p = bwd src tgt e)
    (hc : ∀ e, h (fwd src tgt e) = c e) (hc' : ∀ e, h (bwd src tgt e) = c' e) :
    (L.map h).sum = ∑ e, ((L.count (fwd src tgt e) : ℝ) * c e
      + (L.count (bwd src tgt e) : ℝ) * c' e) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih fun q hq => hL q (List.mem_cons_of_mem _ hq)]
    obtain ⟨e0, he0⟩ := hL p List.mem_cons_self
    have hf : ∀ e e' : E, fwd src tgt e = fwd src tgt e' → e = e' := by
      intro e e' h
      simp only [fwd, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      exact hinj (Prod.ext h.1 h.2)
    have hb : ∀ e e' : E, bwd src tgt e = bwd src tgt e' → e = e' := by
      intro e e' h
      simp only [bwd, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      exact hinj (Prod.ext h.2 h.1)
    have key : h p = ∑ e, ((if p = fwd src tgt e then c e else 0)
        + (if p = bwd src tgt e then c' e else 0)) := by
      rcases he0 with rfl | rfl
      · rw [sum_eq_single e0 (fun e _ hne => ?_) fun h => absurd (mem_univ _) h]
        · rw [if_pos rfl, if_neg (by simp [fwd, bwd]), add_zero, hc]
        · rw [if_neg fun h => hne (hf _ _ h).symm, if_neg (by simp [fwd, bwd]), add_zero]
      · rw [sum_eq_single e0 (fun e _ hne => ?_) fun h => absurd (mem_univ _) h]
        · rw [if_neg (by simp [fwd, bwd]), if_pos rfl, zero_add, hc']
        · rw [if_neg (by simp [fwd, bwd]), if_neg fun h => hne (hb _ _ h).symm, add_zero]
    rw [key, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    split_ifs <;> ring

lemma sum_zed_cost (hinj : Function.Injective fun e => (src e, tgt e))
    (h : (A ⊕ B) × (A ⊕ B) → ℝ) (D : E → ℝ) (L : List ((A ⊕ B) × (A ⊕ B)))
    (hL : ∀ p ∈ L, ∃ e, p = fwd src tgt e ∨ p = bwd src tgt e)
    (hc : ∀ e, h (fwd src tgt e) = D e) (hc' : ∀ e, h (bwd src tgt e) = -D e) :
    (L.map h).sum = ∑ e, D e * zed src tgt L e := by
  rw [arcs_sum hinj h D (fun e => -D e) L hL hc hc']
  exact sum_congr rfl fun e _ => by unfold zed; ring

lemma count_eq_sum (v : A ⊕ B) (l : List (A ⊕ B)) :
    (l.count v : ℝ) = (l.map fun w => if w = v then (1:ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, List.map_cons, List.sum_cons, ih]
    ring

/-- A closed family of arcs preserves the degrees. -/
lemma zed_balanced (hinj : Function.Injective fun e => (src e, tgt e))
    {L : List ((A ⊕ B) × (A ⊕ B))}
    (hL : ∀ p ∈ L, ∃ e, p = fwd src tgt e ∨ p = bwd src tgt e)
    (hperm : (L.map Prod.fst).Perm (L.map Prod.snd)) :
    (∀ a, ∑ e ∈ univ.filter (fun e => src e = a), zed src tgt L e = 0) ∧
    (∀ b, ∑ e ∈ univ.filter (fun e => tgt e = b), zed src tgt L e = 0) := by
  have key : ∀ v : A ⊕ B, (L.map fun p => (if p.1 = v then (1:ℝ) else 0)).sum
      = (L.map fun p => (if p.2 = v then (1:ℝ) else 0)).sum := by
    intro v
    have h := (hperm.map fun w => if w = v then (1:ℝ) else 0).sum_eq
    simpa only [List.map_map, Function.comp_def] using h
  constructor
  · intro a
    have h1 := arcs_sum hinj (fun p => if p.1 = Sum.inl a then (1:ℝ) else 0)
      (fun e => if src e = a then 1 else 0) (fun _ => 0) L hL
      (fun e => by simp [fwd]) (fun e => by simp [bwd])
    have h2 := arcs_sum hinj (fun p => if p.2 = Sum.inl a then (1:ℝ) else 0)
      (fun _ => 0) (fun e => if src e = a then 1 else 0) L hL
      (fun e => by simp [fwd]) (fun e => by simp [bwd])
    rw [key, h2] at h1
    have h3 : ∑ e, (if src e = a then zed src tgt L e else 0) = 0 := by
      have h4 : ∑ e, (if src e = a then zed src tgt L e else 0)
          = ∑ e, ((L.count (fwd src tgt e) : ℝ) * (if src e = a then 1 else 0)
              + (L.count (bwd src tgt e) : ℝ) * 0)
            - ∑ e, ((L.count (fwd src tgt e) : ℝ) * 0
              + (L.count (bwd src tgt e) : ℝ) * (if src e = a then 1 else 0)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        unfold zed
        split_ifs <;> ring
      rw [h4, ← h1, sub_self]
    rwa [sum_filter]
  · intro b
    have h1 := arcs_sum hinj (fun p => if p.1 = Sum.inr b then (1:ℝ) else 0)
      (fun _ => 0) (fun e => if tgt e = b then 1 else 0) L hL
      (fun e => by simp [fwd]) (fun e => by simp [bwd])
    have h2 := arcs_sum hinj (fun p => if p.2 = Sum.inr b then (1:ℝ) else 0)
      (fun e => if tgt e = b then 1 else 0) (fun _ => 0) L hL
      (fun e => by simp [fwd]) (fun e => by simp [bwd])
    rw [key, h2] at h1
    have h3 : ∑ e, (if tgt e = b then zed src tgt L e else 0) = 0 := by
      have h4 : ∑ e, (if tgt e = b then zed src tgt L e else 0)
          = ∑ e, ((L.count (fwd src tgt e) : ℝ) * (if tgt e = b then 1 else 0)
              + (L.count (bwd src tgt e) : ℝ) * 0)
            - ∑ e, ((L.count (fwd src tgt e) : ℝ) * 0
              + (L.count (bwd src tgt e) : ℝ) * (if tgt e = b then 1 else 0)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        unfold zed
        split_ifs <;> ring
      rw [h4, ← h1, sub_self]
    rwa [sum_filter]

/-- Moving along a balanced direction until an edge becomes integral. -/
lemma move {rA : A → ℕ} {rB : B → ℕ} {x z : E → ℝ} (hx : Feasible src tgt rA rB x)
    (hz : ∀ e, z e = 0 ∨ ((z e = 1 ∨ z e = -1) ∧ x e ≠ 0 ∧ x e ≠ 1))
    (hA : ∀ a, ∑ e ∈ univ.filter (fun e => src e = a), z e = 0)
    (hB : ∀ b, ∑ e ∈ univ.filter (fun e => tgt e = b), z e = 0) (hne : ∃ e, z e ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ Feasible src tgt rA rB (fun e => x e + t * z e) ∧
      #{e | x e + t * z e ≠ 0 ∧ x e + t * z e ≠ 1} < #{e | x e ≠ 0 ∧ x e ≠ 1} := by
  set S : Finset E := univ.filter fun e => z e ≠ 0 with hS
  have hSne : S.Nonempty := by
    obtain ⟨e, he⟩ := hne
    exact ⟨e, mem_filter.2 ⟨mem_univ _, he⟩⟩
  set room : E → ℝ := fun e => if z e = 1 then 1 - x e else x e with hroom
  obtain ⟨e0, he0, hmin⟩ := exists_min_image S room hSne
  have hfr : ∀ e ∈ S, (z e = 1 ∨ z e = -1) ∧ 0 < x e ∧ x e < 1 := by
    intro e he
    rcases hz e with h | ⟨h1, h2, h3⟩
    · exact absurd h (mem_filter.1 he).2
    · exact ⟨h1, lt_of_le_of_ne (hx.bounds e).1 (Ne.symm h2), lt_of_le_of_ne (hx.bounds e).2 h3⟩
  have hroom0 : ∀ e ∈ S, 0 < room e := by
    intro e he
    obtain ⟨-, h1, h2⟩ := hfr e he
    simp only [hroom]
    split_ifs
    exacts [by linarith, h1]
  refine ⟨room e0, hroom0 _ he0, ⟨fun e => ?_, fun a => ?_, fun b => ?_⟩, ?_⟩
  · by_cases he : e ∈ S
    · obtain ⟨h1, h2, h3⟩ := hfr e he
      have ht := hmin e he
      have ht0 := (hroom0 _ he0).le
      simp only [hroom] at ht ⊢ ht0
      rcases h1 with h1 | h1
      · rw [if_pos h1] at ht
        rw [h1, mul_one]
        constructor <;> linarith
      · rw [if_neg (by rw [h1]; norm_num : z e ≠ 1)] at ht
        rw [h1, mul_neg, mul_one]
        constructor <;> linarith
    · have : z e = 0 := by
        by_contra h
        exact he (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [this, mul_zero, add_zero]; exact hx.bounds e
  · rw [sum_add_distrib, ← mul_sum, hA, mul_zero, add_zero, hx.degA]
  · rw [sum_add_distrib, ← mul_sum, hB, mul_zero, add_zero, hx.degB]
  · refine card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at he ⊢
      refine ⟨mem_univ _, ?_⟩
      rcases hz e with h | ⟨-, h⟩
      · rw [h, mul_zero, add_zero] at he; exact he.2
      · exact h
    · obtain ⟨h1, h2, h3⟩ := hfr e0 he0
      have := hsub (mem_filter.2 ⟨mem_univ e0, h2.ne', h3.ne⟩)
      rw [mem_filter] at this
      rcases h1 with h1 | h1
      · apply this.2.2
        simp only [hroom, if_pos h1]
        rw [h1]; ring
      · apply this.2.1
        simp only [hroom, if_neg (by rw [h1]; norm_num : z e0 ≠ 1)]
        rw [h1]; ring

/-- A finite graph in which no vertex has exactly one neighbour has a cycle, if it has an
edge. -/
lemma not_acyclic {V : Type*} [Finite V] (H : SimpleGraph V) (hedge : ∃ u v, H.Adj u v)
    (h2 : ∀ u v, H.Adj u v → ∃ w, w ≠ v ∧ H.Adj u w) : ¬ H.IsAcyclic := by
  intro hac
  obtain ⟨a, b, hab⟩ := hedge
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length H
  have h1 := hmax a b (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil) (by simp [hab.ne])
  have hnil : ¬ p.Nil := by
    intro h
    rw [SimpleGraph.Walk.nil_iff_length_eq] at h
    simp [h] at h1
  obtain ⟨w, hw, huw⟩ := h2 u p.snd (p.adj_snd hnil)
  have h3 : ¬ (p.cons huw.symm).IsPath := fun c => by
    have := hmax _ _ _ c
    simp at this
  have h4 : w ∈ p.support := by
    by_contra c
    exact h3 (hp.cons c)
  exact hw (hac.eq_snd_of_adj_start hp huw h4)

lemma exists_other {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (n : ℕ)
    (hsum : ∑ i ∈ s, x i = n) {i : ι} (hi : i ∈ s) (h0 : 0 < x i) (h1 : x i < 1) :
    ∃ j ∈ s, j ≠ i ∧ x j ≠ 0 ∧ x j ≠ 1 := by
  by_contra hc
  push Not at hc
  have h : ∑ j ∈ s.erase i, x j = (#((s.erase i).filter fun j => x j ≠ 0) : ℝ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hji, hjs⟩ := mem_erase.1 hj
    by_cases c : x j = 0
    · simp [c]
    · rw [if_pos c]; exact hc j hjs hji c
  rw [← add_sum_erase s x hi, h] at hsum
  set k := #((s.erase i).filter fun j => x j ≠ 0)
  have h2 : (k:ℝ) < n := by linarith
  have h3 : (n:ℝ) < k + 1 := by linarith
  have h4 : k < n := by exact_mod_cast h2
  have h5 : n < k + 1 := by exact_mod_cast h3
  omega

/-- **Prices**: a feasible fractional solution gives an integral one `M` of least cost, with
prices satisfying complementary slackness. -/
theorem exists_prices (hinj : Function.Injective fun e => (src e, tgt e)) {rA : A → ℕ}
    {rB : B → ℕ} {x0 : E → ℝ} (h0 : Feasible src tgt rA rB x0) (D : E → ℝ) :
    ∃ M : Finset E, Feasible src tgt rA rB (fun e => if e ∈ M then 1 else 0) ∧
      ∃ (p : A → ℝ) (q : B → ℝ), (∀ e ∈ M, D e ≤ p (src e) - q (tgt e)) ∧
        ∀ e ∉ M, p (src e) - q (tgt e) ≤ D e := by
  classical
  -- an optimal fractional solution with as few fractional edges as possible
  set K : Set (E → ℝ) := {x | Feasible src tgt rA rB x} with hK
  set cost : (E → ℝ) → ℝ := fun x => ∑ e, D e * x e with hcost
  have hcont : Continuous cost :=
    continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
  have hKc : IsCompact K := by
    have e : K = (Set.univ.pi fun _ : E => Set.Icc (0:ℝ) 1)
        ∩ ((⋂ a, {x | ∑ e ∈ univ.filter (fun e => src e = a), x e = rA a})
          ∩ ⋂ b, {x | ∑ e ∈ univ.filter (fun e => tgt e = b), x e = rB b}) := by
      ext x
      simp only [hK, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc, Set.mem_iInter]
      exact ⟨fun h => ⟨h.bounds, h.degA, h.degB⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [e]
    have hs : ∀ (s : Finset E) (c : ℝ), IsClosed {x : E → ℝ | ∑ e ∈ s, x e = c} := fun s c =>
      isClosed_eq (continuous_finsetSum _ fun e _ => continuous_apply e) continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      ((isClosed_iInter fun a => hs _ _).inter (isClosed_iInter fun b => hs _ _))
  obtain ⟨x1, hx1, hmin⟩ := hKc.exists_isMinOn ⟨x0, h0⟩ hcont.continuousOn
  set nf : (E → ℝ) → ℕ := fun x => #{e | x e ≠ 0 ∧ x e ≠ 1} with hnf
  have hex : ∃ n, ∃ x, Feasible src tgt rA rB x ∧ cost x = cost x1 ∧ nf x = n :=
    ⟨_, x1, hx1, rfl, rfl⟩
  obtain ⟨x, hx, hxc, hxn⟩ := Nat.find_spec hex
  have hopt : ∀ y, Feasible src tgt rA rB y → cost x ≤ cost y := fun y hy => by
    rw [hxc]; exact hmin hy
  have hint : ∀ e, x e = 0 ∨ x e = 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨e1, he10, he11⟩ := hc
    set H : SimpleGraph (A ⊕ B) := SimpleGraph.fromRel fun u v =>
      ∃ e, x e ≠ 0 ∧ x e ≠ 1 ∧ (u, v) = fwd src tgt e with hH
    have hadj : ∀ u v, H.Adj u v ↔ ∃ e, x e ≠ 0 ∧ x e ≠ 1 ∧
        ((u, v) = fwd src tgt e ∨ (u, v) = bwd src tgt e) := by
      intro u v
      rw [hH, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨-, ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩⟩
        · exact ⟨e, a, b, Or.inl c⟩
        · refine ⟨e, a, b, Or.inr ?_⟩
          simp only [fwd, Prod.mk.injEq] at c
          simp only [bwd, Prod.mk.injEq]
          exact ⟨c.2, c.1⟩
      · rintro ⟨e, a, b, c | c⟩
        · refine ⟨?_, Or.inl ⟨e, a, b, c⟩⟩
          simp only [fwd, Prod.mk.injEq] at c
          rw [c.1, c.2]; simp
        · simp only [bwd, Prod.mk.injEq] at c
          refine ⟨by rw [c.1, c.2]; simp, Or.inr ⟨e, a, b, ?_⟩⟩
          simp only [fwd, Prod.mk.injEq]
          exact ⟨c.2, c.1⟩
    have hfr : ∀ e, x e ≠ 0 → x e ≠ 1 → 0 < x e ∧ x e < 1 := fun e a b =>
      ⟨lt_of_le_of_ne (hx.bounds e).1 (Ne.symm a), lt_of_le_of_ne (hx.bounds e).2 b⟩
    have hcyc : ¬ H.IsAcyclic := by
      refine not_acyclic H ⟨_, _, (hadj (Sum.inl (src e1)) (Sum.inr (tgt e1))).2
        ⟨e1, he10, he11, Or.inl rfl⟩⟩ fun u v huv => ?_
      obtain ⟨e, ha, hb, h | h⟩ := (hadj u v).1 huv
      · simp only [fwd, Prod.mk.injEq] at h
        obtain ⟨e', he', hne, ha', hb'⟩ := exists_other (univ.filter fun e' => src e' = src e)
          x (rA (src e)) (hx.degA _) (mem_filter.2 ⟨mem_univ _, rfl⟩) (hfr e ha hb).1
          (hfr e ha hb).2
        refine ⟨Sum.inr (tgt e'), fun c => hne (hinj ?_), (hadj _ _).2
          ⟨e', ha', hb', Or.inl ?_⟩⟩
        · rw [h.2, Sum.inr.injEq] at c
          exact Prod.ext (mem_filter.1 he').2 c
        · rw [h.1]; unfold fwd; rw [(mem_filter.1 he').2]
      · simp only [bwd, Prod.mk.injEq] at h
        obtain ⟨e', he', hne, ha', hb'⟩ := exists_other (univ.filter fun e' => tgt e' = tgt e)
          x (rB (tgt e)) (hx.degB _) (mem_filter.2 ⟨mem_univ _, rfl⟩) (hfr e ha hb).1
          (hfr e ha hb).2
        refine ⟨Sum.inl (src e'), fun c => hne (hinj ?_), (hadj _ _).2
          ⟨e', ha', hb', Or.inr ?_⟩⟩
        · rw [h.2, Sum.inl.injEq] at c
          exact Prod.ext c (mem_filter.1 he').2
        · rw [h.1]; unfold bwd; rw [(mem_filter.1 he').2]
    unfold SimpleGraph.IsAcyclic at hcyc
    push Not at hcyc
    obtain ⟨v, w, hw⟩ := hcyc
    set L : List ((A ⊕ B) × (A ⊕ B)) := w.darts.map fun d => (d.fst, d.snd) with hL
    have hLarc : ∀ p ∈ L, ∃ e, x e ≠ 0 ∧ x e ≠ 1 ∧
        (p = fwd src tgt e ∨ p = bwd src tgt e) := by
      intro p hp
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hp
      exact (hadj _ _).1 d.adj
    have hL' : ∀ p ∈ L, ∃ e, p = fwd src tgt e ∨ p = bwd src tgt e := fun p hp => by
      obtain ⟨e, -, -, h⟩ := hLarc p hp
      exact ⟨e, h⟩
    have hperm : (L.map Prod.fst).Perm (L.map Prod.snd) := by
      have h1 : L.map Prod.fst = w.support.dropLast := by
        rw [hL, List.map_map, ← SimpleGraph.Walk.map_fst_darts]; rfl
      have h2 : L.map Prod.snd = w.support.tail := by
        rw [hL, List.map_map, ← SimpleGraph.Walk.map_snd_darts]; rfl
      rw [h1, h2]
      have h3 : w.support.dropLast ++ [v] = v :: w.support.tail := by
        rw [SimpleGraph.Walk.cons_tail_support w]
        conv_rhs => rw [← List.dropLast_concat_getLast (SimpleGraph.Walk.support_ne_nil w)]
        rw [SimpleGraph.Walk.getLast_support]
      have h4 : (v :: w.support.dropLast).Perm (v :: w.support.tail) := by
        rw [← h3]
        exact (List.perm_append_singleton v _).symm
      exact h4.cons_inv
    -- each edge is used at most once
    have hedges : (L.map fun p => s(p.1, p.2)) = w.edges := by
      rw [hL, List.map_map]; rfl
    have hnd : (L.map fun p => s(p.1, p.2)).Nodup := hedges ▸ hw.isTrail.edges_nodup
    have hLnd : L.Nodup := hnd.of_map _
    have hnot : ∀ e, ¬ (fwd src tgt e ∈ L ∧ bwd src tgt e ∈ L) := by
      rintro e ⟨h1, h2⟩
      have h3 := List.inj_on_of_nodup_map hnd h1 h2 (by simp [fwd, bwd])
      simp [fwd, bwd] at h3
    have hz01 : ∀ e, zed src tgt L e = 0 ∨ ((zed src tgt L e = 1 ∨ zed src tgt L e = -1)
        ∧ x e ≠ 0 ∧ x e ≠ 1) := by
      intro e
      have hfrac : (fwd src tgt e ∈ L ∨ bwd src tgt e ∈ L) → x e ≠ 0 ∧ x e ≠ 1 := by
        rintro (h | h)
        all_goals
          obtain ⟨e', a, b, c | c⟩ := hLarc _ h
          all_goals
            simp only [fwd, bwd, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
              false_and] at c
          have : e = e' := hinj (Prod.ext (by tauto) (by tauto))
          exact this ▸ ⟨a, b⟩
      unfold zed
      by_cases c1 : fwd src tgt e ∈ L
      · have c2 : bwd src tgt e ∉ L := fun h => hnot e ⟨c1, h⟩
        rw [List.count_eq_one_of_mem hLnd c1, List.count_eq_zero.2 c2]
        exact Or.inr ⟨Or.inl (by simp), hfrac (Or.inl c1)⟩
      · rw [List.count_eq_zero.2 c1]
        by_cases c2 : bwd src tgt e ∈ L
        · rw [List.count_eq_one_of_mem hLnd c2]
          exact Or.inr ⟨Or.inr (by simp), hfrac (Or.inr c2)⟩
        · rw [List.count_eq_zero.2 c2]
          exact Or.inl (by simp)
    have hzne : ∃ e, zed src tgt L e ≠ 0 := by
      have hne : L ≠ [] := by
        intro h
        have : w.darts = [] := List.map_eq_nil_iff.1 h
        exact hw.not_nil (SimpleGraph.Walk.darts_eq_nil.1 this)
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨e, h | h⟩ := hL' p hp
      · refine ⟨e, ?_⟩
        have c2 : bwd src tgt e ∉ L := fun c => hnot e ⟨h ▸ hp, c⟩
        unfold zed
        rw [List.count_eq_one_of_mem hLnd (h ▸ hp), List.count_eq_zero.2 c2]
        simp
      · refine ⟨e, ?_⟩
        have c1 : fwd src tgt e ∉ L := fun c => hnot e ⟨c, h ▸ hp⟩
        unfold zed
        rw [List.count_eq_zero.2 c1, List.count_eq_one_of_mem hLnd (h ▸ hp)]
        simp
    obtain ⟨hbA, hbB⟩ := zed_balanced hinj hL' hperm
    set z := zed src tgt L with hz
    obtain ⟨t, ht, hf, hlt⟩ := move hx hz01 hbA hbB hzne
    obtain ⟨t', ht', hf', -⟩ := move (z := fun e => -z e) hx (fun e => by
        rcases hz01 e with h | ⟨h | h, a⟩
        · exact Or.inl (by rw [h, neg_zero])
        · exact Or.inr ⟨Or.inr (by rw [h]), a⟩
        · exact Or.inr ⟨Or.inl (by rw [h, neg_neg]), a⟩)
      (fun a => by rw [sum_neg_distrib, hbA, neg_zero])
      (fun b => by rw [sum_neg_distrib, hbB, neg_zero])
      (hzne.imp fun e h => neg_ne_zero.2 h)
    have hc : ∀ (u : ℝ) (y : E → ℝ), cost (fun e => x e + u * y e)
        = cost x + u * ∑ e, D e * y e := by
      intro u y
      simp only [hcost]
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring
    have h1 := hopt _ hf
    have h2 := hopt _ hf'
    rw [hc] at h1 h2
    simp only [mul_neg, sum_neg_distrib] at h2
    have hZ : ∑ e, D e * z e = 0 := by
      have a : 0 ≤ t * ∑ e, D e * z e := by linarith
      have b : 0 ≤ t' * -∑ e, D e * z e := by rw [mul_neg]; linarith
      have a' := nonneg_of_mul_nonneg_right a ht
      have b' := nonneg_of_mul_nonneg_right b ht'
      linarith
    have h3 : cost (fun e => x e + t * z e) = cost x1 := by
      rw [hc, hZ, mul_zero, add_zero, hxc]
    have h4 : Nat.find hex ≤ nf (fun e => x e + t * z e) := Nat.find_min' hex ⟨_, hf, h3, rfl⟩
    rw [← hxn] at h4
    exact absurd hlt (not_lt.2 h4)
  set M : Finset E := univ.filter fun e => x e = 1 with hM
  have hxM : x = fun e => if e ∈ M then 1 else 0 := by
    funext e
    rcases hint e with h | h
    · rw [if_neg (by simp [hM, h]), h]
    · rw [if_pos (by simp [hM, h]), h]
  refine ⟨M, hxM ▸ hx, ?_⟩
  -- potentials in the residual graph
  set adj : A ⊕ B → A ⊕ B → Prop := fun u v =>
    (∃ e ∉ M, (u, v) = fwd src tgt e) ∨ ∃ e ∈ M, (u, v) = bwd src tgt e with hadj
  set ℓ : A ⊕ B → A ⊕ B → ℝ := fun u v =>
    if h : ∃ e, (u, v) = fwd src tgt e then D h.choose
    else if h : ∃ e, (u, v) = bwd src tgt e then -D h.choose else 0 with hℓ
  have hlf : ∀ e, ℓ (Sum.inl (src e)) (Sum.inr (tgt e)) = D e := by
    intro e
    have h : ∃ e', (Sum.inl (src e), Sum.inr (tgt e)) = fwd src tgt e' := ⟨e, rfl⟩
    simp only [hℓ, dif_pos h]
    congr 1
    have c := h.choose_spec
    have c1 : src e = src h.choose := Sum.inl.inj (congrArg Prod.fst c)
    have c2 : tgt e = tgt h.choose := Sum.inr.inj (congrArg Prod.snd c)
    exact hinj (Prod.ext c1.symm c2.symm : (fun e => (src e, tgt e)) h.choose = (fun e => (src e, tgt e)) e)
  have hlb : ∀ e, ℓ (Sum.inr (tgt e)) (Sum.inl (src e)) = -D e := by
    intro e
    have h : ∃ e', (Sum.inr (tgt e), Sum.inl (src e)) = bwd src tgt e' := ⟨e, rfl⟩
    have hn : ¬ ∃ e', (Sum.inr (tgt e), Sum.inl (src e)) = fwd src tgt e' := by
      rintro ⟨e', c⟩
      simp [fwd] at c
    simp only [hℓ, dif_neg hn, dif_pos h]
    congr 2
    have c := h.choose_spec
    have c1 : tgt e = tgt h.choose := Sum.inr.inj (congrArg Prod.fst c)
    have c2 : src e = src h.choose := Sum.inl.inj (congrArg Prod.snd c)
    exact hinj (Prod.ext c2.symm c1.symm : (fun e => (src e, tgt e)) h.choose = (fun e => (src e, tgt e)) e)
  have hneg : ∀ a t, (a :: t).Nodup → (a :: t ++ [a]).IsChain adj →
      0 ≤ plen ℓ (a :: t ++ [a]) := by
    intro a t hnd hch
    set L := List.zip (a :: t) (t ++ [a]) with hL
    have hlen : (a :: t).length = (t ++ [a]).length := by simp
    have h1 : L.map Prod.fst = a :: t := List.map_fst_zip hlen.le
    have h2 : L.map Prod.snd = t ++ [a] := List.map_snd_zip hlen.ge
    have hplen : plen ℓ (a :: t ++ [a]) = (L.map fun p => ℓ p.1 p.2).sum := by
      rw [plen_eq_zipWith]
      congr 1
      have h3 : (a :: t ++ [a]).tail = t ++ [a] := by simp
      have h4 : List.zipWith ℓ (a :: t ++ [a]) (t ++ [a])
          = List.zipWith ℓ (a :: t) (t ++ [a]) := by
        conv_lhs => rw [← List.append_nil (t ++ [a])]
        rw [List.zipWith_append hlen]
        simp
      rw [h3, h4, hL, List.zip_eq_zipWith, List.map_zipWith]
    have hLadj : ∀ p ∈ L, adj p.1 p.2 := by
      intro p hp
      have hch' := List.isChain_iff_getElem.1 hch
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [hL, List.getElem_zip]
      have hi' : i < (a :: t).length := by
        rw [hL, List.length_zip, ← hlen, min_self] at hi; exact hi
      have h5 := hch' i (by simp at hi' ⊢; omega)
      have e1 : (a :: t ++ [a])[i]'(by simp at hi' ⊢; omega) = (a :: t)[i] :=
        List.getElem_append_left hi'
      have e2 : (a :: t ++ [a])[i+1]'(by simp at hi' ⊢; omega)
          = (t ++ [a])[i]'(by rw [← hlen]; exact hi') := by simp
      rwa [e1, e2] at h5
    have hLarc : ∀ p ∈ L, (∃ e ∉ M, p = fwd src tgt e) ∨ ∃ e ∈ M, p = bwd src tgt e :=
      fun p hp => hLadj p hp
    have hL' : ∀ p ∈ L, ∃ e, p = fwd src tgt e ∨ p = bwd src tgt e := fun p hp => by
      rcases hLarc p hp with ⟨e, -, h⟩ | ⟨e, -, h⟩
      exacts [⟨e, Or.inl h⟩, ⟨e, Or.inr h⟩]
    have hLnd : L.Nodup := by
      refine List.Nodup.of_map Prod.fst ?_
      rw [h1]; exact hnd
    have hperm : (L.map Prod.fst).Perm (L.map Prod.snd) := by
      rw [h1, h2]
      exact (List.perm_append_singleton a t).symm
    obtain ⟨hbA, hbB⟩ := zed_balanced hinj hL' hperm
    rw [hplen, sum_zed_cost hinj _ D L hL' hlf hlb]
    have hz : ∀ e, 0 ≤ x e + zed src tgt L e ∧ x e + zed src tgt L e ≤ 1 := by
      intro e
      have hf : fwd src tgt e ∈ L → e ∉ M := by
        intro h
        rcases hLarc _ h with ⟨e', he', c⟩ | ⟨e', -, c⟩
        · simp only [fwd, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at c
          rwa [hinj (Prod.ext c.1 c.2 : (src e, tgt e) = (src e', tgt e'))]
        · simp [fwd, bwd] at c
      have hb : bwd src tgt e ∈ L → e ∈ M := by
        intro h
        rcases hLarc _ h with ⟨e', -, c⟩ | ⟨e', he', c⟩
        · simp [fwd, bwd] at c
        · simp only [bwd, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at c
          rwa [hinj (Prod.ext c.2 c.1 : (src e, tgt e) = (src e', tgt e'))]
      have c1 := List.nodup_iff_count_le_one.1 hLnd (fwd src tgt e)
      have c2 := List.nodup_iff_count_le_one.1 hLnd (bwd src tgt e)
      have hxe : x e = if e ∈ M then 1 else 0 := congrFun hxM e
      unfold zed
      by_cases c : e ∈ M
      · rw [List.count_eq_zero.2 fun h => hf h c, hxe, if_pos c]
        have : (L.count (bwd src tgt e) : ℝ) ≤ 1 := by exact_mod_cast c2
        have : (0:ℝ) ≤ L.count (bwd src tgt e) := Nat.cast_nonneg _
        rw [Nat.cast_zero]
        constructor <;> linarith
      · rw [List.count_eq_zero.2 fun h => c (hb h), hxe, if_neg c]
        have : (L.count (fwd src tgt e) : ℝ) ≤ 1 := by exact_mod_cast c1
        have : (0:ℝ) ≤ L.count (fwd src tgt e) := Nat.cast_nonneg _
        rw [Nat.cast_zero]
        constructor <;> linarith
    have hfeas : Feasible src tgt rA rB (fun e => x e + zed src tgt L e) :=
      ⟨hz, fun a => by rw [sum_add_distrib, hbA, add_zero, hx.degA],
        fun b => by rw [sum_add_distrib, hbB, add_zero, hx.degB]⟩
    have h3 := hopt _ hfeas
    simp only [hcost, mul_add, sum_add_distrib] at h3
    linarith
  obtain ⟨f, hf⟩ := exists_potential ℓ adj hneg
  refine ⟨fun a => -f (Sum.inl a), fun b => -f (Sum.inr b), fun e he => ?_, fun e he => ?_⟩
  · have h := hf (Sum.inr (tgt e)) (Sum.inl (src e)) (Or.inr ⟨e, he, rfl⟩)
    rw [hlb] at h
    linarith
  · have h := hf (Sum.inl (src e)) (Sum.inr (tgt e)) (Or.inl ⟨e, he, rfl⟩)
    rw [hlf] at h
    linarith

end HyperTours.Bip
