module

public import ArcMarginals.Applications.Products.Theorem

@[expose] public section

/-!
# Products of many small connected graphs

`product_isHamiltonian_iff`: for `n` large in terms of `b`, the Cartesian product of `n` connected graphs of order in
`[2, b]` is Hamiltonian, except exactly when all factors are bipartite with colour classes of different sizes.
-/

namespace Applications.Products

open Finset SimpleGraph Realization

variable {n : ℕ} {α : Fin n → Type}

/-- The Cartesian product of a family of graphs: change one coordinate along an edge of the factor. -/
def piGraph (G : ∀ i, SimpleGraph (α i)) : SimpleGraph (∀ i, α i) where
  Adj x y := ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j
  symm := ⟨fun _ _ ⟨i, a, r⟩ => ⟨i, a.symm, fun j hj => (r j hj).symm⟩⟩
  loopless := ⟨fun x ⟨i, a, _⟩ => (G i).irrefl a⟩

/-- A bipartite graph whose two colour classes have different sizes. -/
def Unbalanced {β : Type} [Fintype β] (G : SimpleGraph β) : Prop :=
  ∃ c : G.Coloring Bool, (univ.filter fun v => c v = true).card ≠ (univ.filter fun v => c v = false).card

/-- A permutation with a single orbit following the edges gives a Hamiltonian cycle. -/
theorem isHamiltonian_of_circuit {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V) (hc : HasHamiltonianCircuit G.Adj) : G.IsHamiltonian := by
  obtain ⟨σ, hcyc, hadj⟩ := hc
  intro _
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hmove : ∀ x, σ x ≠ x := fun x e => by
    have h := hadj x
    rw [e] at h
    exact G.irrefl h
  have hC : σ.IsCycle := ⟨a, hmove a, fun y _ => hcyc a y⟩
  have hord : orderOf σ = Fintype.card V := by
    rw [hC.orderOf, ← card_univ]
    congr 1
    exact eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 (hmove x)
  have hw : ∀ k, ∃ w : G.Walk a ((σ ^ k) a), w.length = k ∧
      w.support = (List.range (k + 1)).map fun i => (σ ^ i) a := by
    intro k
    induction k with
    | zero => exact ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp, by simp⟩
    | succ k ih =>
      obtain ⟨w, h1, h2⟩ := ih
      have e : (σ ^ (k + 1)) a = σ ((σ ^ k) a) := by rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨(w.concat (hadj _)).copy rfl e.symm, by simp [h1], ?_⟩
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_concat, h2, List.range_succ (n := k + 1), List.map_append,
        List.map_cons, List.map_nil, e]
  obtain ⟨w, hlen, hsup⟩ := hw (Fintype.card V)
  have hback : (σ ^ Fintype.card V) a = a := by
    rw [← hord, pow_orderOf_eq_one]; rfl
  set p : G.Walk a a := w.copy rfl hback with hp
  have hplen : p.length = Fintype.card V := by simp [hp, hlen]
  have hinj : ∀ i j, i < j → j < Fintype.card V → (σ ^ (i + 1)) a ≠ (σ ^ (j + 1)) a := by
    intro i j hij hj e
    have h1 : (σ ^ (j - i)) ((σ ^ (i + 1)) a) = (σ ^ (i + 1)) a := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show j - i + (i + 1) = j + 1 by omega, ← e]
    have h2 : σ ^ (j - i) = 1 := (hC.pow_eq_one_iff).2 ⟨_, hmove _, h1⟩
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  have htail : p.support.tail = (List.range (Fintype.card V)).map fun i => (σ ^ (i + 1)) a := by
    rw [hp, SimpleGraph.Walk.support_copy, hsup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  have hnd : p.support.tail.Nodup := by
    rw [htail]
    refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (hinj i j h hj), h, absurd e.symm (hinj j i h hi)]
  have hnil : ¬ p.Nil := fun h => by
    have := (SimpleGraph.Walk.nil_iff_length_eq (p := p)).mp h
    omega
  have hcycle : p.IsCycle := by
    refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨?_, by omega⟩
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ hnil]
    exact hnd
  exact ⟨a, p, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.2 ⟨hcycle, hplen⟩⟩

/-- A Hamiltonian graph with at least two vertices has a fixed-point-free permutation along its edges. -/
theorem exists_perm_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≠ 1) (h : G.IsHamiltonian) : ∃ σ : Equiv.Perm V, ∀ x, G.Adj x (σ x) := by
  obtain ⟨a, p, hp⟩ := h hcard
  have hcyc := hp.isCycle
  have hpos : 0 < p.length := by
    have := hcyc.three_le_length
    omega
  -- every vertex is visited at exactly one index
  have hex : ∀ x, ∃ i < p.length, p.getVert i = x := fun x => by
    have hx : x ∈ p.support := hp.mem_support x
    obtain ⟨i, hi, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hx
    rcases hle.eq_or_lt with h | h
    · refine ⟨0, hpos, ?_⟩
      rw [h, SimpleGraph.Walk.getVert_length] at hi
      rw [SimpleGraph.Walk.getVert_zero]; exact hi
    · exact ⟨i, h, hi⟩
  choose idx hidx hget using hex
  set f : V → V := fun x => p.getVert (idx x + 1) with hf
  have hadj : ∀ x, G.Adj x (f x) := fun x => by
    have := p.adj_getVert_succ (hidx x)
    rwa [hget x] at this
  have hinj : Function.Injective f := by
    intro x y e
    have h1 : idx x + 1 = idx y + 1 := hcyc.getVert_injOn
      ⟨by omega, by have := hidx x; omega⟩ ⟨by omega, by have := hidx y; omega⟩ e
    rw [← hget x, ← hget y, show idx x = idx y by omega]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hadj⟩

/-- Necessity (any `n`): if all factors are unbalanced bipartite, no permutation follows the edges. -/
theorem no_perm_of_unbalanced [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (G : ∀ i, SimpleGraph (α i))
    (h : ∀ i, Unbalanced (G i)) (σ : Equiv.Perm (∀ i, α i)) (hσ : ∀ x, (piGraph G).Adj x (σ x)) : False := by
  choose c hc using h
  set s : ∀ i, α i → ℤ := fun i u => if c i u = true then 1 else -1 with hs
  set S : (∀ i, α i) → ℤ := fun x => ∏ i, s i (x i) with hS
  have hflip : ∀ x, S (σ x) = - S x := fun x => by
    obtain ⟨i, a, r⟩ := hσ x
    have h1 : s i (σ x i) = - s i (x i) := by
      have := (c i).valid a
      simp only [hs]
      cases e1 : c i (x i) <;> cases e2 : c i (σ x i) <;> simp_all
    simp only [hS]
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => s j (x j)) (mem_univ i), h1, neg_mul]
    congr 2
    exact prod_congr rfl fun j hj => by rw [r j (ne_of_mem_erase hj)]
  have h0 : ∑ x, S x = 0 := by
    have h1 := Equiv.sum_comp σ S
    simp only [hflip, sum_neg_distrib] at h1
    omega
  have h2 : ∑ x, S x = ∏ i, ∑ u, s i u := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  rw [h2] at h0
  obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 h0
  have h3 : ∑ u, s i u = ((univ.filter fun v => c i v = true).card : ℤ) -
      ((univ.filter fun v => c i v = false).card : ℤ) := by
    simp only [hs, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg, Bool.not_eq_true]
    ring
  exact hc i (by omega)

/-- **Products of many small connected graphs.** -/
theorem product_isHamiltonian_iff (b : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α : Fin n → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (G : ∀ i, SimpleGraph (α i)),
      (∀ i, 2 ≤ Fintype.card (α i)) → (∀ i, Fintype.card (α i) ≤ b) → (∀ i, (G i).Connected) →
      ((piGraph G).IsHamiltonian ↔ ¬ ∀ i, Unbalanced (G i)) := by
  obtain ⟨n₀, h0⟩ := product_hamiltonian_iff b
  refine ⟨max n₀ 2, fun n hn α _ _ G h2 hb hG => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have : ∀ i, Nontrivial (α i) := fun i => Fintype.one_lt_card_iff_nontrivial.1 (h2 i)
  have hcard : 4 ≤ Fintype.card (∀ i, α i) := by
    rw [Fintype.card_pi]
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn2
      _ = ∏ _i : Fin n, 2 := by simp
      _ ≤ ∏ i, Fintype.card (α i) := prod_le_prod' fun i _ => h2 i
  constructor
  · intro hH hun
    obtain ⟨σ, hσ⟩ := exists_perm_of_isHamiltonian (piGraph G) (by omega) hH
    exact no_perm_of_unbalanced G hun σ hσ
  intro hnot
  refine isHamiltonian_of_circuit _ (by omega) ?_
  set F : ∀ i, α i → α i → Prop := fun i => (G i).Adj with hF
  have hs : ∀ i, StronglyConnected (F i) := fun i u v => by
    obtain ⟨w⟩ := (hG i).preconnected u v
    induction w with
    | nil => exact ⟨0, rfl⟩
    | cons a _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, a, hk⟩
  choose p hp using fun i => exists_isPeriod (F i)
  choose h hh using fun i => exists_classMap (hs i) (hp i)
  refine (h0 n ((le_max_left _ _).trans hn) α F p h h2 hb (fun i a => (G i).irrefl) hs hp hh).2 ?_
  intro k k'
  -- each period is 1 or 2
  have hp12 : ∀ i, p i = 1 ∨ p i = 2 := fun i => by
    obtain ⟨u⟩ : Nonempty (α i) := inferInstance
    obtain ⟨v, huv⟩ := exists_out (hs i) u
    have h1 : p i ∣ 2 := (hp i).dvd u 2 ⟨v, huv, u, (G i).symm.symm _ _ huv, rfl⟩
    exact (Nat.dvd_prime Nat.prime_two).1 h1
  have hg2 : univ.gcd p ∣ 2 := by
    have i : Fin n := ⟨0, by omega⟩
    refine (Finset.gcd_dvd (mem_univ i)).trans ?_
    rcases hp12 i with e | e <;> rw [e]
    exact one_dvd 2
  by_cases h1 : univ.gcd p = 1
  · have : Subsingleton (ZMod (univ.gcd p)) := by rw [h1]; infer_instance
    rw [Subsingleton.elim k k']
  have hg : univ.gcd p = 2 := ((Nat.dvd_prime Nat.prime_two).1 hg2).resolve_left h1
  have hpi : ∀ i, p i = 2 := fun i => by
    refine (hp12 i).resolve_left fun e => h1 ?_
    have := Finset.gcd_dvd (f := p) (mem_univ i)
    rw [e] at this
    exact Nat.dvd_one.1 this
  push Not at hnot
  obtain ⟨i0, hi0⟩ := hnot
  -- the two colour classes of the balanced factor, and a permutation exchanging them
  have htwo : ∀ z : ZMod (p i0), z = 0 ∨ z = 1 := by
    rw [hpi i0]; decide
  have h01 : (0 : ZMod (p i0)) ≠ 1 ∧ (1 : ZMod (p i0)) + 1 = 0 := by
    rw [hpi i0]; decide
  have hcol : ∀ u v, (G i0).Adj u v → (decide (h i0 u = 1) : Bool) ≠ decide (h i0 v = 1) := by
    intro u v a e
    have h2' := hh i0 u v a
    rcases htwo (h i0 u) with hu | hu <;> rw [hu] at h2' e
    · rw [zero_add] at h2'
      rw [h2'] at e
      simp [h01.1] at e
    · rw [h01.2] at h2'
      rw [h2'] at e
      simp [h01.1] at e
  set c : (G i0).Coloring Bool := Coloring.mk (fun u => decide (h i0 u = 1)) (fun {u v} a => hcol u v a) with hc
  have hbal : (univ.filter fun v => c v = true).card = (univ.filter fun v => c v = false).card :=
    not_not.1 fun hne => hi0 ⟨c, hne⟩
  obtain ⟨e, he⟩ : ∃ e : α i0 ≃ α i0, ∀ u, c (e u) = !(c u) := by
    have h3 : Fintype.card {u // c u = true} = Fintype.card {u // ¬ c u = true} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simpa only [Bool.not_eq_true] using hbal
    set t := Fintype.equivOfCardEq h3 with ht
    set f : α i0 → α i0 := fun u => if hu : c u = true then (t ⟨u, hu⟩).1 else (t.symm ⟨u, hu⟩).1 with hf
    have hpos : ∀ u (hu : c u = true), f u = (t ⟨u, hu⟩).1 := fun u hu => dif_pos hu
    have hneg : ∀ u (hu : ¬ c u = true), f u = (t.symm ⟨u, hu⟩).1 := fun u hu => dif_neg hu
    have hinv : Function.Involutive f := fun u => by
      by_cases hu : c u = true
      · rw [hpos u hu, hneg _ (t ⟨u, hu⟩).2]
        simp
      · rw [hneg u hu, hpos _ (t.symm ⟨u, hu⟩).2]
        simp
    refine ⟨hinv.toPerm f, fun u => ?_⟩
    change c (f u) = !(c u)
    by_cases hu : c u = true
    · rw [hpos u hu, hu]
      simpa using (t ⟨u, hu⟩).2
    · rw [hneg u hu, (t.symm ⟨u, hu⟩).2, Bool.eq_false_of_not_eq_true hu]
      rfl
  have hshift : ∀ u, h i0 (e u) = h i0 u + 1 := fun u => by
    have h3 : decide (h i0 (e u) = 1) = !decide (h i0 u = 1) := he u
    rcases htwo (h i0 u) with hu | hu <;> rcases htwo (h i0 (e u)) with hv | hv <;>
      rw [hu, hv] at h3 ⊢ <;> simp [h01.1, h01.2] at h3 ⊢
  -- changing the colour of coordinate `i0` moves a class to the next one
  have hstep : ∀ k : ZMod (univ.gcd p), (classOf (cls h) k).card ≤ (classOf (cls h) (k + 1)).card := by
    intro k
    refine card_le_card_of_injOn (fun x => Function.update x i0 (e (x i0))) (fun x hx => ?_)
      (fun x _ y _ exy => ?_)
    · simp only [classOf, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      rw [← hx]
      unfold cls
      rw [← add_sum_erase _ _ (mem_univ i0), ← add_sum_erase _ _ (mem_univ i0), Function.update_self,
        hshift, map_add, map_one]
      rw [sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
      ring
    · funext j
      by_cases hj : j = i0
      · subst hj
        have := congrFun exy j
        simp only [Function.update_self] at this
        exact e.injective this
      · have := congrFun exy j
        simpa only [Function.update_of_ne hj] using this
  have : NeZero (univ.gcd p) := ⟨by rw [hg]; decide⟩
  have hmany : ∀ (m : ℕ) k, (classOf (cls h) k).card ≤ (classOf (cls h) (k + m)).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro k
      refine (ih k).trans ((hstep _).trans_eq ?_)
      rw [Nat.cast_succ, add_assoc]
  have hle : ∀ k k', (classOf (cls h) k).card ≤ (classOf (cls h) k').card := fun k k' => by
    have := hmany (k' - k).val k
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  exact le_antisymm (hle k k') (hle k' k)

end Applications.Products
