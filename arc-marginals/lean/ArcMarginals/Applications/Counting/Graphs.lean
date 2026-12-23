module

public import ArcMarginals.Applications.Counting.Basic

@[expose] public section

/-!
# From circuits to Mathlib's Hamiltonian cycles

A permutation with a single orbit whose arcs are edges of a simple graph on at least three vertices gives a Hamiltonian
cycle in the sense of Mathlib. At most two circuits have the same edge set.
-/

set_option linter.unusedSectionVars false

namespace Applications.Counting

open Finset Filter Topology Realization SimpleGraph Equiv

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Orbits of a circuit -/

section Orbit

variable {σ : Perm V}

lemma circuit_apply_ne (h : IsCircuit σ) (h3 : 3 ≤ Fintype.card V) (x : V) : σ x ≠ x := by
  intro hx
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x
  exact hy ((h x y).eq_of_left hx).symm

lemma circuit_isCycle (h : IsCircuit σ) (h3 : 3 ≤ Fintype.card V) : σ.IsCycle := by
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact ⟨x, circuit_apply_ne h h3 x, fun y _ => h x y⟩

lemma circuit_orderOf (h : IsCircuit σ) (h3 : 3 ≤ Fintype.card V) : orderOf σ = Fintype.card V := by
  rw [(circuit_isCycle h h3).orderOf, ← card_univ]
  exact congrArg card (eq_univ_of_forall fun x => Perm.mem_support.2 (circuit_apply_ne h h3 x))

lemma circuit_pow_apply_eq (h : IsCircuit σ) (h3 : 3 ≤ Fintype.card V) (x : V) (k : ℕ) :
    (σ ^ k) x = x ↔ Fintype.card V ∣ k := by
  rw [← circuit_orderOf h h3, orderOf_dvd_iff_pow_eq_one,
    (circuit_isCycle h h3).pow_eq_one_iff' (circuit_apply_ne h h3 x)]

lemma circuit_pow_inj (h : IsCircuit σ) (h3 : 3 ≤ Fintype.card V) (x : V) {i j : ℕ}
    (e : (σ ^ i) x = (σ ^ j) x) : i ≡ j [MOD Fintype.card V] := by
  wlog hij : i ≤ j generalizing i j
  · exact (this e.symm (le_of_not_ge hij)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h1 : (σ ^ k) x = x := by
    rw [pow_add, Perm.mul_apply] at e
    exact ((σ ^ i).injective e).symm
  have h2 := (circuit_pow_apply_eq h h3 x k).1 h1
  exact (Nat.modEq_iff_dvd' hij).2 (by simpa using h2)

end Orbit

/-! ## The walk of a circuit -/

section Walks

variable {G : SimpleGraph V} {σ : Perm V}

/-- The walk `x, σ x, ..., σ^k x`. -/
def orbitWalk (hG : ∀ x, G.Adj x (σ x)) : (k : ℕ) → (x : V) → G.Walk x (σ^[k] x)
  | 0, _ => Walk.nil
  | k + 1, x => Walk.cons (hG x) (orbitWalk hG k (σ x))

lemma length_orbitWalk (hG : ∀ x, G.Adj x (σ x)) (k : ℕ) (x : V) :
    (orbitWalk hG k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) (ih (σ x))

lemma support_orbitWalk (hG : ∀ x, G.Adj x (σ x)) (k : ℕ) (x : V) :
    (orbitWalk hG k x).support = (List.range (k + 1)).map fun i => (σ ^ i) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg (x :: ·) (ih (σ x))

lemma edges_orbitWalk (hG : ∀ x, G.Adj x (σ x)) (k : ℕ) (x : V) :
    (orbitWalk hG k x).edges = (List.range k).map fun i => s((σ ^ i) x, (σ ^ (i + 1)) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg (s(x, σ x) :: ·) (ih (σ x))

/-- The edge set of a circuit. -/
def edgesOf (σ : Perm V) : Finset (Sym2 V) := univ.image fun x => s(x, σ x)

/-- A circuit of `G` is a Hamiltonian cycle of `G` in the sense of Mathlib, with the same edges. -/
lemma exists_isHamiltonianCycle (h : IsCircuit σ) (hG : ∀ x, G.Adj x (σ x))
    (h3 : 3 ≤ Fintype.card V) (x : V) :
    ∃ p : G.Walk x x, p.IsHamiltonianCycle ∧ p.edges.toFinset = edgesOf σ := by
  set N := Fintype.card V with hN
  have hx : σ^[N] x = x := by
    rw [← Perm.coe_pow]; exact (circuit_pow_apply_eq h h3 x N).2 dvd_rfl
  set p : G.Walk x x := (orbitWalk hG N x).copy rfl hx with hp
  have htail : p.support.tail = (List.range N).map fun i => (σ ^ (i + 1)) x := by
    rw [hp, Walk.support_copy, support_orbitWalk, List.range_succ_eq_map, List.map_cons,
      List.tail_cons, List.map_map]
    rfl
  have hnd : p.support.tail.Nodup := by
    rw [htail]
    refine (List.nodup_map_iff_inj_on List.nodup_range).2 fun i hi j hj e => ?_
    have h1 := (circuit_pow_inj h h3 x e).add_right_cancel' 1
    exact h1.eq_of_lt_of_lt (List.mem_range.1 hi) (List.mem_range.1 hj)
  have hed : p.edges = (List.range N).map fun i => s((σ ^ i) x, (σ ^ (i + 1)) x) := by
    rw [hp, Walk.edges_copy, edges_orbitWalk]
  have htrail : p.IsTrail := by
    rw [Walk.isTrail_def, hed]
    refine (List.nodup_map_iff_inj_on List.nodup_range).2 fun i hi j hj e => ?_
    rw [List.mem_range] at hi hj
    rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact (circuit_pow_inj h h3 x e1).eq_of_lt_of_lt hi hj
    · have h1 := (circuit_pow_inj h h3 x e1).add_right 1
      have h2 := circuit_pow_inj h h3 x e2
      have h4 : j + 2 ≡ j + 0 [MOD N] := h1.symm.trans h2
      have h5 := Nat.le_of_dvd two_pos (Nat.modEq_zero_iff_dvd.1 (h4.add_left_cancel' j))
      omega
  have hcyc : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨htrail, fun hc => ?_, hnd⟩
    have h1 : p.length = N := by rw [hp, Walk.length_copy, length_orbitWalk]
    rw [hc, Walk.length_nil] at h1
    omega
  refine ⟨p, Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.2 ⟨hcyc, fun a => ?_⟩, ?_⟩
  · refine List.count_eq_one_of_mem hnd ?_
    obtain ⟨i, hi, hia⟩ := (h (σ x) a).exists_pow_eq'
    rw [circuit_orderOf h h3] at hi
    rw [htail]
    refine List.mem_map.2 ⟨i, List.mem_range.2 hi, ?_⟩
    rw [pow_succ, Perm.mul_apply]
    exact hia
  · ext e
    simp only [hed, edgesOf, List.mem_toFinset, List.mem_map, List.mem_range, mem_image,
      mem_univ, true_and]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨(σ ^ i) x, by rw [pow_succ', Perm.mul_apply]⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (h x y).exists_pow_eq'
      rw [circuit_orderOf h h3] at hi
      exact ⟨i, hi, by rw [pow_succ', Perm.mul_apply]⟩

/-- At most two circuits have the same edges. -/
lemma eq_or_eq_inv_of_edgesOf {τ : Perm V} (hσ : IsCircuit σ) (hτ : IsCircuit τ)
    (h3 : 3 ≤ Fintype.card V) (e : edgesOf τ = edgesOf σ) : τ = σ ∨ τ = σ⁻¹ := by
  have hcase : ∀ x, τ x = σ x ∨ τ x = σ⁻¹ x := by
    intro x
    have h1 : s(x, τ x) ∈ edgesOf σ := e ▸ mem_image_of_mem _ (mem_univ x)
    obtain ⟨y, -, hy⟩ := mem_image.1 h1
    rcases Sym2.eq_iff.1 hy with ⟨rfl, h2⟩ | ⟨h2, h4⟩
    · exact Or.inl h2.symm
    · refine Or.inr ?_
      rw [← h2, Perm.eq_inv_iff_eq]
      exact h4
  have two : ∀ x, τ (τ x) ≠ x := by
    intro x hx
    have h1 := (circuit_pow_apply_eq hτ h3 x 2).1 (by rw [pow_two, Perm.mul_apply]; exact hx)
    have := Nat.le_of_dvd two_pos h1
    omega
  by_cases hex : ∃ x, τ x = σ x
  · left
    obtain ⟨x, hx⟩ := hex
    have step : ∀ y, τ y = σ y → τ (σ y) = σ (σ y) := by
      intro y hy
      rcases hcase (σ y) with h1 | h1
      · exact h1
      · rw [Perm.coe_inv, Equiv.symm_apply_apply, ← hy] at h1
        exact absurd (hy ▸ h1) (two y)
    have pw : ∀ k : ℕ, τ ((σ ^ k) x) = σ ((σ ^ k) x) := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        exact step _ ih
    refine Equiv.ext fun y => ?_
    obtain ⟨k, -, rfl⟩ := (hσ x y).exists_pow_eq'
    exact pw k
  · right
    exact Equiv.ext fun x => (hcase x).resolve_left fun h => hex ⟨x, h⟩

end Walks

/-! ## Regular simple graphs -/

/-- The set of edge sets of the Hamiltonian cycles of `G`: the undirected Hamiltonian cycles. -/
def hamEdgeSets (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E | ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle ∧ p.edges.toFinset = E}

section Regular

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma isRegularDigraph_of_regular (hG : G.IsRegularOfDegree d) : IsRegularDigraph G.Adj d where
  loopless x := G.irrefl
  outDeg x := by
    rw [← hG.degree_eq x, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  inDeg y := by
    rw [← hG.degree_eq y, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    exact congrArg card (filter_congr fun x _ => G.adj_comm x y)

lemma adj_of_onSupport {σ : Perm V} (h : OnSupport (walkW G.Adj d) σ) (x : V) : G.Adj x (σ x) :=
  rel_of_walkW_ne (h x)

lemma card_hamCircuits_le_two_mul (h3 : 3 ≤ Fintype.card V) :
    (hamCircuits (walkW G.Adj d)).card ≤ 2 * (hamEdgeSets G).ncard := by
  classical
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h1 : (hamCircuits (walkW G.Adj d)).card ≤
      2 * ((hamCircuits (walkW G.Adj d)).image edgesOf).card := by
    refine card_le_mul_card_image _ 2 fun E hE => ?_
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hE
    refine (card_le_card (t := {σ, σ⁻¹}) fun τ hτ => ?_).trans card_le_two
    rw [mem_filter] at hτ
    rw [mem_insert, mem_singleton]
    exact eq_or_eq_inv_of_edgesOf (mem_hamCircuits.1 hσ).1 (mem_hamCircuits.1 hτ.1).1 h3 hτ.2
  refine h1.trans (Nat.mul_le_mul_left 2 ?_)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun E hE => ?_) (Set.toFinite _)
  obtain ⟨σ, hσ, rfl⟩ := mem_image.1 (mem_coe.1 hE)
  have h2 := mem_hamCircuits.1 hσ
  obtain ⟨p, hp⟩ := exists_isHamiltonianCycle h2.1 (adj_of_onSupport h2.2) h3 a
  exact ⟨a, p, hp⟩

/-- Local norm on two vertices: the degree of an admissible uniform walk is at least `n ^ a`. -/
lemma rpow_le_degree {a B D : ℝ} {nn : ℕ → ℕ} {n r : ℕ} {cls : V → ZMod r} (hG : G.IsRegularOfDegree d)
    (hW : Admissible a B D nn n (walkW G.Adj d) r cls) (hn0 : nn 0 ≤ n) (hn : 0 < n)
    [Nonempty V] : (n : ℝ) ^ a ≤ d := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have hd : d ≠ 0 := by
    rintro rfl
    have h3 := hW.bisto.row x
    simp [walkW] at h3
  obtain ⟨y, hy⟩ : ∃ y, G.Adj x y := by
    rw [← degree_pos_iff_exists_adj, hG.degree_eq]
    exact Nat.pos_of_ne_zero hd
  have h := hW.localNorm 0 hn0 {x} {y} (by simp) (by simp) (fun _ => 1) (fun _ => 1)
  simp only [sum_singleton, mul_one, one_pow] at h
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hna : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos (by exact_mod_cast hn) a
  rw [show walkW G.Adj d x y = (d : ℝ)⁻¹ from if_pos hy, Real.rpow_neg (Nat.cast_nonneg n)] at h
  have h2 := (sq_le_sq₀ (inv_nonneg.2 hd0.le) (inv_nonneg.2 hna.le)).1 h
  exact (inv_le_inv₀ hd0 hna).1 h2

/-- Conclusion for a `d`-regular graph: Hamiltonicity, number of cycles, uniform law. -/
structure HamiltonianConclusion (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) : Prop where
  /-- There is a Hamiltonian cycle. -/
  hamiltonian : G.IsHamiltonian
  /-- Number of oriented Hamiltonian circuits. -/
  circuits : ((1 - δ) * d / Real.exp 1) ^ Fintype.card V ≤ ((hamCircuits (walkW G.Adj d)).card : ℝ)
  /-- Number of (undirected) Hamiltonian cycles. -/
  cycles : ((1 - δ) * d / Real.exp 1) ^ Fintype.card V / 2 ≤ ((hamEdgeSets G).ncard : ℝ)
  /-- A law on Hamiltonian circuits using every edge with probability exactly `2 / d`. -/
  law : ∃ ν : Perm V → ℝ, CircuitLaw (walkW G.Adj d) ν ∧
    (∀ x y, G.Adj x y → marg ν x y = (d : ℝ)⁻¹) ∧
    ∀ x y, G.Adj x y → prob ν (fun σ => σ x = y ∨ σ y = x) = 2 / d

/-- **Regular graphs.** If the uniform walk of a `d`-regular graph is admissible at a large rank, the graph
is Hamiltonian, has many Hamiltonian cycles, and carries a law on Hamiltonian cycles with uniform edge
probabilities. -/
theorem hamiltonian_of_admissible :
    ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d r : ℕ) (cls : V → ZMod r), G.IsRegularOfDegree d →
      Admissible a B D nn n (walkW G.Adj d) r cls → HamiltonianConclusion G d (δ n) := by
  intro a B D ha ha1 hB hD nn
  obtain ⟨n₁, δ, hδ, h1⟩ := card_hamCircuits_regular a B D ha ha1 hB hD nn
  obtain ⟨C₀, h2⟩ := realizationTheorem a B D ha ha1 hB hD
  obtain ⟨n₂, ε, -, h2⟩ := h2 nn
  have hbig : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  obtain ⟨n₃, h3⟩ := eventually_atTop.1 hbig
  refine ⟨max (max n₁ n₂) (max (max (nn 0) n₃) 1), δ, hδ, fun n hn V _ _ _ G _ d r cls hG hW => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, ⟨hnn, hn3⟩, hnpos⟩ := hn
  have hd2 : 2 ≤ d := by
    have := (h3 n hn3).trans (rpow_le_degree hG hW hnn hnpos)
    exact_mod_cast this
  obtain ⟨x0⟩ := ‹Nonempty V›
  have hN : 3 ≤ Fintype.card V := by
    have := G.degree_lt_card_verts x0
    rw [hG.degree_eq] at this
    omega
  have hc := h1 n hn1 V G.Adj d r cls (isRegularDigraph_of_regular hG) hW
  obtain ⟨ν, hν⟩ := h2 n hn2 V _ r cls hW
  have hmarg : ∀ x y, G.Adj x y → marg ν x y = (d : ℝ)⁻¹ := fun x y h =>
    (hν.marginal x y).trans (if_pos h)
  refine ⟨fun _ => ?_, hc, ?_, ν, hν.law, hmarg, fun x y h => ?_⟩
  · obtain ⟨σ, hσ, hs⟩ := hν.law.exists_circuit
    obtain ⟨p, hp, -⟩ := exists_isHamiltonianCycle hσ (adj_of_onSupport hs) hN x0
    exact ⟨x0, p, hp⟩
  · have h4 : ((hamCircuits (walkW G.Adj d)).card : ℝ) ≤ 2 * ((hamEdgeSets G).ncard : ℝ) := by
      exact_mod_cast card_hamCircuits_le_two_mul (G := G) (d := d) hN
    linarith
  · have h5 : prob ν (fun σ => σ x = y ∨ σ y = x) = marg ν x y + marg ν y x := by
      unfold marg prob
      rw [← sum_add_distrib]
      refine sum_congr rfl fun σ _ => ?_
      by_cases hz : ν σ = 0
      · simp [hz]
      have hσ := (hν.law.supp σ hz).1
      have hnot : ¬ (σ x = y ∧ σ y = x) := by
        rintro ⟨e1, e2⟩
        have h6 := (circuit_pow_apply_eq hσ hN x 2).1 (by rw [pow_two, Perm.mul_apply, e1, e2])
        have := Nat.le_of_dvd two_pos h6
        omega
      by_cases e1 : σ x = y
      · have e2 : σ y ≠ x := fun e2 => hnot ⟨e1, e2⟩
        simp [e1, e2]
      · simp [e1]
    rw [h5, hmarg x y h, hmarg y x h.symm]
    ring

end Regular

end Applications.Counting
