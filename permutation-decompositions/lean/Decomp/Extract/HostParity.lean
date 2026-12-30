module

public import Decomp.Extract.HostCycle

@[expose] public section

/-!
# Degrees in the block of a graph, and the parity of the degree

* `row_reg`, `col_reg`, `regular_of_sums`: the degrees of a graph read in the block `I × J`.
* `even_card`: a regular graph of odd degree has an even number of vertices.
* `alternate`: every second edge of a circuit of even length forms a perfect matching.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Extract

open Finset Realization Decomp.Sector Decomp.Thin

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {I J : Finset V}

lemma ncard_nbr (H : SimpleGraph V) (x : V) (S : Finset V) (hS : ∀ y, H.Adj x y → y ∈ S) :
    ∑ y : S, ones H.Adj x (y : V) = ((H.neighborSet x).ncard : ℝ) := by
  classical
  have e : H.neighborSet x = ((univ.filter fun y => H.Adj x y : Finset V) : Set V) := by ext y; simp
  rw [e, Set.ncard_coe_finset, sum_coe_sort S fun y => ones H.Adj x y]
  rw [sum_subset (subset_univ S) fun y _ hy => ones_not fun c => hy (hS y c)]
  unfold ones
  rw [sum_boole]

lemma row_reg (hS : Shape H I J) (x : I) : ∑ y, ones (rct H.Adj I J) x y = ((H.neighborSet x).ncard : ℝ) :=
  ncard_nbr H x J fun _ h => (hS.side h).1 x.2

lemma col_reg (hS : Shape H I J) (y : J) : ∑ x, ones (rct H.Adj I J) x y = ((H.neighborSet y).ncard : ℝ) := by
  refine Eq.trans ?_ (ncard_nbr H y I fun x h => (hS.side h.symm).2 y.2)
  refine sum_congr rfl fun x _ => ?_
  by_cases c : H.Adj x y
  · rw [ones_of (A := rct H.Adj I J) c, ones_of c.symm]
  · rw [ones_not (A := rct H.Adj I J) c, ones_not fun h => c h.symm]

lemma regular_of_sums (hS : Shape H I J) {u : ℕ} (hr : ∀ x, ∑ y, ones (rct H.Adj I J) x y = u) (hc : ∀ y, ∑ x, ones (rct H.Adj I J) x y = u) :
    IsRegular H u := by
  intro v
  rcases hS.mem v with h | h
  · have := hr ⟨v, h⟩
    rw [row_reg hS] at this
    exact_mod_cast this
  · have := hc ⟨v, h⟩
    rw [col_reg hS] at this
    exact_mod_cast this

/-- A regular graph of odd degree has an even number of vertices. -/
lemma even_card {u : ℕ} (h : IsRegular H u) (hu : Odd u) : Even (Fintype.card V) := by
  classical
  have h1 := H.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, H.degree v = u := fun v => by
    rw [← h v, ← H.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simp only [h2, sum_const, card_univ, smul_eq_mul] at h1
  have h3 : Even (Fintype.card V * u) := ⟨_, h1.trans (two_mul _)⟩
  rcases Nat.even_mul.1 h3 with h | h
  · exact h
  · exact absurd h (Nat.not_even_iff_odd.2 hu)

/-- **Every second edge of a circuit.** -/
lemma alternate {σ : Equiv.Perm V} (h : Decomp.IsCircuit σ) (h3 : 3 ≤ Nat.card V) (hN : Even (Fintype.card V)) :
    ∃ P : SimpleGraph V, P ≤ cycleGraph σ ∧ IsPerfectMatching P := by
  have : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  have hne := h.apply_ne (by omega)
  obtain ⟨e, he⟩ := exists_index h
  let ε : V → ZMod 2 := fun x => ZMod.castHom (even_iff_two_dvd.1 hN) (ZMod 2) (e x)
  have hε : ∀ x, ε (σ x) = ε x + 1 := fun x => by simp only [ε, he, map_add, map_one]
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have ne01 : ∀ z : ZMod 2, z = 0 → z + 1 ≠ 0 := by decide
  let P : SimpleGraph V :=
    { Adj := fun x y => (σ x = y ∧ ε x = 0) ∨ (σ y = x ∧ ε y = 0)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by rcases h with h | h <;> exact hne x h.1⟩ }
  refine ⟨P, fun x y hxy => ?_, fun x => ?_⟩
  · rcases hxy with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨fun c => hne x (by rw [h1, c]), .inl h1⟩
    · exact ⟨fun c => hne y (by rw [h1, c]), .inr h1⟩
  · rcases two (ε x) with h0 | h1
    · have : P.neighborSet x = {σ x} := by
        ext y
        rw [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
          · exact h1.symm
          · rw [← h1, hε] at h0
            exact absurd h0 (ne01 _ h2)
        · rintro rfl
          exact .inl ⟨rfl, h0⟩
      rw [this, Set.ncard_singleton]
    · have hs : ε (σ.symm x) = 0 := by
        have h2 := hε (σ.symm x)
        rw [σ.apply_symm_apply, h1] at h2
        rcases two (ε (σ.symm x)) with h | h
        · exact h
        · rw [h] at h2; exact absurd h2 (by decide)
      have : P.neighborSet x = {σ.symm x} := by
        ext y
        rw [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, Equiv.eq_symm_apply]
        constructor
        · rintro (⟨-, h2⟩ | ⟨h2, -⟩)
          · rw [h1] at h2; exact absurd h2 (by decide)
          · exact h2
        · intro h2
          refine .inr ⟨h2, ?_⟩
          rw [← h2, σ.symm_apply_apply] at hs
          exact hs
      rw [this, Set.ncard_singleton]

/-- The hypotheses on the host give a sector on the block `I × J`, at the scale `w`. -/
theorem isSector_of_host {a B A : ℝ} {nn : ℕ → ℕ} {G : SimpleGraph V} {d : ℕ} (hd : 0 < d) (hV : 0 < Fintype.card V)
    (h : IsHost a B A nn (scale V) G d I J) : IsSector a B 1 A nn (scale V) (hostBlk G d I J) := by
  classical
  have hS : Shape G I J := h.shape
  have p : (0 : ℝ) < d := by exact_mod_cast hd
  have e : ∀ x y, walkMatrix G d x y = scaled G.Adj d x y := fun x y => by
    unfold walkMatrix scaled ones
    split_ifs <;> simp
  have hw : 1 ≤ scale V := Nat.one_le_ceil_iff.2 (Real.log_pos (by
    have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith))
  have w0 : (0 : ℝ) < scale V := by exact_mod_cast hw
  refine ⟨⟨⟨fun x y => div_nonneg (ones_nonneg _ _ _) p.le, fun x => ?_, fun y => ?_⟩, gap_of_block ?_, ?_, fun C hC S T hS' hT' f g => ?_⟩, fun x y hxy => ?_⟩
  · change ∑ y, ones (rct G.Adj I J) x y / (d : ℝ) = 1
    rw [← sum_div, row_reg hS, h.regular, div_self p.ne']
  · change ∑ x, ones (rct G.Adj I J) x y / (d : ℝ) = 1
    rw [← sum_div, col_reg hS, h.regular, div_self p.ne']
  · intro f g
    obtain ⟨m, hm⟩ := h.gap (fun x => if hx : x ∈ I then f ⟨x, hx⟩ else 0) fun y => if hy : y ∈ J then g ⟨y, hy⟩ else 0
    refine ⟨m, ?_⟩
    rw [← sum_coe_sort I, ← sum_coe_sort J, ← sum_coe_sort I] at hm
    simp only [← sum_coe_sort J] at hm
    simpa [e, hostBlk] using hm
  · rw [Real.rpow_one]
    have h1 : (Fintype.card (I ⊕ J) : ℝ) ≤ 2 * Fintype.card V := by
      rw [Fintype.card_sum]
      have a1 : Fintype.card I ≤ Fintype.card V := Fintype.card_subtype_le _
      have a2 : Fintype.card J ≤ Fintype.card V := Fintype.card_subtype_le _
      exact_mod_cast (by omega : Fintype.card I + Fintype.card J ≤ 2 * Fintype.card V)
    refine h1.trans ?_
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact Nat.le_ceil _
  · have h1 := h.dispersion C hC (S.map (Function.Embedding.subtype _)) (fun x hx => by
        obtain ⟨z, -, rfl⟩ := mem_map.1 hx; exact z.2) (T.map (Function.Embedding.subtype _)) (fun x hx => by
        obtain ⟨z, -, rfl⟩ := mem_map.1 hx; exact z.2) (by rwa [card_map]) (by rwa [card_map])
      (fun x => if hx : x ∈ I then f ⟨x, hx⟩ else 0) fun y => if hy : y ∈ J then g ⟨y, hy⟩ else 0
    simpa [e, hostBlk] using h1
  · have c : G.Adj x y := scaled_ne hxy
    change _ ≤ ones G.Adj (x : V) (y : V) / (d : ℝ)
    rw [ones_of c, Real.rpow_neg w0.le, one_div]
    exact inv_anti₀ p h.degree

end

end Decomp.Extract
