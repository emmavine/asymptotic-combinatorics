module

public import Ruskey.Statement
public import Ruskey.Bregman

/-!
# `2 #(Hamiltonian cycles of G) <= #(permutations along the edges of G)`

A Hamiltonian cycle has two orientations; each is a permutation sending every vertex to a
neighbour, and the edge set of the cycle can be read from either of them.
-/

@[expose] public section

namespace Ruskey

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edge set `{s(x, σ x)}` of a permutation. -/
def permEdges (σ : Equiv.Perm V) : Finset (Sym2 V) := univ.image fun x => s(x, σ x)

lemma permEdges_inv (σ : Equiv.Perm V) : permEdges σ⁻¹ = permEdges σ := by
  ext e
  simp only [permEdges, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨σ⁻¹ x, by simp [Sym2.eq_swap]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨σ x, by simp [Sym2.eq_swap]⟩

/-- The two orientations of a Hamiltonian cycle. -/
lemma exists_orientations {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : E ∈ hamCycles G) :
    ∃ σ : Equiv.Perm V, σ ≠ σ⁻¹ ∧ (∀ x, G.Adj x (σ x)) ∧ permEdges σ = E ∧ ∀ x y, σ.SameCycle x y := by
  obtain ⟨a, p, hp, rfl⟩ := hE
  set l := p.support.tail with hl
  have hnd : l.Nodup := hp.isCycle.support_nodup
  have h3 : 3 ≤ p.length := hp.isCycle.three_le_length
  have hlen : l.length = p.length := by simp [hl]
  have hmem : ∀ x, x ∈ l := fun x =>
    List.count_pos_iff.1 (by
      have h := (Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.1 hp).2 x
      rw [hl, h]; exact Nat.one_pos)
  set σ := l.formPerm with hσ
  have hsucc : ∀ (i : ℕ) (hi : i < p.length),
      σ (p.support[i]'(by rw [p.length_support]; omega)) =
        p.support[i + 1]'(by rw [p.length_support]; omega) := by
    intro i hi
    have htail : ∀ (j : ℕ) (hj : j < l.length),
        l[j] = p.support[j + 1]'(by rw [p.length_support]; omega) := fun j hj => by
      simp [hl, List.getElem_tail]
    rcases i with _ | i
    · have hlast : l[l.length - 1]'(by omega) = p.support[0]'(by simp) := by
        rw [htail]
        have : l.length - 1 + 1 = p.length := by omega
        simp [this]
      rw [← hlast, hσ, List.formPerm_apply_getElem _ hnd]
      have : (l.length - 1 + 1) % l.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [this]
      exact htail 0 (by omega)
    · rw [← htail i (by omega), hσ, List.formPerm_apply_getElem _ hnd]
      have : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [this]
      exact htail (i + 1) (by omega)
  have hdart : ∀ d ∈ p.darts, σ d.fst = d.snd := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [p.length_darts] at hi
    rw [p.fst_darts_getElem, p.snd_darts_getElem]
    simpa [List.getElem_dropLast, List.getElem_tail] using hsucc i hi
  have hdart' : ∀ x, ∃ d ∈ p.darts, d.fst = x := by
    intro x
    have hx : x ∈ p.support.dropLast := by
      have h : x ∈ p.support := List.mem_of_mem_tail (hmem x)
      rw [← List.dropLast_append_getLast p.support_ne_nil, List.mem_append,
        List.mem_singleton, p.getLast_support] at h
      rcases h with h | rfl
      · exact h
      · have h0 : (p.support[0]'(by simp)) ∈ p.support.dropLast := by
          rw [List.mem_iff_getElem]
          exact ⟨0, by simp; omega, by rw [List.getElem_dropLast]⟩
        simpa using h0
    rw [← p.map_fst_darts, List.mem_map] at hx
    exact hx
  have hadj : ∀ x, G.Adj x (σ x) := fun x => by
    obtain ⟨d, hd, rfl⟩ := hdart' x
    rw [hdart d hd]
    exact d.adj
  refine ⟨σ, ?_, hadj, ?_, fun x y =>
    (List.isCycle_formPerm hnd (by omega)).sameCycle (hadj x).ne' (hadj y).ne'⟩
  · intro h
    have h2 : σ (σ (l[0]'(by omega))) = l[0]'(by omega) := by
      conv_lhs => arg 1; rw [h]
      simp
    rw [hσ, List.formPerm_apply_getElem _ hnd, List.formPerm_apply_getElem _ hnd] at h2
    have := (hnd.getElem_inj_iff).1 h2
    rw [Nat.mod_eq_of_lt (show 0 + 1 < l.length by omega),
      Nat.mod_eq_of_lt (show 0 + 1 + 1 < l.length by omega)] at this
    omega
  · ext e
    simp only [permEdges, mem_image, mem_univ, true_and, List.mem_toFinset, Walk.edges,
      List.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨d, hd, rfl⟩ := hdart' x
      exact ⟨d, hd, by rw [hdart d hd]; rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d.fst, by rw [hdart d hd]; rfl⟩

/-- Each Hamiltonian cycle gives two compatible permutations. -/
theorem two_mul_ncard_le_card_good (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (hamCycles G).ncard ≤ (Bregman.good G.Adj).card := by
  have hfin : (hamCycles G).Finite := Set.toFinite _
  choose σ hne hadj hedges _hcyc using fun (E : hamCycles G) => exists_orientations E.2
  have : Fintype (hamCycles G) := hfin.fintype
  set T : hamCycles G → Finset (Equiv.Perm V) := fun E => {σ E, (σ E)⁻¹} with hT
  have hTe : ∀ E, ∀ τ ∈ T E, permEdges τ = E.1 := by
    intro E τ hτ
    simp only [hT, mem_insert, mem_singleton] at hτ
    rcases hτ with rfl | rfl
    · exact hedges E
    · rw [permEdges_inv]; exact hedges E
  have hdis : ((univ : Finset (hamCycles G)) : Set _).PairwiseDisjoint T := by
    intro E _ F _ hEF
    refine disjoint_left.2 fun τ hE hF => hEF (Subtype.ext ?_)
    rw [← hTe E τ hE, ← hTe F τ hF]
  have hsub : univ.biUnion T ⊆ Bregman.good G.Adj := by
    intro τ hτ
    obtain ⟨E, -, hτ⟩ := mem_biUnion.1 hτ
    rw [Bregman.mem_good]
    simp only [hT, mem_insert, mem_singleton] at hτ
    rcases hτ with rfl | rfl
    · exact hadj E
    · intro x
      simpa using (hadj E ((σ E)⁻¹ x)).symm
  have h := card_le_card hsub
  rw [card_biUnion hdis, sum_congr rfl fun E _ => card_pair (hne E), sum_const, card_univ,
    smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
  exact h

end Ruskey
