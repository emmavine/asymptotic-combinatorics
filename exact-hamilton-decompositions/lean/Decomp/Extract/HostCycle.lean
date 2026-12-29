module

public import Decomp.Extract.Steps

@[expose] public section

/-!
# A thin Hamilton cycle in a graph

`host_cycle`: a regular graph whose block `I × J` is a sector contains a Hamilton circuit whose edges are thin in this block. One part
(`I = J = V`, one class) and two parts (`J = Iᶜ`, two classes) are both applications of `thinCycle` with `ψ = id`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Extract

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector Decomp.Thin

noncomputable section

section

variable {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

lemma En_reindex (M : α → β → ℝ) (e : α' ≃ α) (e' : β' ≃ β) (f : α ⊕ β → ℝ) :
    En (fun x y => M (e x) (e' y)) (fun z => f (z.map e e')) = En M f := by
  unfold En
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e']
  rfl

lemma thin_reindex {M W : α → β → ℝ} {C : ℝ} (e : α' ≃ α) (e' : β' ≃ β)
    (h : ∀ f, En (fun x y => M (e x) (e' y)) f ≤ C * En (fun x y => W (e x) (e' y)) f) (f : α ⊕ β → ℝ) : En M f ≤ C * En W f := by
  rw [← En_reindex M e e', ← En_reindex W e e']
  exact h _

end

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The restriction of a relation to a rectangle. -/
def rct (A : V → V → Prop) (I J : Finset V) (x : I) (y : J) : Prop := A x y

lemma hostBlk_eq (G : SimpleGraph V) (u : ℕ) (I J : Finset V) : hostBlk G u I J = scaled (rct G.Adj I J) u := rfl

lemma Shape.side {G : SimpleGraph V} {I J : Finset V} (h : Shape G I J) {x y : V} (hxy : G.Adj x y) : x ∈ I ↔ y ∈ J := by
  rcases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
  · simp
  · exact h x y hxy

lemma Shape.mono {G H : SimpleGraph V} {I J : Finset V} (h : Shape G I J) (hH : H ≤ G) : Shape H I J :=
  h.imp id fun h => ⟨h.1, fun x y hxy => h.2 x y (hH hxy)⟩

lemma Shape.mem {G : SimpleGraph V} {I J : Finset V} (h : Shape G I J) (x : V) : x ∈ I ∨ x ∈ J := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
  · simp
  · rw [mem_compl]; exact em _

lemma hostBlk_swap (G : SimpleGraph V) (u : ℕ) (I J : Finset V) : (fun (y : J) (x : I) => hostBlk G u I J x y) = hostBlk G u J I := by
  funext y x
  unfold hostBlk scaled ones
  beta_reduce
  rw [show G.Adj (x : V) y = G.Adj y x from propext (G.adj_comm _ _)]

lemma hostBlk_symm {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ} {G : SimpleGraph V} {u : ℕ} {I J : Finset V} (h : IsSector a B D F nn n (hostBlk G u I J)) :
    IsSector a B D F nn n (hostBlk G u J I) := by
  have h1 := sector_transpose h
  rwa [hostBlk_swap] at h1

/-- The two forms of the thin cycle, for the arcs from `I` to `J` and from `J` to `I`. -/
lemma host_arcs (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) (u : ℕ), Shape G I J → IsSector a B D F nn n (hostBlk G u I J) →
      ∃ σ : Equiv.Perm V, Decomp.IsCircuit σ ∧ (∀ x, G.Adj x (σ x)) ∧
        (∀ f, En (ones (rct (arcs σ) I J)) f ≤ C * En (hostBlk G u I J) f) ∧ ∀ f, En (ones (rct (arcs σ) J I)) f ≤ C * En (hostBlk G u J I) f := by
  obtain ⟨C, hC, h0⟩ := thinCycle a B D F 1 ha hB hD hF zero_le_one
  refine ⟨C, hC, fun nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  refine ⟨max n₁ 2, fun n hn V _ _ G I J u hS hY => ?_⟩
  have n2 : 2 ≤ n := (le_max_right _ _).trans hn
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  rcases hS with ⟨rfl, rfl⟩ | ⟨hJ, hG⟩
  · let e : ∀ s : Unit, {x : V // (fun _ : V => ()) x = s} ≃ (univ : Finset V) := fun s => Equiv.subtypeEquivRight fun x => by simp
    obtain ⟨M, m1, m2, m3⟩ := h1 n ((le_max_left _ _).trans hn) V V Unit (fun _ => ()) (fun _ => ()) (scaled G.Adj u) (Equiv.refl V) 1
      (by rw [Fintype.card_unit, Real.rpow_one, Nat.cast_one]; linarith) (fun _ _ _ => rfl) (fun s => hY.reindex (e s) (e s)) (fun _ _ => ⟨0, rfl⟩)
      (fun _ => rfl) fun x y h hxy => (scaled_ne h).ne hxy.symm
    have m4 : ∀ f, En (ones (rct (arcs M) univ univ)) f ≤ C * En (hostBlk G u univ univ) f := thin_reindex (e ()) (e ()) (m3 ())
    exact ⟨M, m2, fun x => scaled_ne (m1 x), m4, m4⟩
  · let p : V → Bool := fun x => decide (x ∈ I)
    let q : V → Bool := fun y => decide (y ∈ J)
    let e1 : {x : V // p x = true} ≃ I := Equiv.subtypeEquivRight fun x => by simp [p]
    let e2 : {x : V // q x = true} ≃ J := Equiv.subtypeEquivRight fun x => by simp [q]
    let e3 : {x : V // p x = false} ≃ J := Equiv.subtypeEquivRight fun x => by simp [p, hJ]
    let e4 : {x : V // q x = false} ≃ I := Equiv.subtypeEquivRight fun x => by simp [q, hJ]
    obtain ⟨M, m1, m2, m3⟩ := h1 n ((le_max_left _ _).trans hn) V V Bool p q (scaled G.Adj u) (Equiv.refl V) Equiv.boolNot
      (by rw [Fintype.card_bool, Real.rpow_one]; exact r2) (fun x y h => by have := hG x y (scaled_ne h); simp only [p, q, this]) (fun s => by
        cases s
        · exact (hostBlk_symm hY).reindex e3 e4
        · exact hY.reindex e1 e2) (fun s t => by
        by_cases h : s = t
        · exact ⟨0, h⟩
        · refine ⟨1, ?_⟩
          revert h
          cases s <;> cases t <;> simp)
      (fun y => by by_cases h : y ∈ I <;> simp [p, q, hJ, h]) fun x y h hxy => (scaled_ne h).ne hxy.symm
    exact ⟨M, m2, fun x => scaled_ne (m1 x), thin_reindex e1 e2 (m3 true), thin_reindex e3 e4 (m3 false)⟩

/-- **A thin Hamilton cycle.** -/
theorem host_cycle (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (I J : Finset V) (u : ℕ), Shape G I J →
      IsSector a B D F nn n (hostBlk G u I J) → ∃ σ : Equiv.Perm V, Decomp.IsCircuit σ ∧ (∀ x, G.Adj x (σ x)) ∧ 3 ≤ Nat.card V ∧
        ∀ f, En (ones (rct (cycleGraph σ).Adj I J)) f ≤ 2 * C * En (hostBlk G u I J) f := by
  obtain ⟨C, hC, h0⟩ := host_arcs a B D F ha hB hD hF
  refine ⟨C, hC, fun nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  refine ⟨max n₁ (max 3 (nn 1)), fun n hn V _ _ _ G I J u hS hY => ?_⟩
  have n3 : 3 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnn : nn 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨σ, s1, s2, s3, s4⟩ := h1 n ((le_max_left _ _).trans hn) V G I J u hS hY
  refine ⟨σ, s1, s2, ?_, fun f => ?_⟩
  · have hc := hY.card_eq
    have hI : Nonempty I := by
      obtain ⟨x⟩ := ‹Nonempty V›
      rcases hS.mem x with h | h
      · exact ⟨⟨x, h⟩⟩
      · have : 0 < Fintype.card I := by rw [← hc]; exact Fintype.card_pos_iff.2 ⟨⟨x, h⟩⟩
        exact Fintype.card_pos_iff.1 this
    have h2 := hY.toIsWeakSector.large ha (by omega) 1 hnn
    rw [pow_one] at h2
    have h3 : n < Fintype.card I := by exact_mod_cast h2
    have h4 : Fintype.card I ≤ Fintype.card V := Fintype.card_subtype_le _
    rw [Nat.card_eq_fintype_card]; omega
  · have h1 : En (ones (rct (cycleGraph σ).Adj I J)) f ≤ En (ones (rct (arcs σ) I J)) f + En (ones (rct (arcs σ) J I)) fun z => f z.swap := by
      have e : En (ones (rct (arcs σ) J I)) (fun z => f z.swap) = En (fun (x : I) (y : J) => ones (rct (arcs σ) J I) y x) f := by
        rw [← En_transpose]
      rw [e]
      have e' : ∀ M M' : I → J → ℝ, En M f + En M' f = En (fun x y => M x y + M' x y) f := fun M M' => by
        simp only [En, add_mul, sum_add_distrib]
      rw [e']
      refine En_mono (fun x y => ?_) f
      have a0 := ones_nonneg (rct (arcs σ) I J) x y
      have b0 := ones_nonneg (rct (arcs σ) J I) y x
      by_cases c : rct (cycleGraph σ).Adj I J x y
      · rw [ones_of c]
        rcases c.2 with c | c
        · rw [ones_of (A := rct (arcs σ) I J) c]; linarith
        · rw [ones_of (A := rct (arcs σ) J I) c]; linarith
      · rw [ones_not c]; linarith
    have h2 : En (hostBlk G u J I) (fun z => f z.swap) = En (hostBlk G u I J) f := by
      rw [← En_transpose, hostBlk_swap]
    have h3 := s4 fun z => f z.swap
    rw [h2] at h3
    linarith [s3 f]

end

end Decomp.Extract
