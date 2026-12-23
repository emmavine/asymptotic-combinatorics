module

public import GrayCodes.LadderCycle

@[expose] public section

/-!
# The lower bound for `X □ (Y □ C₄)`

`C₄ = cycleGraph 4` plays the role of `Q_2`. If `X` has a Hamiltonian path and `Y` has a Hamiltonian path `y0, y1, …` with at
least two vertices, then for every family `A` of covers of `X` by paths with the same pairs of ends, the graph `X □ (Y □ C₄)` has
at least `|A|^(4(|Y| − 1))` Hamiltonian cycles.

With `Y = Q_b` this gives `L = 4(2^b − 1)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProductBound

open CycleLists Splicing LadderCycle SimpleGraph

variable {V Yt : Type*} [DecidableEq V] [DecidableEq Yt]

/-- Group a list into consecutive pairs. -/
def pairUp {α : Type*} : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairUp l
  | _ => []

lemma flat_pairUp {α : Type*} [DecidableEq α] : ∀ (l : List α), Even l.length → flat (pairUp l) = l
  | [], _ => rfl
  | [a], h => by simp at h
  | a :: b :: l, h => by
    have h' : Even l.length := by
      simpa [List.length_cons, Nat.even_add_one] using h
    simp [pairUp, flat_pairUp l h']

lemma flat_head {α : Type*} [DecidableEq α] (lp : List (α × α)) (hne : lp ≠ []) :
    (flat lp).head? = some (lp.head hne).1 := by
  cases lp with
  | nil => exact absurd rfl hne
  | cons q lp => simp

lemma flat_getLast {α : Type*} [DecidableEq α] : ∀ (lp : List (α × α)) (hne : lp ≠ []),
    (flat lp).getLast? = some (lp.getLast hne).2
  | [], hne => absurd rfl hne
  | [q], _ => by simp
  | q :: q' :: lp, _ => by
    have ih := flat_getLast (q' :: lp) (by simp)
    have e1 : flat (q :: q' :: lp) = q.1 :: q.2 :: flat (q' :: lp) := rfl
    have e3 : flat (q' :: lp) = q'.1 :: q'.2 :: flat lp := rfl
    rw [e1, List.getLast?_cons_cons, e3, List.getLast?_cons_cons, ← e3, ih]
    simp [List.getLast_cons]

lemma C4_01 : (cycleGraph 4).Adj 0 1 := by decide
lemma C4_12 : (cycleGraph 4).Adj 1 2 := by decide
lemma C4_23 : (cycleGraph 4).Adj 2 3 := by decide
lemma C4_30 : (cycleGraph 4).Adj 3 0 := by decide

lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

/-- **Lower bound for `X □ (Y □ C₄)`**, where `Y` is any graph with a Hamiltonian path. -/
theorem product_bound [Fintype V] [Fintype Yt] (X : SimpleGraph V) (Ygr : SimpleGraph Yt)
    {U : Finset V} {pt : V → V}
    (A : Finset (PathCover X U pt)) (hA : Set.InjOn PathCover.edges (A : Set (PathCover X U pt)))
    (tX : List V) (htX : tX ≠ []) (htXnd : tX.Nodup) (htXch : tX.IsChain X.Adj)
    (htXcov : ∀ x, x ∈ tX)
    (y0 : Yt) (ty : List Yt) (hty : ty ≠ []) (hYnd : (y0 :: ty).Nodup)
    (hYch : (y0 :: ty).IsChain Ygr.Adj) (hYcov : ∀ y, y ∈ y0 :: ty) :
    A.card ^ (4 * ty.length) ≤ (hamCycleSet (X □ (Ygr □ cycleGraph 4))).ncard := by
  classical
  set Λ := Ygr □ cycleGraph 4 with hΛ
  -- The first cycle, a ladder above `y0`.
  have hΛ01 : Λ.Adj (y0, 0) (y0, 1) := by simp [hΛ, boxProd_adj, C4_01]
  have hΛ12 : Λ.Adj (y0, 1) (y0, 2) := by simp [hΛ, boxProd_adj, C4_12]
  have hΛ23 : Λ.Adj (y0, 2) (y0, 3) := by simp [hΛ, boxProd_adj, C4_23]
  have hΛ30 : Λ.Adj (y0, 3) (y0, 0) := by simp [hΛ, boxProd_adj, C4_30]
  obtain ⟨C0, hC0, hrung0, -⟩ := ladder X Λ hΛ01 hΛ12 hΛ23 hΛ30 (by simp) (by simp)
    tX htX htXnd htXch
  set I0 : Set (Yt × Fin 4) := {i | i.1 = y0} with hI0
  have hC0' : IsCycOn (X □ Λ) {p | p.2 ∈ I0} C0 := by
    convert hC0 using 1
    ext ⟨x, y, k⟩
    simp only [hI0, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro rfl
      refine ⟨htXcov x, ?_⟩
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp
    · rintro ⟨-, h | h | h | h⟩ <;> exact h.1
  -- The sequence of layers: a ladder above `ty`, opened at its first rung.
  rw [List.nodup_cons] at hYnd
  rw [List.isChain_cons] at hYch
  obtain ⟨y1, ty', rfl⟩ := List.exists_cons_of_ne_nil hty
  have hy01 : Ygr.Adj y0 y1 := hYch.1 y1 (by simp)
  obtain ⟨C1, hC1, hrung1, -⟩ := ladder Ygr (cycleGraph 4) C4_01 C4_12 C4_23 C4_30
    (by decide) (by decide) (y1 :: ty') (by simp) hYnd.2 hYch.2
  obtain ⟨m, r, hm, -, hform⟩ := exists_rotation hC1 (hrung1 y1 (by simp))
  -- Properties of `m`, seen as a path.
  have hmnd : m.Nodup := hm.nodup
  have hmch : m.IsChain Λ.Adj := hm.chain.left_of_append
  have hmmem : ∀ i : Yt × Fin 4, i ∈ m ↔ i.1 ∈ y1 :: ty' := by
    rintro ⟨y, k⟩
    rw [hm.mem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, fin4_cases k⟩
  have hmlen : m.length = 4 * (y1 :: ty').length := by
    rw [← List.toFinset_card_of_nodup hmnd]
    have : m.toFinset = (y1 :: ty').toFinset ×ˢ (Finset.univ : Finset (Fin 4)) := by
      ext ⟨y, k⟩
      simp [hmmem]
    rw [this, Finset.card_product, List.toFinset_card_of_nodup hYnd.2, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  have heven : Even m.length := by rw [hmlen]; exact even_two_mul 2 |>.mul_right _
  set lp := pairUp m with hlp
  have hflat : flat lp = m := flat_pairUp m heven
  have hne : lp ≠ [] := by
    intro h
    have : m = [] := by rw [← hflat, h]; rfl
    rw [this] at hmlen
    simp at hmlen
  have hlayers : ∀ i, i ∈ flat lp ↔ i ∉ I0 := by
    rintro ⟨y, k⟩
    rw [hflat, hmmem]
    simp only [hI0, Set.mem_ofPred_eq]
    constructor
    · rintro h rfl; exact hYnd.1 h
    · intro h
      rcases List.mem_cons.mp (hYcov y) with h' | h'
      · exact absurd h' h
      · exact h'
  have hhead := flat_head lp hne
  have hlast := flat_getLast lp hne
  rw [hflat] at hhead hlast
  have hlen : (flat lp).length = 4 * (y1 :: ty').length := by rw [hflat, hmlen]
  rw [← hlen]
  rcases hform with rfl | rfl
  · -- `m` goes from `(y1, 1)` to `(y1, 0)`: we take `α = (y0, 1)`, `β = (y0, 0)`.
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.some.injEq] at hlast
    refine splicing_card A hA (I0 := I0) (α := (y0, 1)) (β := (y0, 0)) (by simp [hI0])
      (by simp [hI0]) hC0' (fun u _ => ?_) hne (hflat ▸ hmnd) (hflat ▸ hmch) ?_ ?_ hlayers
    · rw [Sym2.eq_swap]; exact hrung0 u (htXcov u)
    · rw [← hhead]; simp [hΛ, boxProd_adj, hy01]
    · rw [← hlast]; simp [hΛ, boxProd_adj, hy01.symm]
  · -- `m` goes from `(y1, 0)` to `(y1, 1)`: we take `α = (y0, 0)`, `β = (y0, 1)`.
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.some.injEq] at hlast
    refine splicing_card A hA (I0 := I0) (α := (y0, 0)) (β := (y0, 1)) (by simp [hI0])
      (by simp [hI0]) hC0' (fun u _ => hrung0 u (htXcov u)) hne (hflat ▸ hmnd)
      (hflat ▸ hmch) ?_ ?_ hlayers
    · rw [← hhead]; simp [hΛ, boxProd_adj, hy01]
    · rw [← hlast]; simp [hΛ, boxProd_adj, hy01.symm]

end ProductBound
