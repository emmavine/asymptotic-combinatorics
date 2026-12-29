module

public import Decomp.Large.Fill
public import Decomp.Large.Near

@[expose] public section

/-!
# Perfect matchings in regular graphs of odd degree with a gap

Tutte's theorem. An odd component `C` of the graph without the vertices of `U` sends at least `d` edges to `U`: this is elementary if `C` or its
complement has at most `d` vertices, and it follows from the gap otherwise.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Sector Decomp.Thin Decomp.Extract

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The number of edges leaving `C`. -/
noncomputable def bd (H : SimpleGraph V) (C : Finset V) : ℝ := ∑ x ∈ C, ∑ y ∈ Cᶜ, ones H.Adj x y

lemma ones_comm (H : SimpleGraph V) (x y : V) : ones H.Adj x y = ones H.Adj y x := by
  unfold ones; congr 1; exact propext (H.adj_comm _ _)

lemma bd_compl (H : SimpleGraph V) (C : Finset V) : bd H Cᶜ = bd H C := by
  unfold bd
  rw [compl_compl, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => ones_comm H _ _

/-- Small sets. -/
lemma bd_small {H : SimpleGraph V} {d : ℕ} (hH : IsRegular H d) {C : Finset V} (h1 : 1 ≤ #C) (h2 : #C ≤ d) : (d : ℝ) ≤ bd H C := by
  have row : ∀ x ∈ C, (d : ℝ) - (#C - 1) ≤ ∑ y ∈ Cᶜ, ones H.Adj x y := by
    intro x hx
    have e1 : ∑ y, ones H.Adj x y = d := by rw [Reserve.sum_ones_row]; exact_mod_cast hH x
    rw [← sum_add_sum_compl C] at e1
    have e2 : ∑ y ∈ C, ones H.Adj x y ≤ #C - 1 := by
      rw [← add_sum_erase C _ hx, ones_not (H.loopless.irrefl x), zero_add]
      refine (sum_le_card_nsmul _ _ 1 fun y _ => ones_le _ _ _).trans (le_of_eq ?_)
      rw [card_erase_of_mem hx, nsmul_eq_mul, mul_one, Nat.cast_sub h1, Nat.cast_one]
    linarith
  have h3 := card_nsmul_le_sum C _ _ row
  rw [nsmul_eq_mul] at h3
  refine le_trans ?_ h3
  have a1 : (1 : ℝ) ≤ #C := by exact_mod_cast h1
  have a2 : (#C : ℝ) ≤ d := by exact_mod_cast h2
  nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]

/-- Large sets, from the gap of the block. -/
lemma bd_gap {H : SimpleGraph V} {d : ℕ} {I J : Finset V} (hS : Shape H I J) (d0 : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (h : HasBlockGap (walkMatrix H d) I J γ) (C : Finset V) :
    d * γ / 2 * min (#C : ℝ) #Cᶜ ≤ bd H C := by
  have dr : (0 : ℝ) < d := by exact_mod_cast d0
  obtain ⟨m, hm⟩ := h (fun x => if x ∈ C then 1 else 0) fun x => if x ∈ C then 1 else 0
  have h1 := min_card_le C m
  set Q := ∑ x, ((if x ∈ C then (1 : ℝ) else 0) - m) ^ 2 with hQ
  have b0 : 0 ≤ bd H C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => ones_nonneg _ _ _
  -- the energy of the indicator on all ordered pairs
  have h2 : ∑ x, ∑ y, ones H.Adj x y * ((if x ∈ C then (1 : ℝ) else 0) - if y ∈ C then 1 else 0) ^ 2 = 2 * bd H C := by
    have e1 : ∀ x y, ones H.Adj x y * ((if x ∈ C then (1 : ℝ) else 0) - if y ∈ C then 1 else 0) ^ 2 =
        (if x ∈ C then (if y ∈ Cᶜ then ones H.Adj x y else 0) else 0) + if x ∈ Cᶜ then (if y ∈ C then ones H.Adj x y else 0) else 0 := by
      intro x y
      by_cases c : x ∈ C <;> by_cases c' : y ∈ C <;> simp [c, c']
    have e2 : ∀ A B : Finset V, ∑ x, ∑ y, (if x ∈ A then (if y ∈ B then ones H.Adj x y else 0) else 0) = ∑ x ∈ A, ∑ y ∈ B, ones H.Adj x y := by
      intro A B
      rw [← sum_subset (subset_univ A) fun x _ hx => by simp [hx]]
      refine sum_congr rfl fun x hx => ?_
      simp only [if_pos hx, sum_ite_mem, univ_inter]
    simp only [e1, sum_add_distrib, e2]
    have := bd_compl H C
    unfold bd at this ⊢
    rw [compl_compl] at this
    rw [this]; ring
  have e3 : ∀ A B : Finset V, ∑ x ∈ A, ∑ y ∈ B, walkMatrix H d x y * ((if x ∈ C then (1 : ℝ) else 0) - if y ∈ C then 1 else 0) ^ 2 =
      (∑ x ∈ A, ∑ y ∈ B, ones H.Adj x y * ((if x ∈ C then (1 : ℝ) else 0) - if y ∈ C then 1 else 0) ^ 2) / (d : ℝ) := by
    intro A B
    rw [sum_div]; refine sum_congr rfl fun x _ => ?_
    rw [sum_div]; refine sum_congr rfl fun y _ => ?_
    rw [walk_adjM, adjM, Matrix.of_apply]; ring
  rw [e3, le_div_iff₀ dr] at hm
  have key : γ * Q * d ≤ bd H C := by
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, hS⟩
    · rw [h2] at hm
      have : γ * (Q + Q) * d ≤ 2 * bd H C := hm
      linarith
    · have e4 : ∑ x ∈ I, ((if x ∈ C then (1 : ℝ) else 0) - m) ^ 2 + ∑ x ∈ Iᶜ, ((if x ∈ C then (1 : ℝ) else 0) - m) ^ 2 = Q := sum_add_sum_compl I _
      rw [e4] at hm
      refine hm.trans ?_
      -- only one half of the ordered pairs
      set g : V → V → ℝ := fun x y => ones H.Adj x y * ((if x ∈ C then (1 : ℝ) else 0) - if y ∈ C then 1 else 0) ^ 2 with hg
      have g0 : ∀ x y, 0 ≤ g x y := fun x y => mul_nonneg (ones_nonneg _ _ _) (sq_nonneg _)
      have sy : ∑ x ∈ Iᶜ, ∑ y ∈ I, g x y = ∑ x ∈ I, ∑ y ∈ Iᶜ, g x y := by
        rw [sum_comm]; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        simp only [hg]; rw [ones_comm]; ring
      have tot : ∑ x ∈ I, ∑ y ∈ Iᶜ, g x y + ∑ x ∈ Iᶜ, ∑ y ∈ I, g x y ≤ ∑ x, ∑ y, g x y := by
        rw [← sum_add_sum_compl I fun x => ∑ y, g x y]
        exact add_le_add (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => g0 x y)
          (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => g0 x y)
      rw [sy, h2] at tot
      linarith
  have h5 : d * γ / 2 * min (#C : ℝ) #Cᶜ ≤ d * γ / 2 * (2 * Q) := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- **Perfect matchings.** -/
theorem perfect_matching {H : SimpleGraph V} {d : ℕ} (hH : IsRegular H d) (hd : Odd d) (hcut : ∀ C : Finset V, d < #C → d < #Cᶜ → (d : ℝ) ≤ bd H C) :
    ∃ P : SimpleGraph V, P ≤ H ∧ IsPerfectMatching P := by
  classical
  have hN : Even (Fintype.card V) := even_card hH hd
  have d0 : 0 < d := hd.pos
  have all : ∀ C : Finset V, Odd #C → (d : ℝ) ≤ bd H C := by
    intro C hC
    have c1 : 1 ≤ #C := hC.pos
    have c2 : 1 ≤ #Cᶜ := by
      by_contra c
      have h1 := card_add_card_compl C
      have : #C = Fintype.card V := by omega
      rw [this] at hC
      exact Nat.not_even_iff_odd.2 hC hN
    rcases le_or_gt #C d with h | h
    · exact bd_small hH c1 h
    rcases le_or_gt #Cᶜ d with h' | h'
    · rw [← bd_compl]; exact bd_small hH c2 h'
    · exact hcut C h h'
  have key : ∃ M : H.Subgraph, M.IsPerfectMatching := by
    rw [SimpleGraph.tutte]
    intro u hu
    unfold SimpleGraph.IsTutteViolator at hu
    set D := (⊤ : H.Subgraph).deleteVerts u with hD
    let F : D.coe.ConnectedComponent → Finset V := fun c => univ.filter fun v => ∃ h : v ∈ D.verts, D.coe.connectedComponentMk ⟨v, h⟩ = c
    have memF : ∀ c v, v ∈ F c ↔ ∃ h : v ∈ D.verts, D.coe.connectedComponentMk ⟨v, h⟩ = c := fun c v => by simp [F]
    have cardF : ∀ c, #(F c) = c.supp.ncard := by
      intro c
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp only [mem_coe, memF, Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff, Subtype.exists, exists_and_right, exists_eq_right]
    -- the edges leaving a component go to `u`
    have out : ∀ c, ∀ x ∈ F c, ∀ y ∉ F c, H.Adj x y → y ∈ u := by
      intro c x hx y hy hxy
      by_contra hyu
      obtain ⟨h1, h2⟩ := (memF c x).1 hx
      have h3 : y ∈ D.verts := by simp [hD, hyu]
      refine hy ((memF c y).2 ⟨h3, ?_⟩)
      rw [← h2]
      refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
      have h4 : x ∉ u := by have := h1; simp [hD] at this; exact this
      simp [hD, hxy.symm, h4, hyu]
    set U : Finset V := univ.filter fun v => v ∈ u with hU
    have cU : #U = u.ncard := by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [hU]
    have bdF : ∀ c, bd H (F c) ≤ ∑ y ∈ U, ∑ x ∈ F c, ones H.Adj x y := by
      intro c
      rw [sum_comm]
      refine sum_le_sum fun x hx => ?_
      rw [← sum_filter_add_sum_filter_not (F c)ᶜ fun y => y ∈ U]
      have h1 : ∑ y ∈ (F c)ᶜ.filter (fun y => ¬ y ∈ U), ones H.Adj x y = 0 := sum_eq_zero fun y hy => ones_not fun h => by
        obtain ⟨h2, h3⟩ := mem_filter.1 hy
        exact h3 (mem_filter.2 ⟨mem_univ _, out c x hx y (mem_compl.1 h2) h⟩)
      rw [h1, add_zero]
      exact sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.1 hy).2) fun _ _ _ => ones_nonneg _ _ _
    set O : Finset D.coe.ConnectedComponent := univ.filter fun c => Odd c.supp.ncard with hO
    have cO : #O = D.coe.oddComponents.ncard := by rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [hO]
    have disj : ∀ c ∈ O, ∀ c' ∈ O, c ≠ c' → Disjoint (F c) (F c') := fun c _ c' _ hne => disjoint_left.2 fun v h1 h2 => by
      obtain ⟨a, ha⟩ := (memF c v).1 h1
      obtain ⟨b, hb⟩ := (memF c' v).1 h2
      exact hne (ha.symm.trans hb)
    have low : (#O : ℝ) * d ≤ ∑ c ∈ O, bd H (F c) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun c hc => all (F c) (by rw [cardF]; exact (mem_filter.1 hc).2)
    have up : ∑ c ∈ O, bd H (F c) ≤ #U * d := by
      refine (sum_le_sum fun c _ => bdF c).trans ?_
      rw [sum_comm, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun y _ => ?_
      rw [← sum_biUnion disj]
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ones_nonneg _ _ _).trans (le_of_eq ?_)
      rw [sum_congr rfl fun x _ => ones_comm H x y, Reserve.sum_ones_row]
      exact_mod_cast hH y
    have fin : #O ≤ #U := by
      have h1 := low.trans up
      have h2 : (0 : ℝ) < d := by exact_mod_cast d0
      exact_mod_cast le_of_mul_le_mul_right h1 h2
    rw [cU, cO] at fin
    exact absurd hu (not_lt.2 fin)
  obtain ⟨M, hM⟩ := key
  refine ⟨M.spanningCoe, M.spanningCoe_le, fun v => ?_⟩
  obtain ⟨w, hw, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM v
  rw [Set.ncard_eq_one]
  refine ⟨w, Set.ext fun y => ?_⟩
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.Subgraph.spanningCoe_adj, Set.mem_singleton_iff]
  exact ⟨fun h => huniq y h, fun h => h ▸ hw⟩

end Decomp.Large
