module

public import ArcMarginals.Applications.Products.Undirected

@[expose] public section

/-!
# Examples of the product criterion: triangles and paths on three vertices
-/

namespace Applications.Products

open Finset SimpleGraph

/-- The proper 2-colouring of the path on three vertices: the middle vertex against the two ends. -/
def path3Coloring : (pathGraph 3).Coloring Bool :=
  Coloring.mk (fun v => decide (v = 1)) fun {u v} a => by
    rw [pathGraph_adj] at a
    revert a
    revert u v
    decide

/-- The path on three vertices is bipartite with classes of sizes 1 and 2. -/
lemma unbalanced_path3 : Unbalanced (pathGraph 3) := by
  refine ⟨path3Coloring, ?_⟩
  change (univ.filter fun v : Fin 3 => decide (v = 1) = true).card ≠
    (univ.filter fun v : Fin 3 => decide (v = 1) = false).card
  decide

lemma not_unbalanced_triangle : ¬ Unbalanced (completeGraph (Fin 3)) := by
  rintro ⟨c, -⟩
  have h : ∀ f : Fin 3 → Bool, ∃ u v, u ≠ v ∧ f u = f v := by decide
  obtain ⟨u, v, huv, e⟩ := h c
  exact c.valid (by simpa using huv) e

lemma connected_path3 : (pathGraph 3).Connected := connected_pathGraph_add_one 2

lemma connected_triangle : (completeGraph (Fin 3)).Connected := connected_top

/-- A product of many triangles is Hamiltonian. -/
theorem triangles_isHamiltonian : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (piGraph fun _ : Fin n => completeGraph (Fin 3)).IsHamiltonian := by
  obtain ⟨n₀, h⟩ := product_isHamiltonian_iff 3
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  refine (h n ((le_max_left _ _).trans hn) (fun _ => Fin 3) _ (fun _ => by simp) (fun _ => by simp)
    fun _ => connected_triangle).2 fun hun => ?_
  exact not_unbalanced_triangle (hun ⟨0, (le_max_right _ _).trans hn⟩)

/-- A product of paths on three vertices is never Hamiltonian (any dimension `n ≥ 1`). -/
theorem paths_not_isHamiltonian (n : ℕ) (hn : 1 ≤ n) : ¬ (piGraph fun _ : Fin n => pathGraph 3).IsHamiltonian := by
  intro hH
  have hcard : Fintype.card (Fin n → Fin 3) ≠ 1 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.one_lt_pow (by omega) (by norm_num)).ne'
  obtain ⟨σ, hσ⟩ := exists_perm_of_isHamiltonian _ hcard hH
  exact no_perm_of_unbalanced _ (fun _ => unbalanced_path3) σ hσ

/-- One triangle among many paths on three vertices is enough to make the product Hamiltonian. -/
theorem paths_and_one_triangle_isHamiltonian : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (piGraph fun i : Fin n => if i.val = 0 then completeGraph (Fin 3) else pathGraph 3).IsHamiltonian := by
  obtain ⟨n₀, h⟩ := product_isHamiltonian_iff 3
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  refine (h n ((le_max_left _ _).trans hn) (fun _ => Fin 3) _ (fun _ => by simp) (fun _ => by simp)
    fun i => ?_).2 fun hun => ?_
  · split_ifs
    exacts [connected_triangle, connected_path3]
  · have h0 := hun ⟨0, (le_max_right _ _).trans hn⟩
    rw [if_pos rfl] at h0
    exact not_unbalanced_triangle h0

end Applications.Products
