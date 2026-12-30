module

public import NearTransversals.Statement

@[expose] public section

/-! Exact reduction to nonnegative arrays with three families of line sums,
and the logical passage from a relative error to existence. -/

namespace NearTransversals

open Finset

noncomputable section

variable {n : ℕ}

/-- The incidence array of a square. -/
def graph (L : Square n) : Array3 n := fun i j z => if L i j = z then 1 else 0

def liftCell (L : Square n) (c : Cell n) : Entry n := (c.1, c.2, L c.1 c.2)

def forget (t : Entry n) : Cell n := (t.1, t.2.1)

theorem liftCell_injective (L : Square n) : Function.Injective (liftCell L) :=
  Function.LeftInverse.injective (g := forget) (fun _ => rfl)

theorem graph_polystochastic {L : Square n} (h : IsLatin L) : Polystochastic (graph L) where
  nonneg i j z := by unfold graph; split <;> norm_num
  symbol i j := by simp [graph]
  column i z := by
    let e := Equiv.ofBijective (fun j => L i j) (h.1 i)
    simpa [graph, e] using e.sum_comp (fun t => if t = z then (1 : ℝ) else 0)
  row j z := by
    let e := Equiv.ofBijective (fun i => L i j) (h.2 j)
    simpa [graph, e] using e.sum_comp (fun t => if t = z then (1 : ℝ) else 0)

theorem graph_kappa (hn : 0 < n) (L : Square n) : kappa (graph L) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [kappa, graph, ite_pow, sq, hn']

@[simp] theorem lift_mem {L : Square n} {S : Finset (Cell n)} {k : ℕ} :
    S.image (liftCell L) ∈ diagonals n k ↔ S ∈ transversals L k := by
  simp [diagonals, Diagonal, card_image_of_injective _ (liftCell_injective L),
    image_image, IsPartialTransversal, Compatible, Function.comp_def, liftCell]

theorem liftSet_injective (L : Square n) :
    Function.Injective (fun S : Finset (Cell n) => S.image (liftCell L)) := by
  apply Function.LeftInverse.injective (g := fun D => D.image forget)
  intro S
  simp [image_image, Function.comp_def, forget, liftCell]

/-- Every diagonal with nonzero weight comes from exactly one set of cells. -/
theorem graph_permanent (L : Square n) (k : ℕ) :
    permanent (graph L) k = count L k := by
  let f := fun S : Finset (Cell n) => S.image (liftCell L)
  let W := fun D : Finset (Entry n) => ∏ t ∈ D, graph L t.1 t.2.1 t.2.2
  have hsub : (transversals L k).image f ⊆ diagonals n k := by
    intro D hD
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hD
    exact lift_mem.mpr hS
  have hzero : ∀ D ∈ diagonals n k, D ∉ (transversals L k).image f → W D = 0 := by
    intro D hD hnot
    by_contra hw
    have hs : f (D.image forget) = D := by
      rw [show f (D.image forget) = D.image (liftCell L ∘ forget) from image_image]
      refine (image_congr (g := id) ?_).trans (by simp)
      intro t ht
      have hh : L t.1 t.2.1 = t.2.2 := by
        by_contra hn
        exact hw (prod_eq_zero ht (by simp [graph, hn]))
      simp [Function.comp_def, liftCell, forget, hh]
    have hm : f (D.image forget) ∈ diagonals n k := by rw [hs]; exact hD
    exact hnot (mem_image.mpr ⟨D.image forget, lift_mem.mp hm, hs⟩)
  change ∑ D ∈ diagonals n k, W D = _
  rw [← sum_subset hsub hzero, sum_image (liftSet_injective L).injOn]
  have hw (S : Finset (Cell n)) : W (f S) = 1 := by
    unfold W f
    rw [prod_image (liftCell_injective L).injOn]
    simp [graph, liftCell]
  change ∑ S ∈ transversals L k, W (f S) = _
  simp [hw, count]

theorem graph_main (hn : 0 < n) (L : Square n) (k : ℕ) :
    weightedMain (graph L) k = latinMain n k := by
  simp [weightedMain, graph_kappa hn, latinMain]

theorem near_of_weighted (h : WeightedEstimate NearSize) : NearEstimate := by
  obtain ⟨C, hC, n₀, h₀, H⟩ := h
  refine ⟨C, hC, n₀, h₀, ?_⟩
  intro n hn L hL
  have hp : 0 < n := h₀.trans hn
  simpa only [graph_main hp, graph_permanent] using
    H n hn _ (graph_polystochastic hL) (n - 1) (by omega) rfl

theorem latin_of_weighted (h : WeightedEstimate AllSizes) : LatinEstimate := by
  obtain ⟨C, hC, n₀, h₀, H⟩ := h
  refine ⟨C, hC, n₀, h₀, ?_⟩
  intro n hn L hL k hk
  have hp : 0 < n := h₀.trans hn
  simpa only [graph_main hp, graph_permanent] using
    H n hn _ (graph_polystochastic hL) k hk trivial

theorem near_of_latin (h : LatinEstimate) : NearEstimate := by
  obtain ⟨C, hC, n₀, h₀, H⟩ := h
  exact ⟨C, hC, n₀, h₀, fun n hn L hL => H n hn L hL _ (by omega)⟩

theorem latinFactor_pos {k : ℕ} (h : k < n) : 0 < latinFactor n k := by
  have h₁ := Nat.descFactorial_pos.mpr h.le
  have h₂ := Nat.factorial_pos k
  have h₃ : 0 < n := by omega
  unfold latinFactor falling
  positivity

theorem latinMain_pos {k : ℕ} (h : k < n) : 0 < latinMain n k :=
  mul_pos (latinFactor_pos h) (Real.exp_pos _)

theorem count_pos_iff {L : Square n} {k : ℕ} :
    0 < count L k ↔ ∃ S, IsPartialTransversal L k S := by
  simp [count, Finset.card_pos, Finset.Nonempty]

/-- An explicit sufficient order for the relative-error argument is n > C². -/
theorem exists_of_relative {L : Square n} {k : ℕ} {C : ℝ} (hk : k < n)
    (hC : C ^ 2 < (n : ℝ)) (h : RelativeEstimate C n (count L k) (latinMain n k)) :
    ∃ S, IsPartialTransversal L k S := by
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hC
  have hs : C < Real.sqrt n := by
    nlinarith [Real.sq_sqrt hn.le, Real.sqrt_nonneg (n : ℝ)]
  have he : C / Real.sqrt n < 1 := (div_lt_one (Real.sqrt_pos.mpr hn)).mpr hs
  have hlt := lt_of_le_of_lt h (mul_lt_of_lt_one_left (latinMain_pos hk) he)
  have hc : (0 : ℝ) < count L k := by linarith [(abs_lt.mp hlt).1]
  exact count_pos_iff.mp (by exact_mod_cast hc)

theorem existence_of_near (h : NearEstimate) : NearExistence := by
  obtain ⟨C, _, n₀, h₀, H⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt (C ^ 2)
  refine ⟨max n₀ m, h₀.trans (le_max_left _ _), ?_⟩
  intro n hn L hL
  obtain ⟨hs, ht⟩ := max_le_iff.mp hn
  exact exists_of_relative (by omega) (hm.trans_le (by exact_mod_cast ht)) (H n hs L hL)

end

end NearTransversals
