module

public import NearTransversals.TestProjection

@[expose] public section

/-! Small complementary projection near the axis and small projection far from it. -/

namespace NearTransversals

open Contour Finset Real

noncomputable section

variable {n : ℕ} {x y : Fin n → ℂ} {α : ℝ}

theorem stretch_pay {u : ℝ} (hu : u ≤ α/8) :
    exp (4*n*u) * exp (-(α*n)) ≤ exp (-(α*n/2)) := by
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]

theorem high_small (ho : herm x y = 0) (he : energy x + energy y = 1)
    (hx : energy x ≤ α/8) :
    ‖blockTest (x+y) - low x y ⌊α*n⌋₊‖ ≤ (n+1 : ℝ) * exp (-(α*n/2)) := by
  have hu (z : ℂ) (hz : ‖z‖ = exp 1) :
      ‖∑ S ∈ (univ : Finset (Fin n)).powerset, z^S.card * selection x y S‖ ≤
        exp (4*n*energy x) := by
    rw [selection_left]
    exact blockTest_stretched ho he _ hz
  have hb := degrees_bound (n := n) (fun j => ¬ j ≤ ⌊α*n⌋₊) (d := Finset.card)
    (fun S _ => by simpa using S.card_le_univ) (exp_pos _).le hu (q := α*n)
    (fun k _ hk => by rw [mul_one]; exact (Nat.lt_of_floor_lt (not_le.mp hk)).le)
  rw [selection_sum, low, ← sum_filter_add_sum_filter_not
    (p := fun S : Finset (Fin n) => S.card ≤ ⌊α*n⌋₊), add_sub_cancel_left]
  exact hb.trans (mul_le_mul_of_nonneg_left (stretch_pay hx) (by positivity))

theorem low_small (ho : herm x y = 0) (he : energy x + energy y = 1)
    (hα : 0 ≤ α) (hα' : α ≤ 1/100) (hy : energy y ≤ α/8) :
    ‖low x y ⌊α*n⌋₊‖ ≤ (n+1 : ℝ) * exp (-(α*n/2)) := by
  have hu (z : ℂ) (hz : ‖z‖ = exp 1) :
      ‖∑ S ∈ (univ : Finset (Fin n)).powerset, z^(n-S.card) * selection x y S‖ ≤
        exp (4*n*energy y) := by
    rw [selection_right, add_comm]
    exact blockTest_stretched (by rw [herm_swap, ho, map_zero]) (by rwa [add_comm]) _ hz
  have hq (k : ℕ) (hk : k ≤ n) (hk' : n-k ≤ ⌊α*n⌋₊) : α*n ≤ k*1 := by
    have hh := (Nat.le_floor_iff (by positivity : 0 ≤ α*(n:ℝ))).mp hk'
    rw [Nat.cast_sub hk] at hh
    linarith [mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg (α := ℝ) n)]
  have hb := degrees_bound (n := n) (fun j => n-j ≤ ⌊α*n⌋₊)
    (d := fun S : Finset (Fin n) => n-S.card) (fun S _ => Nat.sub_le _ _) (exp_pos _).le hu hq
  have hs (S : Finset (Fin n)) : n-(n-S.card) = S.card :=
    Nat.sub_sub_self (by simpa using S.card_le_univ)
  simp only [hs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (stretch_pay hy) (by positivity))

variable {u z : Point n}

theorem UnitBlocks.split (hu : UnitBlocks u) (hz : UnitBlocks z) (i : Fin 3) :
    energy (perp u z i) + energy (parallelPart u z i) = 1 := by
  rw [hu.parallel_mass, hu.perp_mass hz, sub_add_cancel]

theorem UnitBlocks.test_bound (hz : UnitBlocks z) : ‖test z‖ ≤ 1 := by
  rw [test_blocks, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => blockTest_unit (hz i)

theorem UnitBlocks.sector_bound (hu : UnitBlocks u) (hz : UnitBlocks z) (α : ℝ) :
    ‖sector α u z‖ ≤ (n+1 : ℝ)^3 := by
  rw [sector_low, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    low_bound (hu.orth z i) (hu.split hz i) _).trans_eq ?_
  simp

theorem UnitBlocks.sector_far (hu : UnitBlocks u) (hz : UnitBlocks z)
    (hα : 0 ≤ α) (hα' : α ≤ 1/100) (hf : ‖overlap u z 0‖^2 ≤ α/8) :
    ‖sector α u z‖ ≤ (n+1 : ℝ)^3 * exp (-(α*n/2)) := by
  rw [sector_low, norm_prod, Fin.prod_univ_three]
  have h0 := low_small (hu.orth z 0) (hu.split hz 0) hα hα' (by rwa [hu.parallel_mass])
  refine (mul_le_mul (mul_le_mul h0 (low_bound (hu.orth z 1) (hu.split hz 1) _)
    (norm_nonneg _) (by positivity)) (low_bound (hu.orth z 2) (hu.split hz 2) _)
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem telescope_three (f g : Fin 3 → ℂ) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : ∀ i, ‖f i‖ ≤ M) (hg : ∀ i, ‖g i‖ ≤ M) (he : ∀ i, ‖f i-g i‖ ≤ D) :
    ‖∏ i, f i - ∏ i, g i‖ ≤ 3 * D * M^2 := by
  have hh : ∏ i, f i - ∏ i, g i =
      (f 0 - g 0)*f 1*f 2 + g 0*(f 1 - g 1)*f 2 + g 0*g 1*(f 2 - g 2) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    ring
  rw [hh]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul]
  calc
    _ ≤ D*M*M + M*D*M + M*M*D := by gcongr <;> first | apply he | apply hf | apply hg
    _ = _ := by ring

theorem UnitBlocks.sector_near (hu : UnitBlocks u) (hz : UnitBlocks z)
    (hf : ∀ i, 1-‖overlap u z i‖^2 ≤ α/8) :
    ‖test z - sector α u z‖ ≤ 3*(n+1 : ℝ)^3 * exp (-(α*n/2)) := by
  rw [test_blocks, sector_low]
  refine (telescope_three _ _ (by positivity : 0 ≤ (n+1:ℝ))
    (by positivity : 0 ≤ (n+1:ℝ)*exp (-(α*n/2))) ?_ ?_ ?_).trans_eq (by ring)
  · exact fun i => (blockTest_unit (hz i)).trans (by simp)
  · exact fun i => low_bound (hu.orth z i) (hu.split hz i) _
  · intro i
    have hh := high_small (hu.orth z i) (hu.split hz i) (by rw [hu.perp_mass hz]; exact hf i)
    rwa [perp_add] at hh

end

end NearTransversals
