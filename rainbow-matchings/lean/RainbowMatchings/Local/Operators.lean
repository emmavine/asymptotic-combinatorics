module

public import RainbowMatchings.Local.Recurrence
public import RainbowMatchings.Local.Bounds

@[expose] public section

/-! Pointwise operator identities, with and without marked vertices. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

lemma abs_two {x y U : ℝ} (hx : |x| ≤ U) (hy : |y| ≤ U) : |x - y| ≤ 2 * U := by
  exact (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring))

lemma abs_three {x y U : ℝ} (hx : |x| ≤ U) (hy : |y| ≤ U) : |x - 2*y| ≤ 3 * U := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

lemma L_bound (u : Fin n) (f : VSet n → ℝ) (S : VSet n) {U : ℝ}
    (hf : ∀ T : VSet n, S.card ≤ T.card + 1 → T.card ≤ S.card + 1 → |f T| ≤ U) :
    |L u f S| ≤ 3 * U := by
  by_cases hu : u ∈ S
  · rw [L_in hu]
    refine abs_three (hf _ ?_ ?_) (hf S (by omega) (by omega))
    all_goals rw [card_erase_of_mem hu]; omega
  · rw [L_out hu, abs_neg]
    have h := hf (insert u S) (by rw [card_insert_of_notMem hu]; omega)
      (by rw [card_insert_of_notMem hu])
    linarith [abs_nonneg (f (insert u S))]

lemma LL_bound (u v : Fin n) (f : VSet n → ℝ) (S : VSet n) {U : ℝ}
    (hf : ∀ T : VSet n, S.card ≤ T.card + 2 → T.card ≤ S.card + 2 → |f T| ≤ U) :
    |L u (L v f) S| ≤ 9 * U := by
  refine (L_bound u (L v f) S (U := 3 * U) ?_).trans_eq (by ring)
  intro T hl hr
  exact L_bound _ _ _ (fun R h₁ h₂ => hf R (by omega) (by omega))

lemma LL_out {u v : Fin n} {S : VSet n} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v)
    (f : VSet n → ℝ) : L u (L v f) S = f (insert u (insert v S)) := by
  rw [L_out hu, L_out (by simp [Ne.symm huv, hv] : v ∉ insert u S),
    neg_neg, insert_comm v u]

lemma LL_in {u v : Fin n} {S : VSet n} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (f : VSet n → ℝ) :
    L u (L v f) S = f ((S.erase u).erase v) - 2 * f (S.erase u) -
      2 * f (S.erase v) + 4 * f S := by
  rw [L_in hu, L_in (mem_erase.mpr ⟨huv.symm, hv⟩ : v ∈ S.erase u), L_in hv]
  ring

lemma LL_one {u v : Fin n} {S : VSet n} (hu : u ∈ S) (hv : v ∉ S)
    (f : VSet n → ℝ) :
    L u (L v f) S = -f (insert v (S.erase u)) + 2 * f (insert v S) := by
  rw [L_in hu, L_out (by simp [hv] : v ∉ S.erase u), L_out hv]
  ring

lemma LL_other {u v : Fin n} {S : VSet n} (hu : u ∉ S) (hv : v ∈ S)
    (f : VSet n → ℝ) :
    L u (L v f) S = -f (insert u (S.erase v)) + 2 * f (insert u S) := by
  have huv : u ≠ v := fun he => hu (he ▸ hv)
  rw [L_out hu, L_in (mem_insert_of_mem hv : v ∈ insert u S), erase_insert_of_ne huv]
  ring

lemma card_out {u v : Fin n} {S : VSet n} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    (insert u (insert v S)).card = S.card + 2 := by
  rw [card_insert_of_notMem (by simp [hu, huv] : u ∉ insert v S), card_insert_of_notMem hv]

end

end RainbowMatchings.Local
