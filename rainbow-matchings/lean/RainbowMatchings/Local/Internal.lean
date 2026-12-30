module

public import RainbowMatchings.Local.Radius
public import RainbowMatchings.Local.Moments

@[expose] public section

/-! Isolating the leading internal pair in a colour recurrence. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

def inside (S : VSet n) (g : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  if u ∈ S ∧ v ∈ S then g u v else 0

lemma inside_sum (S : VSet n) (t g : Fin n → Fin n → ℝ) :
    (∑ u, ∑ v, t u v * inside S g u v) = ∑ u ∈ S, ∑ v ∈ S, t u v * g u v := by
  calc
    _ = ∑ u, if u ∈ S then ∑ v ∈ S, t u v * g u v else 0 := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ S <;> simp [inside,hu,mul_ite,sum_ite_mem]
    _ = _ := by rw [sum_ite_mem, univ_inter]

lemma two_inside (h : Factorization s χ) {a d : Fin n} (had : a ≠ d)
    (c : Fin n) (m : ℝ) :
    ∑ u ∈ ({a,d} : VSet n), ∑ v ∈ ({a,d} : VSet n), t s χ u v c * m =
      2 * t s χ a d c * m := by
  simp [sum_insert,had,t_swap h d a]
  ring

lemma card_erase_both {S : VSet n} {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) : ((S.erase u).erase v).card + 2 = S.card := by
  have hv' : v ∈ S.erase u := mem_erase.mpr ⟨huv.symm,hv⟩
  have hp := card_pos.mpr (show (S.erase u).Nonempty from ⟨v,hv'⟩)
  rw [card_erase_of_mem hu] at hp
  rw [card_erase_of_mem hv', card_erase_of_mem hu]
  omega

lemma LL_one_bound {u v : Fin n} {S : VSet n} (hu : u ∈ S) (hv : v ∉ S)
    {f : VSet n → ℝ} {U : ℝ}
    (hf : ∀ T : VSet n, S.card ≤ T.card → T.card ≤ S.card+1 → |f T| ≤ U) :
    |-f (insert v (S.erase u)) + 2 * f (insert v S)| ≤ 3 * U := by
  have hv' : v ∉ S.erase u := fun h => hv (mem_of_mem_erase h)
  have he : (insert v (S.erase u)).card = S.card := by
    have := card_pos.mpr (show S.Nonempty from ⟨u,hu⟩)
    rw [card_insert_of_notMem hv', card_erase_of_mem hu]
    omega
  rw [show -f (insert v (S.erase u)) + 2 * f (insert v S) =
      -(f (insert v (S.erase u)) - 2 * f (insert v S)) by ring, abs_neg]
  refine abs_three (hf _ (by rw [he]) (by rw [he]; omega))
    (hf _ (by rw [card_insert_of_notMem hv]; omega) (by rw [card_insert_of_notMem hv]))

lemma internal_hit {u v : Fin n} {S : VSet n} (huv : u ≠ v) (hit : u ∈ S ∨ v ∈ S)
    {f : VSet n → ℝ} {g : Fin n → Fin n → ℝ} {U : ℝ} (hU : 0 ≤ U)
    (hf : ∀ T : VSet n, S.card ≤ T.card+1 → T.card ≤ S.card+1 → |f T| ≤ U)
    (hg : u ∈ S → v ∈ S → |f ((S.erase u).erase v) - g u v| ≤ U) :
    |L u (L v f) S - inside S g u v| ≤ 9 * U := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rw [LL_in hu hv huv, inside, if_pos ⟨hu,hv⟩]
    have h₁ := abs_le.mp (hf (S.erase u) (by rw [card_erase_of_mem hu]; omega)
      (by rw [card_erase_of_mem hu]; omega))
    have h₂ := abs_le.mp (hf (S.erase v) (by rw [card_erase_of_mem hv]; omega)
      (by rw [card_erase_of_mem hv]; omega))
    have h₃ := abs_le.mp (hf S (by omega) (by omega))
    have h₄ := abs_le.mp (hg hu hv)
    rw [abs_le]
    constructor <;> linarith
  · rw [LL_one hu hv, inside, if_neg (by simp [hv]), sub_zero]
    exact (LL_one_bound hu hv (fun T h => hf T (by omega))).trans (by linarith)
  · rw [LL_other hu hv, inside, if_neg (by simp [hu]), sub_zero]
    exact (LL_one_bound hv hu (fun T h => hf T (by omega))).trans (by linarith)
  · exact False.elim (hit.elim hu hv)

variable {j : ℕ}

lemma colour_internal (w : Work s χ j) (S : VSet n) (c : Fin n) (g : Fin n → Fin n → ℝ)
    (r : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ T : VSet n, T.card = S.card+2 → |Z s χ j c T| ≤ a * R n j (r+1))
    (hh : ∀ T : VSet n, S.card ≤ T.card+1 → T.card ≤ S.card+1 →
      |Z s χ j c T| ≤ b * R n j r)
    (hg : ∀ u v, u ≠ v → u ∈ S → v ∈ S →
      |Z s χ j c ((S.erase u).erase v) - g u v| ≤ b * R n j r) :
    |2 * Y s χ (j+1) c S - ∑ u ∈ S, ∑ v ∈ S, t s χ u v c * g u v| ≤
      (2*a + 4*S.card*(9*b)) * R n j (r+1) := by
  have he := bound_hits (fun u v => t s χ u v c)
    (fun u v => L u (L v (Z s χ j c)) S - inside S g u v) S
    (fun u => mass_y w.four w.fac u c) (fun v => mass_x w.four w.fac v c)
    (j := j) (r := r) ha (show 0 ≤ 9*b by positivity)
    (by
      intro u v ht hu hv
      rw [LL_out hu hv (t_ne ht).1, inside, if_neg (by simp [hu]), sub_zero]
      exact hf _ (card_out hu hv (t_ne ht).1))
    (by
      intro u v ht hit
      rw [mul_assoc]
      exact internal_hit (t_ne ht).1 hit (mul_nonneg hb (R_nonneg _ _ _)) hh
        (hg u v (t_ne ht).1))
  simp only [mul_sub, sum_sub_distrib] at he
  rw [← Y_rec w.four w.fac, inside_sum] at he
  exact he

lemma Y_pair (w : Work s χ j) {a d : Fin n} (had : a ≠ d) (c : Fin n) :
    |Y s χ j c {a,d} - t s χ a d c * back (b s χ) 1 j| ≤ 2000 * R n j 2 := by
  cases j with
  | zero =>
    simp only [Y_zero, back_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) (R_nonneg _ _ _)
  | succ j =>
    have hc : ({a,d} : VSet n).card = 2 := by simp [had]
    have he := colour_internal w.prev {a,d} c (fun _ _ => b s χ j) 1
      (show (0:ℝ) ≤ 2 by norm_num) (show (0:ℝ) ≤ 2 by norm_num)
      (by
        intro T hT
        rw [hc] at hT
        apply w.prev.Z
        all_goals rw [hT]; decide)
      (by
        intro T h₁ h₂
        rw [hc] at h₁ h₂
        apply w.prev.Z
        · omega
        · unfold gx; split <;> omega
        · unfold gy; split <;> omega)
      (by
        intro u v huv hu hv
        have hcard := card_erase_both hu hv huv
        have hempty := card_eq_zero.mp
          (show ((({a,d} : VSet n).erase u).erase v).card = 0 by omega)
        rw [hempty, Z, X_empty, sub_right_comm, sub_self, zero_sub, abs_neg]
        exact (w.prev.Y c ∅ 1 (by simp) (by rw [card_empty]; decide)).trans
          (by linarith [R_nonneg n j 1]))
    rw [two_inside w.fac had, hc, show 1+1 = 2 by rfl, R_step n j 2] at he
    rw [back_one]
    norm_num only [Nat.cast_ofNat] at he
    rw [abs_le] at *
    constructor <;> linarith [R_nonneg n (j+1) 2]

end

end RainbowMatchings.Local
