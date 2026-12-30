module

public import RainbowMatchings.Local.Operators
public import RainbowMatchings.Local.Weights

@[expose] public section

/-! Simultaneous induction, including the empty-set boundary. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- The window uses one letter even at the empty set, for the last equation. -/
structure InWindow (s : Fin n) (χ : Coloring n) (j : ℕ) : Prop where
  x : ∀ S : VSet n, window n j S.card →
    |X s χ j S| ≤ budget n j S.card (gx S.card)
  y : ∀ (c : Fin n) (S : VSet n), window n j (S.card+1) →
    |Y s χ j c S| ≤ budget n j (S.card+1) (gy S.card)

variable {j : ℕ}

lemma initial (s : Fin n) (χ : Coloring n) : InWindow s χ 0 := by
  constructor
  · intro S _
    rw [X_zero]
    split
    · subst S; simp [gx,budget,cost,scale]
    · rw [abs_zero]; exact budget_nonneg _ _ _ _
  · intro c S _
    rw [Y_zero,abs_zero]
    exact budget_nonneg _ _ _ _

lemma return_empty (hn : 100000000000 ≤ n) (h : Factorization s χ) (ih : InWindow s χ j)
    (hw : window n (j+1) 0) : |X s χ (j+1) ∅| ≤ budget n (j+1) 0 (gx 0) := by
  have hn' : 4 ≤ n := by omega
  have hb := weighted_triple (t s χ) (fun u v c => Y s χ j c {u,v})
    (budget_nonneg n j 3 1) (mass_xyz hn' h) (by
      intro u v c ht
      have hc : ( ({u,v} : VSet n).card ) = 2 := by simp [(t_ne ht).1]
      have hh := ih.y c {u,v} (by rw [hc]; unfold window at *; omega)
      rw [hc] at hh
      exact hh)
  rw [← abs_neg (a := (∑ u, ∑ v, ∑ c, t s χ u v c * Y s χ j c {u,v}))] at hb
  rw [← b_rec hn' h, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by positivity : 0 < (j:ℝ)+1)] at hb
  rw [X_empty]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+1)
  change _ ≤ ((j:ℝ)+1) * budget n (j+1) 0 0
  linarith only [hb, zero_cost hn j]

lemma more_Y (hn : 100000000000 ≤ n) (ih : InWindow s χ j)
    {a : ℕ} (hw : window n (j+1) (a+1)) (c : Fin n) (T : VSet n)
    (hl : a+1 ≤ T.card) (hr : T.card ≤ a+2) :
    |Y s χ j c T| ≤ (1/128:ℝ) * budget n j (a+1) (gx (a+1)) := by
  refine (ih.y c T (by unfold window at *; omega)).trans (budget_more hn j (by omega) ?_)
  unfold gx gy
  split_ifs <;> omega

lemma hit_Y (hn : 100000000000 ≤ n) (ih : InWindow s χ j)
    {a : ℕ} (hw : window n (j+1) (a+1)) (c : Fin n) (T : VSet n)
    (hl : a ≤ T.card+1) (hr : T.card ≤ a+2) :
    |Y s χ j c T| ≤ loss n (a+1) * budget n j (a+1) (gx (a+1)) := by
  refine (ih.y c T (by unfold window at *; omega)).trans (budget_hit hn j (by omega) ?_ ?_)
  all_goals unfold gx gy; split_ifs <;> omega

lemma next_X (hn : 100000000000 ≤ n) (h : Factorization s χ) (ih : InWindow s χ j)
    (x : Fin n) (S : VSet n) (hx : x ∉ S) (hw : window n (j+1) (S.card+1)) :
    |X s χ (j+1) (insert x S)| ≤ budget n (j+1) (S.card+1) (gx (S.card+1)) := by
  have hn' : 4 ≤ n := by omega
  let B := budget n j (S.card+1) (gx (S.card+1))
  have hb : 0 ≤ B := budget_nonneg _ _ _ _
  have hl := loss_nonneg n (S.card+1)
  rw [X_rec hn' h j x S hx]
  refine le_trans ?_ (pay hn hw _)
  apply with_hits (t s χ x)
    (fun y c => L y (Y s χ j c) (insert x S) - L y (Y s χ j c) S)
    S (mass_c hn' h x) (mass_y hn' h x)
  · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hb)
  · exact mul_nonneg (by norm_num) (mul_nonneg hl hb)
  · intro y c ht hy _
    have hy' : y ∉ insert x S := by simp [hy, (t_ne ht).1.symm]
    rw [L_out hy', L_out hy]
    refine abs_two ?_ ?_
    · rw [abs_neg]
      have hc := card_out hy hx (t_ne ht).1.symm
      exact more_Y hn ih hw c _ (by omega) hc.le
    · rw [abs_neg]
      have hc := card_insert_of_notMem hy
      exact more_Y hn ih hw c _ hc.ge (by omega)
  · intro y c _ _
    have h₁ := L_bound y (Y s χ j c) (insert x S)
      (U := loss n (S.card+1) * B) (by
        intro T h₁ h₂
        rw [card_insert_of_notMem hx] at h₁ h₂
        exact hit_Y hn ih hw c T (by omega) (by omega))
    have h₂ := L_bound y (Y s χ j c) S
      (U := loss n (S.card+1) * B) (by
        intro T h₁ h₂
        exact hit_Y hn ih hw c T h₁ (by omega))
    refine (abs_two h₁ h₂).trans ?_
    change _ ≤ 9 * (loss n (S.card+1) * B)
    linarith [mul_nonneg hl hb]

lemma more_Z (hn : 100000000000 ≤ n) (ih : InWindow s χ j)
    {a : ℕ} (hw : window n (j+1) (a+1)) (c : Fin n) (T : VSet n)
    (ht : T.card = a+2) :
    |Z s χ j c T| ≤ 2 * ((1/128:ℝ) * budget n j (a+1) (gy a)) := by
  apply abs_two
  · refine (ih.x T (by unfold window at *; omega)).trans (budget_more hn j (by omega) ?_)
    unfold gx gy
    split_ifs <;> omega
  · refine (ih.y c T (by unfold window at *; omega)).trans (budget_more hn j (by omega) ?_)
    unfold gy
    split_ifs <;> omega

lemma hit_Z (hn : 100000000000 ≤ n) (ih : InWindow s χ j)
    {a : ℕ} (hw : window n (j+1) (a+1)) (c : Fin n) (T : VSet n)
    (hl : a ≤ T.card+2) (hr : T.card ≤ a+2) :
    |Z s χ j c T| ≤ 2 * (loss n (a+1) * budget n j (a+1) (gy a)) := by
  apply abs_two
  · refine (ih.x T (by unfold window at *; omega)).trans (budget_hit hn j (by omega) ?_ ?_)
    all_goals unfold gx gy; split_ifs <;> omega
  · refine (ih.y c T (by unfold window at *; omega)).trans (budget_hit hn j (by omega) ?_ ?_)
    all_goals unfold gy; split_ifs <;> omega

lemma next_Y (hn : 100000000000 ≤ n) (h : Factorization s χ) (ih : InWindow s χ j)
    (c : Fin n) (S : VSet n) (hw : window n (j+1) (S.card+1)) :
    |Y s χ (j+1) c S| ≤ budget n (j+1) (S.card+1) (gy S.card) := by
  have hn' : 4 ≤ n := by omega
  let B := budget n j (S.card+1) (gy S.card)
  have hb : 0 ≤ B := budget_nonneg _ _ _ _
  have hl := loss_nonneg n (S.card+1)
  have hh := with_hits (fun u v => t s χ u v c) (fun u v => L u (L v (Z s χ j c)) S)
    S (fun u => mass_y hn' h u c) (fun v => mass_x hn' h v c)
    (U := 2 * ((1/128:ℝ) * B)) (W := 9 * (2 * (loss n (S.card+1) * B)))
    (by positivity) (by positivity)
    (by
      intro u v ht hu hv
      rw [LL_out hu hv (t_ne ht).1]
      exact more_Z hn ih hw c _ (card_out hu hv (t_ne ht).1))
    (by
      intro u v _ _
      exact LL_bound u v _ _ (hit_Z hn ih hw c))
  rw [← Y_rec hn' h, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  have hh' := pay hn hw (gy S.card)
  dsimp [B] at hh hb
  linarith only [hh,hh',hb]

theorem in_window (hn : 100000000000 ≤ n) (h : Factorization s χ) (j : ℕ) :
    InWindow s χ j := by
  induction j with
  | zero => exact initial s χ
  | succ j ih =>
    refine ⟨?_,next_Y hn h ih⟩
    intro S hw
    by_cases hS : S = ∅
    · subst S; exact return_empty hn h ih hw
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hS
    have hh := next_X hn h ih x (S.erase x) (notMem_erase _ _)
    have hc : (S.erase x).card+1 = S.card := by
      rw [← card_insert_of_notMem (notMem_erase x S), insert_erase hx]
    rw [hc, insert_erase hx] at hh
    exact hh hw

end

end RainbowMatchings.Local
