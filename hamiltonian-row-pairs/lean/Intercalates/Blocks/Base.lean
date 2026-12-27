module

public import Intercalates.Process
public import Schedules.Blocks

@[expose] public section

/-!
# The martingale of the blocks

`xi` is the centred increment of `∑ λ_ab S_ab / n`; its conditional variance is `∑_a μ_a(t)² a_a(t) / 2` up to the error of
lemma 11(b), and these main terms add up to the variances of the blocks.
-/

namespace Intercalates.Blocks

open Finset Equiv Filter
open scoped Topology
open Schedules (Kern pathSum blockStart blk blk_end_le blk_le_total blk_disj Pab sum_range_blk sq_one)

variable {n l : ℕ}

theorem aA_blk (s len t : ℕ) : aA (Ico s (s + len)) t = ((min t (s + len) - s : ℕ) : ℝ) := Schedules.aA_blk s len t

theorem sum_aA_blk (ℓ : Fin l → ℕ) {a b : Fin l} (ab : a ≤ b) :
    ∑ k ∈ range (ℓ b), aA (blk ℓ a) (blockStart ℓ b + k) = Pab ℓ a b := Schedules.sum_aA_blk ℓ ab

/-- Coefficient of `Y^{I_a}` at the row `t`. -/
noncomputable def muc (n : ℕ) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (a : Fin l) (t : ℕ) : ℝ :=
  (∑ b ∈ Ici a, if t ∈ blk ℓ b then lam a b else 0) / n

noncomputable def phi (n : ℕ) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (g : List (Perm (Fin n)))
    (σ : Perm (Fin n)) : ℝ :=
  ∑ a, muc n ℓ lam a g.length * YA (blk ℓ a) g σ

/-- The centred increment. -/
noncomputable def xi (n : ℕ) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (g : List (Perm (Fin n)))
    (σ : Perm (Fin n)) : ℝ :=
  phi n ℓ lam g σ - (qKern n).mean (phi n ℓ lam g) g

theorem mean_xi (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (g : List (Perm (Fin n))) :
    (qKern n).mean (xi n ℓ lam g) g = 0 := by
  unfold xi
  rw [(qKern n).mean_sub, (qKern n).mean_const, sub_self]

theorem xi_good {ℓ : Fin l → ℕ} {lam : Fin l → Fin l → ℝ} {g : List (Perm (Fin n))}
    (ne : (nextSet g).Nonempty) (σ : Perm (Fin n)) :
    xi n ℓ lam g σ = ∑ a, muc n ℓ lam a g.length * (YA (blk ℓ a) g σ - BA (blk ℓ a) g) := by
  unfold xi
  rw [mean_ex ne]
  have : ex (hostG g) (phi n ℓ lam g) = ∑ a, muc n ℓ lam a g.length * BA (blk ℓ a) g := by
    unfold phi
    rw [ex_sum]
    exact sum_congr rfl fun a _ => by rw [ex_const_mul]; rfl
  rw [this]
  unfold phi
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

theorem sum_abs_muc (n0 : 0 < n) (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) (t : ℕ) :
    ∑ a, |muc n ℓ lam a t| ≤ (∑ a, ∑ b, |lam a b|) / n := by
  have c : (0 : ℝ) < n := by exact_mod_cast n0
  unfold muc
  simp only [abs_div, abs_of_pos c]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) c.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun b _ => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- The limit variance at finite size. -/
theorem sum_w (ℓ : Fin l → ℕ) (lam : Fin l → Fin l → ℝ) :
    ∑ t ∈ range (∑ a, ℓ a), ∑ a, muc n ℓ lam a t ^ 2 * (aA (blk ℓ a) t / 2) =
      ∑ a, ∑ b ∈ Ici a, lam a b ^ 2 * (Pab ℓ a b / (2 * (n : ℝ) ^ 2)) := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have e : ∀ t, muc n ℓ lam a t ^ 2 * (aA (blk ℓ a) t / 2) =
      ∑ b ∈ Ici a, (if t ∈ blk ℓ b then lam a b ^ 2 / (2 * (n : ℝ) ^ 2) * aA (blk ℓ a) t else 0) := by
    intro t
    unfold muc
    rw [div_pow, sq_one (Ici a) (fun b => t ∈ blk ℓ b) (fun b b' h h' => blk_disj ℓ h h'), sum_div, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    split_ifs
    · ring
    · ring
  rw [sum_congr rfl fun t _ => e t, sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_range_blk ℓ b (fun t => lam a b ^ 2 / (2 * (n : ℝ) ^ 2) * aA (blk ℓ a) t), ← mul_sum,
    sum_aA_blk ℓ (mem_Ici.1 hb)]
  ring

theorem pathSum_range (ξ : List (Perm (Fin n)) → Perm (Fin n) → ℝ) (h : List (Perm (Fin n))) :
    pathSum ξ h = ∑ t ∈ range h.length, ξ (h.take t) (row h t) := by
  unfold pathSum
  rw [← Fin.sum_univ_eq_sum_range (fun t => ξ (h.take t) (row h t))]
  refine sum_congr rfl fun t _ => ?_
  unfold row
  rw [List.getD_eq_getElem _ _ t.2, List.get_eq_getElem]

theorem blockStat_eq {ℓ : Fin l → ℕ} {h : List (Perm (Fin n))} (hl : h.length = ∑ a, ℓ a) {a b : Fin l} (ab : a ≤ b) :
    (blockStat h ℓ a b : ℝ) = ∑ k ∈ range (ℓ b),
      YA (blk ℓ a) (h.take (blockStart ℓ b + k)) (row h (blockStart ℓ b + k)) := by
  unfold blockStat
  rw [sum_comm]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  set t := blockStart ℓ b + k with ht
  have tl : t < h.length := by
    have := blk_le_total ℓ b
    omega
  have len : (h.take t).length = t := by rw [List.length_take]; omega
  have atI : At (blk ℓ a) t = ((range (ℓ a)).filter fun i => a < b ∨ i < k).image fun i => blockStart ℓ a + i := by
    ext m
    unfold At blk
    simp only [mem_filter, mem_range, mem_Ico, mem_image]
    rcases lt_or_eq_of_le ab with q | q
    · have := blk_end_le ℓ q
      constructor
      · rintro ⟨-, m1, m2⟩
        exact ⟨m - blockStart ℓ a, ⟨by omega, Or.inl q⟩, by omega⟩
      · rintro ⟨i, ⟨i1, -⟩, rfl⟩
        exact ⟨by omega, by omega, by omega⟩
    · subst q
      constructor
      · rintro ⟨m0, m1, m2⟩
        exact ⟨m - blockStart ℓ a, ⟨by omega, Or.inr (by omega)⟩, by omega⟩
      · rintro ⟨i, ⟨i1, i2⟩, rfl⟩
        have i3 : i < k := i2.resolve_left (lt_irrefl _)
        exact ⟨by omega, by omega, by omega⟩
  unfold YA
  rw [len, atI, sum_image fun x _ y _ e => by omega, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  split_ifs with q
  swap
  · simp
  have it : blockStart ℓ a + i < t := by
    rcases q with q | q
    · have := blk_end_le ℓ q; omega
    · rcases lt_or_eq_of_le ab with q' | q'
      · have := blk_end_le ℓ q'; omega
      · subst q'; omega
  rw [row_take it]

/-! ## Scales -/

theorem tendsto_Rn_div : Tendsto (fun n : ℕ => Rn n / n) atTop (𝓝 0) := by
  have t := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).comp tendsto_natCast_atTop_atTop
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n n0
  have N0 : (0 : ℝ) < n := by exact_mod_cast n0
  simp only [Function.comp, Rn]
  rw [show -(2 / 5 : ℝ) = 3 / 5 - 1 by norm_num, Real.rpow_sub N0, Real.rpow_one]

theorem tendsto_fifth : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5)) atTop (𝓝 0) := by
  have t := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp tendsto_natCast_atTop_atTop
  refine t.congr fun n => ?_
  simp only [Function.comp]
  congr 1; norm_num

theorem Rn_nonneg (n : ℕ) : 0 ≤ Rn n := Real.rpow_nonneg (Nat.cast_nonneg _) _

end Intercalates.Blocks
