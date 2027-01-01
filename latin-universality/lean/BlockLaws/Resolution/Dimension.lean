module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Growth

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

def limit (D n : ℕ) := ((D:ℝ)+1) * scale n ^ 12

theorem limit_ge (hn : 0 < n) (D : ℕ) : scale n ^ 12 ≤ limit D n :=
  le_mul_of_one_le_left (pow_nonneg (scale_pos hn).le _) (by simp)

theorem sizes_bound (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u) :
    (Fintype.card (Coord D i j k):ℝ) ≤ limit D n := by
  simp only [Coord,Block,Pair,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  push_cast
  have hh := scale_pos hn
  calc
    _ ≤ (D:ℝ) * (scale n ^ 4 * scale n ^ 4) * scale n ^ 4 + scale n ^ 4 := by
      gcongr
      all_goals first | exact hs.dim hn | exact ht.dim hn | exact hu.dim hn
    _ ≤ limit D n := by
      unfold limit
      linarith only [power_le hn (show 4 ≤ 12 by decide)]

theorem blocks_bound (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u) :
    (Fintype.card (Block D i j k):ℝ) ≤ limit D n := by
  apply le_trans _ (sizes_bound hn hs ht hu)
  simp [Coord]

theorem pair_bound (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) :
    (D:ℝ) * i * j ≤ limit D n := by
  have hh := scale_pos hn
  calc
    _ ≤ (D:ℝ) * scale n ^ 4 * scale n ^ 4 := by
      gcongr
      all_goals first | exact hs.dim hn | exact ht.dim hn
    _ = (D:ℝ) * scale n ^ 8 := by ring
    _ ≤ limit D n :=
      mul_le_mul (by simp) (power_le hn (by decide)) (by positivity) (by positivity)

namespace Large

variable (h : Large D n L K C T a)
include h

theorem limit_le : limit D n + 1 ≤ scale n ^ 13 := by
  have hn := h.widths.hn
  calc
    _ ≤ ((D:ℝ) + 2) * scale n ^ 12 := by
      unfold limit
      linarith only [one_le_pow₀ (n:=12) (scale_ge hn)]
    _ ≤ scale n * scale n ^ 12 :=
      mul_le_mul_of_nonneg_right h.dim (pow_nonneg (scale_pos hn).le _)
    _ = _ := by ring

theorem sizes_price (hu : Valid n u) : price n k ≤ room n a := by
  have hn := h.widths.hn
  apply h.bound (by positivity)
  · rw [← scale_full n]
    calc
      _ ≤ 2 * scale n ^ 160 := by linarith [one_le_pow₀ (n:=160) (scale_ge hn)]
      _ ≤ scale n * scale n ^ 160 := by
        exact mul_le_mul_of_nonneg_right (by linarith [h.four]) (pow_nonneg (scale_pos hn).le _)
      _ = scale n ^ 161 := by ring
      _ ≤ _ := power_le hn (by decide)
  · push_cast
    exact (hu.card hn).trans ((power_le hn (show 4 ≤ 12 by decide)).trans (limit_ge hn D))

theorem power_two {d : ℕ} (hd : (d:ℝ) ≤ limit D n) : (2:ℝ)^d ≤ room n a :=
  h.bound (by norm_num) ((by linarith [h.four] : (2:ℝ) ≤ scale n).trans
    (power_lower h.widths.hn (by decide))) hd

theorem cube_cost {ι : Type} [Fintype ι] (hd : (Fintype.card ι:ℝ) ≤ limit D n) :
    cost ι (entry n K) ≤ room n a := by
  have hn := h.widths.hn
  have hK := h.widths.hk
  have hp := scale_pos hn
  unfold cost entry
  refine h.bound (by positivity) ?_ hd
  have hd' : (Fintype.card ι:ℝ)+1 ≤ scale n ^ 13 :=
    (add_le_add_left hd 1).trans h.limit_le
  rw [← scale_full n]
  calc
    _ ≤ scale n * scale n ^ 13 * (scale n * (scale n ^ 160)^2) := by
      gcongr
      all_goals first | exact h.pi | exact h.K_le
    _ = scale n ^ 335 := by ring
    _ ≤ _ := power_le hn (by decide)

theorem support_cost (hL : 1 ≤ L) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u) :
    boxCost D i j k n L ≤ room n a := by
  have hn := h.widths.hn
  have hp := scale_pos hn
  refine h.bound (by positivity) ?_ (blocks_bound hn hs ht hu)
  rw [← scale_full n]
  calc
    _ ≤ (2 * L + 1) * (scale n ^ 160)^2 := by
      linarith only [one_le_pow₀ (n:=2) (one_le_pow₀ (n:=160) (scale_ge hn))]
    _ ≤ scale n * (scale n ^ 160)^2 := mul_le_mul_of_nonneg_right h.lim (sq_nonneg _)
    _ = scale n ^ 321 := by ring
    _ ≤ _ := power_le hn (by decide)

end Large

end
end BlockLaws.Resolution
