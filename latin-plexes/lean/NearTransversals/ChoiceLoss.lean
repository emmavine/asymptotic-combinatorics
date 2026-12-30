module

public import NearTransversals.FreshWeights

@[expose] public section

/-! The exact remaining choices differ from their leading powers by a controlled amount. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

structure ChoiceScale (n d j : ℕ) (r K : ℝ) : Prop where
  nonneg : 0 ≤ r
  le : r ≤ K
  bound : K ≤ (n:ℝ)^d
  loss : (K-r)*n ≤ 2*((j:ℝ)+1)*(n:ℝ)^d

variable {n d j k : ℕ} {a r K : ℝ}

def leftOver (k j : ℕ) : ℝ := ((k-j:ℕ):ℝ)

theorem leftOver_le (k j : ℕ) : leftOver k j ≤ k := by
  unfold leftOver
  exact_mod_cast Nat.sub_le k j

theorem leftOver_loss (k j : ℕ) : (k:ℝ) - leftOver k j ≤ j := by
  rw [sub_le_iff_le_add]
  unfold leftOver
  exact_mod_cast (show k ≤ j + (k-j) by omega)

theorem scale_single (hk : k ≤ n) (j : ℕ) : ChoiceScale n 1 j (leftOver k j) k where
  nonneg := Nat.cast_nonneg _
  le := leftOver_le _ _
  bound := by rw [pow_one]; exact_mod_cast hk
  loss := by
    rw [pow_one]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith [leftOver_loss k j, Nat.cast_nonneg (α := ℝ) j]

theorem scale_double (hk : k ≤ n) (j : ℕ) :
    ChoiceScale n 2 j (leftOver k (j+1) * leftOver k j) ((k:ℝ)^2) := by
  have ha := scale_single hk (j+1)
  have hb := scale_single hk j
  have hc : (k:ℝ) ≤ n := by exact_mod_cast hk
  refine ⟨mul_nonneg ha.nonneg hb.nonneg,?_,pow_le_pow_left₀ (by positivity) hc _,?_⟩
  · rw [sq]
    exact mul_le_mul ha.le hb.le hb.nonneg (by positivity)
  have hl : (k:ℝ) - leftOver k (j+1) ≤ j+1 := by simpa using leftOver_loss k (j+1)
  have ht := mul_le_mul hl hc (Nat.cast_nonneg _) (by positivity)
  have hu := mul_le_mul (leftOver_loss k j) (ha.le.trans hc) ha.nonneg (Nat.cast_nonneg _)
  have he : (k:ℝ)^2 - leftOver k (j+1) * leftOver k j ≤ 2*(j+1:ℝ)*n := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq (by ring)

variable {L : Type*} [Fintype L] [DecidableEq L] {q : Finset L → ℝ} {A : RowList L j}

theorem ChoiceScale.main_le (c : ChoiceScale n d j r K) (h : Controlled n d a q) :
    K * (a / (n:ℝ)^d) ≤ a := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  exact (mul_le_mul_of_nonneg_right c.bound (div_nonneg h.lo (by positivity))).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem ChoiceScale.fresh_le (c : ChoiceScale n d j r K) (h : Controlled n d a q)
    (A : RowList L j) : r * fresh q A ≤ K * (a / (n:ℝ)^d) :=
  mul_le_mul c.le (h.fresh_le A) (h.fresh_pos A) (c.nonneg.trans c.le)

theorem ChoiceScale.error (c : ChoiceScale n d j r K) (h : Controlled n d a q)
    (hp : PureRows A) :
    K * (a / (n:ℝ)^d) - r * fresh q A ≤ 342*(j+1:ℝ) / n := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have hh : (K-r) * (a / (n:ℝ)^d) ≤ 12*(j+1:ℝ) / n := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hn]
    have he := mul_le_mul_of_nonneg_left h.hi (sub_nonneg.mpr c.le)
    linarith only [mul_le_mul_of_nonneg_right he hn.le,c.loss]
  have hu : r * (a / (n:ℝ)^d - fresh q A) ≤ 330*(j+1:ℝ) / n := by
    refine (mul_le_mul_of_nonneg_left (h.fresh_loss hp) c.nonneg).trans ?_
    refine (mul_le_mul_of_nonneg_right (c.le.trans c.bound) (by positivity)).trans_eq ?_
    field_simp
  refine le_trans (b := 12*(j+1:ℝ) / n + 330*(j+1:ℝ) / n) ?_ (by exact le_of_eq (by ring))
  exact le_trans (le_of_eq (by ring)) (add_le_add hh hu)

end

end NearTransversals.Reveal
