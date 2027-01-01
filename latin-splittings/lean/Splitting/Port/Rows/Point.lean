module

/- Adapted from ProperPlex/Rows/Point.lean of the library ProperPlex. -/

public import Splitting.Port.Rows.Basic

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {U : Directions b A q w D p}

def pointC (α : ℝ) : ℝ := 48 / strength α

theorem pointC_pos (ha : 0 < α) : 0 < pointC α :=
  div_pos (by norm_num) (strength_pos ha)

theorem sq_nonnegative (x : Angles b V) : 0 ≤ sizeSq x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem coord_max (x : Angles b V) (i : Free b) (v : V) :
    |x i v| ≤ Real.sqrt (sizeSq x) :=
  Real.le_sqrt_of_sq_le ((sq_abs _).trans_le (coord_sq x i v))

theorem free_card (b : Fin m) : Fintype.card (Free b) ≤ m :=
  (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m)

theorem cauchy {N : ℕ} (hV : Fintype.card V ≤ 3*N) (x : Angles b V) :
    (sizeOne x)^2 ≤ 3*m*(N : ℝ)*sizeSq x := by
  apply (sum_sq_bound (I := Free b) univ (fun i => ∑ v, |x i v|)).trans
  rw [card_univ]
  have hc : (Fintype.card (Free b) : ℝ) ≤ m := by exact_mod_cast free_card b
  have hd : (Fintype.card V : ℝ) ≤ 3*(N : ℝ) := by exact_mod_cast hV
  rw [show 3*m*(N : ℝ)*sizeSq x = m * (3*(N : ℝ)*sizeSq x) by ring]
  apply mul_le_mul hc _ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [sizeSq,mul_sum]
  apply sum_le_sum
  intro i _
  have hh := sum_sq_bound univ (fun v => |x i v|)
  simp only [card_univ,sq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hd (sum_nonneg fun _ _ => sq_nonneg _))

namespace Directions

variable (U : Directions b A q w (active A X) p)

theorem size (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p)
    (e : E) (i : Fin m) :
    Real.sqrt (sizeSq (U.u e i)) ≤ pointC α / n := by
  let z := U.u e i
  have h₁ := coercive hg hs hc ha hu hl z
  have h₂ := form_max hg.three hl (Real.sqrt_nonneg (sizeSq z)) (coord_max z) e i
  rw [show full A q w (active A X) p z z = form A p e i z from U.extended e i z] at h₁
  have he := h₁.trans ((le_abs_self _).trans h₂)
  have hn := hs.n_pos
  have ht := strength_pos ha
  change Real.sqrt (sizeSq z) ≤ _
  rw [pointC,div_div,le_div_iff₀ (by positivity)]
  rcases (Real.sqrt_nonneg (sizeSq z)).eq_or_lt with hz | hz
  · rw [← hz,zero_mul]; norm_num
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [mul_right_comm, ← pow_two, Real.sq_sqrt (sq_nonnegative _),mul_comm]
  exact he

theorem point (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p)
    (e : E) (i : Fin m) (j : Free b) (v : V) :
    |U.u e i j v| ≤ pointC α / n :=
  (coord_max _ _ _).trans (U.size hg hs hc ha hu hl e i)

theorem entry (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p)
    (e : E) (i : Fin m) (f : E) (j : Fin m) :
    |U.sigma e i f j| ≤ 48 * pointC α / n := by
  rw [mul_div_assoc]
  exact form_max hg.three hl (div_nonneg (pointC_pos ha).le (Nat.cast_nonneg _))
    (U.point hg hs hc ha hu hl e i) f j

end Directions

end

end ProperPlex.Covariance
