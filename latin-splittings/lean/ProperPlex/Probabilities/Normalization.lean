module

public import ProperPlex.Probabilities.Weights

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

theorem normalize {d t k a y R : ℝ} (hR : 0 < R) (ht : 36 ≤ t)
    (hk : 0 ≤ k) (hle : k ≤ R) (ha : 1 ≤ a) (ha' : a ≤ 3)
    (hden : |d - 2*R^2| * t ≤ 36*R^2) (hy : |y - a*R| * t ≤ 21*R) :
    |k / d * y - a * (k/R) / 2| ≤ 75/t := by
  have ht' : 0 < t := by linarith
  have hd : R^2 ≤ d := by
    have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg (d - 2*R^2))
    linarith only [hh,hden,neg_le_abs (d - 2*R^2)]
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hh : (2 * R * d) * (k / d * y - a * (k/R) / 2) =
      k * (2 * R * (y - a * R) - a * (d - 2 * R^2)) := by
    field_simp
    ring
  rw [le_div_iff₀ ht']
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * R * d by positivity)).mp
  rw [← mul_assoc,show 2 * R * d * |k / d * y - a * (k/R) / 2| =
      |(2 * R * d) * (k / d * y - a * (k/R) / 2)| by
        rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * R * d)], hh, abs_mul,
    abs_of_nonneg hk, mul_assoc]
  calc
    _ ≤ k * ((|2*R * (y - a*R)| + |a * (d - 2*R^2)|) * t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_sub _ _) ht'.le) hk
    _ ≤ R * (2 * R * (21 * R) + 3 * (36 * R^2)) := by
      rw [abs_mul,abs_mul a,abs_of_pos (by positivity : 0 < 2*R),
        abs_of_nonneg (by linarith : 0 ≤ a),add_mul,mul_assoc (2 * R),mul_assoc a]
      gcongr
    _ = 2 * R * R^2 * 75 := by ring
    _ ≤ _ := by gcongr

theorem mean_bound (hs : Scale n r) (hg : Geometry A n ρ q w)
    (h : s.Valid C n q A Γ) (hk : k ≤ ρ) (e : E) (he : e ∈ active A s.X) :
    |meanWeight A q w k (retained A s.X s.B) e -
      factor A s.X s.B e * ((k : ℝ)/ρ) / 2| ≤ 75 / (r : ℝ)^3 := by
  obtain ⟨hl,hu⟩ := active_factor hg.three s.B he
  have ht : 36 ≤ r^3 := by
    have := hs.large
    exact (show 36 ≤ r by omega).trans (Nat.le_self_pow (by decide) _)
  rw [meanWeight, div_div]
  exact normalize (by exact_mod_cast hg.degree_pos hs.n_pos) (by exact_mod_cast ht)
    (Nat.cast_nonneg _) (by exact_mod_cast hk) hl hu (scale_den hs hg h) (scale_weight hs hg h e)

theorem corrected_bound (hs : Scale n r) (hg : Geometry A n ρ q w)
    (h : s.Valid C n q A Γ) (hk : k ≤ ρ)
    (hw : ∀ e, |W e| ≤ 1 / (r : ℝ)^3) (e : E) (he : e ∈ active A s.X) :
    |(meanWeight A q w k (retained A s.X s.B) + W) e -
      factor A s.X s.B e * ((k : ℝ)/ρ) / 2| ≤ 100 / (r : ℝ)^3 := by
  rw [Pi.add_apply,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (mean_bound hs hg h hk e he) (hw e)).trans
  rw [← add_div]
  gcongr
  norm_num

end

end ProperPlex.Probabilities
