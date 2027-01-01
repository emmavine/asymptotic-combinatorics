module

/- Adapted from ProperPlex/Low/Size.lean of the library ProperPlex. -/

public import Splitting.Port.Low.Energy

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Γ : Gauges A ok}
  {U : Directions b A q w D p} {M : ℕ} [NeZero M] {L : ℝ} {a z : Domain b V M}
  {e : E} {i j : Fin m}

variable {K : ℝ}

theorem tilt_sq (hs : Scale n r) (hl : Law A n r ρ α k b D G p)
    (hu : α ≤ 1) (ha : 0 < α) (h : Low A D r a)
    (hh : action A D p (angles a) ≤ α^2 * (r : ℝ)^4) :
    ∑ j, tilt A D p a j ^ 2 ≤ (r : ℝ)^4 := by
  apply le_trans _ (hh.trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ ha.le hu)))
  rw [h.action_eq hs hl,Fintype.sum_prod_type,← sum_subset (subset_univ D)]
  · refine sum_le_sum fun e he => sum_le_sum fun i _ => ?_
    simp only [tilt,he,if_true,div_pow,mul_pow,neg_sq]
    have hp := hl.nonneg e i
    have hu := hl.le_one e i
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2^2),mul_right_comm _ _ (2^2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hp,hu]) (sq_nonneg _)
  · exact fun e _ he => by simp [tilt,he]

theorem size_sq {c : E × Fin m → ℝ} (hc : ∑ j, c j ^ 2 ≤ (r : ℝ)^4) (T : Finset E) :
    (∑ e ∈ T, ∑ i, |c (e,i)|)^2 ≤ T.card * (m : ℝ) * (r : ℝ)^4 := by
  have he := sum_sq_bound (T ×ˢ (univ : Finset (Fin m))) (fun j => |c j|)
  simp only [sum_product,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,sq_abs] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Fintype.sum_prod_type] at hc
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans hc

theorem size_all {c : E × Fin m → ℝ} (hg : Geometry A n ρ q w)
    (hc : ∑ j, c j ^ 2 ≤ (r : ℝ)^4) : ∑ j, |c j| ≤ m * (n : ℝ) * (r : ℝ)^2 := by
  rw [Fintype.sum_prod_type]
  apply le_of_sq_le_sq _ (by positivity)
  apply (size_sq hc univ).trans
  rw [card_univ]
  have he : (Fintype.card E : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hg.size_hi
  have hm : (m : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m
  exact (mul_le_mul_of_nonneg_right (mul_le_mul he hm (by positivity) (by positivity))
    (by positivity : 0 ≤ (r : ℝ)^4)).trans_eq (by ring)

theorem size_bad {c : E × Fin m → ℝ} (hs : Scale n r)
    (hv : (univ \ G).card ≤ n*r^25) (hc : ∑ j, c j ^ 2 ≤ (r : ℝ)^4) :
    ∑ e ∈ univ \ G, ∑ i, |c (e,i)| ≤ m * (n : ℝ) / r := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast hs.r_pos
  apply le_of_sq_le_sq _ (by positivity)
  apply (size_sq hc _).trans
  have he : ((univ \ G).card : ℝ) ≤ (n : ℝ) * (r : ℝ)^25 := by exact_mod_cast hv
  have hm : (m : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m
  apply (mul_le_mul_of_nonneg_right (mul_le_mul he hm (by positivity) (by positivity))
    (by positivity : 0 ≤ (r : ℝ)^4)).trans
  rw [div_pow,le_div_iff₀ (by positivity : 0 < (r : ℝ)^2)]
  have hn : (r : ℝ)^31 ≤ n := by exact_mod_cast hs.pow_le (by decide : 31 ≤ 1000)
  convert mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (m : ℝ)^2*n) using 1 <;> ring

end

end ProperPlex.Central
