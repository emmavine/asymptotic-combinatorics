module

/- Adapted from ProperPlex/Covariance/Positive.lean of the library ProperPlex. -/

public import Splitting.Port.Covariance.Loss
public import Splitting.Port.Covariance.Gram

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

theorem energy_lower (ha : 0 < α) (hl : Law A n r ρ α k b D G p)
    (x : Angles b V) :
    α^2/16 * (∑ i, ∑ e ∈ D, cellSum A (x i) e ^ 2) ≤ gram A D p x x := by
  rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum fun e he => cell_lower ha hl x he

theorem alpha_le_one {ok : ℕ → Prop} (hρ : 0 < ρ) (hs : Splitting.Sizes α ρ ok k) (i : Fin m) : α ≤ 1 := by
  have hc : k i ≤ ρ := (single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq hs.1
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (ρ : ℝ))).mp
  rw [one_mul]
  exact (hs.2 i).1.trans (by exact_mod_cast hc)

def strength (α : ℝ) : ℝ := α^2 / 128

theorem strength_pos (ha : 0 < α) : 0 < strength α := by unfold strength; positivity

theorem coercive (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G)
    (ha : 0 < α) (hu : α ≤ 1)
    (hl : Law A n r ρ α k b (active A X) G p) (x : Angles b V) :
    strength α * n * sizeSq x ≤ full A q w (active A X) p x x := by
  have he := sum_le_sum (s := univ) fun i _ => scalar_lower hg hs hc (x i)
  rw [← mul_sum,sum_add_distrib] at he
  rw [full,sizeSq,strength,show α^2/128 * (n : ℝ) = α^2/16 * (n/8) by ring,mul_assoc]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ α^2/16)).trans
  rw [mul_add]
  apply add_le_add (energy_lower ha hl x)
  apply mul_le_of_le_one_left (sum_nonneg fun i _ => scalar_nonneg hg hs (x i))
  linarith only [pow_le_one₀ ha.le hu (n := 2)]

theorem coord_sq (x : Angles b V) (i : Free b) (v : V) : (x i v)^2 ≤ sizeSq x := by
  apply (single_le_sum (f := fun u => (x i u)^2) (fun _ _ => sq_nonneg _) (mem_univ v)).trans
  exact single_le_sum (f := fun j => ∑ u, (x j u)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)

theorem definite (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G)
    (ha : 0 < α) (hu : α ≤ 1)
    (hl : Law A n r ρ α k b (active A X) G p) (x : Angles b V)
    (he : full A q w (active A X) p x x = 0) : x = 0 := by
  have hn := hs.n_pos
  have ht := coercive hg hs hc ha hu hl x
  rw [he] at ht
  have hx : sizeSq x ≤ 0 := nonpos_of_mul_nonpos_right ht
    (mul_pos (strength_pos ha) (by positivity))
  funext i v
  exact eq_zero_of_pow_eq_zero
    (le_antisymm ((coord_sq x i v).trans hx) (sq_nonneg _))

end

end ProperPlex.Covariance
