module

/- Adapted from ProperPlex/Diagonal/Star.lean of the library ProperPlex. -/

public import Splitting.Port.Diagonal.Vertex

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Z : ℝ} {e f : E} {i j : Fin m} {v : V}

theorem except_sum (hl : LinearTriples A) (v : V) (x : Angles b V) :
    ∑ f ∈ star A v, ∑ u ∈ (A f).erase v, site x u ≤ sizeOne x := by
  let f := fun u => if u = v then (0 : ℝ) else site x u
  have he (e) : ∑ u ∈ (A e).erase v, site x u = cellSum A f e := by
    rw [show (A e).erase v = (A e).filter fun u => u ≠ v by ext; simp [and_comm]]
    simp [sum_filter,f,cellSum]
  simp_rw [he]
  change starSum A (cellSum A f) v ≤ _
  rw [sum_on_star,← size_site]
  apply sum_le_sum
  intro u _
  by_cases hv : u = v
  · subst u; simpa [f] using site_pos x v
  rw [nsmul_eq_mul,show f u = site x u from if_neg hv]
  exact mul_le_of_le_one_left (site_pos _ _) (by exact_mod_cast hl _ _ (Ne.symm hv))

theorem off_error (ht : LinearTriples A) (hl : Law A n r ρ α k b D G p)
    (v : V) (i : Fin m) (x : Angles b V) :
    |(∑ f ∈ star A v, p f i * form A p f i x) - ∑ f ∈ star A v, p f i * part p f i x v| ≤
      16 * sizeOne x := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (except_sum ht v x) (by norm_num : (0 : ℝ) ≤ 16))
  rw [mul_sum]
  apply sum_le_sum
  intro f hf
  rw [← mul_sub,abs_mul,abs_of_nonneg (hl.nonneg f i)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hl.le_one f i)).trans
    (form_except hl i x (mem_star.mp hf))

theorem typical_diff (hl : Law A n r ρ α k b D G p)
    (he : e ∈ G) (hf : f ∈ G) (j : Fin m) :
    |p e j - p f j| ≤ 200 * m / (r : ℝ)^3 := by
  rw [show p e j - p f j = p e j - (k j : ℝ) / ρ - (p f j - (k j : ℝ)/ρ) by ring]
  exact ((abs_sub _ _).trans (add_le_add (hl.typical _ he j) (hl.typical _ hf j))).trans_eq
    (by ring)

theorem scale_star (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (v : V) (hv : v ∉ X) :
    (∑ f ∈ star A v, (if f ∈ G then 200 * (m : ℝ) / (r : ℝ)^3 else 1)) ≤
      (200 * m + 2) * n / (r : ℝ)^3 := by
  let z := 200 * (m : ℝ) / (r : ℝ)^3
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have he : ((star A v).card : ℝ) ≤ n := by rw [hg.reg]; exact_mod_cast hg.degree_hi
  have hh : ((star A v \ G).card : ℝ) ≤ 2 * n / (r : ℝ)^3 := by
    rw [le_div_iff₀ (by have := hs.r_pos; positivity)]
    exact_mod_cast hc.outside v hv
  calc
    _ ≤ ∑ f ∈ star A v, (z + if f ∉ G then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro f _
      by_cases h : f ∈ G
      · simp [h,z]
      simp [h,hz]
    _ = ((star A v).card : ℝ)*z + (star A v \ G).card := by
      rw [sum_add_distrib,← sum_filter,show (star A v).filter (fun f => f ∉ G) =
        star A v \ G by ext; simp]
      simp [nsmul_eq_mul]
    _ ≤ n*z + 2*n/(r : ℝ)^3 := add_le_add (mul_le_mul_of_nonneg_right he hz) hh
    _ = _ := by dsimp only [z]; ring

end

end ProperPlex.Covariance
