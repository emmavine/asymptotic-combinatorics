module

public import PerfectCovers.LocalLaw.Ordinary
public import PerfectCovers.LocalLaw.Total

@[expose] public section

/-! Replacing the product by full star factors and independent ordinary factors. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

variable {B : ℕ} {η : ℝ} {E : Finset (Coord n)} {r : ℂ} {z : Point n}

theorem exceptional (s : Scale n B C η) (hL : IsLatin L) (hE : E.card ≤ B)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) (h : Estimates L (frequency a χ) a r z C) :
    ‖∏ w ∈ E, (1+z w)‖ ≤ exp (budget C) ∧
    ‖(∏ w ∈ E, (1+z w)) - ∏ w ∈ E, starFactor L a χ w‖ ≤ exp (budget C) * η := by
  let d := star L (frequency a χ)
  let b := fun w => ‖z w‖ + ‖d w‖
  have he : ∑ w ∈ E, b w ≤ budget C := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
    unfold b d budget
    rw [sum_add_distrib]
    linarith only [total_l1 s.hn s.hc h hb,star_l1 s.hn χ hb,s.cell_cost,s.hc]
  have hz (w) (_ : w ∈ E) : ‖1+z w‖ ≤ exp (b w) :=
    (one_le_exp_norm _).trans (exp_le_exp.mpr (le_add_of_nonneg_right (norm_nonneg _)))
  have hd (w) (_ : w ∈ E) : ‖1+d w‖ ≤ exp (b w) :=
    (one_le_exp_norm _).trans (exp_le_exp.mpr (le_add_of_nonneg_left (norm_nonneg _)))
  have ha (w) : starFactor L a χ w = 1+d w := by simp [d,starFactor,star,diff,char_prod]
  refine ⟨(majorant hz).trans (exp_le_exp.mpr he),?_⟩
  simp only [ha]
  refine (prod_change E (fun w => 1+z w) (fun w => 1+d w) b
    (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) hz hd).trans ?_
  apply mul_le_mul (exp_le_exp.mpr he) _ (by positivity) (exp_pos _).le
  simp only [add_sub_add_left_eq_sub]
  exact (s.star_errors hL hE h).trans (by linarith [s.hp])

theorem compare_products (s : Scale n B C η) (hL : IsLatin L) (hE : E.card ≤ B)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) (h : Estimates L (frequency a χ) a r z C)
    (hl : ∀ w ∉ E, ((badStar L a w).card:ℝ) ≤ η/4*n) :
    ‖conj (χ (∑ w, a w)) * (r^n * ∏ w, (1+z w)) - term L a E χ‖ ≤ price C * η := by
  obtain ⟨hz,he⟩ := exceptional s hL hE hb h
  have hc := ordinary_packet s χ E hb
  have ht := (outside_packet s hL hb h hl).compare hc (small_sum s hL hE h) s.hs
  rw [term,mul_assoc (conj _),← mul_sub,norm_mul,Complex.norm_conj,χ.norm_apply,one_mul,
    ← prod_mul_prod_compl E (fun w => 1+z w),mul_left_comm (r^n)]
  refine (prod_two _ _ _ _).trans ?_
  have hp := (norm_nonneg _).trans he
  exact (add_le_add (mul_le_mul hz ht (norm_nonneg _) (exp_pos _).le)
    (mul_le_mul he hc.bound (norm_nonneg _) hp)).trans_eq (by unfold price; ring)

theorem replacement : Replace := by
  intro K hK δ hd
  have hc : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hh := price_pos hc
  let e := min 1 (δ/price K)
  have he : 0 < e := by unfold e; positivity
  have hb : price K * e ≤ δ :=
    (mul_comm _ _).le.trans ((le_div_iff₀ hh).mp (min_le_right _ _))
  refine ⟨e/4,by positivity,?_⟩
  intro J
  obtain ⟨N,hN,h⟩ := thresholds hc he (min_le_left _ _) J
  refine ⟨N,hN,?_⟩
  intro m hm S H hH hF b T hS ht hβ hl ψ R Z hx
  exact (compare_products (h _ hm) hS ht (by exact_mod_cast hβ) hx hl).trans hb

end Local

end

end PerfectCovers
