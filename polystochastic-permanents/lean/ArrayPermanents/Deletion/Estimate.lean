module

public import ArrayPermanents.Deletion.Erase

@[expose] public section

/-! Cost of the transfer and a uniform bound at full size. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Deletion

variable {d n m : ℕ} {w : Weights d n}

theorem compare (hm : 0 < m) (hn : n = m+2) (hw : Polystochastic w)
    {x y : Cell d n} (hxy : x ≠ y) (f : Choice d m n)
    (hf : ∀ i t, t ≠ x i → t ≠ y i → ∃ b, f i b = t) :
    (∑ S ∈ marked x y, ∏ a ∈ S, w a) ≤
      w x * w y * (((n:ℝ)/m)^m)^(d-1) * permanent (transfer f w) m := by
  have hn' : 0 < n := by omega
  have h₀ := hw.nonneg x
  have h₁ := hw.nonneg y
  have hp := law hm hn' hw f
  rw [permanent,mul_sum]
  apply sum_le_sum_of_injOn (shrink f x y)
  · intro S hS T hT he
    have hu := congrArg (image (extend f)) he
    rw [image_shrink f hf hS, image_shrink f hf hT] at hu
    exact (restore hxy hS).symm.trans
      ((congrArg (fun U => insert x (insert y U)) hu).trans (restore hxy hT))
  · intro t ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    exact reduced hn hxy f hf hS
  · intro S hS
    have hre : S = insert x (insert y (rest x y S)) := (restore hxy hS).symm
    have hcard := (mem_powersetCard.mp (mem_filter.mp (reduced hn hxy f hf hS)).1).2
    have he : (∏ a ∈ S, w a) = w x * w y * ∏ b ∈ shrink f x y S, w (extend f b) := by
      conv_lhs => rw [hre]
      rw [prod_insert (by simp [rest,hxy]),prod_insert (by simp [rest]),
        ← mul_assoc,← image_shrink f hf hS,prod_image (extend_inj f).injOn]
    have cp : (((n:ℝ)/m)^m)^(d-1) =
        ∏ _b ∈ shrink f x y S, ((n:ℝ)/m)^(d-1) := by
      rw [prod_const,hcard,← pow_mul,← pow_mul,Nat.mul_comm]
    rw [he, mul_assoc (w x * w y),cp, ← prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg h₀ h₁)
    exact prod_le_prod₀ (fun _ _ => hw.nonneg _) (fun i _ => dominates hm hn' hw f i)
  · intro t _ _
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ => hp.nonneg i)

theorem power_est (hm : 0 < m) (hn : n = m+2) :
    ((n:ℝ)/m)^m ≤ Real.exp 2 := by
  have he : (n:ℝ)/m = 2/(m:ℝ) + 1 := by rw [hn]; push_cast; field_simp; ring
  calc
    _ ≤ Real.exp (2/(m:ℝ))^m := pow_le_pow_left₀ (by positivity)
      (he.le.trans (Real.add_one_le_exp _)) m
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp

theorem mult_bounds (w : Weights d n) :
    0 < multiplier w ∧ multiplier w ≤ 1 := by
  have hp : 0 ≤ density w := by unfold density; positivity
  unfold multiplier
  split
  · exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  · simp

theorem rough (hs : StationaryFormula d) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
      permanent w n ≤ 3 * scale d n := by
  obtain ⟨C,-,h⟩ := hs
  obtain ⟨N,hN,h⟩ := h 1 one_pos
  refine ⟨N,hN,?_⟩
  intro n hn w hw
  obtain ⟨A,hA,hv⟩ := h n hn w hw
  have hn' : 0 < n := hN.trans hn
  have hp : 0 < scale d n := by unfold scale; have := Nat.factorial_pos n; positivity
  have ha : ‖∑ u ∈ A, weight w u‖ ≤ 2*(n:ℝ) := calc
    _ ≤ ∑ u ∈ A, ‖weight w u‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ A, (1:ℝ) := sum_le_sum hA.mass
    _ ≤ _ := by simpa using (show (A.card:ℝ) ≤ 2*(n:ℝ) by exact_mod_cast hA.card)
  have he : ‖(multiplier w:ℂ) * (∑ u ∈ A, weight w u) / (n:ℂ)‖ ≤ 2 := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mult_bounds w).1,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mult_bounds w).2).trans ha
  have ht := norm_le_norm_sub_add (value w:ℂ) ((multiplier w:ℂ) * (∑ u ∈ A, weight w u) / (n:ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  apply (div_le_iff₀ hp).mp
  change value w ≤ 3
  linarith [le_abs_self (value w)]

end Deletion

end

end ArrayPermanents
