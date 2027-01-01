module

public import BlockLaws.Exposure.Gram

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {n D i j : ℕ} {p : Colour i → ℝ} {q : Colour j → ℝ}
    {A : Array3 n D} {L H : ℝ}

theorem price {x y t C R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 1 ≤ t)
    (hC : 6 ≤ C) (hR : 0 ≤ R) :
    x*t*(2*R) + y^2 * ((2*x^2+4*x+4)*R) ≤ C*(x+1)^2*t*(y+1)^2*R := by
  have ht' : 0 ≤ t := by linarith
  have hx' : x ≤ (x+1)^2 := by nlinarith
  have hy' : 1 ≤ (y+1)^2 := by nlinarith
  have hyy : y^2 ≤ (y+1)^2 := by nlinarith
  have hxx : 2*x^2+4*x+4 ≤ 4*(x+1)^2 := by nlinarith
  calc
    _ ≤ (x+1)^2*t*(2*R)*(y+1)^2 + (y+1)^2*(4*(x+1)^2*R)*t := by
      apply add_le_add
      · exact le_trans (by gcongr : x*t*(2*R) ≤ (x+1)^2*t*(2*R))
          (le_mul_of_one_le_right (by positivity) hy')
      · exact le_trans (by gcongr : y^2*((2*x^2+4*x+4)*R) ≤ (y+1)^2*(4*(x+1)^2*R))
          (le_mul_of_one_le_right (by positivity) ht)
    _ = 6*(x+1)^2*t*(y+1)^2*R := by ring
    _ ≤ _ := by gcongr

theorem exceptional_mass (hn : 0 < n) (hp : IsLaw p) (hq : IsLaw q)
    (hA : Bounded A L) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    avg (iid p) (fun X => mass (iid q) (fun Y => ¬ Good A p q H (allowance L) X Y)) ≤
      (n:ℝ) * 2^(D*i*j) * (2 * risk H) +
      ((D:ℝ)*i*j)^2 * ((2*(n:ℝ)^2 + 4*n + 4) * risk H) := by
  let S (X : Paint n i) (Y : Paint n j) :=
    ¬ ∀ z, ∑ u, |slice A p q X Y z u| ≤ 64*L*Real.sqrt n*H
  let G (X : Paint n i) (Y : Paint n j) :=
    ∃ u v, badEntry A p q H (allowance L) u v X Y
  have hH' : 0 ≤ H := by linarith
  have hs : 64*L*Real.sqrt n*H ≤ allowance L*Real.sqrt n*H :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (allowance_large hL) (Real.sqrt_nonneg _)) hH'
  have hb (X : Paint n i) :
      mass (iid q) (fun Y => ¬ Good A p q H (allowance L) X Y) ≤
        mass (iid q) (S X) + mass (iid q) (G X) := by
    apply mass_cover (iid_law (Fin n) hq)
    intro Y hy
    by_cases h : S X Y
    · exact Or.inl h
    · right
      have hh := not_not.mp h
      by_contra hg
      exact hy ⟨fun z => (hh z).trans hs,fun u v =>
        le_of_not_gt (fun he => hg ⟨u,v,he⟩)⟩
  apply (avg_mono (iid_law (Fin n) hp) hb).trans
  rw [avg_add]
  exact add_le_add (avg_le (iid_law (Fin n) hp) (slice_tail hn hp hq hA hL hH))
    (all_gram_tail hn hp hq hA hL hH)

/-- Uniform concentration in the independent model with an explicit constant. -/
theorem concentration_bound (hn : 0 < n) (hp : IsLaw p) (hq : IsLaw q)
    (hA : Bounded A L) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    avg (iid p) (fun X => mass (iid q) (fun Y => ¬ Good A p q H (allowance L) X Y)) ≤
    allowance L * ((n:ℝ)+1)^2 * 2^(D*i*j) * ((D:ℝ)*i*j+1)^2 * Real.exp (-(12*H^2)) := by
  have hc : 6 ≤ allowance L := by linarith [allowance_large hL]
  exact (exceptional_mass hn hp hq hA hL hH).trans
    (price (Nat.cast_nonneg n) (by positivity) (one_le_pow₀ (by norm_num)) hc (risk_pos H).le)

theorem concentration : Concentration := by
  intro L hL
  refine ⟨allowance L,by linarith [allowance_large hL],?_⟩
  intro n D i j A p q H hn hp hq hA hH
  exact concentration_bound hn hp hq hA hL hH

end
end BlockLaws.Exposure
