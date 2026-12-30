module

public import NearTransversals.BinomialMode
public import NearTransversals.ResidualBounds

@[expose] public section

/-! Recovering any prescribed number of free positions by a finite sum. -/

namespace NearTransversals

open Contour Finset Prox MeasureTheory

noncomputable section

variable {n : ℕ} {P : Point n → ℂ}

theorem pairing_sum {ι : Type*} (s : Finset ι) (G : ι → Point n → ℂ) (a : ι → ℂ)
    (hG : ∀ i ∈ s, Contour.Poly (G i)) (hp : Contour.Poly P) :
    pairing (fun x => ∑ i ∈ s, a i * G i x) P =
      ∑ i ∈ s, a i * pairing (G i) P := by
  let d := (Real.pi : ℂ)^Fintype.card (Coord n) * (n.factorial:ℂ)^3
  have he : original (fun x => ∑ i ∈ s, a i * G i x) P =
      fun x => ∑ i ∈ s, a i * original (G i) P x := by
    funext x
    simp only [original, sum_mul, mul_assoc]
  change (∫ x, original (fun x => ∑ i ∈ s, a i * G i x) P x) / d =
    ∑ i ∈ s, a i * ((∫ x, original (G i) P x) / d)
  rw [he, integral_finsetSum s (f := fun i x => a i * original (G i) P x)
    (fun i hi => (original_integrable (hG i hi) hp).const_mul _), sum_div]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul, mul_div_assoc]

theorem pairing_scale (G P : Point n → ℂ) (c : ℂ) :
    pairing (fun x => c * G x) P = c * pairing G P := by
  simp only [pairing, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem marked_expansion (w : Array3 n) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ = 1)
    (x : Point n) :
    (1+(r:ℂ))^n * marked w (z*r) x^n =
      ∑ i ∈ range (n+1), (z^i * (binWeight n r i : ℂ)) * partialForm w (n-i) x := by
  have h0 : 1 + (r:ℂ) ≠ 0 := by exact_mod_cast (show 1+r ≠ 0 by positivity)
  rw [← mul_pow, marked, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, mul_div_cancel₀ _ h0, add_comm, add_pow]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [partialForm, Nat.sub_sub_self hi', binWeight, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, mul_pow, mul_pow]
  ring

theorem marked_pairing_sum (w : Array3 n) (hp : Contour.Poly P) (z : ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ = 1) :
    ∑ i ∈ range (n+1), z^i *
      ((binWeight n r i : ℂ) * pairing (partialForm w (n-i)) P) =
      (1+(r:ℂ))^n * pairing (fun x => marked w (z*r) x^n) P := by
  rw [← pairing_scale, show (fun x => (1+(r:ℂ))^n * marked w (z*r) x^n) =
    (fun x => ∑ i ∈ range (n+1), (z^i * (binWeight n r i : ℂ)) * partialForm w (n-i) x)
    from funext (marked_expansion w z hr hz)]
  rw [pairing_sum _ _ _ (fun _ _ => partialForm_poly _ _) hp]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem partial_pairing_bound (w : Array3 n) (hp : Contour.Poly P) {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ ζ : ℂ, ‖pairing (fun z => marked w ζ z ^ n) P‖ ≤ M)
    {k : ℕ} (hk : k < n) :
    ‖pairing (partialForm w k) P‖ ≤ (n+1:ℝ)*M := by
  have hj : 0 < n-k := Nat.sub_pos_of_lt hk
  let a := fun i => pairing (partialForm w (n-i)) P
  have he : a (n-k) = pairing (partialForm w k) P := by
    unfold a
    rw [Nat.sub_sub_self hk.le]
  rw [← he]
  apply marker_bound a hj (Nat.sub_le n k) hm
  intro z hz
  have hr := markerRadius_pos n hj
  unfold a
  rw [marked_pairing_sum w hp z hr.le hz, norm_mul, norm_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hu _) (by positivity)

theorem Cover.partial_pairing {w : Array3 n} {A : Finset (Point n)} {α ε ρ η : ℝ}
    (h : Cover w ε A) (hn : 0 < n) (hw : Polystochastic w)
    (ha : 0 ≤ α) (ha' : α ≤ 1/100) (he' : ε ≤ α/10^8)
    (g : Gaps ε ρ η) (hr : ready ρ η n) {k : ℕ} (hk : k < n) :
    ‖pairing (partialForm w k) (residual α A)‖ ≤
      (n+1:ℝ) * (capCost n * extraCost ρ η * (1-ε/4)^n) := by
  have hc := capCost_pos n
  have hd := g.cost
  have hb : 0 < 1-ε/4 := by linarith [g.le]
  exact partial_pairing_bound w (residual_poly _ _) (by positivity)
    (h.marked_pairing hn hw ha ha' he' g hr) hk

end

end NearTransversals
