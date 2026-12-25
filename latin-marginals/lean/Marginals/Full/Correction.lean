module

public import Marginals.Full.Steps

@[expose] public section

/-! # Lemma 3.3: exact correction of row and column sums along paths of length three -/

namespace Marginals.Full
open Finset

section
variable {n : ℕ}

/-- Number of paths of length three from the row `x` to the column `y`. -/
def paths3 (d : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ := ∑ u, ∑ v, d x u * d v u * d v y

/-- The correction: the demand `G x y` is spread on the paths `x, u, v, y` with signs `+, -, +`. -/
def corrF (d G : Fin n → Fin n → ℝ) (x u : Fin n) : ℝ :=
  d x u * (∑ v, ∑ y, G x y * d v u * d v y - ∑ v, ∑ y, G v y * d v u * d x y + ∑ v, ∑ y, G v u * d v y * d x y)

theorem corrF_row (d G : Fin n → Fin n → ℝ) (x : Fin n) :
    ∑ u, corrF d G x u = ∑ y, G x y * paths3 d x y := by
  have e1 : ∑ u, d x u * ∑ v, ∑ y, G x y * d v u * d v y = ∑ y, G x y * paths3 d x y := by
    simp only [paths3, mul_sum]
    rw [(sum_congr rfl fun u _ => sum_comm).trans sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have e2 : ∑ u, d x u * ∑ v, ∑ y, G v y * d v u * d x y = ∑ u, d x u * ∑ v, ∑ y, G v u * d v y * d x y := by
    simp only [mul_sum]
    rw [(sum_congr rfl fun u _ => sum_comm).trans sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  simp only [corrF, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [e1, e2]; ring

theorem corrF_col (d G : Fin n → Fin n → ℝ) (u : Fin n) :
    ∑ x, corrF d G x u = ∑ x, G x u * paths3 d x u := by
  have e1 : ∑ x, d x u * ∑ v, ∑ y, G v u * d v y * d x y = ∑ x, G x u * paths3 d x u := by
    simp only [paths3, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, d x u * ∑ v, ∑ y, G v y * d v u * d x y = ∑ x, d x u * ∑ v, ∑ y, G x y * d v u * d v y := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [corrF, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [e1, e2]; ring

theorem corrF_abs {d G : Fin n → Fin n → ℝ} (h0 : ∀ x u, 0 ≤ d x u) (h1 : ∀ x u, d x u ≤ 1) {g : ℝ}
    (hG : ∀ x y, |G x y| ≤ g) (x u : Fin n) : |corrF d G x u| ≤ 3 * (n ^ 2 * g) := by
  have key : ∀ F : Fin n → Fin n → ℝ, (∀ v y, |F v y| ≤ g) → |∑ v, ∑ y, F v y| ≤ n ^ 2 * g := by
    intro F hF
    calc |∑ v, ∑ y, F v y| ≤ ∑ v, ∑ y, |F v y| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _v : Fin n, ∑ _y : Fin n, g := sum_le_sum fun v _ => sum_le_sum fun y _ => hF v y
      _ = n ^ 2 * g := by simp; ring
  have term : ∀ a b c e e' : Fin n, ∀ w z, |G w z * d a b * d c e| ≤ g := by
    intro a b c e _ w z
    rw [abs_mul, abs_mul, abs_of_nonneg (h0 a b), abs_of_nonneg (h0 c e)]
    calc |G w z| * d a b * d c e ≤ |G w z| * 1 * 1 := by gcongr <;> first | exact h0 _ _ | exact h1 _ _
      _ ≤ g := by simpa using hG w z
  have k1 := key (fun v y => G x y * d v u * d v y) fun v y => term v u v y y x y
  have k2 := key (fun v y => G v y * d v u * d x y) fun v y => term v u x y y v y
  have k3 := key (fun v y => G v u * d v y * d x y) fun v y => term v y x y y v u
  rw [corrF, abs_mul, abs_of_nonneg (h0 x u)]
  calc _ ≤ 1 * |_| := mul_le_mul_of_nonneg_right (h1 x u) (abs_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      refine (abs_add_le _ _).trans ?_
      have := abs_sub (∑ v, ∑ y, G x y * d v u * d v y) (∑ v, ∑ y, G v y * d v u * d x y)
      linarith

end

theorem correction : Correction := by
  intro n D _ α δ t hα hδ hrow hcol b b' hb hbt hbt'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ _ => 0, fun x => x.elim0, fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ t := (abs_nonneg _).trans (hbt ⟨0, hn⟩)
  let d : Fin n → Fin n → ℝ := fun x u => if D x u then 1 else 0
  have d0 : ∀ x u, 0 ≤ d x u := fun x u => by simp only [d]; split_ifs <;> norm_num
  have d1 : ∀ x u, d x u ≤ 1 := fun x u => by simp only [d]; split_ifs <;> norm_num
  -- many paths
  have hN : ∀ x y, δ * α * n ^ 2 ≤ paths3 d x y := by
    intro x y
    have h1 : ∀ v, ∑ u, d x u * d v u = ((univ.filter fun u => D x u ∧ D v u).card : ℝ) := by
      intro v
      rw [card_filter]; push_cast
      exact sum_congr rfl fun u _ => by by_cases h : D x u <;> by_cases h' : D v u <;> simp [d, h, h']
    have h2 : ∑ v, d v y = ((univ.filter fun v => D v y).card : ℝ) := by
      rw [card_filter]; push_cast; rfl
    calc δ * α * n ^ 2 = (α * n) * (δ * n) := by ring
      _ ≤ (α * n) * ∑ v, d v y := by rw [h2]; gcongr; exact hcol y
      _ = ∑ v, (α * n) * d v y := mul_sum _ _ _
      _ ≤ ∑ v, (∑ u, d x u * d v u) * d v y :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by rw [h1]; exact hrow x v) (d0 v y)
      _ = paths3 d x y := by simp only [paths3, sum_mul]; exact sum_comm
  have hN0 : 0 < δ * α * n ^ 2 := by positivity
  -- the demand
  let T : Fin n → Fin n → ℝ := fun x y => b x / n + b' y / n - (∑ z, b z) / n ^ 2
  have hT : ∀ x y, |T x y| ≤ 3 * t / n := by
    intro x y
    have h1 : |∑ z, b z| ≤ n * t := by
      calc _ ≤ ∑ z, |b z| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z : Fin n, t := sum_le_sum fun z _ => hbt z
        _ = n * t := by simp
    have a1 : |b x / n| ≤ t / n := by rw [abs_div, abs_of_pos hn']; gcongr; exact hbt x
    have a2 : |b' y / n| ≤ t / n := by rw [abs_div, abs_of_pos hn']; gcongr; exact hbt' y
    have a3 : |(∑ z, b z) / (n : ℝ) ^ 2| ≤ t / n := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n ^ 2), div_le_div_iff₀ (by positivity) hn']
      calc _ ≤ n * t * n := by gcongr
        _ = _ := by ring
    have a4 := abs_sub (b x / n + b' y / n) ((∑ z, b z) / (n : ℝ) ^ 2)
    have a5 := abs_add_le (b x / n) (b' y / n)
    have : 3 * t / n = t / n + t / n + t / n := by ring
    simp only [T]; linarith
  let G : Fin n → Fin n → ℝ := fun x y => T x y / paths3 d x y
  have hGN : ∀ x y, G x y * paths3 d x y = T x y := fun x y =>
    div_mul_cancel₀ _ (hN0.trans_le (hN x y)).ne'
  have hG : ∀ x y, |G x y| ≤ 3 * t / n / (δ * α * n ^ 2) := by
    intro x y
    have := hN0.trans_le (hN x y)
    simp only [G]
    rw [abs_div, abs_of_pos this]
    exact div_le_div₀ (by positivity) (hT x y) hN0 (hN x y)
  refine ⟨corrF d G, fun x u h => by simp [corrF, d, h], fun x => ?_, fun u => ?_, fun x u => ?_⟩
  · rw [corrF_row]
    simp only [hGN, T, sum_sub_distrib, sum_add_distrib, ← sum_div, ← hb]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  · rw [corrF_col]
    simp only [hGN, T, sum_sub_distrib, sum_add_distrib, ← sum_div]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  · refine (corrF_abs d0 d1 hG x u).trans (le_of_eq ?_)
    field_simp; ring

end Marginals.Full
