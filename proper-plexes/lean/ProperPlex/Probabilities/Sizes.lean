module

public import ProperPlex.Probabilities.Fits

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

variable {I J : Finset (Fin r)}

theorem small_partial_energy (h : s.Valid C n q A Γ) (hI : I ⊆ s.S) :
    energy A (∑ i ∈ I, s.θ i) ≤ (r : ℝ)^55 := by
  have hn : (I.card : ℝ) ≤ r := by
    exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin r)
  calc
    _ ≤ _ := energy_sum_le A I s.θ
    _ ≤ (r : ℝ) * ((I.card : ℝ) * (r : ℝ)^53) := by
      apply mul_le_mul hn _ (sum_nonneg fun _ _ => energy_nonneg _ _) (by positivity)
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun i hi => h.bounded i (hI hi)
    _ ≤ (r : ℝ) * (r * (r : ℝ)^53) := by gcongr
    _ = (r : ℝ)^55 := by ring

theorem small_difference (hs : Scale n r) (h : s.Valid C n q A Γ) (hI : I ⊆ s.S)
    (hJ : J ⊆ s.S) (hφ : energy A φ ≤ (r : ℝ)^53) :
    energy A (φ - ((∑ i ∈ I, s.θ i) - ∑ j ∈ J, s.θ j)) ≤ (r : ℝ)^56 := by
  have hφ' : energy A φ ≤ (r : ℝ)^55 := hφ.trans (by exact_mod_cast hs.le_pow (by decide : 53 ≤ 55))
  apply (energy_sub_le _ _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hφ'
    ((energy_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (small_partial_energy h hI) (small_partial_energy h hJ)) (by norm_num))))
    (by norm_num)).trans
  rw [show (2 : ℝ) * (r^55 + 2 * (r^55 + r^55)) = 10 * (r : ℝ)^55 by ring]
  exact_mod_cast hs.pow_step (by have := hs.large; omega : 10 ≤ r) (by decide : 55 < 56)

theorem small_lift (hs : Scale n r) (hc : C ≤ (r : ℝ)^2) {γ : V → ℝ}
    (hφ : energy A φ ≤ (r : ℝ)^56)
    (he : (n : ℝ) * (∑ v, turnDist (φ v - γ v) ^ 2) ≤ C * energy A φ) (v : V) :
    |center (φ v - γ v)| ≤ 1 / (r : ℝ)^10 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast hs.n_pos
  have hr : 0 < (r : ℝ) := by exact_mod_cast hs.r_pos
  have ha : (n : ℝ) * turnDist (φ v - γ v)^2 ≤ (r : ℝ)^58 := by
    apply (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun u => turnDist (φ u - γ u)^2)
        (fun _ _ => sq_nonneg _) (mem_univ v)) hn.le).trans
    apply he.trans
    rw [show (r : ℝ)^58 = (r : ℝ)^2 * r^56 by ring]
    exact mul_le_mul hc hφ (energy_nonneg _ _) (by positivity)
  change turnDist _ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,one_pow]
  apply (mul_le_mul_iff_right₀ hn).mp
  apply ha.trans
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  rw [show (r : ℝ)^58 * ((r : ℝ)^10)^2 = r^78 by ring]
  exact_mod_cast hs.pow_le (by decide : 78 ≤ 1000)

theorem partial_bound (h : s.Valid C n q A Γ) (hI : I ⊆ s.S)
    {e : E} (he : e ∈ active A s.X) :
    |(∑ i ∈ I, s.rows A i) e| ≤ (r : ℝ) * (1 / (r : ℝ)^8) := by
  rw [Finset.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  have hn : (I.card : ℝ) ≤ r := by
    exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin r)
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1 / (r : ℝ)^8))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => h.small i (hI hi) e he

theorem cell_bound (ht : triples A) {ξ : V → ℝ} (hξ : ∀ v, |ξ v| ≤ 1 / (r : ℝ)^10) (e : E) :
    |cellSum A ξ e| ≤ 3 * (1 / (r : ℝ)^10) := by
  apply (abs_sum_le_sum_abs _ (A e)).trans
  apply (sum_le_sum fun v (_ : v ∈ A e) => hξ v).trans
  simp [ht e]

theorem budget (hs : Scale n r) :
    (r : ℝ) * (1/(r : ℝ)^8) + r * (1/(r : ℝ)^8) + 3 * (1/(r : ℝ)^10) ≤ 1/(r : ℝ)^6 ∧
    1/(r : ℝ)^6 < 1 / 2 := by
  have hr : (10 : ℝ) ≤ r := by exact_mod_cast (show 10 ≤ r by have := hs.large; omega)
  have hr' : 0 < (r : ℝ) := by linarith
  have h₃ : (1 : ℝ) ≤ (r : ℝ)^3 := one_le_pow₀ (by linarith)
  constructor
  · field_simp
    linarith only [h₃, mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (r : ℝ)^3)]
  · field_simp
    exact_mod_cast (show 2 < r^6 by
      have := hs.large
      have := hs.le_pow (by decide : 1 ≤ 6)
      rw [pow_one] at this
      omega)

end

end ProperPlex.Probabilities
