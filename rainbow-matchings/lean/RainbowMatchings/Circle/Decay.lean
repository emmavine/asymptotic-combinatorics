module

public import RainbowMatchings.Circle.Amplify
public import RainbowMatchings.Circle.Parameters

@[expose] public section

/-! Uniform bounds on the deformed polynomial, at every exponential rate. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model

namespace Circle

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

open ArrayPermanents.Radial

def damp (s : Fin n) (χ : Coloring n) (z : ℂ) (r : ℝ) (v : PairVec n) :=
  fourth s χ z v / (r:ℂ)

def smallPower (s : Fin n) (χ : Coloring n) (m : ℕ) (z : ℂ) (r : ℝ) (v : PairVec n) :=
  mainPower s χ m z v / (r:ℂ)^m

theorem damping {r : ℝ} (hr : 1 < r) (hn : 2 ≤ n) (h : Factorization s χ)
    {z : ℂ} (hz : ‖z‖ ≤ 5/4) :
    Localization.Transport (quadraticMap χ) 224 4 (damp s χ z r) := by
  intro x y R u hx hy hu hv
  rw [damp,damp,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < r)]
  exact (div_le_self (norm_nonneg _) hr.le).trans
    (Model.transport hn h z (by linarith) x y R u hx hy hu hv)

theorem factors {r δ : ℝ} (hr : 1 < r) (hn : 2 ≤ n)
    (hc : 1+12 / Real.sqrt n ≤ r*(1-δ)^4) (h : Factorization s χ)
    {m : ℕ} (hm : n = 2*m) {z : ℂ} (hz : ‖z‖ ≤ 5/4) :
    Localization.Factors (quadraticMap χ) 4 (2*n) δ 224 1
      (amplified (smallPower s χ m z r)) (amplified ArrayPermanents.Multi.test)
      (fun _ : Fin m => 4) (fun _ => damp s χ z r) where
  deg_pos _ := by decide
  deg_le _ := le_rfl
  sum_deg := by simp; omega
  prod v := by
    rw [prod_const,card_univ,Fintype.card_fin,damp,div_pow,← power_eq hm]
    unfold amplified smallPower
    ring
  move _ := damping hr hn h hz
  cap v := by
    refine ⟨1,zero_le_one,le_rfl,?_,by simpa only [one_mul] using test_bound (Fin.pos s) v⟩
    intro i
    rw [one_pow,one_mul,damp,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < r),div_le_iff₀ (by linarith),mul_pow]
    refine (bound hn h hz v).trans ?_
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ‖v‖^4)).trans (le_of_eq (by ring))

def value (s : Fin n) (χ : Coloring n) (m : ℕ) (z : ℂ) :=
  ArrayPermanents.Multi.pair (mainPower s χ m z) ArrayPermanents.Multi.test

theorem on_circle {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m → ∀ (s : Fin n) (χ : Coloring n),
      Factorization s χ → ∀ z : ℂ, ‖z‖ ≤ 5/4 → ‖value s χ m z‖ ≤ r^m := by
  obtain ⟨δ,hδ,hd,N,hN⟩ := choose hr
  obtain ⟨M,hM⟩ := Localization.localization hδ hd (by decide : 1 ≤ 4)
    (by norm_num : (1:ℝ) ≤ 224)
  refine ⟨N+M+2, ?_⟩
  intro n hn m hm s χ h z hz
  have hp : Contour.Poly (smallPower s χ m z r) := (main_poly s χ m z).div_const _
  have hb : ‖ArrayPermanents.Multi.pair (smallPower s χ m z r) ArrayPermanents.Multi.test‖ ≤
      1 * (1-δ/4)^(2*n) := by
    apply (pair_le (by decide : 0 < 2) _ _).trans
    apply hM _ (by omega) (factors hr (by omega) (hN n (by omega)) h hm hz)
      (control_valid h) zero_le_one _ (amplified_poly hp)
      (amplified_poly ArrayPermanents.Multi.test_poly)
    simp only [Twin,Fintype.card_prod,Fintype.card_fin]
    omega
  have hs : 1 * (1-δ/4)^(2*n) ≤ 1 := by
    rw [one_mul]
    exact pow_le_one₀ (by linarith) (by linarith)
  have he : smallPower s χ m z r = fun v => ((r:ℂ)^m)⁻¹ * mainPower s χ m z v := by
    funext v
    rw [smallPower,div_eq_inv_mul]
  have hr' : 0 < r := by linarith
  rw [he,ArrayPermanents.Multi.pair_scale,norm_mul,norm_inv,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr'] at hb
  exact (inv_mul_le_iff₀ (by positivity : 0 < r^m)).mp (hb.trans hs) |>.trans (by rw [mul_one])

end Circle

end

end RainbowMatchings
