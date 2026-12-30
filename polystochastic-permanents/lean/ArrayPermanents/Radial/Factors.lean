module

public import ArrayPermanents.Radial.Normalize

@[expose] public section

/-! Factoring the amplified polynomial at total degree dn. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Caps
open NearTransversals.OneBlock (normalize_vector)

namespace Radial

variable {d n : ℕ} {u v z : Bundle d n} {w : Weights d n} {A : Finset (Bundle d n)}
  {α ε δ : ℝ}

def amplify (G : Point d n → ℂ) (z : Point d n) := (cst d:ℂ) * G z

def amplified (P : Point d n → ℂ) (z : Point d n) := (cst d:ℂ)^n * P z

def price (d : ℕ) := cst d * d

theorem price_one (hd : 0 < d) : 1 ≤ price d :=
  one_le_mul_of_one_le_of_one_le (cst_one hd) (by exact_mod_cast hd)

theorem transport {β : Type*} [Fintype β]
    {Q : Space (Coord d n) →L[ℝ] Space (Coord d n) →L[ℝ] Space β}
    {G : Point d n → ℂ} (hd : 0 < d)
    (h : Localization.Transport Q d d G) :
    Localization.Transport Q (price d) d (amplify G) := by
  intro x y R u hx hy hu hw
  rw [amplify,amplify,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (cst_pos hd),price,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact h x y R u hx hy hu hw) (cst_pos hd).le

theorem cap (ha : Cover w ε A) (hw : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (g : Width α ε) (hl : Loss d α ε δ) (y : Space (Coord d n)) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b^d*‖amplify (main w) (readVec y)‖ ≤ ((1-δ)*‖y‖)^d ∧
      b^d*‖amplify free (readVec y)‖ ≤ ((1-δ)*‖y‖)^d ∧
      ‖amplified (Multi.residual ⌊α*n⌋₊ A) (readVec y)‖ ≤ cost d n * (b*‖y‖)^(d*n) := by
  obtain ⟨r,z,hz,he,hv⟩ := normalize (by omega) hn y
  obtain ⟨b,hb,hb',h₁,h₂,h₃⟩ := damping ha hw hn hd g hl hz
  have hp := cst_pos (show 0 < d by omega)
  have ht := sub_nonneg.mpr hl.le
  have hc := cost_pos (show 0 < d by omega) n
  have bound (z : ℂ) (hx : b^d*‖z‖ ≤ (1-δ)^d) :
      b^d * ‖(cst d:ℂ)*((∏ i, r i)*z)‖ ≤ ((1-δ)*‖y‖)^d := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_mul,mul_pow]
    convert mul_le_mul hx hv (by positivity) (by positivity) using 1
    ring
  refine ⟨b,hb,hb',?_,?_,?_⟩
  · rw [amplify,he,main_stretch]
    exact bound _ h₁
  · rw [amplify,he,free_stretch]
    exact bound _ h₂
  · rw [amplified,he,residual_stretch,norm_mul,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hp,norm_pow,mul_pow]
    have hq := mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) hv n)
      (by positivity) (by positivity)
    rw [← pow_mul,mul_pow] at hq
    convert hq using 1 <;> ring

def factors (w : Weights d n) (k : ℕ) :
    Fin k ⊕ Fin (n-k) → Point d n → ℂ :=
  Sum.elim (fun _ => amplify (main w)) (fun _ => amplify free)

theorem product (w : Weights d n) (k : ℕ) (hk : k ≤ n) (z : Point d n) :
    amplified (power w k) z = ∏ i, factors w k i z := by
  simp only [Fintype.prod_sum_type,factors,Sum.elim_inl,Sum.elim_inr,prod_const,
    card_univ,Fintype.card_fin,amplified,amplify,mul_pow,power]
  rw [mul_mul_mul_comm ((cst d:ℂ)^k),← pow_add,Nat.add_sub_of_le hk]

theorem good {r : ℕ} {w : Weights (r+2) n} {A : Finset (Bundle (r+2) n)}
    (ha : Cover w ε A) (hw : Polystochastic w) (hn : 0 < n) (hr : 0 < r)
    (g : Width α ε) (hl : Loss (r+2) α ε δ) {k : ℕ} (hk : k ≤ n) :
    Localization.Factors (Direct.controller w) (r+2) ((r+2)*n) δ (price (r+2)) (cost (r+2) n)
      (amplified (power w k)) (amplified (Multi.residual ⌊α*n⌋₊ A))
      (fun _ => r+2) (factors w k) where
  deg_pos i := by omega
  deg_le i := le_rfl
  sum_deg := by simp [Nat.add_sub_of_le hk,mul_comm]
  prod := product w k hk
  move i := by
    cases i
    · exact transport (by omega) (Direct.main_move hw hn hr)
    · exact transport (by omega) (Direct.free_move hw hn hr)
  cap y := by
    obtain ⟨b,hb,hb',h₁,h₂,h₃⟩ := cap ha hw hn (by omega) g hl y
    refine ⟨b,hb,hb',?_,h₃⟩
    intro i
    cases i
    · exact h₁
    · exact h₂

end Radial

end

end ArrayPermanents
