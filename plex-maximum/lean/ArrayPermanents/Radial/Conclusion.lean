module

public import ArrayPermanents.Radial.Ratio

@[expose] public section

/-! Uniform inverse-power error bound in the localization step. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Caps
open NearTransversals.OneBlock (normalize_vector)

namespace Radial

variable {d n : ℕ} {u v z : Bundle d n} {w : Weights d n} {A : Finset (Bundle d n)}
  {α ε δ : ℝ}

open Filter

theorem estimate (hd : 3 ≤ d) (g : Width α ε) (hl : Loss d α ε δ) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ w : Weights d n, Polystochastic w →
      ∀ A, Cover w ε A → ∀ k ≤ n,
      ‖pair (power w k) (Multi.residual ⌊α*n⌋₊ A)‖ ≤ cost d n * (1-δ/4)^(d*n) := by
  obtain ⟨M,hM⟩ := Localization.localization hl.pos hl.le (show 1 ≤ d by omega)
    (price_one (by omega : 0 < d))
  refine ⟨M+1,?_⟩
  intro n hn w hw A ha k hk
  have hn' : 0 < n := by omega
  have hm : M ≤ d*n := by
    exact (by omega : M ≤ n).trans (Nat.le_mul_of_pos_left _ (by omega))
  apply (pair_le (by omega) _ _).trans
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2, by omega⟩
  apply hM _ hm (good ha hw hn' (by omega) g hl hk)
    (Direct.control hw hn' (by omega)) (cost_pos (by omega) n).le _
    (amplified_poly (power_poly _ _)) (amplified_poly (residual_poly _ _))
  simp only [Coord,Fintype.card_prod,Fintype.card_fin]
  omega

theorem cost_bound (d : ℕ) (hn : 0 < n) :
    cost d n ≤ ((d:ℝ)+2)*2^d * (n:ℝ)^(d+1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (((d:ℝ)+2)*n) * (2*(n:ℝ))^d := by
      unfold cost
      gcongr <;> nlinarith
    _ = _ := by rw [pow_succ,mul_pow]; ring

theorem localization (hd : 3 ≤ d) (g : Width α ε) (q : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ n ≥ M, ∀ w : Weights d n, Polystochastic w →
      ∀ A, Cover w ε A → ∀ k ≤ n,
      ‖pair (power w k) (Multi.residual ⌊α*n⌋₊ A)‖ ≤ 1 / (n:ℝ)^q := by
  obtain ⟨δ,hl⟩ := choose_loss (show 0 < d by omega) g
  obtain ⟨M,hM⟩ := estimate hd g hl
  have hp : 0 ≤ 1-δ/4 := by linarith [hl.le]
  have hs : 1-δ/4 < 1 := by linarith [hl.pos]
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one (d+1+q) hp hs
  have hu := ht.const_mul (((d:ℝ)+2)*2^d)
  rw [mul_zero] at hu
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hu.eventually (gt_mem_nhds one_pos))
  refine ⟨M+N+1,by omega,?_⟩
  intro n hn w hw A ha k hk
  have hn' : 0 < n := by omega
  apply (hM n (by omega) w hw A ha k hk).trans
  have hh := pow_le_pow_of_le_one hp hs.le (Nat.le_mul_of_pos_left n (by omega : 0 < d))
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (cost_bound d hn') hh
    (by positivity) (by positivity)) (by positivity)).trans ?_
  have he := (hN n (by omega)).le
  rw [pow_add] at he
  convert he using 1
  ring

end Radial

end

end ArrayPermanents
