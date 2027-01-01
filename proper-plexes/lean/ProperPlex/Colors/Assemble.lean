module

public import ProperPlex.Colors.Budget

/-! # The distinguished colour absorbs the deficit -/

@[expose] public section

noncomputable section

namespace ProperPlex.Colors

open Finset Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}
    {A : E → Finset V} {n r ρ : ℕ} {α η : ℝ} {k : Fin m → ℕ} {b : Fin m}
    {D G : Finset E} {f : Fin m → E → ℝ} {ok : ℕ → Prop}

/-- Retain all ordinary colours and replace the distinguished one by the complement. -/
def mix (b : Fin m) (f : Fin m → E → ℝ) (e : E) (i : Fin m) : ℝ :=
  if i = b then 1 - ∑ j ∈ univ.erase b, f j e else f i e

theorem mix_ne {i : Fin m} (hi : i ≠ b) (f : Fin m → E → ℝ) (e : E) :
    mix b f e i = f i e := if_neg hi

theorem mix_b (b : Fin m) (f : Fin m → E → ℝ) (e : E) :
    mix b f e b = 1 - ∑ i ∈ univ.erase b, f i e := if_pos rfl

theorem total (b : Fin m) (f : Fin m → E → ℝ) (e : E) :
    ∑ i, mix b f e i = 1 := by
  rw [← add_sum_erase _ _ (mem_univ b), mix_b,
    sum_congr rfl (fun i hi => mix_ne (mem_erase.mp hi).1 f e), sub_add_cancel]

theorem stars (hreg : regular A ρ) (hs : ∑ i, k i = ρ)
    (hf : ∀ i, Single A n r ρ (k i) D G (f i)) (b i : Fin m) (v : V) :
    starSum A (fun e => mix b f e i) v = (k i : ℝ) := by
  by_cases hi : i = b
  · subst i
    simp only [starSum, mix_b, sum_sub_distrib, sum_const, hreg v, nsmul_eq_mul, mul_one]
    rw [sum_comm]
    have h : (∑ i ∈ univ.erase b, ∑ e ∈ star A v, f i e) =
        ∑ i ∈ univ.erase b, (k i : ℝ) := sum_congr rfl fun i _ => (hf i).stars v
    rw [h, ← hs, Nat.cast_sum, ← add_sum_erase _ _ (mem_univ b), add_sub_cancel_right]
  · simpa only [mix_ne hi] using (hf i).stars v

theorem lower (ha : 0 < α) (hk : PartSizes α ρ ok k) (hρ : 0 < ρ)
    (hb : (1 / 3 + α) * ρ ≤ (k b : ℝ)) (hu : Budget α m r η)
    (hf : ∀ i, Single A n r ρ (k i) D G (f i)) (e : E) (he : e ∈ D) (i : Fin m) :
    α / 4 ≤ mix b f e i := by
  by_cases hi : i = b
  · subst i
    rw [mix_b]
    have hbig := (le_div_iff₀ (by positivity : 0 < (ρ : ℝ))).mpr hb
    have hsum := shares_sum hk hρ
    rw [← add_sum_erase _ _ (mem_univ b)] at hsum
    have hrest : (∑ j ∈ univ.erase b, f j e) ≤
        ∑ j ∈ univ.erase b, (3 * ((k j : ℝ) / ρ) / 2 + 100 / (r : ℝ) ^ 3) :=
      sum_le_sum fun j _ => ((hf j).bounds e he).2
    rw [sum_add_distrib, ← sum_div, ← mul_sum] at hrest
    linarith only [ha, hbig, hsum, hrest, error_sum b r, hu.many]
  · rw [mix_ne hi]
    linarith only [share_ge hk hρ i, hu.single, ((hf i).bounds e he).1]

theorem nonneg (ha : 0 < α) (hk : PartSizes α ρ ok k) (hρ : 0 < ρ)
    (hb : (1 / 3 + α) * ρ ≤ (k b : ℝ)) (hu : Budget α m r η)
    (hf : ∀ i, Single A n r ρ (k i) D G (f i)) (e : E) (i : Fin m) :
    0 ≤ mix b f e i := by
  by_cases he : e ∈ D
  · exact le_trans (by positivity) (lower ha hk hρ hb hu hf e he i)
  · have hz (j) : f j e = 0 := (hf j).zero e he
    by_cases hi : i = b <;> simp [mix, hi, hz]

theorem typical (hk : PartSizes α ρ ok k) (hρ : 0 < ρ)
    (hf : ∀ i, Single A n r ρ (k i) D G (f i)) (b : Fin m) (e : E) (he : e ∈ G)
    (i : Fin m) : |mix b f e i - (k i : ℝ) / ρ| ≤ 100 * m / (r : ℝ) ^ 3 := by
  by_cases hi : i = b
  · subst i
    have hsum := shares_sum hk hρ
    rw [← add_sum_erase _ _ (mem_univ b)] at hsum
    have h : mix b f e b - (k b : ℝ) / ρ =
        -(∑ j ∈ univ.erase b, (f j e - (k j : ℝ) / ρ)) := by
      rw [mix_b, sum_sub_distrib]
      linarith only [hsum]
    rw [h, abs_neg]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun j _ => (hf j).typical e he).trans (error_sum b r))
  · rw [mix_ne hi]
    exact ((hf i).typical e he).trans (one_error b r)

theorem assemble (ha : 0 < α) (hk : PartSizes α ρ ok k) (hρ : 0 < ρ) (hreg : regular A ρ)
    (hb : (1 / 3 + α) * ρ ≤ (k b : ℝ)) (hu : Budget α m r η)
    (hf : ∀ i, Single A n r ρ (k i) D G (f i)) : Law A n r ρ α k b D G (mix b f) where
  big := hb
  nonneg := nonneg ha hk hρ hb hu hf
  total := total b f
  lower := lower ha hk hρ hb hu hf
  zero e he i hi := (mix_ne hi f e).trans ((hf i).zero e he)
  stars := stars hreg hk.1 hf b
  typical := typical hk hρ hf b
  phases i hi φ hφ := by
    simpa only [mix_ne hi] using (hf i).phases φ hφ

end ProperPlex.Colors

end
