module

/- Adapted from ProperPlex/Gradient/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Gradient.Axes

/-! # The discrete minimality bound for the gradient of the action -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection

/-- Cancel the two quadratic errors for opposite steps. -/
theorem two_steps {M B H s N : ℝ} (hm : 0 < M) (hb : B ≤ 64 * N)
    (hu : H ≤ H + 1 / M * s + (1 / M) ^ 2 * B / 2)
    (hv : H ≤ H + -(1 / M) * s + (-(1 / M)) ^ 2 * B / 2) :
    |s| ≤ 32 * N / M := by
  field_simp at hu hv
  rw [le_div_iff₀ hm, ← abs_of_pos hm, ← abs_mul, abs_le]
  constructor <;> linarith only [hu, hv, hb]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r M ρ : ℕ} [NeZero M] {α K C : ℝ} {k : Fin m → ℕ} {b : Fin m}
    {A : E → Finset V} {p : E → Fin m → ℝ} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {D G : Finset E} {u : Domain b V M} {x : Angles b V}

theorem Classes.slope_axis (s : Classes A D p Γ n r b M K C) (hu : u ∈ s.centers)
    (hr : 0 < r) (hreg : regular A ρ) (hp : Law A n r ρ α k b D G p)
    (i : Free b) (v : V) :
    |slope A D p (angles u) (axis i v)| ≤ 32 * ρ / (M : ℝ) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hr' : (1 : ℝ) ≤ (r : ℝ) ^ 10 := one_le_pow₀ (by exact_mod_cast hr : (1 : ℝ) ≤ r)
  have he := hop_congruent M i v
  have he' : Congruent (angles (-hop M i v)) ((-(1 / (M : ℝ))) • axis i v) := by
    rw [neg_smul]
    exact (angles_neg _).trans he.neg
  have h₁ := (s.perturb_zero hu ((hop_distSq M i v).trans hr')).1.trans
    (action_shift hp.nonneg A D u he)
  have h₂ := (s.perturb_zero hu ((neg_hop_distSq M i v).trans hr')).1.trans
    (action_shift hp.nonneg A D u he')
  rw [slope_smul, bend_smul] at h₁ h₂
  exact two_steps hm (axis_bend hp.nonneg hp.total hreg D i v) h₁ h₂

/-- Control the linear functional in every real direction with coordinates bounded by 1. -/
theorem Classes.slope_bound (s : Classes A D p Γ n r b M K C) (hu : u ∈ s.centers)
    (hr : 0 < r) (hreg : regular A ρ) (hρ : ρ ≤ n) (hv : Fintype.card V ≤ 3 * n)
    (hp : Law A n r ρ α k b D G p) (hx : ∀ i v, |x i v| ≤ 1) :
    |slope A D p (angles u) x| ≤ 96 * m * (n : ℝ) ^ 2 / M := by
  let L := slopeMap A D p (angles u)
  have hsum : L x = ∑ i, ∑ v, x i v * L (axis i v) := by
    calc
      _ = L (∑ i, ∑ v, x i v • axis i v) := by rw [axis_expansion]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  have hρ' : (ρ : ℝ) ≤ n := by exact_mod_cast hρ
  have hv' : (Fintype.card V : ℝ) ≤ 3 * n := by exact_mod_cast hv
  have hm : (Fintype.card (Free b) : ℝ) ≤ m := by
    rw [free_card]
    exact_mod_cast Nat.sub_le m 1
  change |L x| ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ _i : Free b, ∑ _v : V, 32 * ρ / (M : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_))
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx i v)).trans (s.slope_axis hu hr hreg hp i v)
    _ ≤ (m : ℝ) * (3 * n * (32 * n / (M : ℝ))) := by
      simp only [sum_const, nsmul_eq_mul, card_univ]
      gcongr
    _ = _ := by ring

end ProperPlex.Fourier

end
