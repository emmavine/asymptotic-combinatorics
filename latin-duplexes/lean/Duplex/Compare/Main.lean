module

public import Duplex.Compare.Law
public import Duplex.Signs.Main

@[expose] public section

/-!
# The comparison of two laws

Two laws with the same pair densities and the same stationary points which count have the same common factor and the same sum of the
powers of the values. Hence their sums over diagonals differ by the factor of the energies only.
-/

namespace Duplex.Compare
open Finset Duplex.Gains Duplex.Pairs Duplex.Scales Duplex.Points
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ ν : Triple m → ℝ} {g c ζ : ℝ}

lemma alike_compose {u v w : Vect m} (h1 : Alike u w) (h2 : Alike v w) : Alike u v := by
  obtain ⟨y, hy, py, ey⟩ := h1
  obtain ⟨z, hz, pz, ez⟩ := h2
  refine ⟨fun i => y i * conj (z i), fun i => by rw [norm_mul, Complex.norm_conj, hy i, hz i, one_mul], ?_, fun i a => ?_⟩
  · rw [prod_mul_distrib, py, ← map_prod, pz, map_one, one_mul]
  · rw [ey, ez]; linear_combination (-(y i * w i a)) * unit_mul_conj (hz i)

/-- The same points which count give the same sum. -/
theorem total_le {S S' : Finset (Vect m)} {val val' : Vect m → ℝ} (hc : 0 < c) (hS : Net (g / 100) ζ c μ S val)
    (hS' : Net (g / 100) ζ c ν S' val') (h : ∀ u lam, Peak (g / 100) μ u lam → Peak (g / 100) ν u lam) : total S val ≤ total S' val' := by
  have near : ∀ u ∈ S.filter (fun u => High m (val u)), ∃ v ∈ S', Alike u v ∧ val u = val' v := by
    intro u hu
    obtain ⟨hu, hh⟩ := mem_filter.mp hu
    have nr := hS.near u hu
    exact hS'.cover u (val u) ⟨(h u (val u) ⟨nr.1, hh, nr.2.2⟩).1, nr.2.1, nr.2.2⟩
  choose! f hf using near
  refine sum_le_image f (fun u hu => ?_) (fun u hu v hv e => ?_) (fun u hu => ?_) fun v hv => ?_
  · obtain ⟨h1, -, h3⟩ := hf u hu
    exact mem_filter.mpr ⟨h1, h3 ▸ (mem_filter.mp hu).2⟩
  · by_contra huv
    obtain ⟨-, a1, -⟩ := hf u hu
    obtain ⟨-, a2, -⟩ := hf v hv
    rw [← e] at a2
    obtain ⟨z, hz, -, hzz⟩ := alike_compose a1 a2
    have h1 := hS.apart u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 huv z hz
    have h2 : gapSq z u v = 0 := by simp [gapSq, hzz]
    linarith
  · rw [(hf u hu).2.2]
  · exact (pow_pos (hS'.near v (mem_filter.mp hv).1).1.2.1 m).le

lemma no_regular {d : ℝ} (hm : 0 < m) (hg : 1 < g) (h : Regular g d μ) : False := by
  have h1 := (abs_nonneg _).trans (h.gap fun _ _ => 1)
  have m0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp at h1
  nlinarith

lemma base_congr (h : ∀ i j, i ≠ j → pair μ i j = pair ν i j) : base μ = base ν := by
  ext v w
  simp only [base, Matrix.of_apply]
  split_ifs with hvw
  · rfl
  · rw [h _ _ hvw]

/-- The last computation: `x`, `y` are the sums of the two laws, `p`, `q` the factors of the energies. -/
lemma conclude {x y p q r t z ε e : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t) (hp : |x - p * r * t| ≤ e * t) (hq : |y - q * r * t| ≤ e * t)
    (p0 : 0 < p) (q0 : 0 < q) (hz : 0 < z) (hr : z ≤ p * |r|) (hw : q / p ≤ 3) (he : e ≤ z / 4) (he' : 8 * e ≤ ε * z) (hε : 0 < ε) :
    0 < x ∧ |y - q / p * x| ≤ ε * x := by
  have t0 : 0 < t := by linarith
  have w0 : 0 < q / p := by positivity
  have r0 : 0 < r := by
    by_contra hc
    push Not at hc
    rw [abs_of_nonpos hc] at hr
    have h1 := (abs_le.mp hp).1
    have h2 := (abs_le.mp hp).2
    have h3 := mul_le_mul_of_nonneg_right hr t0.le
    have h4 := mul_le_mul_of_nonneg_right he t0.le
    nlinarith
  rw [abs_of_pos r0] at hr
  have h3 := mul_le_mul_of_nonneg_right hr t0.le
  have h4 := mul_le_mul_of_nonneg_right he t0.le
  have low : 3 / 4 * z * t ≤ x := by nlinarith [(abs_le.mp hp).1]
  have zt : 0 < z * t := by positivity
  refine ⟨by linarith, ?_⟩
  have e1 : y - q / p * x = (y - q * r * t) - q / p * (x - p * r * t) := by field_simp; ring
  have e0 : 0 ≤ e * t := (abs_nonneg _).trans hp
  rw [e1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos w0]
  have h5 := mul_le_mul hw hp (abs_nonneg _) (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right he' t0.le
  have h7 := mul_le_mul_of_nonneg_left low hε.le
  nlinarith [mul_pos hε zt]

end

end Duplex.Compare

namespace Duplex
open Finset Duplex.Gains Duplex.Pairs Duplex.Scales Duplex.Compare
open scoped BigOperators Classical

noncomputable section

/-- **The comparison of two laws**, without hypothesis. -/
theorem comparison : Comparison := by
  intro g hg
  rcases lt_or_ge 1 g with hg1 | hg1
  · refine ⟨1, g / 100, 1, one_pos, by positivity, le_rfl, one_pos, fun ε _ => ⟨1, one_pos, 1, ?_⟩⟩
    intro m hm J θ _ _ _ _ μ ν h
    exact (no_regular hm hg1 (h μ (by simp)).1).elim
  obtain ⟨c, hc, ⟨m₁, h₁⟩, H⟩ := law_value hg hg1
  obtain ⟨N₀, hN⟩ : ∃ N₀ : ℕ, (N₀ : ℝ) = 10 ^ 7 := ⟨10 ^ 7, by norm_num⟩
  have N0 : 0 < N₀ := by
    have : (0 : ℝ) < N₀ := by rw [hN]; norm_num
    exact_mod_cast this
  refine ⟨N₀, g / 100, c, N0, by positivity, le_rfl, hc, fun ε hε => ?_⟩
  set k := (factorCost (8 / 5) (1 - g) 1)⁻¹ with hk
  have k0 : 0 < k := inv_pos.mpr (Real.exp_pos _)
  set z := Real.exp (-1) * k with hz
  have z0 : 0 < z := by positivity
  obtain ⟨δ, δ0, m₂, h₂⟩ := H (min (z / 4) (ε * z / 8)) (lt_min (by positivity) (by positivity))
  refine ⟨δ, δ0, max (max m₁ m₂) 1, ?_⟩
  intro m hm J θ hJ hJN hθN hθ μ ν h hpair hpeak
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨⟨a1, a2⟩, m0⟩ := hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have mp : (0 : ℝ) < m := by linarith
  have J1 : J ≤ m ^ᵣ (1 / 10 ^ 7) := by
    have h3 := Real.rpow_le_rpow (by positivity) hJN (show (0 : ℝ) ≤ (N₀ : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by linarith) N0.ne'] at h3
    rwa [one_div, ← hN]
  have θ1 : m ^ᵣ (-(1 / 400) / 2) ≤ θ := by
    have h3 : (m : ℝ)⁻¹ ≤ θ ^ N₀ := by rw [inv_le_iff_one_le_mul₀ mp]; exact hθN
    have h4 := Real.rpow_le_rpow (by positivity) h3 (show (0 : ℝ) ≤ (N₀ : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast hθ.le N0.ne', Real.inv_rpow mp.le, ← Real.rpow_neg mp.le, hN] at h4
    exact (Real.rpow_le_rpow_of_exponent_le m1 (by norm_num)).trans h4
  obtain ⟨rμ, fμ, cμ⟩ := h μ (by simp)
  obtain ⟨rν, fν, cν⟩ := h ν (by simp)
  obtain ⟨S, val, hS⟩ := h₁ m a1 J μ hJ J1 rμ θ θ1 fμ
  obtain ⟨S', val', hS'⟩ := h₁ m a1 J ν hJ J1 rν θ θ1 fν
  obtain ⟨t1, vμ⟩ := h₂ m a2 J μ hJ J1 rμ cμ S val hS
  obtain ⟨-, vν⟩ := h₂ m a2 J ν hJ J1 rν cν S' val' hS'
  have tt : total S val = total S' val' :=
    le_antisymm (total_le hc hS hS' fun u lam => (hpeak u lam).1) (total_le hc hS' hS fun u lam => (hpeak u lam).2)
  obtain ⟨r, hr, hrk⟩ := common_real m0 rμ hg hg1
  have hr' : common ν = r := by rw [common, ← base_congr hpair]; exact hr
  rw [← tt, hr'] at vν
  rw [hr] at vμ
  set e := min (z / 4) (ε * z / 8) with he
  have real : ∀ x p t : ℝ, ‖(x : ℂ) - ((p : ℝ) * (r : ℂ)) * (t : ℝ)‖ = |x - p * r * t| := by
    intro x p t
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [real] at vμ vν
  have E0 : ∀ ξ : Triple m → ℝ, 0 ≤ energy ξ := fun ξ => by unfold energy; positivity
  have E1 : ∀ ξ : Triple m → ℝ, Regular g J ξ → energy ξ ≤ 2 := fun ξ hξ => by
    have := Signs.energy_regular m0 hξ; norm_num at this; linarith
  have ratio : Real.exp (-energy ν / 2) / Real.exp (-energy μ / 2) = Real.exp ((energy μ - energy ν) / 2) := by
    rw [← Real.exp_sub]; congr 1; ring
  have D0 : 0 ≤ diagonals μ := sum_nonneg fun s _ => prod_nonneg fun a _ => rμ.nonneg _
  set K : ℝ := (m : ℝ) ^ (3 * m) / (m.factorial : ℝ) ^ 2 with hK
  have K0 : 0 < K := by positivity
  have nK : ∀ ξ : Triple m → ℝ, normal ξ = K * diagonals ξ := fun ξ => by rw [normal, hK]; ring
  have fin := conclude (x := normal μ) (y := normal ν) (z := z) (ε := ε) (e := e) (by rw [nK]; positivity) t1 vμ vν
    (Real.exp_pos _) (Real.exp_pos _) z0 (by
      rw [hz]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [E1 μ rμ])) hrk k0.le (Real.exp_pos _).le) (by
      rw [ratio]
      refine (Real.exp_le_exp.mpr (by linarith [E1 μ rμ, E0 ν] : (energy μ - energy ν) / 2 ≤ 1)).trans Real.exp_one_lt_three.le)
    (min_le_left _ _) (by have := min_le_right (z / 4) (ε * z / 8); linarith) hε
  rw [ratio, nK, nK] at fin
  obtain ⟨f1, f2⟩ := fin
  refine ⟨pos_of_mul_pos_right f1 K0.le, ?_⟩
  have e1 : K * diagonals ν - Real.exp ((energy μ - energy ν) / 2) * (K * diagonals μ) =
      K * (diagonals ν - Real.exp ((energy μ - energy ν) / 2) * diagonals μ) := by ring
  rw [e1, abs_mul, abs_of_pos K0] at f2
  exact le_of_mul_le_mul_left (f2.trans_eq (by ring)) K0

end

end Duplex
