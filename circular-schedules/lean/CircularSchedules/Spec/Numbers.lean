module

public import CircularSchedules.Spec.Transfer

/-! # The numbers, and the conclusion for one sample -/

@[expose] public section

namespace CircularSchedules.Spec
open Finset Equiv Sequential Schedules Filter Kernel Cycles
open scoped Classical Topology

noncomputable section

lemma one_le_c : 1 ≤ c := by
  unfold c
  have h1 : 1 ≤ Real.sqrt (Real.pi / 2) := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have h2 : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
  nlinarith

/-- Expected degree in the sample. -/
def dd (n : ℕ) : ℝ := ((2 * ss n : ℕ) : ℝ) * p0 n
/-- Bound for the degrees of the sample. -/
def DD (n : ℕ) : ℝ := dd n * (((2 * n : ℕ) : ℝ) ^ (0.01 : ℝ)) ^ 4

theorem numbers {η : ℝ} (hη : 0 < η) (K : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ((2 * ss n : ℕ) : ℝ) * (400 * DD n / η) ^ 10 ≤ dd n ^ 20 ∧
    2 * ((2 * ss n : ℕ) : ℝ) * (4 * dd n / DD n) ^ 20 ≤ η ∧ K ≤ dd n ∧ K ≤ ((2 * ss n : ℕ) : ℝ) ∧ K ≤ DD n ∧ 0 < dd n := by
  have cast : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos)
  have yt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ (0.01 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp cast
  set B : ℝ := max 4 (max ((800 / η) ^ 10) (max (2 * 4 ^ 20 / η) (2 * |K|))) with hB
  obtain ⟨n₀, h⟩ := eventually_atTop.1 ((yt.eventually (eventually_ge_atTop B)).and (eventually_gt_atTop 0))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, hn0⟩ := h n hn
  set x : ℝ := ((2 * n : ℕ) : ℝ) with hx
  have x0 : 0 < x := by rw [hx]; exact_mod_cast (by omega : 0 < 2 * n)
  set y := x ^ (0.01 : ℝ) with hy
  have y4 : 4 ≤ y := (le_max_left _ _).trans h1
  have yB1 : (800 / η) ^ 10 ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  have yB2 : 2 * 4 ^ 20 / η ≤ y := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h1
  have yB3 : 2 * |K| ≤ y := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h1
  have y1 : 1 ≤ y := by linarith
  have y0 : 0 < y := by linarith
  have pw : ∀ k : ℕ, y ^ k = x ^ (0.01 * k : ℝ) := fun k => by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul x0.le]
  have x65 : x ^ (0.65 : ℝ) = y ^ 65 := by rw [pw]; norm_num
  have sx : Real.sqrt x = y ^ 50 := by
    have : x = (y ^ 50) ^ 2 := by
      rw [← pow_mul, pw]; norm_num
    rw [this]; exact Real.sqrt_sq (by positivity)
  set l : ℝ := ((2 * ss n : ℕ) : ℝ) with hl
  have el : l = 2 * ((⌊y ^ 65 / 2⌋₊ : ℕ) : ℝ) := by rw [hl]; unfold ss; rw [Nat.cast_mul, ← hx, x65]; norm_num
  have l1 : l ≤ y ^ 65 := by have := Nat.floor_le (a := y ^ 65 / 2) (by positivity); rw [el]; linarith
  have y65 : 4 ≤ y ^ 65 := y4.trans (le_self_pow₀ y1 (by norm_num))
  have l2 : y ^ 65 / 2 ≤ l := by have := Nat.lt_floor_add_one (y ^ 65 / 2); rw [el]; linarith
  have l0 : 0 < l := by linarith
  have ed : dd n = l * c / y ^ 50 := by unfold dd p0; rw [← hl, ← hx, sx]; ring
  have d1 : y ^ 15 / 2 ≤ dd n := by
    rw [ed, le_div_iff₀ (by positivity)]
    calc _ = y ^ 65 / 2 * 1 := by ring
      _ ≤ _ := mul_le_mul l2 one_le_c zero_le_one l0.le
  have d0 : 0 < dd n := lt_of_lt_of_le (by positivity) d1
  have eD : DD n = dd n * y ^ 4 := rfl
  have Dd : dd n ≤ DD n := by rw [eD]; exact le_mul_of_one_le_right d0.le (one_le_pow₀ y1)
  have Kd : K ≤ dd n := by
    have : y ≤ y ^ 15 := le_self_pow₀ y1 (by norm_num)
    linarith [le_abs_self K]
  refine ⟨?_, ?_, Kd, ?_, Kd.trans Dd, d0⟩
  · -- first condition
    have h3 : (800 / η) ^ 10 * y ^ 105 ≤ y ^ 150 := by
      calc _ ≤ y * y ^ 105 := mul_le_mul_of_nonneg_right yB1 (by positivity)
        _ = y ^ 106 := by ring
        _ ≤ _ := pow_le_pow_right₀ y1 (by norm_num)
    have h4 : (y ^ 15 / 2) ^ 10 ≤ dd n ^ 10 := pow_le_pow_left₀ (by positivity) d1 10
    calc l * (400 * DD n / η) ^ 10 = l * ((400 / η) ^ 10 * y ^ 40) * dd n ^ 10 := by rw [eD]; ring
      _ ≤ y ^ 65 * ((400 / η) ^ 10 * y ^ 40) * dd n ^ 10 := by gcongr
      _ = ((800 / η) ^ 10 * y ^ 105) / 2 ^ 10 * dd n ^ 10 := by ring
      _ ≤ y ^ 150 / 2 ^ 10 * dd n ^ 10 := by gcongr
      _ = (y ^ 15 / 2) ^ 10 * dd n ^ 10 := by ring
      _ ≤ dd n ^ 10 * dd n ^ 10 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  · have e : 4 * dd n / DD n = 4 / y ^ 4 := by rw [eD]; field_simp
    rw [e]
    calc 2 * l * (4 / y ^ 4) ^ 20 = 2 * 4 ^ 20 * l / y ^ 80 := by ring
      _ ≤ 2 * 4 ^ 20 * y ^ 65 / y ^ 80 := by gcongr
      _ = 2 * 4 ^ 20 / y ^ 15 := by field_simp
      _ ≤ η := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hη] at yB2
        calc _ ≤ y * η := yB2
          _ ≤ y ^ 15 * η := mul_le_mul_of_nonneg_right (le_self_pow₀ y1 (by norm_num)) hη.le
          _ = _ := by ring
  · have : y ≤ y ^ 65 := le_self_pow₀ y1 (by norm_num)
    linarith [le_abs_self K]

/-- `tests_le` for walks of length 20. -/
lemma tests20 {l : ℕ} {M : Matrix (Fin l) (Fin l) ℝ} (hs : ∀ u v, M u v = M v u) (h01 : ∀ u v, M u v = 0 ∨ M u v = 1)
    (hd : ∀ u, M u u = 0) {Δ η d ρ : ℝ} (hΔ : 0 < Δ) (hrow : ∀ u, ∑ v, M u v ≤ Δ) (hη : 0 < η) (hη1 : η ≤ 1)
    (num : (l : ℝ) * (400 * Δ / η) ^ 10 ≤ d ^ 20) {x y : Fin l → ℝ}
    (hx : ∑ u, x u ^ 2 ≤ 1) (hy : ∑ u, y u ^ 2 ≤ 1) (hρ : |∑ u, x u * y u| ≤ ρ) :
    (1 - η) * (qf M x ^ 20 + qf M y ^ 20) ≤ (1 + ρ) * (inj 17 M + η * d ^ 20) := by
  have := tests_le hs h01 hd (d := d) 8 hΔ hrow hη hη1 (by
    rw [Fintype.card_fin]
    have e : (2 * ((8 : ℕ) : ℝ) + 4) ^ 2 = 400 := by norm_num
    rw [e]; exact num) hx hy hρ
  exact this

/-- The compatibility matrix of a factorization. -/
def adj {N : ℕ} (F : Fin (N - 1) → Perm (Fin N)) (a b : Fin (N - 1)) : ℝ := if con (F a) (F b) then 1 else 0

lemma sum_pick {N l : ℕ} {S : Finset (Fin (N - 1))} (h : S.card = l) (f : Fin (N - 1) → ℝ) :
    ∑ i : Fin l, f (S.orderEmbOfFin h i) = ∑ a ∈ S, f a := by
  conv_rhs => rw [← map_orderEmbOfFin_univ S h]
  rw [sum_map]; rfl

lemma mat_pick {N l : ℕ} (F : Fin (N - 1) → Perm (Fin N)) {S : Finset (Fin (N - 1))} (h : S.card = l) (i k : Fin l) :
    mat (pick F S) i k = adj F (S.orderEmbOfFin h i) (S.orderEmbOfFin h k) := by
  unfold mat pick adj; rw [dif_pos h]

lemma qf_pick {N l : ℕ} (F : Fin (N - 1) → Perm (Fin N)) {S : Finset (Fin (N - 1))} (h : S.card = l) (g : Fin (N - 1) → ℝ) :
    qf (mat (pick (l := l) F S)) (fun i => g (S.orderEmbOfFin h i)) = qS (fun a b => adj F a b * g a * g b) S := by
  unfold qf qS
  rw [← sum_pick h]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_pick h]
  exact sum_congr rfl fun k _ => by rw [mat_pick F h]

lemma qf_smul {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) (r : ℝ) (x : Fin l → ℝ) : qf M (fun i => r * x i) = r ^ 2 * qf M x := by
  unfold qf
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun k _ => by ring

/-- **One sample.** `H₂` if the sample has the right number of edges, `H₃` if it sees a bad direction. -/
theorem one_sample {N l : ℕ} (hN : 3 ≤ N) {F : Fin (N - 1) → Perm (Fin N)} (hF : ∀ a, IsMatching (F a)) {S : Finset (Fin (N - 1))}
    (h : S.card = l) (l4 : 4 ≤ l) (lD : l ≤ N - 1) {δ Δ η d θ : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (δ0 : 0 < δ) (d0 : 0 < d)
    (θ0 : 0 < θ) (hrow : ∀ u, ∑ v, mat (pick (l := l) F S) u v ≤ Δ) (num : (l : ℝ) * (400 * Δ / η) ^ 10 ≤ d ^ 20)
    (hd : d * N ≤ δ * l) (hl : 2 / η ^ 2 ≤ l)
    (edge : (1 - η) ^ 2 * (Pk (N - 1) l 2 * ((N - 1 : ℕ) * δ)) ≤ qS (adj F) S) :
    (1 - η) * ((1 - η) ^ 3 * d) ^ 20 ≤ inj 17 (mat (pick (l := l) F S)) + η * d ^ 20 ∧
    ∀ g : Fin (N - 1) → ℝ, ∑ a ∈ S, g a ^ 2 ≤ 8 * (l / (N - 1 : ℕ)) → (∑ a ∈ S, g a) ^ 2 ≤ 16 * (l / (N - 1 : ℕ)) →
      Pk (N - 1) l 2 * (θ * δ) / 2 ≤ |qS (fun a b => adj F a b * g a * g b) S| →
      (1 - η) * (((1 - η) ^ 3 * d) ^ 20 + (θ / 32 * d) ^ 20) ≤ (1 + η) * (inj 17 (mat (pick (l := l) F S)) + η * d ^ 20) := by
  set M := mat (pick (l := l) F S) with hM
  have pm : ∀ i, IsMatching (pick (l := l) F S i) := fun i => by unfold pick; rw [dif_pos h]; exact hF _
  have hs : ∀ u v, M u v = M v u := fun u v => by simp only [hM, mat]; rw [con_comm]
  have h01 : ∀ u v, M u v = 0 ∨ M u v = 1 := fun u v => by simp only [hM, mat]; split_ifs <;> simp
  have hdg : ∀ u, M u u = 0 := fun u => by
    simp only [hM, mat]
    exact if_neg fun q => con_ne hN q (pm u) (pm u) ⟨0, by omega⟩ rfl
  have l0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  set D : ℝ := ((N - 1 : ℕ) : ℝ) with hD
  have D0 : 0 < D := by rw [hD]; exact_mod_cast (by omega : 0 < N - 1)
  obtain ⟨-, -, -, -, P2⟩ := Pk_vals lD l4
  have P2' := P2_ge l4 lD
  rw [← hD] at P2 P2'
  have sl : Real.sqrt l ^ 2 = l := Real.sq_sqrt l0.le
  have sl0 : 0 < Real.sqrt l := Real.sqrt_pos.2 l0
  -- the constant vector
  let x : Fin l → ℝ := fun _ => (Real.sqrt l)⁻¹ * 1
  have hx : ∑ u, x u ^ 2 ≤ 1 := by
    simp only [x, mul_one, inv_pow, sl, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel₀ l0.ne']
  have η1 : 0 ≤ 1 - η := by linarith
  have qx : (1 - η) ^ 3 * d ≤ qf M x := by
    have e : qf M x = qS (adj F) S / l := by
      rw [qf_smul, inv_pow, sl]
      have := qf_pick F h (fun _ => 1)
      rw [hM, this]
      simp only [mul_one]
      rw [inv_mul_eq_div]
    rw [e, le_div_iff₀ l0]
    refine le_trans ?_ edge
    have h2 : (1 - η) * d * l ≤ Pk (N - 1) l 2 * (D * δ) := by
      have l1 : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have N1 : ((N - 1 - 1 : ℕ) : ℝ) = N - 2 := by rw [Nat.sub_sub, Nat.cast_sub (by omega)]; norm_num
      have N2 : (0 : ℝ) < N - 2 := by have : (3 : ℝ) ≤ N := by exact_mod_cast hN
                                      linarith
      have e2 : Pk (N - 1) l 2 * (D * δ) = l * (l - 1) * δ / (N - 2) := by rw [P2, l1, N1]; field_simp
      rw [e2, le_div_iff₀ N2]
      have η2 : (1 : ℝ) ≤ η * l := by
        have h3 : 2 ≤ l * η ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hl
        nlinarith
      have h4 : (1 - η) * l ≤ l - 1 := by linarith
      calc (1 - η) * d * l * (N - 2) ≤ (1 - η) * l * (d * N) := by
            have : 0 ≤ (1 - η) * l * d := by positivity
            nlinarith
        _ ≤ (1 - η) * l * (δ * l) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ ≤ (l - 1) * (δ * l) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := by ring
    calc _ = (1 - η) ^ 2 * ((1 - η) * d * l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have qx20 : ((1 - η) ^ 3 * d) ^ 20 ≤ qf M x ^ 20 := pow_le_pow_left₀ (by positivity) qx 20
  constructor
  · have t := tests20 hs h01 hdg hΔ hrow hη (by linarith) num hx (y := fun _ => 0) (by simp) (ρ := 0) (by simp)
    have z : qf M (fun _ => 0) = 0 := by unfold qf; simp
    rw [z, add_zero, one_mul, zero_pow (by norm_num), add_zero] at t
    exact (mul_le_mul_of_nonneg_left qx20 η1).trans t
  · intro g g1 g2 g3
    set q : ℝ := l / D with hq
    have q0 : 0 < q := by positivity
    set s := Real.sqrt (8 * q) with hs8
    have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have s2 : s ^ 2 = 8 * q := Real.sq_sqrt (by positivity)
    let y : Fin l → ℝ := fun i => s⁻¹ * g (S.orderEmbOfFin h i)
    have hy : ∑ i, y i ^ 2 ≤ 1 := by
      simp only [y, mul_pow]
      rw [← mul_sum, sum_pick h (fun a => g a ^ 2), inv_pow, s2, inv_mul_le_iff₀ (by positivity), mul_one]
      exact g1
    have hρ : |∑ i, x i * y i| ≤ η := by
      have e : ∑ i, x i * y i = (Real.sqrt l)⁻¹ * s⁻¹ * ∑ a ∈ S, g a := by
        rw [← sum_pick h, mul_sum]; exact sum_congr rfl fun i _ => by simp only [x, y]; ring
      refine abs_le_of_sq_le_sq ?_ hη.le
      rw [e, mul_pow, mul_pow, inv_pow, inv_pow, sl, s2]
      calc _ ≤ (l : ℝ)⁻¹ * (8 * q)⁻¹ * (16 * q) := mul_le_mul_of_nonneg_left g2 (by positivity)
        _ = 2 / l := by field_simp; norm_num
        _ ≤ η ^ 2 := by rw [div_le_iff₀ l0]; rw [div_le_iff₀ (by positivity)] at hl; linarith
    have qy : θ / 32 * d ≤ |qf M y| := by
      have e : qf M y = qS (fun a b => adj F a b * g a * g b) S / (8 * q) := by
        rw [qf_smul, inv_pow, s2, hM, qf_pick F h g, inv_mul_eq_div]
      rw [e, abs_div, abs_of_pos (by positivity : 0 < 8 * q), le_div_iff₀ (by positivity)]
      refine le_trans ?_ g3
      have dq : d ≤ q * δ := by
        rw [hq, div_mul_eq_mul_div, le_div_iff₀ D0]
        have : D ≤ N := by rw [hD]; exact_mod_cast Nat.sub_le _ _
        calc d * D ≤ d * N := mul_le_mul_of_nonneg_left this d0.le
          _ ≤ δ * l := hd
          _ = _ := by ring
      calc _ ≤ θ / 32 * (q * δ) * (8 * q) := by gcongr
        _ = q ^ 2 / 2 * (θ * δ) / 2 := by ring
        _ ≤ _ := by gcongr
    have qy20 : (θ / 32 * d) ^ 20 ≤ qf M y ^ 20 := by
      rw [← (by decide : Even 20).pow_abs (qf M y)]; exact pow_le_pow_left₀ (by positivity) qy 20
    exact (mul_le_mul_of_nonneg_left (add_le_add qx20 qy20) η1).trans
      (tests20 hs h01 hdg hΔ hrow hη (by linarith) num hx hy hρ)

end
end CircularSchedules.Spec
