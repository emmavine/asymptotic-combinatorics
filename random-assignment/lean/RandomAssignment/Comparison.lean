module

public import RandomAssignment.Defs

/-!
# The deterministic part of the comparison (Proposition 5.1)

Once the costs, an optimal price vector `h` and a map `cen` to a few centres are fixed,
and the law of large numbers holds for the centre prices, `J(h)` is at most the cost of
the fractional matching `m` with penalties, up to `4 u n`.
-/

@[expose] public section

open Finset

namespace RandomAssignment

/-- A geometric progression has a term `K` for which `K * #{v | K < a v}` is small. -/
lemma geom_sum_below (H x : ℝ) (hH : 0 ≤ H) (hx : 0 ≤ x) (J : ℕ) :
    ∑ j ∈ range J, (if 2 ^ j * H < x then 2 ^ j * H else 0) ≤ min (2 ^ J * H) (2 * x) := by
  induction J with
  | zero => simp [hH, hx]
  | succ J ih =>
    have h1 := ih.trans (min_le_left _ _)
    have h2 := ih.trans (min_le_right _ _)
    have h3 : 0 ≤ 2 ^ J * H := by positivity
    rw [sum_range_succ, pow_succ]
    split_ifs with h
    · exact le_min (by linarith) (by linarith)
    · exact le_min (by linarith) (by linarith)

lemma exists_scale {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ v, 0 ≤ a v) (H : ℝ) (hH : 0 ≤ H)
    {J : ℕ} (hJ : 0 < J) :
    ∃ j < J, 2 ^ j * H * (#{v | 2 ^ j * H < a v} : ℝ) ≤ 2 * (∑ v, a v) / J := by
  have htot : ∑ j ∈ range J, 2 ^ j * H * (#{v | 2 ^ j * H < a v} : ℝ) ≤ 2 * ∑ v, a v := by
    have : ∀ j, 2 ^ j * H * (#{v | 2 ^ j * H < a v} : ℝ)
        = ∑ v, if 2 ^ j * H < a v then 2 ^ j * H else 0 := by
      intro j
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [this]
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun v _ => (geom_sum_below H (a v) hH (ha v) J).trans (min_le_right _ _)
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  obtain ⟨j, hj, hle⟩ := exists_le_of_sum_le (s := range J) ⟨0, mem_range.2 hJ⟩
    (f := fun j => 2 ^ j * H * (#{v | 2 ^ j * H < a v} : ℝ))
    (g := fun _ => 2 * (∑ v, a v) / J) (by
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hJ'.ne']
      exact htot)
  exact ⟨j, mem_range.1 hj, hle⟩

variable {n : ℕ}

/-- Proposition 5.1 for fixed costs, prices and centres. -/
theorem comparison {d : ℕ} {E : Finset (Fin n × Fin n)} (hd : 0 < d) (hE : IsRegular d E)
    (w m : Fin n × Fin n → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e) (hm : IsFracMatching E m)
    (h : V n → ℝ) (hfeas : ∀ e ∈ E, grad h e ≤ d * w e) (cen : V n → V n)
    (A H u lam α : ℝ) (J0 : ℕ) (hJ0 : 0 < J0) (hH : 0 < H) (hu : 0 ≤ u)
    (hA : ∑ v, |h v - h (cen v)| ≤ A * n) (hAJ : 64 * A ≤ u * J0)
    (hα0 : 0 ≤ α) (hα : α ≤ 1) (hlam : 2 * (2 ^ J0 * H) ≤ lam) (hαu : 4 * (2 ^ J0 * H) * (1 - α) ≤ u)
    (htest : ∀ j < J0, |∑ e ∈ E, (m e - α / d) * clip (4 * (2 ^ j * H)) (grad (h ∘ cen) e)|
      ≤ u * n)
    (htail : esum d E (fun e => max (grad h e - H) 0) ≤ u * n) :
    Jd h ≤ penValue lam d w m + 4 * u * n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set ω : V n → ℝ := fun v => h v - h (cen v) with hω
  obtain ⟨j, hj, hscale⟩ := exists_scale (fun v => |ω v|) (fun _ => abs_nonneg _) H hH.le hJ0
  set K : ℝ := 2 ^ j * H with hK
  have hK0 : 0 < K := by positivity
  have hHK : H ≤ K := le_mul_of_one_le_left hH.le (one_le_pow₀ one_le_two)
  have hKmax : K ≤ 2 ^ J0 * H :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj.le) hH.le
  set S : Finset (V n) := {v | K < |ω v|} with hS
  have hKS : K * S.card ≤ u * n / 32 := by
    refine hscale.trans ?_
    have hJ' : (0 : ℝ) < J0 := by exact_mod_cast hJ0
    rw [div_le_iff₀ hJ']
    have h1 : 64 * A * n ≤ u * J0 * n := mul_le_mul_of_nonneg_right hAJ (Nat.cast_nonneg n)
    change 2 * ∑ v, |ω v| ≤ _
    have h2 : ∑ v, |ω v| ≤ A * n := hA
    linarith
  set z : V n → ℝ := fun v => if v ∈ S then 0 else ω v with hz
  have hzK : ∀ v, |z v| ≤ K := by
    intro v
    by_cases hv : v ∈ S
    · simp [hz, hv, hK0.le]
    · simp only [hz, if_neg hv]
      exact not_lt.1 fun hlt => hv (by simp [hS, hlt])
  set φ := grad z with hφ
  set ψ := grad (h - z) with hψ
  set q : Fin n × Fin n → ℝ := fun e => clip (4 * K) (ψ e) with hq
  have hsplit : ∀ e, grad h e = φ e + ψ e := by
    intro e; simp [hφ, hψ, grad]; ring
  have hφK : ∀ e, |φ e| ≤ 2 * K := by
    intro e
    refine (abs_sub _ _).trans ?_
    linarith [hzK (.inl e.1), hzK (.inr e.2)]
  have hqK : ∀ e, |q e| ≤ 4 * K := by
    intro e
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmsum : ∀ g : Fin n × Fin n → ℝ, ∑ e, m e * g e = ∑ e ∈ E, m e * g e := by
    intro g
    refine (sum_subset (subset_univ E) fun e _ he => ?_).symm
    rw [hm.support e he, zero_mul]
  -- first estimate
  have hbad : ∀ g : Fin n × Fin n → ℝ, (∀ e, 0 ≤ g e) → (∀ i, ∑ j, g (i, j) ≤ 1) →
      (∀ j, ∑ i, g (i, j) ≤ 1) →
      ∑ e ∈ E with (.inl e.1 ∈ S ∨ .inr e.2 ∈ S), g e ≤ S.card := by
    intro g hg hrow hcol
    have h1 : ∑ e ∈ E with (.inl e.1 ∈ S ∨ .inr e.2 ∈ S), g e
        ≤ ∑ e : Fin n × Fin n, ((if .inl e.1 ∈ S then g e else 0)
            + (if .inr e.2 ∈ S then g e else 0)) := by
      rw [sum_filter]
      refine (sum_le_sum fun e _ => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ E) fun e _ _ => ?_)
      · have := hg e
        split_ifs <;> first | linarith | tauto
      · have := hg e
        split_ifs <;> linarith
    have h2 : ∑ e : Fin n × Fin n, (if .inl e.1 ∈ S then g e else 0)
        ≤ ∑ i : Fin n, if .inl i ∈ S then (1:ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun i _ => ?_
      split_ifs
      · exact hrow i
      · simp
    have h3 : ∑ e : Fin n × Fin n, (if .inr e.2 ∈ S then g e else 0)
        ≤ ∑ j : Fin n, if .inr j ∈ S then (1:ℝ) else 0 := by
      rw [Fintype.sum_prod_type_right]
      refine sum_le_sum fun j _ => ?_
      split_ifs
      · exact hcol j
      · simp
    have h4 : (∑ i : Fin n, if (.inl i : V n) ∈ S then (1:ℝ) else 0)
        + (∑ j : Fin n, if (.inr j : V n) ∈ S then (1:ℝ) else 0) = S.card := by
      rw [← Fintype.sum_sum_type fun v : V n => if v ∈ S then (1:ℝ) else 0]
      simp
    rw [sum_add_distrib] at h1
    linarith
  have hreg1 : ∀ i : Fin n, ∑ j, (if (i, j) ∈ E then (1:ℝ) / d else 0) ≤ 1 := by
    intro i
    rw [← sum_filter, sum_const, nsmul_eq_mul, hE.1 i, mul_one_div_cancel hd'.ne']
  have hreg2 : ∀ j : Fin n, ∑ i, (if (i, j) ∈ E then (1:ℝ) / d else 0) ≤ 1 := by
    intro j
    rw [← sum_filter, sum_const, nsmul_eq_mul, hE.2 j, mul_one_div_cancel hd'.ne']
  have hbadx : ∑ e ∈ E with (.inl e.1 ∈ S ∨ .inr e.2 ∈ S), (1:ℝ) / d ≤ S.card := by
    have := hbad (fun e => if e ∈ E then (1:ℝ) / d else 0)
      (fun e => by split_ifs <;> positivity) hreg1 hreg2
    rwa [sum_congr rfl fun e he => if_pos (mem_filter.1 he).1] at this
  have hbadm := hbad m hm.nonneg hm.row hm.col
  have est1 : α * (∑ e ∈ E, q e / d) - 2 * u * n ≤ ∑ e ∈ E, m e * q e := by
    set q' : Fin n × Fin n → ℝ := fun e => clip (4 * K) (grad (h ∘ cen) e) with hq'
    have hq'K : ∀ e, |q' e| ≤ 4 * K := by
      intro e
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hagree : ∀ e, ¬ (.inl e.1 ∈ S ∨ .inr e.2 ∈ S) → q e = q' e := by
      intro e he
      rw [not_or] at he
      have : ψ e = grad (h ∘ cen) e := by
        simp only [hψ, grad, Pi.sub_apply, Function.comp, hz, if_neg he.1, if_neg he.2, hω]
        ring
      simp only [hq, hq', this]
    have hdiff : |∑ e ∈ E, (m e - α / d) * (q e - q' e)|
        ≤ ∑ e ∈ E with (.inl e.1 ∈ S ∨ .inr e.2 ∈ S), (m e + |α| / d) * (8 * K) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_filter]
      refine sum_le_sum fun e _ => ?_
      split_ifs with he
      · rw [abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (add_nonneg (hm.nonneg e) (by positivity))
        · refine (abs_sub _ _).trans_eq ?_
          rw [abs_of_nonneg (hm.nonneg e), abs_div, abs_of_pos hd']
        · exact (abs_sub _ _).trans (by linarith [hqK e, hq'K e])
      · rw [hagree e he, sub_self, mul_zero, abs_zero]
    have hbound : ∑ e ∈ E with (.inl e.1 ∈ S ∨ .inr e.2 ∈ S), (m e + |α| / d) * (8 * K)
        ≤ 16 * K * S.card := by
      rw [← sum_mul, sum_add_distrib]
      have h1 : ∑ e ∈ E with (.inl e.1 ∈ S ∨ .inr e.2 ∈ S), |α| / d ≤ S.card := by
        have : ∑ e ∈ E with (.inl e.1 ∈ S ∨ .inr e.2 ∈ S), |α| / d
            = |α| * ∑ e ∈ E with (.inl e.1 ∈ S ∨ .inr e.2 ∈ S), (1:ℝ) / d := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [this]
        have h2 : |α| ≤ 1 := by rw [abs_of_nonneg hα0]; exact hα
        exact (mul_le_mul h2 hbadx (sum_nonneg fun _ _ => by positivity) zero_le_one).trans_eq
          (one_mul _)
      nlinarith
    have h2 := htest j hj
    have h3 : ∑ e ∈ E, (m e - α / d) * q e
        = ∑ e ∈ E, (m e - α / d) * q' e + ∑ e ∈ E, (m e - α / d) * (q e - q' e) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring
    have h4 : ∑ e ∈ E, (m e - α / d) * q e
        = ∑ e ∈ E, m e * q e - α * (∑ e ∈ E, q e / d) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by ring
    have h5 := (abs_le.1 (hdiff.trans hbound)).1
    have h6 : -(u * n) ≤ ∑ e ∈ E, (m e - α / d) * q' e := (abs_le.1 h2).1
    have h7 : 16 * K * S.card ≤ u * n := by
      have h8 : 0 ≤ u * n := mul_nonneg hu (Nat.cast_nonneg n)
      have h9 : 16 * K * S.card = 16 * (K * S.card) := by ring
      linarith
    linarith
  -- second estimate
  have est2 : ∑ e ∈ E, (ψ e - q e) / d ≤ u * n := by
    refine le_trans ?_ htail
    unfold esum
    rw [sum_div]
    refine sum_le_sum fun e _ => div_le_div_of_nonneg_right ?_ hd'.le
    have h1 := (abs_le.1 (hφK e)).1
    have h2 := hsplit e
    have h3 : ψ e - q e ≤ max (ψ e - 4 * K) 0 := by
      have : min (4 * K) (ψ e) ≤ q e := le_max_right _ _
      rcases le_total (ψ e) (4 * K) with h' | h'
      · rw [min_eq_right h'] at this
        exact le_trans (by linarith) (le_max_right _ _)
      · rw [min_eq_left h'] at this
        exact le_trans (by linarith) (le_max_left _ _)
    exact h3.trans (max_le_max (by linarith) le_rfl)
  -- third estimate
  have est3 : ∑ e ∈ E, φ e / d - 2 * K * ((n:ℝ) - ∑ e, m e) ≤ ∑ e ∈ E, m e * φ e := by
    have hx : ∑ e ∈ E, φ e / d = ∑ i, z (.inl i) - ∑ j, z (.inr j) := by
      rw [← sum_div]
      exact esum_grad hd hE z
    have hmφ : ∑ e ∈ E, m e * φ e
        = ∑ i, (∑ j, m (i, j)) * z (.inl i) - ∑ j, (∑ i, m (i, j)) * z (.inr j) := by
      rw [← hmsum]
      simp only [hφ, grad, mul_sub, sum_sub_distrib]
      congr 1
      · rw [Fintype.sum_prod_type]
        simp [sum_mul]
      · rw [Fintype.sum_prod_type_right]
        simp [sum_mul]
    have hL : ∑ i, ((∑ j, m (i, j)) * z (.inl i) - z (.inl i)) ≥ -(K * ((n:ℝ) - ∑ e, m e)) := by
      have : ∀ i, -(K * (1 - ∑ j, m (i, j))) ≤ (∑ j, m (i, j)) * z (.inl i) - z (.inl i) := by
        intro i
        have h1 := (abs_le.1 (hzK (.inl i))).2
        have h2 := hm.row i
        nlinarith
      refine le_of_eq_of_le ?_ (sum_le_sum fun i _ => this i)
      rw [sum_neg_distrib, ← mul_sum, sum_sub_distrib, Fintype.sum_prod_type]
      simp
    have hR : ∑ j, (z (.inr j) - (∑ i, m (i, j)) * z (.inr j)) ≥ -(K * ((n:ℝ) - ∑ e, m e)) := by
      have : ∀ j, -(K * (1 - ∑ i, m (i, j))) ≤ z (.inr j) - (∑ i, m (i, j)) * z (.inr j) := by
        intro j
        have h1 := (abs_le.1 (hzK (.inr j))).1
        have h2 := hm.col j
        nlinarith
      refine le_of_eq_of_le ?_ (sum_le_sum fun j _ => this j)
      rw [sum_neg_distrib, ← mul_sum, sum_sub_distrib, Fintype.sum_prod_type_right]
      simp
    rw [sum_sub_distrib] at hL hR
    rw [hx, hmφ]
    linarith
  -- conclusion
  have hcost : ∑ e ∈ E, m e * φ e + ∑ e ∈ E, m e * q e ≤ ∑ e, (d:ℝ) * w e * m e := by
    have : ∑ e, (d:ℝ) * w e * m e = ∑ e ∈ E, m e * (d * w e) := by
      rw [← hmsum]; exact sum_congr rfl fun e _ => by ring
    rw [this, ← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hm.nonneg e)
    have h0 : 0 ≤ (d:ℝ) * w e := mul_nonneg hd'.le (hw e he)
    have h1 := hfeas e he
    rw [hsplit e] at h1
    have h2 := (abs_le.1 (hφK e)).2
    rcases le_or_gt (-(4 * K)) (ψ e) with h' | h'
    · have : q e ≤ ψ e := max_le h' (min_le_right _ _)
      linarith
    · have : q e = -(4 * K) :=
        max_eq_left ((min_le_right _ _).trans h'.le)
      linarith
  have hJ : Jd h = ∑ e ∈ E, φ e / d + ∑ e ∈ E, ψ e / d := by
    rw [← esum_grad hd hE h, esum, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [hsplit e, add_div]
  have hqsum : ∑ e ∈ E, q e / d ≤ 4 * K * n := by
    have h1 : ∑ e ∈ E, q e / d ≤ ∑ e ∈ E, 4 * K / d :=
      sum_le_sum fun e _ => div_le_div_of_nonneg_right (abs_le.1 (hqK e)).2 hd'.le
    refine h1.trans_eq ?_
    rw [sum_edges_left hE fun _ => 4 * K / d, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hsize : ∑ e, m e ≤ n := by
    rw [Fintype.sum_prod_type]
    exact (sum_le_sum fun i _ => hm.row i).trans (by simp)
  have h1α : (1 - α) * (∑ e ∈ E, q e / d) ≤ u * n := by
    refine (mul_le_mul_of_nonneg_left hqsum (by linarith)).trans ?_
    have : 4 * K * (1 - α) ≤ u :=
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hαu
    have := mul_le_mul_of_nonneg_right this hn0
    linarith
  have hpsum : ∑ e ∈ E, (ψ e - q e) / d = ∑ e ∈ E, ψ e / d - ∑ e ∈ E, q e / d := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by ring
  have h2K : 2 * K * ((n:ℝ) - ∑ e, m e) ≤ lam * ((n:ℝ) - ∑ e, m e) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hsize)
  unfold penValue
  linarith

end RandomAssignment
