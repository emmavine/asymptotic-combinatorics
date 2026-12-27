module

public import OneFactorizations.MeanBound.ZeroFree
public import OneFactorizations.MeanBound.Dense
public import OneFactorizations.MeanBound.Count
public import OneFactorizations.CentredMoments.Conc

@[expose] public section

/-!
# The upper bound on the mean, hence `Concentration`

For `n ≤ 2 j` the dense estimate applies. For `2 j < n`, write a `j`-regular graph with a marked perfect matching as
`G' + σ`; Cauchy-Schwarz and the dense relative variance at degree `2n - j` reduce the bad part of `E Z` to probabilities
for a uniform `(j-1)`-regular `G'`.
-/

namespace OneFactorizations.MeanBound

open Finset Filter Equiv OneFactorizations.Inclusion OneFactorizations.Sequential OneFactorizations.CentredMoments
open OneFactorizations.Cumulants OneFactorizations.Variance
open scoped Classical Topology

noncomputable section

/-- The norm bound of `G'` at degree `j - 1` gives the doubled bound for `G' + σ` at degree `j`. -/
lemma norm_transfer_aux {N : ℕ} (G : SimpleGraph (Fin N)) (σ : Perm (Fin N))
    (h1 : ∀ v, σ v ≠ v) (h2 : ∀ v, σ (σ v) = v) (nadj : ∀ v, ¬G.Adj v (σ v))
    (j d p p' : ℝ) (hj4 : 4 ≤ j) (hNr : 18 ≤ (N : ℝ)) (hd : 0 < d) (hdN : d ≤ N)
    (pv : p = j / d) (p'v : p' = (j - 1) / d) (x : Fin N → ℝ)
    (h0 : ∑ u, (∑ v, Ymat G p' u v / (N : ℕ) * x v) ^ 2 ≤
      ((j - 1) ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2) :
    ∑ u, (∑ v, Ymat (G ⊔ mg σ) p u v / (N : ℕ) * x v) ^ 2 ≤
      (2 * j ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2 := by
  have N0 : (0 : ℝ) < N := by linarith
  have hj0 : 0 < j := by linarith
  have p0 : 0 < p := by rw [pv]; exact div_pos hj0 hd
  have p'0 : 0 < p' := by rw [p'v]; exact div_pos (by linarith) hd
  set X := ∑ u, x u ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  set a : Fin N → ℝ := fun u => ∑ v, Ymat G p' u v / (N : ℕ) * x v with ha
  set b : Fin N → ℝ := fun u => -((∑ v, x v) - x u) / (j * N) with hb
  set c : Fin N → ℝ := fun u => x (σ u) / (p * N) with hc
  have split : ∀ u, ∑ v, Ymat (G ⊔ mg σ) p u v / (N : ℕ) * x v =
      (1 - j⁻¹) * a u + b u + c u := by
    intro u
    have entry : ∀ v, Ymat (G ⊔ mg σ) p u v / (N : ℕ) * x v =
        (1 - j⁻¹) * (Ymat G p' u v / (N : ℕ) * x v) -
          ((x v - if u = v then x v else 0) / (j * N)) +
          (if σ u = v then x v else 0) / (p * N) := by
      intro v
      unfold Ymat
      rcases eq_or_ne u v with rfl | huv
      · rw [if_pos rfl, if_pos rfl, if_pos rfl, if_neg (h1 u)]; simp
      rw [if_neg huv, if_neg huv, if_neg huv, sub_zero]
      have adj : (G ⊔ mg σ).Adj u v ↔ G.Adj u v ∨ σ u = v := by
        rw [SimpleGraph.sup_adj, mg_adj h1 h2]
      have both : G.Adj u v → σ u ≠ v := fun g e => nadj u (e ▸ g)
      have j1 : j - 1 ≠ 0 := by
        have : 0 < j - 1 := by linarith
        exact this.ne'
      have hj' := hj0.ne'
      have hd' := hd.ne'
      have hN' := N0.ne'
      by_cases hg : G.Adj u v
      · rw [if_pos (adj.2 (Or.inl hg)), if_pos hg, if_neg (both hg), pv, p'v]
        field_simp
        ring
      by_cases hs : σ u = v
      · rw [if_pos (adj.2 (Or.inr hs)), if_neg hg, if_pos hs, pv]
        field_simp
        ring
      · rw [if_neg (fun k => (adj.1 k).elim hg hs), if_neg hg, if_neg hs]
        field_simp
        ring
    rw [sum_congr rfl fun v _ => entry v, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_div, ← sum_div, sum_sub_distrib, sum_ite_eq, sum_ite_eq, if_pos (mem_univ u),
      if_pos (mem_univ _)]
    simp only [ha, hb, hc]
    ring
  set t : ℝ := j - 1 with ht
  have t0 : 0 < t := by linarith
  set α : ℝ := (1 - j⁻¹) * t ^ (-(1 / 3 : ℝ)) with hα
  set β : ℝ := j⁻¹ with hβ
  have β0 : 0 < β := inv_pos.2 hj0
  have one0 : 0 < 1 - j⁻¹ := by
    have : j⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have α0 : 0 < α := mul_pos one0 (Real.rpow_pos_of_pos t0 _)
  have na : ∑ u, ((1 - j⁻¹) * a u) ^ 2 ≤ α ^ 2 * X := by
    simp only [mul_pow]
    rw [← mul_sum, hα, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
  have nb : ∑ u, b u ^ 2 ≤ β ^ 2 * X := by
    have key : ∑ u, ((∑ v, x v) - x u) ^ 2 ≤ (N : ℝ) ^ 2 * X := by
      set S := ∑ v, x v with hS
      have e : ∑ u, (S - x u) ^ 2 = ((N : ℝ) - 2) * S ^ 2 + X := by
        have : ∀ u : Fin N, (S - x u) ^ 2 = S ^ 2 - 2 * S * x u + x u ^ 2 := fun u => by ring
        rw [sum_congr rfl fun u _ => this u, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hS,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hX]
        ring
      have cs : S ^ 2 ≤ N * X := by
        have := sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
        rwa [card_univ, Fintype.card_fin] at this
      rw [e]
      have := mul_le_mul_of_nonneg_left cs (show (0 : ℝ) ≤ N - 2 by linarith)
      have h9 : 0 ≤ (2 * (N : ℝ) - 1) * X := mul_nonneg (by linarith) X0
      nlinarith
    have e : ∑ u, b u ^ 2 = (∑ u, ((∑ v, x v) - x u) ^ 2) / (j * N) ^ 2 := by
      rw [sum_div]
      exact sum_congr rfl fun u _ => by simp only [hb]; rw [div_pow, neg_sq]
    rw [e, div_le_iff₀ (pow_pos (mul_pos hj0 N0) 2)]
    refine key.trans_eq ?_
    have hj' := hj0.ne'
    rw [hβ]; field_simp
  have nc : ∑ u, c u ^ 2 ≤ β ^ 2 * X := by
    have e : ∑ u, c u ^ 2 = X / (p * N) ^ 2 := by
      simp only [hc, div_pow]
      rw [← sum_div, hX]
      congr 1
      exact Equiv.sum_comp σ fun u => x u ^ 2
    have pN : j ≤ p * N := by
      rw [pv, div_mul_eq_mul_div, le_div_iff₀ hd]
      exact mul_le_mul_of_nonneg_left hdN hj0.le
    rw [e, hβ, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left X0 (pow_pos hj0 2) (pow_le_pow_left₀ hj0.le pN 2)
  have le : α + β + β ≤ 2 * j ^ (-(1 / 3 : ℝ)) := by
    set y : ℝ := j ^ (1 / 3 : ℝ) with hy
    have y0 : 0 < y := Real.rpow_pos_of_pos hj0 _
    have y3 : y ^ 3 = j := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le]; norm_num
    have neg : j ^ (-(1 / 3 : ℝ)) = y⁻¹ := by rw [hy, Real.rpow_neg hj0.le]
    have y32 : 3 / 2 ≤ y := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) y0.le ?_
      rw [y3]; norm_num; linarith
    set z : ℝ := t ^ (1 / 3 : ℝ) with hz
    have z0 : 0 < z := Real.rpow_pos_of_pos t0 _
    have z3 : z ^ 3 = t := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul t0.le]; norm_num
    have zy : z ≤ y := Real.rpow_le_rpow t0.le (by linarith) (by norm_num)
    have eα : α = z ^ 2 / y ^ 3 := by
      have e1 : 1 - j⁻¹ = t / j := by
        have hj' := hj0.ne'
        rw [ht]; field_simp
      rw [hα, e1, Real.rpow_neg t0.le, ← hz, y3, ← z3]
      have hz' := z0.ne'
      have hj' := hj0.ne'
      field_simp
    have aα : α ≤ y⁻¹ := by
      rw [eα, div_le_iff₀ (pow_pos y0 3)]
      have e : y⁻¹ * y ^ 3 = y ^ 2 := by
        have := y0.ne'
        field_simp
      rw [e]
      exact pow_le_pow_left₀ z0.le zy 2
    have bβ : β + β ≤ y⁻¹ := by
      rw [hβ, ← y3, ← two_mul, ← div_eq_mul_inv, div_le_iff₀ (pow_pos y0 3)]
      have e : y⁻¹ * y ^ 3 = y ^ 2 := by
        have := y0.ne'
        field_simp
      rw [e]
      nlinarith
    rw [neg]
    linarith
  have titu : ∀ u, ((1 - j⁻¹) * a u + b u + c u) ^ 2 ≤
      (α + β + β) * (((1 - j⁻¹) * a u) ^ 2 / α + b u ^ 2 / β + c u ^ 2 / β) := by
    intro u
    have h := sq_sum_div_le_sum_sq_div (univ : Finset (Fin 3))
      ![(1 - j⁻¹) * a u, b u, c u] (g := ![α, β, β])
      (fun i _ => by fin_cases i <;> assumption)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    rw [div_le_iff₀ (by positivity)] at h
    exact h.trans_eq (mul_comm _ _)
  rw [sum_congr rfl fun u _ => by rw [split u]]
  refine (sum_le_sum fun u _ => titu u).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div]
  have sumle : (∑ u, ((1 - j⁻¹) * a u) ^ 2) / α + (∑ u, b u ^ 2) / β +
      (∑ u, c u ^ 2) / β ≤ (α + β + β) * X := by
    have d : ∀ (s γ : ℝ), 0 < γ → s ≤ γ ^ 2 * X → s / γ ≤ γ * X := fun s γ hγ hs => by
      rw [div_le_iff₀ hγ]; exact hs.trans_eq (by ring)
    have := d _ α α0 na
    have := d _ β β0 nb
    have := d _ β β0 nc
    rw [add_mul, add_mul]
    linarith
  have s0 : 0 ≤ α + β + β := by positivity
  refine (mul_le_mul_of_nonneg_left sumle s0).trans ?_
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 le 2) X0

lemma norm_transfer {n j : ℕ} (hj : 4 ≤ j) (hjn : 2 * j < n) {G : SimpleGraph (Fin (2 * n))}
    {σ : Perm (Fin (2 * n))} (hσ : σ ∈ Mh Gᶜ) (h : NormBound n (j - 1) G) :
    NormBoundC 2 n j (G ⊔ mg σ) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Mh.1 hσ
  have nadj : ∀ v, ¬G.Adj v (σ v) := fun v => (h3 v).2
  intro x
  have cj : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h0 := h x
  rw [cj] at h0
  refine norm_transfer_aux G σ h1 h2 nadj j (dg n) (pdens n j) (pdens n (j - 1))
    (by exact_mod_cast hj) (by exact_mod_cast (by omega : 18 ≤ 2 * n))
    (by exact_mod_cast (show 0 < dg n by unfold dg; omega))
    (by exact_mod_cast (show dg n ≤ 2 * n by unfold dg; omega)) rfl ?_ x h0
  unfold pdens
  rw [cj]

/-- The density `Z / z` of the `j`-regular graphs with a marked matching, seen from the
`(j-1)`-regular side, has a bounded second moment: Cauchy-Schwarz. -/
lemma nu_bound_aux {N j n : ℕ} (hn : 0 < n) (hN : N = 2 * n) (hj : 1 ≤ j) (hjn : 2 * j < n)
    (hrel : (∑ H ∈ regs N (N - j), ((Z H : ℝ) / zbar N (N - j) - 1) ^ 2) /
      ((regs N (N - j)).card : ℝ) ≤ 1)
    (B : SimpleGraph (Fin N) → Prop) (r : SimpleGraph (Fin N) → ℝ) (ρ : ℝ)
    (hr : ∀ G ∈ regs N (j - 1),
      r G = ((Mh Gᶜ).filter fun σ => B (G ⊔ mg σ)).card / (Mh Gᶜ).card)
    (hsum : ∑ G ∈ regs N (j - 1), r G ≤ ρ * (regs N (j - 1)).card) :
    ∑ G ∈ regs N j, (if B G then (Z G : ℝ) else 0) ≤
      Real.sqrt (2 * ρ) * ∑ G ∈ regs N j, (Z G : ℝ) := by
  have hjN : j ≤ N := by omega
  set D := N - j with hD
  set R' := regs N (j - 1) with hR'
  set RD := regs N D with hRD
  set z := zbar N D with hz
  have z0 : 0 < z := by
    have h := zbar_pos hn (j := D) (by omega) (show D ≤ 2 * n - 1 by omega)
    rwa [← hN] at h
  have card : RD.card = R'.card := by
    have h := sum_compl (N := N) hj hjN fun _ => (1 : ℝ)
    rw [← hD, ← hR', ← hRD, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_one] at h
    exact_mod_cast h.symm
  have zdef : z = (∑ H ∈ RD, (Z H : ℝ)) / RD.card := rfl
  have RD0 : (0 : ℝ) < RD.card := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 => ?_
    rw [zdef, ← h0, div_zero] at z0
    exact lt_irrefl _ z0
  have zsum : ∑ H ∈ RD, (Z H : ℝ) = RD.card * z := by
    rw [zdef, mul_div_cancel₀ _ RD0.ne']
  have zsq : ∑ H ∈ RD, (Z H : ℝ) ^ 2 ≤ 2 * z ^ 2 * RD.card := by
    have h : (∑ H ∈ RD, ((Z H : ℝ) / z - 1) ^ 2) ≤ 1 * (RD.card : ℝ) := by
      rwa [div_le_iff₀ RD0] at hrel
    have e : ∑ H ∈ RD, ((Z H : ℝ) / z - 1) ^ 2 =
        (∑ H ∈ RD, (Z H : ℝ) ^ 2) / z ^ 2 - RD.card := by
      have z' := z0.ne'
      have e1 : ∀ H ∈ RD, ((Z H : ℝ) / z - 1) ^ 2 =
          (Z H : ℝ) ^ 2 / z ^ 2 - 2 / z * (Z H : ℝ) + 1 := fun H _ => by
        field_simp; ring
      rw [sum_congr rfl e1, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, zsum,
        sum_const, nsmul_eq_mul, mul_one]
      field_simp
      ring
    rw [e, sub_le_iff_le_add, div_le_iff₀ (pow_pos z0 2)] at h
    exact h.trans_eq (by ring)
  -- the pairs
  have pairs : ∀ g : SimpleGraph (Fin N) → ℝ, ∑ G ∈ regs N j, g G * (Z G : ℝ) =
      ∑ G ∈ R', ∑ σ ∈ Mh Gᶜ, g (G ⊔ mg σ) := by
    intro g
    rw [hR', ← sum_pairs hj fun G _ => g G]
    refine sum_congr rfl fun G _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm, Z_eq]
  have total : ∑ G ∈ regs N j, (Z G : ℝ) = RD.card * z := by
    have h := pairs fun _ => 1
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
    rw [h, ← zsum, hRD, hD, ← sum_compl hj hjN fun H => (Z H : ℝ)]
    exact sum_congr rfl fun G _ => by rw [Z_eq]
  have lhs : ∑ G ∈ regs N j, (if B G then (Z G : ℝ) else 0) = ∑ G ∈ R', (Z Gᶜ : ℝ) * r G := by
    have h := pairs fun G => if B G then 1 else 0
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h]
    refine sum_congr rfl fun G hG => ?_
    rw [sum_boole, hr G hG, Z_eq]
    rcases Nat.eq_zero_or_pos (Mh Gᶜ).card with h0 | h0
    · rw [card_eq_zero] at h0
      simp [h0]
    · rw [mul_div_cancel₀]
      exact_mod_cast h0.ne'
  have r01 : ∀ G ∈ R', 0 ≤ r G ∧ r G ≤ 1 := by
    intro G hG
    rw [hr G hG]
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)⟩
  have r2 : ∑ G ∈ R', r G ^ 2 ≤ ρ * R'.card := by
    refine (sum_le_sum fun G hG => ?_).trans hsum
    obtain ⟨a, b⟩ := r01 G hG
    rw [sq]; exact mul_le_of_le_one_left a b
  have cs := sum_mul_sq_le_sq_mul_sq R' (fun G => (Z Gᶜ : ℝ)) r
  have zc : ∑ G ∈ R', (Z Gᶜ : ℝ) ^ 2 = ∑ H ∈ RD, (Z H : ℝ) ^ 2 :=
    sum_compl hj hjN fun H => (Z H : ℝ) ^ 2
  rw [zc] at cs
  rw [lhs, total]
  have ρ0 : 0 ≤ ρ := by
    have h : 0 ≤ ρ * R'.card := (sum_nonneg fun _ _ => sq_nonneg _).trans r2
    rw [← card] at h
    exact nonneg_of_mul_nonneg_left h RD0
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg RD0.le z0.le)) (cs.trans ?_)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two ρ0)]
  rw [← card] at r2
  refine (mul_le_mul zsq r2 (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _))).trans_eq ?_
  ring

lemma nu_bound {n j : ℕ} (hn : 0 < n) (hj : 1 ≤ j) (hjn : 2 * j < n)
    (hrel : relVar n (2 * n - j) ≤ 1) (B : SimpleGraph (Fin (2 * n)) → Prop)
    (r : SimpleGraph (Fin (2 * n)) → ℝ) (ρ : ℝ)
    (hr : ∀ G ∈ regs (2 * n) (j - 1),
      r G = ((Mh Gᶜ).filter fun σ => B (G ⊔ mg σ)).card / (Mh Gᶜ).card)
    (hsum : ∑ G ∈ regs (2 * n) (j - 1), r G ≤ ρ * (regs (2 * n) (j - 1)).card) :
    ∑ G ∈ regs (2 * n) j, (if B G then (Z G : ℝ) else 0) ≤
      Real.sqrt (2 * ρ) * ∑ G ∈ regs (2 * n) j, (Z G : ℝ) :=
  nu_bound_aux hn rfl hj hjn hrel B r ρ hr hsum

/-- The mean of `Z` from above, given that the bad part of `E Z` is small. -/
lemma log_bound {α : Type*} (R : Finset α) (hR : R.Nonempty) (Zf P : α → ℝ) (B : α → Prop)
    (M z ν s V : ℝ) (hM : 0 < M) (hz : 0 < z) (hZ : ∑ a ∈ R, Zf a = R.card * z)
    (m : ℝ) (hm : ∑ a ∈ R, P a = R.card * m) (hV : ∑ a ∈ R, (P a - m) ^ 2 ≤ V * R.card)
    (hgood : ∀ a ∈ R, ¬B a → |P a - m| ≤ 1 ∧ 0 ≤ Zf a ∧
      (Zf a = 0 ∨ (0 < Zf a ∧ Real.log (Zf a) - Real.log M - P a ≤ s)))
    (hbad : ∑ a ∈ R, (if B a then Zf a else 0) ≤ ν * ∑ a ∈ R, Zf a) (hν : ν ≤ 1 / 2)
    (hν0 : 0 ≤ ν) : Real.log z - (Real.log M + m) ≤ s + V + 2 * ν := by
  have Rc : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  set ℓ := Real.log z - (Real.log M + m) with hℓ
  have ez : z = M * Real.exp m * Real.exp ℓ := by
    rw [mul_assoc, ← Real.exp_add, hℓ,
      show m + (Real.log z - (Real.log M + m)) = Real.log z - Real.log M by ring, Real.exp_sub,
      Real.exp_log hz, Real.exp_log hM]
    field_simp
  have pt : ∀ a ∈ R, (if B a then 0 else Zf a) ≤
      M * Real.exp m * Real.exp s * (1 + (P a - m) + (P a - m) ^ 2) := by
    intro a ha
    have pos : 0 ≤ 1 + (P a - m) + (P a - m) ^ 2 := by
      nlinarith [sq_nonneg (P a - m + 1 / 2)]
    have c0 : 0 ≤ M * Real.exp m * Real.exp s := by positivity
    split_ifs with hB
    · exact mul_nonneg c0 pos
    obtain ⟨hΔ, h0, h⟩ := hgood a ha hB
    rcases h with h | ⟨hp, h⟩
    · rw [h]; exact mul_nonneg c0 pos
    have e1 : Zf a ≤ M * Real.exp m * Real.exp s * Real.exp (P a - m) := by
      have : Real.log (Zf a) ≤ Real.log M + m + s + (P a - m) := by linarith
      have := (Real.log_le_iff_le_exp hp).1 this
      rwa [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hM] at this
    have e2 : Real.exp (P a - m) ≤ 1 + (P a - m) + (P a - m) ^ 2 := by
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hΔ)).2
      linarith
    exact e1.trans (mul_le_mul_of_nonneg_left e2 c0)
  have total := sum_le_sum pt
  have lhs : ∑ a ∈ R, (if B a then 0 else Zf a) =
      ∑ a ∈ R, Zf a - ∑ a ∈ R, (if B a then Zf a else 0) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by split_ifs <;> ring
  have rhs : ∑ a ∈ R, M * Real.exp m * Real.exp s * (1 + (P a - m) + (P a - m) ^ 2) ≤
      M * Real.exp m * Real.exp s * (R.card * (1 + V)) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, hm,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    nlinarith
  have key : Real.exp ℓ * (1 - ν) ≤ Real.exp s * (1 + V) := by
    have h1 := (lhs ▸ total).trans rhs
    have h2 : R.card * z * (1 - ν) ≤ M * Real.exp m * Real.exp s * (R.card * (1 + V)) := by
      rw [hZ] at h1 hbad
      nlinarith
    have c : 0 < (R.card : ℝ) * (M * Real.exp m) := mul_pos Rc (mul_pos hM (Real.exp_pos _))
    refine le_of_mul_le_mul_left ?_ c
    calc (R.card : ℝ) * (M * Real.exp m) * (Real.exp ℓ * (1 - ν))
        = R.card * z * (1 - ν) := by rw [ez]; ring
      _ ≤ _ := h2
      _ = (R.card : ℝ) * (M * Real.exp m) * (Real.exp s * (1 + V)) := by ring
  have V0 : 0 ≤ V := by
    have h : 0 ≤ V * R.card := (sum_nonneg fun _ _ => sq_nonneg _).trans hV
    exact nonneg_of_mul_nonneg_left h Rc
  have nu1 : 0 < 1 - ν := by linarith
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) nu1) key
  rw [Real.log_mul (Real.exp_pos _).ne' nu1.ne', Real.log_mul (Real.exp_pos _).ne'
    (by linarith : (1 : ℝ) + V ≠ 0), Real.log_exp, Real.log_exp] at h
  have a := Real.log_le_sub_one_of_pos (show 0 < 1 + V by linarith)
  have b := Real.one_sub_inv_le_log_of_pos nu1
  have c : -(2 * ν) ≤ 1 - (1 - ν)⁻¹ := by
    have e : 1 - (1 - ν)⁻¹ = -(ν / (1 - ν)) := by
      have := nu1.ne'
      field_simp
      ring
    rw [e, neg_le_neg_iff, div_le_iff₀ nu1]
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **`MeanUpper`** for all large truncation orders. -/
theorem meanUpper : ∃ L0 : ℕ, ∀ L ≥ L0, MeanUpper L := by
  obtain ⟨η, hη, L0, CZ, hz2⟩ := zeroFreeAt2_of_disc (zeroFreeDisc2_of_rook rookDisc2)
  obtain ⟨η', hη', L1, CZ', hz1⟩ :=
    zeroFreeAt_of_disc (zeroFreeDisc_of_rook ClusterExpansion.rookDisc)
  refine ⟨max L0 L1, fun L hL => ?_⟩
  have zf := hz2 L ((le_max_left _ _).trans hL)
  have zf1 := hz1 L ((le_max_right _ _).trans hL)
  obtain ⟨Cd, hd⟩ := half_main Inclusion.inclusionExpansion Cumulants.templates η' hη' L CZ' zf1
  obtain ⟨K, v, F, _, hF, CT0, hT⟩ := Cumulants.templates L
  set CT := max CT0 0 with hCT
  have CT00 : 0 ≤ CT := le_max_right _ _
  obtain ⟨Dc, hDc, hdisp⟩ := disp_comb K v F hF CT CT00
  obtain ⟨Cv, hCv, hvar⟩ := taylor_variance L
  obtain ⟨Cn, hCn, htail⟩ := normTail 1 one_pos 4
  choose Bs hBs hshift using fun i => mean_shift (F i) (hF i) CT CT00
  choose Bn hBn hnew using fun i => new_moment (F i) (hF i)
  set τ : ℝ := 3 * ((K : ℝ) + 1) with hτ
  have τ0 : 0 < τ := by positivity
  set A4 : ℝ := ∑ i, τ ^ 4 * Bn i * CT ^ 4 with hA4
  have A40 : 0 ≤ A4 := sum_nonneg fun i _ => by have := hBn i; positivity
  set A3 : ℝ := 72 * Dc + A4 with hA3
  have A30 : 0 ≤ A3 := by positivity
  set Bsum : ℝ := ∑ i, Bs i with hBsum
  set W : ℝ := max CZ 0 + max Cd 0 + Cv + 2 * Real.sqrt (2 * Cn) + 2 * Real.sqrt (2 * A3)
    with hW
  have W0 : 0 ≤ W := by
    have := le_max_right CZ 0
    have := le_max_right Cd 0
    positivity
  set h32 : ℕ → ℝ := fun j => ((j : ℝ) ^ (3 / 2 : ℝ))⁻¹ with h32def
  have h320 : ∀ j, 0 ≤ h32 j := fun j => by simp only [h32def]; positivity
  have hsum : Summable h32 := Real.summable_nat_rpow_inv.2 (by norm_num)
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  set r32 : ℕ → ℝ := fun n => ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) with hr32
  have r320 : ∀ n, 0 ≤ r32 n := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨fun n j => W * (r32 n + h32 j), fun n j => mul_nonneg W0 (add_nonneg (r320 _) (h320 _)),
    ?_, ?_⟩
  · have t1 : Tendsto (fun n => ∑' i, h32 (i + bsize n)) atTop (𝓝 0) :=
      (tendsto_sum_nat_add h32).comp tendsto_bsize
    have t2 : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hNt
    have lim := (t2.add t1).const_mul W
    simp only [add_zero, mul_zero] at lim
    refine squeeze_zero (fun n => sum_nonneg fun j _ =>
      mul_nonneg W0 (add_nonneg (r320 _) (h320 _))) (fun n => ?_) lim
    rw [← mul_sum, sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) W0
    · rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have N0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
      have e : ((2 * n : ℕ) : ℝ) * r32 n = ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        simp only [hr32]
        nth_rewrite 1 [← Real.rpow_one ((2 * n : ℕ) : ℝ)]
        rw [← Real.rpow_add N0]; norm_num
      rw [← e]
      refine mul_le_mul_of_nonneg_right ?_ (r320 _)
      exact_mod_cast (by omega : n - bsize n ≤ 2 * n)
    · have hsub : Ico (bsize n) n ⊆ (range n).image (fun i => i + bsize n) := by
        intro j hj
        rw [mem_Ico] at hj
        exact mem_image.2 ⟨j - bsize n, mem_range.2 (by omega), by omega⟩
      refine (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => h320 j).trans ?_
      rw [sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
      exact ((summable_nat_add_iff (bsize n)).2 hsum).sum_le_tsum _ fun i _ => h320 _
  set Em := univ.sup fun i => (F i).edgeFinset.card with hEm
  have hrel : ∀ᶠ n : ℕ in atTop, max Cd 0 * r32 n ≤ 1 := by
    have h : Tendsto (fun n => max Cd 0 * r32 n) atTop (𝓝 0) := by
      simp only [hr32]
      simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp
        hNt).const_mul (max Cd 0)
    exact h.eventually_le_const one_pos
  have hsmallν : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (2 * Cn) * (((2 * n : ℕ) : ℝ) ^ 2)⁻¹ +
        Real.sqrt (2 * A3) * ((bsize n : ℝ))⁻¹ ≤ 1 / 2 := by
    have a : Tendsto (fun n : ℕ => (((2 * n : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hNt)
    have b : Tendsto (fun n : ℕ => ((bsize n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
    have t := (a.const_mul (Real.sqrt (2 * Cn))).add (b.const_mul (Real.sqrt (2 * A3)))
    simp only [mul_zero, add_zero] at t
    exact t.eventually_le_const (by norm_num)
  have hBj : ∀ᶠ n : ℕ in atTop, 3 * Bsum + 4 ≤ (bsize n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_bsize).eventually_ge_atTop _
  filter_upwards [zf, hd, hT, hdisp, hvar, htail, eventually_all.2 hshift, eventually_all.2 hnew,
    hrel, hsmallν, hBj, eventually_ge_atTop (64 * Em + 64)]
    with n hzf hdn hTn hdispn hvarn htailn hshiftn hnewn hreln hsν hBjn hnE j hbj hjn
  have hn0 : 0 < n := by omega
  have hb4 : 4 ≤ bsize n := by
    have : (4 : ℝ) ≤ bsize n := by
      have : 0 ≤ Bsum := sum_nonneg fun i _ => hBs i
      linarith
    exact_mod_cast this
  have hj4 : 4 ≤ j := hb4.trans hbj
  have hj1 : 1 ≤ j := by omega
  have hjd : j ≤ dg n := by unfold dg; omega
  have hj2 : j + 2 ≤ 2 * n := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  obtain ⟨κ, c, hc, hP⟩ := hTn j hbj hjd
  have hNr : (64 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 64 ≤ 2 * n)
  have N0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by linarith
  rcases Nat.lt_or_ge (2 * j) n with half | half
  swap
  · have h := (hdn j half hjd).2
    have h1 : Real.log (zbar (2 * n) j) - (Real.log (((matchings (2 * n)).card : ℝ) *
        pdens n j ^ n) + Emu (2 * n) j (Ptaylor L n j)) ≤ W * r32 n := by
      refine (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right ?_ (r320 n)))
      have := le_max_left Cd 0
      have := le_max_right CZ 0
      have := Real.sqrt_nonneg (2 * Cn)
      have := Real.sqrt_nonneg (2 * A3)
      rw [hW]; linarith
    have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h320 j) : r32 n ≤ r32 n + h32 j) W0
    linarith
  -- the sparse degrees
  set m := Emu (2 * n) j (Ptaylor L n j) with hm
  set R := regs (2 * n) j with hR
  set R' := regs (2 * n) (j - 1) with hR'
  have hzpos : 0 < zbar (2 * n) j := zbar_pos hn0 hj1 hjd
  have hRne : R.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    unfold zbar Emu at hzpos
    rw [← hR, h0] at hzpos
    simp at hzpos
  have Rc : (0 : ℝ) < R.card := by exact_mod_cast hRne.card_pos
  have hpre : 0 < zbar (2 * n) (j - 1) := zbar_pos hn0 (by omega) (show j - 1 ≤ 2 * n - 1 by omega)
  have R'c : (0 : ℝ) < R'.card := by
    have : R'.Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      unfold zbar Emu at hpre
      rw [← hR', h0] at hpre
      simp at hpre
    exact_mod_cast this.card_pos
  set Mc : ℝ := ((matchings (2 * n)).card : ℝ) * pdens n j ^ n with hMc
  have hp0 : 0 < pdens n j := by
    unfold pdens
    exact div_pos hj0 (by exact_mod_cast (show 0 < dg n by unfold dg; omega))
  have hM : (matchings (2 * n)).card ≠ 0 := (Entropy.card_matchings_pos hn0).ne'
  have Mc0 : 0 < Mc := mul_pos (by exact_mod_cast Entropy.card_matchings_pos hn0) (pow_pos hp0 _)
  set e4 : ℝ := (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ with he4
  have he40 : 0 ≤ e4 := by positivity
  set B : SimpleGraph (Fin (2 * n)) → Prop := fun G =>
    ¬NormBoundC 2 n j G ∨ 1 < |Ptaylor L n j G - m| with hB
  -- the Taylor polynomial under `μ_{j-1}`
  set E' : Fin K → ℝ := fun i => Emu (2 * n) (j - 1) (inj (F i)) with hE'
  set E : Fin K → ℝ := fun i => Emu (2 * n) j (inj (F i)) with hE
  set X : SimpleGraph (Fin (2 * n)) → ℝ :=
    fun G => ∑ i, c i * inj (F i) G - ∑ i, c i * E' i with hX
  have meanP : m = κ + ∑ i, c i * E i := by
    have s : ∑ G ∈ R, Ptaylor L n j G = R.card * κ + ∑ i, c i * ∑ G ∈ R, inj (F i) G := by
      rw [sum_congr rfl hP, sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
      exact congrArg _ (sum_congr rfl fun i _ => (mul_sum _ _ _).symm)
    rw [hm]
    unfold Emu
    rw [← hR, s, add_div, mul_div_cancel_left₀ _ Rc.ne', sum_div]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [hE]; unfold Emu; rw [← hR, mul_div_assoc]
  have hc' : ∀ i, |c i| * ((2 * n : ℕ) : ℝ) ^ Nat.card (F i).ConnectedComponent *
      (j : ℝ) ^ (F i).edgeFinset.card ≤ CT * (2 * n : ℕ) := fun i =>
    (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have shift : |∑ i, c i * E' i - ∑ i, c i * E i| ≤ 1 / 3 := by
    rw [← sum_sub_distrib]
    have each : ∀ i ∈ univ, |c i * E' i - c i * E i| ≤ Bs i * (j : ℝ)⁻¹ := by
      intro i _
      rw [← mul_sub, abs_mul]
      exact hshiftn i j (by omega) hj2 (c i) (hc' i)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
    rw [← sum_mul, ← hBsum, ← div_eq_mul_inv, div_le_iff₀ hj0]
    have : (bsize n : ℝ) ≤ j := by exact_mod_cast hbj
    linarith
  have X2 : ∑ G ∈ R', X G ^ 2 ≤ 8 * Dc * ((j : ℝ)⁻¹) ^ 3 * R'.card := by
    have hcj : ∀ i, |c i| * ((2 * n : ℕ) : ℝ) ^ Nat.card (F i).ConnectedComponent *
        ((j - 1 : ℕ) : ℝ) ^ (F i).edgeFinset.card ≤ CT * (2 * n : ℕ) := fun i =>
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.sub_le j 1) _) (by positivity)).trans (hc' i)
    obtain ⟨c0, h0⟩ := hdispn (j - 1) (by omega) (by omega) c hcj
    have mean : ∑ G ∈ R', X G ^ 2 ≤ ∑ G ∈ R', (∑ i, c i * inj (F i) G - c0) ^ 2 := by
      have z : ∑ G ∈ R', X G = 0 := by
        have s : ∑ G ∈ R', ∑ i, c i * inj (F i) G = R'.card * ∑ i, c i * E' i := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, hE']; unfold Emu; rw [← hR']
          have := R'c.ne'
          field_simp
        simp only [hX]
        rw [sum_sub_distrib, s, sum_const, nsmul_eq_mul, sub_self]
      set m' := ∑ i, c i * E' i with hm'
      have e : ∀ G ∈ R', (∑ i, c i * inj (F i) G - c0) ^ 2 =
          X G ^ 2 + 2 * (m' - c0) * X G + (m' - c0) ^ 2 := fun G _ => by
        simp only [hX]; ring
      rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, z, mul_zero, add_zero]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    refine (mean.trans h0).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have inv : ((j - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (j : ℝ)⁻¹ := by
      have cj : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
      have : (4 : ℝ) ≤ j := by exact_mod_cast hj4
      rw [cj, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) hj0]
      linarith
    have inv3 := pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg _)) inv 3
    rw [mul_pow] at inv3
    exact (mul_le_mul_of_nonneg_left inv3 hDc).trans_eq (by ring)
  -- the pairs
  set r : SimpleGraph (Fin (2 * n)) → ℝ := fun G =>
    ((Mh Gᶜ).filter fun σ => B (G ⊔ mg σ)).card / (Mh Gᶜ).card with hr
  set bad : SimpleGraph (Fin (2 * n)) → ℝ := fun G =>
    if NormBoundC 1 n (j - 1) G then 0 else 1 with hbad
  set r4 : Fin K → SimpleGraph (Fin (2 * n)) → ℝ := fun i G =>
    (∑ σ ∈ Mh Gᶜ, newc (F i) G σ ^ 4) / (Mh Gᶜ).card with hr4
  have r40 : ∀ i G, 0 ≤ r4 i G := fun i G =>
    div_nonneg (sum_nonneg fun _ _ => pow_nonneg (newc_nonneg _ _ _) _) (Nat.cast_nonneg _)
  have bad0 : ∀ G, 0 ≤ bad G := fun G => by simp only [hbad]; split_ifs <;> norm_num
  have c4 : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x => by positivity
  have pointwise : ∀ G ∈ R', r G ≤ bad G + 9 * X G ^ 2 + ∑ i, τ ^ 4 * c i ^ 4 * r4 i G := by
    intro G hG
    have pos : 0 ≤ bad G + 9 * X G ^ 2 + ∑ i, τ ^ 4 * c i ^ 4 * r4 i G :=
      add_nonneg (add_nonneg (bad0 G) (mul_nonneg (by norm_num) (sq_nonneg _)))
        (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (c4 _) (c4 _)) (r40 i G))
    rcases Nat.eq_zero_or_pos (Mh Gᶜ).card with h0 | h0
    · simp only [hr]
      rw [h0, Nat.cast_zero, div_zero]
      exact pos
    have hc0 : (0 : ℝ) < (Mh Gᶜ).card := by exact_mod_cast h0
    have pt : ∀ σ ∈ Mh Gᶜ, (if B (G ⊔ mg σ) then (1 : ℝ) else 0) ≤
        bad G + 9 * X G ^ 2 + ∑ i, τ ^ 4 * c i ^ 4 * newc (F i) G σ ^ 4 := by
      intro σ hσ
      have s0 : 0 ≤ ∑ i, τ ^ 4 * c i ^ 4 * newc (F i) G σ ^ 4 :=
        sum_nonneg fun i _ => mul_nonneg (mul_nonneg (c4 _) (c4 _)) (c4 _)
      have x0 : 0 ≤ 9 * X G ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have b0 := bad0 G
      split_ifs with hBσ
      swap
      · linarith
      by_cases hnb : NormBoundC 1 n (j - 1) G
      swap
      · have : bad G = 1 := if_neg hnb
        linarith
      have hmem := (add_mem hj1 hG hσ).1
      have nb2 := norm_transfer hj4 half hσ ((normBoundC_one G).1 hnb)
      have big : 1 < |Ptaylor L n j (G ⊔ mg σ) - m| := hBσ.resolve_left (not_not.2 nb2)
      by_cases hx : 1 / 3 < |X G|
      · have h9 : 1 ≤ 9 * X G ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 3) hx.le 2
          rw [sq_abs] at this
          linarith
        linarith
      have some : ∃ i, 1 < τ * |c i| * newc (F i) G σ := by
        by_contra hall
        push Not at hall
        have e : Ptaylor L n j (G ⊔ mg σ) - m =
            X G + (∑ i, c i * E' i - ∑ i, c i * E i) + ∑ i, c i * newc (F i) G σ := by
          rw [hP _ hmem, meanP]
          simp only [hX]
          rw [sum_congr rfl fun i _ => by rw [inj_add, mul_add], sum_add_distrib]
          ring
        have small : |∑ i, c i * newc (F i) G σ| ≤ 1 / 3 := by
          have each : ∀ i ∈ univ, |c i * newc (F i) G σ| ≤ τ⁻¹ := by
            intro i _
            rw [abs_mul, abs_of_nonneg (newc_nonneg _ _ _), inv_eq_one_div, le_div_iff₀ τ0,
              mul_comm, ← mul_assoc]
            exact hall i
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv,
            div_le_iff₀ τ0, hτ]
          linarith
        have h1 := abs_add_le (X G + (∑ i, c i * E' i - ∑ i, c i * E i))
          (∑ i, c i * newc (F i) G σ)
        have h2 := abs_add_le (X G) (∑ i, c i * E' i - ∑ i, c i * E i)
        rw [← e] at h1
        linarith [not_lt.1 hx]
      obtain ⟨i, hi⟩ := some
      have h1 : 1 ≤ τ ^ 4 * c i ^ 4 * newc (F i) G σ ^ 4 := by
        have h := one_le_pow₀ (n := 4) hi.le
        rw [mul_pow, mul_pow] at h
        have e : |c i| ^ 4 = c i ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rwa [e] at h
      have h2 := single_le_sum (f := fun i => τ ^ 4 * c i ^ 4 * newc (F i) G σ ^ 4)
        (fun i _ => mul_nonneg (mul_nonneg (c4 _) (c4 _)) (c4 _)) (mem_univ i)
      linarith
    have h := sum_le_sum pt
    rw [sum_boole, sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, sum_comm] at h
    simp only [hr]
    rw [div_le_iff₀ hc0]
    refine h.trans_eq ?_
    rw [add_mul, add_mul, sum_mul]
    congr 1
    · ring
    refine sum_congr rfl fun i _ => ?_
    simp only [hr4]
    rw [← mul_sum, mul_assoc (τ ^ 4 * c i ^ 4), div_mul_cancel₀ _ hc0.ne']
  have badsum : ∑ G ∈ R', bad G ≤ Cn * e4 * R'.card := by
    have h := htailn (j - 1) (by omega) (show j - 1 ≤ 2 * n - 1 by omega)
    unfold Emu at h
    rw [← hR', div_le_iff₀ R'c] at h
    exact h
  have four : ∑ G ∈ R', ∑ i, τ ^ 4 * c i ^ 4 * r4 i G ≤ A4 * ((j : ℝ)⁻¹) ^ 4 * R'.card := by
    rw [sum_comm, hA4, sum_mul, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    have h := hnewn i j (by omega) half
    rw [← hR'] at h
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg (c4 _) (c4 _))).trans ?_
    set χ := Nat.card (F i).ConnectedComponent with hχ
    set e := (F i).edgeFinset.card with he
    set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
    have key : |c i| * (N ^ χ / N) * (j : ℝ) ^ e ≤ CT := by
      have h := hc' i
      rw [← hχ, ← he] at h
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ N0]
      exact h
    have key4 := pow_le_pow_left₀ (by positivity) key 4
    have e4' : (|c i| * (N ^ χ / N) * (j : ℝ) ^ e) ^ 4 =
        c i ^ 4 * (j : ℝ) ^ (4 * e) * (N ^ χ / N) ^ 4 := by
      have a : |c i| ^ 4 = c i ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [mul_pow, mul_pow, a, mul_comm 4 e, pow_mul]; ring
    rw [e4'] at key4
    have := mul_le_mul_of_nonneg_left key4 (show 0 ≤ τ ^ 4 * Bn i * ((j : ℝ)⁻¹) ^ 4 * R'.card by
      have := hBn i
      positivity)
    exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
  set ρ : ℝ := Cn * e4 + A3 * ((j : ℝ)⁻¹) ^ 3 with hρ
  have rsum : ∑ G ∈ R', r G ≤ ρ * R'.card := by
    refine (sum_le_sum pointwise).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
    have j4 : ((j : ℝ)⁻¹) ^ 4 ≤ ((j : ℝ)⁻¹) ^ 3 :=
      pow_le_pow_of_le_one (inv_nonneg.2 hj0.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hj1))
        (by norm_num)
    have h4 := four.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j4 A40)
      (Nat.cast_nonneg _))
    refine (add_le_add (add_le_add badsum (mul_le_mul_of_nonneg_left X2 (by norm_num)))
      h4).trans_eq ?_
    rw [hρ, hA3]; ring
  have relD : relVar n (2 * n - j) ≤ 1 := by
    have h := (hdn (2 * n - j) (by omega) (show 2 * n - j ≤ 2 * n - 1 by omega)).1
    exact h.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (r320 n)).trans hreln)
  have nu := nu_bound hn0 hj1 half relD B r ρ (fun G _ => by simp only [hr]; congr) rsum
  set ν := Real.sqrt (2 * ρ) with hνd
  have νle : ν ≤ Real.sqrt (2 * Cn) * (((2 * n : ℕ) : ℝ) ^ 2)⁻¹ + Real.sqrt (2 * A3) * h32 j := by
    have a : ((((2 * n : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 = e4 := by rw [he4, inv_pow, ← pow_mul]
    have b : h32 j ^ 2 = ((j : ℝ)⁻¹) ^ 3 := by
      simp only [h32def, inv_pow]
      rw [← Real.rpow_natCast ((j : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hj0.le,
        show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hνd, Real.sqrt_le_left (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (inv_nonneg.2 (sq_nonneg _))) (mul_nonneg (Real.sqrt_nonneg _) (h320 j)))]
    have s1 : Real.sqrt (2 * Cn) ^ 2 = 2 * Cn := Real.sq_sqrt (by positivity)
    have s2 : Real.sqrt (2 * A3) ^ 2 = 2 * A3 := Real.sq_sqrt (by positivity)
    have c0 : 0 ≤ 2 * (Real.sqrt (2 * Cn) * (((2 * n : ℕ) : ℝ) ^ 2)⁻¹) *
        (Real.sqrt (2 * A3) * h32 j) :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _)
        (inv_nonneg.2 (sq_nonneg _)))) (mul_nonneg (Real.sqrt_nonneg _) (h320 j))
    rw [add_sq, mul_pow, mul_pow, s1, s2, a, b, hρ]
    linarith
  have h32b : h32 j ≤ ((bsize n : ℝ))⁻¹ := by
    have hb0 : (0 : ℝ) < bsize n := by exact_mod_cast (by omega : 0 < bsize n)
    have h1 : (bsize n : ℝ) ≤ j := by exact_mod_cast hbj
    have h2 : (j : ℝ) ≤ (j : ℝ) ^ (3 / 2 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one (j : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj1) (by norm_num)
    exact inv_anti₀ hb0 (h1.trans h2)
  have ν12 : ν ≤ 1 / 2 := νle.trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h32b (Real.sqrt_nonneg _))).trans hsν)
  have main := log_bound R hRne (fun G => (Z G : ℝ)) (Ptaylor L n j) B Mc (zbar (2 * n) j) ν
    (max CZ 0 * e4) (Cv * ((j : ℝ)⁻¹) ^ 3) Mc0 hzpos
    (by unfold zbar Emu; rw [← hR, mul_div_cancel₀ _ Rc.ne']) m
    (by rw [hm]; unfold Emu; rw [← hR, mul_div_cancel₀ _ Rc.ne'])
    (by
      have h := hvarn j hbj hjd hj2
      unfold Emu at h
      rw [← hR, div_le_iff₀ Rc] at h
      exact h)
    (fun G hG hnB => by
      rw [hB] at hnB
      push Not at hnB
      refine ⟨hnB.2, Nat.cast_nonneg _, ?_⟩
      obtain ⟨_, happ⟩ := hzf j hbj hjd G hG hnB.1
      have eZ : (Z G : ℝ) = Mc * (Wpoly G (pdens n j)).eval 1 := Wpoly_eval_one G hp0.ne' hM
      rcases (Nat.cast_nonneg (α := ℝ) (Z G)).eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      have Wpos : 0 < (Wpoly G (pdens n j)).eval 1 := by
        rw [eZ] at h0
        exact pos_of_mul_pos_right h0 Mc0.le
      refine Or.inr ⟨h0, ?_⟩
      rw [eZ, Real.log_mul Mc0.ne' Wpos.ne']
      have := (abs_le.1 happ).2
      have h9 := mul_le_mul_of_nonneg_right (le_max_left CZ 0) he40
      have e : Real.log Mc + Real.log ((Wpoly G (pdens n j)).eval 1) - Real.log Mc -
          Ptaylor L n j G = Real.log ((Wpoly G (pdens n j)).eval 1) - Ptaylor L n j G := by ring
      rw [e]
      exact this.trans h9)
    nu ν12 (Real.sqrt_nonneg _)
  -- collect the errors
  refine sub_le_iff_le_add'.1 (main.trans ?_)
  have e1 : e4 ≤ r32 n := by
    have : e4 = ((2 * n : ℕ) : ℝ) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg N0.le, he4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have e2 : (((2 * n : ℕ) : ℝ) ^ 2)⁻¹ ≤ r32 n := by
    have : (((2 * n : ℕ) : ℝ) ^ 2)⁻¹ = ((2 * n : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg N0.le, Real.rpow_two]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have e3 : ((j : ℝ)⁻¹) ^ 3 ≤ h32 j := by
    simp only [h32def, inv_pow]
    refine inv_anti₀ (Real.rpow_pos_of_pos hj0 _) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj1) (by norm_num)
  have a1 := mul_le_mul_of_nonneg_left e1 (le_max_right CZ 0)
  have a2 := mul_le_mul_of_nonneg_left e3 hCv
  have a3 := νle.trans (add_le_add (mul_le_mul_of_nonneg_left e2 (Real.sqrt_nonneg _)) le_rfl)
  have s1 := Real.sqrt_nonneg (2 * Cn)
  have s2 := Real.sqrt_nonneg (2 * A3)
  have m1 := le_max_right CZ 0
  have m2 := le_max_right Cd 0
  have r0 := r320 n
  have h0 := h320 j
  rw [hW]
  nlinarith [mul_nonneg m1 h0, mul_nonneg m2 r0, mul_nonneg m2 h0, mul_nonneg hCv r0,
    mul_nonneg s1 h0, mul_nonneg s2 r0]

/-- **`Concentration`**. -/
theorem concentration : Concentration :=
  concentration_of_meanUpper normTailRegular meanUpper

end

end OneFactorizations.MeanBound
