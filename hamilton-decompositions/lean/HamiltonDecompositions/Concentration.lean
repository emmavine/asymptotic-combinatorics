module

public import HamiltonDecompositions.ConcentrationDense
public import OneFactorizations.CentredMoments.Conc

/-!
# Concentration of the number of Hamilton cycles in a uniform `2j`-regular graph

The step `StepConcentration`: `∑_{b ≤ j ≤ n} E |Z / z_{2j} - 1| → 0` from the prescribed edges, the norm tail, the
zero-free disc and the form of the Taylor polynomial. The dense degrees are `n ≤ 4 j` (`ConcentrationDense.lean`); a larger
range than the `n ≤ 2 j` of the first written proof. For `4 j < n` a `2j`-regular graph
with a marked Hamilton cycle is written `G' ⊔ σ`; Cauchy-Schwarz and the dense relative variance at the degree `2 (n - j + 1)`
reduce the bad part of `E Z` to probabilities for a uniform `G'` of degree `2j - 2`. Port of `MeanBound/Main.lean` and
`CentredMoments/Conc.lean` of the project `oneFactorizations`.
-/

@[expose] public section

namespace HamiltonDecompositions.Conc

open Finset Filter
open OneFactorizations (regs Emu Ymat)
open OneFactorizations.Sequential (inj Cyc)
open OneFactorizations.CentredMoments (Disp abs_dev_le)
open HamiltonDecompositions.Low (PM mem_PM card_PM mem_PM_compl sdiff_mem sup_sdiff_mem sup_regs sdiff_regs)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open TwoFactorizations.Conc (expansion_small var_inj_half normBound_mono eventually_norm_tail2 normBound_of_nice half_norm_tail)
open scoped Classical Topology

noncomputable section

/-! ## A marked Hamilton cycle -/

/-- The norm bound of `G` with `j - 1` colours gives the doubled bound for `G ⊔ σ`, `σ` a Hamilton cycle, with `j` colours. -/
lemma norm_transfer_aux {N : ℕ} (G : SimpleGraph (Fin N)) (σ : SimpleGraph (Fin N))
    (hσ : σ ∈ hams N) (nadj : ∀ u v, σ.Adj u v → ¬G.Adj u v)
    (j d p p' : ℝ) (hj4 : 4 ≤ j) (hNr : 18 ≤ (N : ℝ)) (hd : 0 < d) (hdN : 2 * d ≤ N)
    (pv : p = j / d) (p'v : p' = (j - 1) / d) (x : Fin N → ℝ)
    (h0 : ∑ u, (∑ v, Ymat G p' u v / (N : ℕ) * x v) ^ 2 ≤
      ((j - 1) ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2) :
    ∑ u, (∑ v, Ymat (G ⊔ σ) p u v / (N : ℕ) * x v) ^ 2 ≤
      (2 * j ^ (-(1 / 3 : ℝ))) ^ 2 * ∑ u, x u ^ 2 := by
  have N0 : (0 : ℝ) < N := by linarith
  have hj0 : 0 < j := by linarith
  have p0 : 0 < p := by rw [pv]; exact div_pos hj0 hd
  have p'0 : 0 < p' := by rw [p'v]; exact div_pos (by linarith) hd
  set X := ∑ u, x u ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  set a : Fin N → ℝ := fun u => ∑ v, Ymat G p' u v / (N : ℕ) * x v with ha
  set b : Fin N → ℝ := fun u => -((∑ v, x v) - x u) / (j * N) with hb
  set c : Fin N → ℝ := fun u => (∑ v ∈ univ.filter (σ.Adj u), x v) / (p * N) with hc
  have split : ∀ u, ∑ v, Ymat (G ⊔ σ) p u v / (N : ℕ) * x v =
      (1 - j⁻¹) * a u + b u + c u := by
    intro u
    have entry : ∀ v, Ymat (G ⊔ σ) p u v / (N : ℕ) * x v =
        (1 - j⁻¹) * (Ymat G p' u v / (N : ℕ) * x v) -
          ((x v - if u = v then x v else 0) / (j * N)) +
          (if σ.Adj u v then x v else 0) / (p * N) := by
      intro v
      unfold Ymat
      rcases eq_or_ne u v with rfl | huv
      · rw [if_pos rfl, if_pos rfl, if_pos rfl, if_neg (σ.loopless.irrefl u)]; simp
      rw [if_neg huv, if_neg huv, if_neg huv, sub_zero]
      have adj : (G ⊔ σ).Adj u v ↔ G.Adj u v ∨ σ.Adj u v := SimpleGraph.sup_adj _ _ _ _
      have both : G.Adj u v → ¬σ.Adj u v := fun g e => nadj u v e g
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
      by_cases hs : σ.Adj u v
      · rw [if_pos (adj.2 (Or.inr hs)), if_neg hg, if_pos hs, pv]
        field_simp
        ring
      · rw [if_neg (fun k => (adj.1 k).elim hg hs), if_neg hg, if_neg hs]
        field_simp
        ring
    rw [sum_congr rfl fun v _ => entry v, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_div, ← sum_div, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ u), ← sum_filter]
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
    have deg : ∀ u, (univ.filter (σ.Adj u)).card = 2 := mem_regs.1 (hams_sub hσ)
    have s4 : ∑ u, (∑ v ∈ univ.filter (σ.Adj u), x v) ^ 2 ≤ 4 * X := by
      have each : ∀ u ∈ (univ : Finset (Fin N)), (∑ v ∈ univ.filter (σ.Adj u), x v) ^ 2 ≤
          2 * ∑ v, if σ.Adj u v then x v ^ 2 else 0 := by
        intro u _
        have h := sq_sum_le_card_mul_sum_sq (s := univ.filter (σ.Adj u)) (f := x)
        rw [deg u] at h
        rw [← sum_filter]
        exact_mod_cast h
      refine (sum_le_sum each).trans_eq ?_
      rw [← mul_sum, sum_comm, hX]
      have col : ∀ v : Fin N, (∑ u, if σ.Adj u v then x v ^ 2 else 0) = 2 * x v ^ 2 := by
        intro v
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have : univ.filter (fun u => σ.Adj u v) = univ.filter (σ.Adj v) := by
          ext u; simp [σ.adj_comm]
        rw [this, deg v]; norm_num
      rw [sum_congr rfl fun v _ => col v, ← mul_sum]; ring
    have e : ∑ u, c u ^ 2 = (∑ u, (∑ v ∈ univ.filter (σ.Adj u), x v) ^ 2) / (p * N) ^ 2 := by
      simp only [hc, div_pow]
      rw [← sum_div]
    have pN : 2 * j ≤ p * N := by
      rw [pv, div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hdN hj0.le]
    rw [e, div_le_iff₀ (pow_pos (by linarith) 2)]
    refine s4.trans ?_
    have h2 := pow_le_pow_left₀ (by linarith) pN 2
    have h3 : β ^ 2 * (2 * j) ^ 2 = 4 := by
      have hj' := hj0.ne'
      rw [hβ]; field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ β ^ 2 * X by positivity)
    calc 4 * X = β ^ 2 * X * (2 * j) ^ 2 := by rw [← h3]; ring
      _ ≤ _ := h4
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

lemma norm_transfer {n j : ℕ} (hj : 4 ≤ j) (hjn : 4 * j < n) {G σ : SimpleGraph (Fin (2 * n + 1))}
    (hσ : σ ∈ PM Gᶜ) (h : NormBound 1 n (j - 1) G) : NormBound 2 n j (G ⊔ σ) := by
  obtain ⟨h1, h2⟩ := mem_PM.1 hσ
  have nadj : ∀ u v, σ.Adj u v → ¬G.Adj u v := fun u v h => (h2 h).2
  intro x
  have cj : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h0 := h x
  rw [cj, one_mul] at h0
  refine norm_transfer_aux G σ h1 nadj j n (pdens n j) (pdens n (j - 1))
    (by exact_mod_cast hj) (by exact_mod_cast (by omega : 18 ≤ 2 * n + 1))
    (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith) rfl ?_ x h0
  unfold pdens
  rw [cj]

/-- **The bijection**: `(G, σ)` with `σ ≤ G`, and `(G', σ)` with `σ ≤ G'ᶜ`. -/
lemma sum_pairs {N i : ℕ} (g : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ) :
    ∑ G ∈ regs N (2 * (i + 1)), ∑ σ ∈ PM G, g G σ =
      ∑ G ∈ regs N (2 * i), ∑ σ ∈ PM Gᶜ, g (G ⊔ σ) σ := by
  rw [sum_sigma' (regs N (2 * (i + 1))) (fun G => PM G) (fun G σ => g G σ),
    sum_sigma' (regs N (2 * i)) (fun G => PM Gᶜ) (fun G σ => g (G ⊔ σ) σ)]
  refine sum_bij' (fun x _ => ⟨x.1 \ x.2, x.2⟩) (fun y _ => ⟨y.1 ⊔ y.2, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_sigma] at hx ⊢
    exact ⟨sdiff_regs hx.1 hx.2, (sdiff_mem hx.2).1⟩
  · intro y hy
    rw [mem_sigma] at hy ⊢
    exact ⟨sup_regs hy.1 hy.2, (sup_sdiff_mem hy.2).1⟩
  · intro x hx
    rw [mem_sigma] at hx
    simp only [(sdiff_mem hx.2).2]
  · intro y hy
    rw [mem_sigma] at hy
    simp only [(sup_sdiff_mem hy.2).2]
  · intro x hx
    rw [mem_sigma] at hx
    simp only [(sdiff_mem hx.2).2]

/-- The density `Z / z` of the `2j`-regular graphs with a marked Hamilton cycle, seen from the side of degree `2j - 2`, has a
bounded second moment: Cauchy-Schwarz. -/
lemma nu_bound {n j : ℕ} (hj : 1 ≤ j) (hjn : 4 * j < n) (hrel : relVar n (n - (j - 1)) ≤ 1)
    (B : SimpleGraph (Fin (2 * n + 1)) → Prop) (r : SimpleGraph (Fin (2 * n + 1)) → ℝ) (ρ : ℝ)
    (hr : ∀ G ∈ regs (2 * n + 1) (2 * (j - 1)),
      r G = ((PM Gᶜ).filter fun σ => B (G ⊔ σ)).card / (PM Gᶜ).card)
    (hsum : ∑ G ∈ regs (2 * n + 1) (2 * (j - 1)), r G ≤ ρ * (regs (2 * n + 1) (2 * (j - 1))).card) :
    ∑ G ∈ regs (2 * n + 1) (2 * j), (if B G then (Z G : ℝ) else 0) ≤
      Real.sqrt (2 * ρ) * ∑ G ∈ regs (2 * n + 1) (2 * j), (Z G : ℝ) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hrel hr hsum
  have hin : i ≤ n := by omega
  set D := n - i with hD
  set R' := regs (2 * n + 1) (2 * i) with hR'
  set RD := regs (2 * n + 1) (2 * D) with hRD
  set z := zbar (2 * n + 1) D with hz
  have z0 : 0 < z := zbar_pos (by omega) (Nat.sub_le _ _)
  have card : RD.card = R'.card := (TwoFactorizations.Low.card_compl hin).symm
  have zdef : z = (∑ H ∈ RD, (Z H : ℝ)) / RD.card := rfl
  have RD0 : (0 : ℝ) < RD.card := by exact_mod_cast (regs_nonempty (n := n) (Nat.sub_le n i)).card_pos
  have zsum : ∑ H ∈ RD, (Z H : ℝ) = RD.card * z := by
    rw [zdef, mul_div_cancel₀ _ RD0.ne']
  have zsq : ∑ H ∈ RD, (Z H : ℝ) ^ 2 ≤ 2 * z ^ 2 * RD.card := by
    have h : (∑ H ∈ RD, ((Z H : ℝ) / z - 1) ^ 2) ≤ 1 * (RD.card : ℝ) := by
      unfold relVar Emu at hrel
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
  have pairs : ∀ g : SimpleGraph (Fin (2 * n + 1)) → ℝ, ∑ G ∈ regs (2 * n + 1) (2 * (i + 1)), g G * (Z G : ℝ) =
      ∑ G ∈ R', ∑ σ ∈ PM Gᶜ, g (G ⊔ σ) := by
    intro g
    rw [hR', ← sum_pairs fun G _ => g G]
    refine sum_congr rfl fun G _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm, card_PM]
  have total : ∑ G ∈ regs (2 * n + 1) (2 * (i + 1)), (Z G : ℝ) = RD.card * z := by
    have h := pairs fun _ => 1
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, card_PM] at h
    rw [h, ← zsum, hRD, hD, ← TwoFactorizations.Low.sum_compl hin fun H => (Z H : ℝ)]
  have lhs : ∑ G ∈ regs (2 * n + 1) (2 * (i + 1)), (if B G then (Z G : ℝ) else 0) =
      ∑ G ∈ R', (Z Gᶜ : ℝ) * r G := by
    have h := pairs fun G => if B G then 1 else 0
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h]
    refine sum_congr rfl fun G hG => ?_
    rw [sum_boole, hr G hG, ← card_PM]
    rcases Nat.eq_zero_or_pos (PM Gᶜ).card with h0 | h0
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
    TwoFactorizations.Low.sum_compl hin fun H => (Z H : ℝ) ^ 2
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

/-! ## The fluctuations of the Taylor polynomial -/

/-- The mean is the best constant. -/
lemma Disp_centred {N r : ℕ} {f : SimpleGraph (Fin N) → ℝ} {B : ℝ} (h : Disp N r f B) :
    ∑ G ∈ regs N r, (f G - Emu N r f) ^ 2 ≤ B := by
  obtain ⟨c, hc⟩ := h
  refine le_trans ?_ hc
  set s := regs N r with hs
  rcases s.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast h0.card_pos
  set m := Emu N r f with hm
  have hm' : m = (∑ G ∈ s, f G) / s.card := rfl
  have e : ∑ G ∈ s, (f G - c) ^ 2 = ∑ G ∈ s, (f G - m) ^ 2 + s.card * (m - c) ^ 2 := by
    have z : ∑ G ∈ s, (f G - m) = 0 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm', mul_div_cancel₀ _ hcard.ne', sub_self]
    have : ∀ G ∈ s, (f G - c) ^ 2 = (f G - m) ^ 2 + 2 * (m - c) * (f G - m) + (m - c) ^ 2 :=
      fun G _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, z, mul_zero, add_zero,
      sum_const, nsmul_eq_mul]
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

lemma Emu_comb {N r K : ℕ} {v : Fin K → ℕ} (F : ∀ i, SimpleGraph (Fin (v i))) (c : Fin K → ℝ) :
    Emu N r (fun G => ∑ i, c i * inj (F i) G) = ∑ i, c i * Emu N r (inj (F i)) := by
  unfold Emu
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, mul_div_assoc]

lemma inv_double (j : ℕ) : (((2 * j : ℕ) : ℝ)⁻¹) ^ 3 ≤ ((j : ℝ)⁻¹) ^ 3 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have : (0 : ℝ) < j := by exact_mod_cast hj
  refine pow_le_pow_left₀ (by positivity) (inv_anti₀ this ?_) 3
  push_cast; linarith

/-- The variance of `Λ_G` is `O(j^{-3})`. -/
theorem taylor_variance (tpl : Templates) (L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j < n →
    ∑ G ∈ regs (2 * n + 1) (2 * j), (Ptaylor L n j G - Emu (2 * n + 1) (2 * j) (Ptaylor L n j)) ^ 2 ≤
      C * ((j : ℝ)⁻¹) ^ 3 * (regs (2 * n + 1) (2 * j)).card := by
  obtain ⟨K, v, F, _, hF, CT0, hT⟩ := tpl L
  obtain ⟨Dc, hDc, hd⟩ := disp_comb K v F hF (max CT0 0) (le_max_right _ _)
  refine ⟨Dc, hDc, ?_⟩
  filter_upwards [hT, hd, tendsto_bsize.eventually_ge_atTop 1] with n hTn hdn hb j hj hjn
  obtain ⟨κ, c, hc, hP⟩ := hTn j hj hjn.le
  obtain ⟨c0, h0⟩ := hdn (2 * j) (by omega) (by omega) (even_two_mul j) c fun i =>
    (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  refine Disp_centred ⟨κ + c0, ((sum_congr rfl fun G hG => ?_).trans_le h0).trans ?_⟩
  · rw [hP G hG]; ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_double j) hDc) (Nat.cast_nonneg _)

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

/-! ## The mean from above -/

/-- An upper bound on `log z_{2j}` for `b ≤ j < n`, with a summable error. -/
def MeanUpper (L : ℕ) : Prop :=
  ∃ δ : ℕ → ℕ → ℝ, (∀ n j, 0 ≤ δ n j) ∧
    Tendsto (fun n => ∑ j ∈ Ico (bsize n) n, δ n j) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j < n →
      Real.log (zbar (2 * n + 1) j) ≤
        Real.log (((hams (2 * n + 1)).card : ℝ) * pdens n j ^ (2 * n + 1)) +
          Emu (2 * n + 1) (2 * j) (Ptaylor L n j) + δ n j

lemma tendsto_N : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)

/-- `j^(-3/2)`. -/
def h32 (j : ℕ) : ℝ := ((j : ℝ) ^ (3 / 2 : ℝ))⁻¹

lemma h32_nonneg (j : ℕ) : 0 ≤ h32 j := by unfold h32; positivity

lemma h32_sq (j : ℕ) : h32 j ^ 2 = ((j : ℝ)⁻¹) ^ 3 := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  simp only [h32, inv_pow]
  rw [← Real.rpow_natCast ((j : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hj0,
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma summable_h32 : Summable h32 := Real.summable_nat_rpow_inv.2 (by norm_num)

lemma tendsto_tail_h32 : Tendsto (fun n => ∑' i, h32 (i + bsize n)) atTop (𝓝 0) :=
  (tendsto_sum_nat_add h32).comp tendsto_bsize

lemma sum_h32_le (n : ℕ) : ∑ j ∈ Ico (bsize n) n, h32 j ≤ ∑' i, h32 (i + bsize n) := by
  have hsub : Ico (bsize n) n ⊆ (range n).image (fun i => i + bsize n) := by
    intro j hj
    rw [mem_Ico] at hj
    exact mem_image.2 ⟨j - bsize n, mem_range.2 (by omega), by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => h32_nonneg j).trans ?_
  rw [sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
  exact ((summable_nat_add_iff (bsize n)).2 summable_h32).sum_le_tsum _ fun i _ => h32_nonneg _

/-- `N^(-3/2)`. -/
def r32 (n : ℕ) : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))

lemma r32_nonneg (n : ℕ) : 0 ≤ r32 n := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma inv_pow_le_r32 (n k : ℕ) (hk : 2 ≤ k) : (((2 * n + 1 : ℕ) : ℝ) ^ k)⁻¹ ≤ r32 n := by
  have N1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  have N0 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_neg N0.le]
  refine Real.rpow_le_rpow_of_exponent_le N1 ?_
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma tendsto_sum_err (W : ℝ) (hW : 0 ≤ W) :
    Tendsto (fun n => ∑ j ∈ Ico (bsize n) n, W * (r32 n + h32 j)) atTop (𝓝 0) := by
  have t2 : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_N
  have lim := (t2.add tendsto_tail_h32).const_mul W
  simp only [add_zero, mul_zero] at lim
  refine squeeze_zero (fun n => sum_nonneg fun j _ =>
    mul_nonneg hW (add_nonneg (r32_nonneg _) (h32_nonneg _))) (fun n => ?_) lim
  rw [← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (sum_h32_le n)) hW
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
  have N0 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n + 1)
  have e : ((2 * n + 1 : ℕ) : ℝ) * r32 n = ((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold r32
    nth_rewrite 1 [← Real.rpow_one ((2 * n + 1 : ℕ) : ℝ)]
    rw [← Real.rpow_add N0]; norm_num
  rw [← e]
  refine mul_le_mul_of_nonneg_right ?_ (r32_nonneg _)
  exact_mod_cast (by omega : n - bsize n ≤ 2 * n + 1)

set_option maxHeartbeats 1000000 in
/-- **`MeanUpper`**, for every truncation order for which the zero-free statement holds. -/
theorem meanUpper (ie : TwoFactorizations.InclusionExpansion) (hNT : TwoFactorizations.NormTailRegular) (tpl : Templates) {η : ℝ} (hη : 0 < η) {L : ℕ}
    {CZ : ℝ} (zf : ZeroFreeAt η L CZ) : MeanUpper L := by
  obtain ⟨Cd, hd⟩ := half_main ie tpl η hη L CZ zf
  obtain ⟨K, v, F, _, hF, CT0, hT⟩ := tpl L
  set CT := max CT0 0 with hCT
  have CT00 : 0 ≤ CT := le_max_right _ _
  obtain ⟨Dc, hDc, hdisp⟩ := disp_comb K v F hF CT CT00
  obtain ⟨Cv, hCv, hvar⟩ := taylor_variance tpl L
  obtain ⟨Cn0, htail⟩ := hNT 4
  set Cn := max Cn0 0 with hCnd
  have hCn : 0 ≤ Cn := le_max_right _ _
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
  refine ⟨fun n j => W * (r32 n + h32 j), fun n j => mul_nonneg W0 (add_nonneg (r32_nonneg _) (h32_nonneg _)),
    tendsto_sum_err W W0, ?_⟩
  set Em := univ.sup fun i => (F i).edgeFinset.card with hEm
  have hrel : ∀ᶠ n : ℕ in atTop, max Cd 0 * r32 n ≤ 1 := by
    have h : Tendsto (fun n => max Cd 0 * r32 n) atTop (𝓝 0) := by
      unfold r32
      simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp
        tendsto_N).const_mul (max Cd 0)
    exact h.eventually_le_const one_pos
  have hsmallν : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (2 * Cn) * (((2 * n + 1 : ℕ) : ℝ) ^ 2)⁻¹ +
        Real.sqrt (2 * A3) * ((bsize n : ℝ))⁻¹ ≤ 1 / 2 := by
    have a : Tendsto (fun n : ℕ => (((2 * n + 1 : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_N)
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
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  obtain ⟨κ, c, hc, hP⟩ := hTn j hbj hjn.le
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n + 1 := ⟨_, rfl⟩
  have hNr : (64 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 64 ≤ 2 * n + 1)
  have N0 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by linarith
  rcases Nat.lt_or_ge (4 * j) n with half | half
  swap
  · have h := (hdn j half hjn.le).2
    have h1 : Real.log (zbar (2 * n + 1) j) - (Real.log (((hams (2 * n + 1)).card : ℝ) *
        pdens n j ^ (2 * n + 1)) + Emu (2 * n + 1) (2 * j) (Ptaylor L n j)) ≤ W * r32 n := by
      refine (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right ?_ (r32_nonneg n)))
      have := le_max_left Cd 0
      have := le_max_right CZ 0
      have := Real.sqrt_nonneg (2 * Cn)
      have := Real.sqrt_nonneg (2 * A3)
      rw [hW]; linarith
    have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h32_nonneg j) : r32 n ≤ r32 n + h32 j) W0
    linarith
  -- the sparse degrees
  set m := Emu (2 * n + 1) (2 * j) (Ptaylor L n j) with hm
  set R := regs (2 * n + 1) (2 * j) with hR
  set R' := regs (2 * n + 1) (2 * j - 2) with hR'
  have hR2 : regs (2 * n + 1) (2 * (j - 1)) = R' := by
    rw [hR', show 2 * (j - 1) = 2 * j - 2 by omega]
  have hzpos : 0 < zbar (2 * n + 1) j := zbar_pos hj1 hjn.le
  have hRne : R.Nonempty := regs_nonempty hjn.le
  have Rc : (0 : ℝ) < R.card := by exact_mod_cast hRne.card_pos
  have R'c : (0 : ℝ) < R'.card := by
    rw [← hR2]
    exact_mod_cast (regs_nonempty (n := n) (j := j - 1) (by omega)).card_pos
  set Mc : ℝ := ((hams (2 * n + 1)).card : ℝ) * pdens n j ^ (2 * n + 1) with hMc
  have hp0 : 0 < pdens n j := by
    unfold pdens
    exact div_pos hj0 (by exact_mod_cast hn0)
  have hM : (hams (2 * n + 1)).card ≠ 0 := (card_factors_pos hn0).ne'
  have Mc0 : 0 < Mc := mul_pos (by exact_mod_cast card_factors_pos hn0) (pow_pos hp0 _)
  set e4 : ℝ := (((2 * n + 1 : ℕ) : ℝ) ^ 4)⁻¹ with he4
  have he40 : 0 ≤ e4 := by positivity
  set B : SimpleGraph (Fin (2 * n + 1)) → Prop := fun G =>
    ¬NormBound 2 n j G ∨ 1 < |Ptaylor L n j G - m| with hB
  -- the Taylor polynomial under `μ_{2j-2}`
  set E' : Fin K → ℝ := fun i => Emu (2 * n + 1) (2 * j - 2) (inj (F i)) with hE'
  set E : Fin K → ℝ := fun i => Emu (2 * n + 1) (2 * j) (inj (F i)) with hE
  set X : SimpleGraph (Fin (2 * n + 1)) → ℝ :=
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
  have hc' : ∀ i, |c i| * ((2 * n + 1 : ℕ) : ℝ) ^ Nat.card (F i).ConnectedComponent *
      ((2 * j : ℕ) : ℝ) ^ (F i).edgeFinset.card ≤ CT * (2 * n + 1 : ℕ) := fun i =>
    (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have inv2j : ((2 * j : ℕ) : ℝ)⁻¹ ≤ (j : ℝ)⁻¹ := by
    refine inv_anti₀ hj0 ?_
    push_cast; linarith
  have shift : |∑ i, c i * E' i - ∑ i, c i * E i| ≤ 1 / 3 := by
    rw [← sum_sub_distrib]
    have each : ∀ i ∈ univ, |c i * E' i - c i * E i| ≤ Bs i * (j : ℝ)⁻¹ := by
      intro i _
      rw [← mul_sub, abs_mul]
      exact (hshiftn i (2 * j) (by omega) (by omega) (even_two_mul j) (c i) (hc' i)).trans
        (mul_le_mul_of_nonneg_left inv2j (hBs i))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
    rw [← sum_mul, ← hBsum, ← div_eq_mul_inv, div_le_iff₀ hj0]
    have : (bsize n : ℝ) ≤ j := by exact_mod_cast hbj
    linarith
  have X2 : ∑ G ∈ R', X G ^ 2 ≤ 8 * Dc * ((j : ℝ)⁻¹) ^ 3 * R'.card := by
    have hcj : ∀ i, |c i| * ((2 * n + 1 : ℕ) : ℝ) ^ Nat.card (F i).ConnectedComponent *
        ((2 * j - 2 : ℕ) : ℝ) ^ (F i).edgeFinset.card ≤ CT * (2 * n + 1 : ℕ) := fun i =>
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.sub_le (2 * j) 2) _) (by positivity)).trans (hc' i)
    have hev : Even (2 * j - 2) := ⟨j - 1, by omega⟩
    have h0 := Disp_centred (hdispn (2 * j - 2) (by omega) (by omega) hev c hcj)
    have eX : ∀ G, (∑ i, c i * inj (F i) G) -
        Emu (2 * n + 1) (2 * j - 2) (fun G => ∑ i, c i * inj (F i) G) = X G := by
      intro G
      rw [Emu_comb]
    simp only [eX] at h0
    refine h0.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have inv : ((2 * j - 2 : ℕ) : ℝ)⁻¹ ≤ 2 * (j : ℝ)⁻¹ := by
      have : (j : ℝ) ≤ ((2 * j - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * j - 2)
      refine (inv_anti₀ hj0 this).trans ?_
      have : 0 ≤ (j : ℝ)⁻¹ := inv_nonneg.2 hj0.le
      linarith
    have inv3 := pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg _)) inv 3
    rw [mul_pow] at inv3
    exact (mul_le_mul_of_nonneg_left inv3 hDc).trans_eq (by ring)
  -- the pairs
  set r : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G =>
    ((PM Gᶜ).filter fun σ => B (G ⊔ σ)).card / (PM Gᶜ).card with hr
  set bad : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G =>
    if NormBound 1 n (j - 1) G then 0 else 1 with hbad
  set r4 : Fin K → SimpleGraph (Fin (2 * n + 1)) → ℝ := fun i G =>
    (∑ σ ∈ PM Gᶜ, newc (F i) G σ ^ 4) / (PM Gᶜ).card with hr4
  have r40 : ∀ i G, 0 ≤ r4 i G := fun i G =>
    div_nonneg (sum_nonneg fun _ _ => pow_nonneg (newc_nonneg _ _ _) _) (Nat.cast_nonneg _)
  have bad0 : ∀ G, 0 ≤ bad G := fun G => by simp only [hbad]; split_ifs <;> norm_num
  have c4 : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x => by positivity
  have pointwise : ∀ G ∈ R', r G ≤ bad G + 9 * X G ^ 2 + ∑ i, τ ^ 4 * c i ^ 4 * r4 i G := by
    intro G hG
    have pos : 0 ≤ bad G + 9 * X G ^ 2 + ∑ i, τ ^ 4 * c i ^ 4 * r4 i G :=
      add_nonneg (add_nonneg (bad0 G) (mul_nonneg (by norm_num) (sq_nonneg _)))
        (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (c4 _) (c4 _)) (r40 i G))
    rcases Nat.eq_zero_or_pos (PM Gᶜ).card with h0 | h0
    · simp only [hr]
      rw [h0, Nat.cast_zero, div_zero]
      exact pos
    have hc0 : (0 : ℝ) < (PM Gᶜ).card := by exact_mod_cast h0
    have pt : ∀ σ ∈ PM Gᶜ, (if B (G ⊔ σ) then (1 : ℝ) else 0) ≤
        bad G + 9 * X G ^ 2 + ∑ i, τ ^ 4 * c i ^ 4 * newc (F i) G σ ^ 4 := by
      intro σ hσ
      have s0 : 0 ≤ ∑ i, τ ^ 4 * c i ^ 4 * newc (F i) G σ ^ 4 :=
        sum_nonneg fun i _ => mul_nonneg (mul_nonneg (c4 _) (c4 _)) (c4 _)
      have x0 : 0 ≤ 9 * X G ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have b0 := bad0 G
      split_ifs with hBσ
      swap
      · linarith
      by_cases hnb : NormBound 1 n (j - 1) G
      swap
      · have : bad G = 1 := if_neg hnb
        linarith
      have hmem : G ⊔ σ ∈ R := by
        have h := sup_regs (j := j - 1) (hR2 ▸ hG) hσ
        rwa [Nat.sub_add_cancel hj1] at h
      have nb2 := norm_transfer hj4 half hσ hnb
      have big : 1 < |Ptaylor L n j (G ⊔ σ) - m| := hBσ.resolve_left (not_not.2 nb2)
      by_cases hx : 1 / 3 < |X G|
      · have h9 : 1 ≤ 9 * X G ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 3) hx.le 2
          rw [sq_abs] at this
          linarith
        linarith
      have some : ∃ i, 1 < τ * |c i| * newc (F i) G σ := by
        by_contra hall
        push Not at hall
        have e : Ptaylor L n j (G ⊔ σ) - m =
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
    have h := htailn (j - 1) (by omega) (by omega)
    unfold Emu at h
    rw [hR2, div_le_iff₀ R'c] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) he40)
      (Nat.cast_nonneg _))
  have four : ∑ G ∈ R', ∑ i, τ ^ 4 * c i ^ 4 * r4 i G ≤ A4 * ((j : ℝ)⁻¹) ^ 4 * R'.card := by
    rw [sum_comm, hA4, sum_mul, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    have h := hnewn i (2 * j) (by omega) (by omega) (even_two_mul j)
    rw [← hR'] at h
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg (c4 _) (c4 _))).trans ?_
    set χ := Nat.card (F i).ConnectedComponent with hχ
    set e := (F i).edgeFinset.card with he
    set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
    set J : ℝ := ((2 * j : ℕ) : ℝ) with hJ
    have key : |c i| * (N ^ χ / N) * J ^ e ≤ CT := by
      have h := hc' i
      rw [← hχ, ← he] at h
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ N0]
      exact h
    have key4 := pow_le_pow_left₀ (by positivity) key 4
    have e4' : (|c i| * (N ^ χ / N) * J ^ e) ^ 4 =
        c i ^ 4 * J ^ (4 * e) * (N ^ χ / N) ^ 4 := by
      have a : |c i| ^ 4 = c i ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [mul_pow, mul_pow, a, mul_comm 4 e, pow_mul]; ring
    rw [e4'] at key4
    have := mul_le_mul_of_nonneg_left key4 (show 0 ≤ τ ^ 4 * Bn i * (J⁻¹) ^ 4 * R'.card by
      have := hBn i
      positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans ?_)
    have hJj : (J⁻¹) ^ 4 ≤ ((j : ℝ)⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) inv2j 4
    have := mul_le_mul_of_nonneg_left hJj (show 0 ≤ τ ^ 4 * Bn i * CT ^ 4 * R'.card by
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
  have relD : relVar n (n - (j - 1)) ≤ 1 := by
    have h := (hdn (n - (j - 1)) (by omega) (Nat.sub_le _ _)).1
    exact h.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (r32_nonneg n)).trans hreln)
  have nu := nu_bound hj1 half relD B r ρ (fun G _ => by simp only [hr]; congr) (by rw [hR2]; exact rsum)
  set ν := Real.sqrt (2 * ρ) with hνd
  have νle : ν ≤ Real.sqrt (2 * Cn) * (((2 * n + 1 : ℕ) : ℝ) ^ 2)⁻¹ + Real.sqrt (2 * A3) * h32 j := by
    have a : ((((2 * n + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 = e4 := by rw [he4, inv_pow, ← pow_mul]
    have b := h32_sq j
    rw [hνd, Real.sqrt_le_left (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (inv_nonneg.2 (sq_nonneg _))) (mul_nonneg (Real.sqrt_nonneg _) (h32_nonneg j)))]
    have s1 : Real.sqrt (2 * Cn) ^ 2 = 2 * Cn := Real.sq_sqrt (by positivity)
    have s2 : Real.sqrt (2 * A3) ^ 2 = 2 * A3 := Real.sq_sqrt (by positivity)
    have c0 : 0 ≤ 2 * (Real.sqrt (2 * Cn) * (((2 * n + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
        (Real.sqrt (2 * A3) * h32 j) :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _)
        (inv_nonneg.2 (sq_nonneg _)))) (mul_nonneg (Real.sqrt_nonneg _) (h32_nonneg j))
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
  have main := log_bound R hRne (fun G => (Z G : ℝ)) (Ptaylor L n j) B Mc (zbar (2 * n + 1) j) ν
    (max CZ 0 * e4) (Cv * ((j : ℝ)⁻¹) ^ 3) Mc0 hzpos
    (by unfold zbar Emu; rw [← hR, mul_div_cancel₀ _ Rc.ne']) m
    (by rw [hm]; unfold Emu; rw [← hR, mul_div_cancel₀ _ Rc.ne'])
    (hvarn j hbj hjn)
    (fun G hG hnB => by
      rw [hB] at hnB
      push Not at hnB
      refine ⟨hnB.2, Nat.cast_nonneg _, ?_⟩
      obtain ⟨_, happ⟩ := hzf j hbj hjn.le G hG hnB.1
      have eZ : (Z G : ℝ) = Mc * (Wpoly G (pdens n j)).eval 1 := Z_eq_Wpoly G hp0.ne' hM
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
  have e1 : e4 ≤ r32 n := inv_pow_le_r32 n 4 (by norm_num)
  have e2 : (((2 * n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ r32 n := inv_pow_le_r32 n 2 le_rfl
  have e3 : ((j : ℝ)⁻¹) ^ 3 ≤ h32 j := by
    simp only [h32, inv_pow]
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
  have r0 := r32_nonneg n
  have h0 := h32_nonneg j
  rw [hW]
  nlinarith [mul_nonneg m1 h0, mul_nonneg m2 r0, mul_nonneg m2 h0, mul_nonneg hCv r0,
    mul_nonneg s1 h0, mul_nonneg s2 r0]

/-! ## Concentration -/

/-- One degree: `E |Z / z - 1|` from the upper bound on the mean. -/
lemma dev_bound {n j L : ℕ} {η CZ Cv C1 δ : ℝ} (hη : 0 < η) (hj1 : 1 ≤ j) (hjn : j ≤ n) (hCZ : 0 ≤ CZ) (hCv : 0 ≤ Cv)
    (hδ : 0 ≤ δ)
    (hz : ∀ G ∈ regs (2 * n + 1) (2 * j), NormBound 2 n j G →
      (∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0) ∧
      |Real.log ((Wpoly G (pdens n j)).eval 1) - Ptaylor L n j G| ≤ CZ * (((2 * n + 1 : ℕ) : ℝ) ^ 4)⁻¹)
    (hv : ∑ G ∈ regs (2 * n + 1) (2 * j), (Ptaylor L n j G - Emu (2 * n + 1) (2 * j) (Ptaylor L n j)) ^ 2 ≤
      Cv * ((j : ℝ)⁻¹) ^ 3 * (regs (2 * n + 1) (2 * j)).card)
    (ht : Emu (2 * n + 1) (2 * j) (fun G => if NormBound 1 n j G then 0 else 1) ≤
      C1 * (((2 * n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
    (hu : Real.log (zbar (2 * n + 1) j) ≤ Real.log (((hams (2 * n + 1)).card : ℝ) * pdens n j ^ (2 * n + 1)) +
      Emu (2 * n + 1) (2 * j) (Ptaylor L n j) + δ) :
    Emu (2 * n + 1) (2 * j) (fun G => |(Z G : ℝ) / zbar (2 * n + 1) j - 1|) ≤
      2 * (Real.sqrt Cv * h32 j + (CZ * (((2 * n + 1 : ℕ) : ℝ) ^ 4)⁻¹ + C1 * (((2 * n + 1 : ℕ) : ℝ) ^ 2)⁻¹) + δ) := by
  have hn0 : 0 < n := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  set p := pdens n j with hp
  have hp0 : 0 < p := div_pos hj0 (by exact_mod_cast hn0)
  have hzb : 0 < zbar (2 * n + 1) j := zbar_pos hj1 hjn
  have hne : (regs (2 * n + 1) (2 * j)).Nonempty := regs_nonempty hjn
  set R := regs (2 * n + 1) (2 * j) with hR
  have hRc : (0 : ℝ) < R.card := by exact_mod_cast hne.card_pos
  set Mc : ℝ := ((hams (2 * n + 1)).card : ℝ) with hMc
  have hM0 : (hams (2 * n + 1)).card ≠ 0 := (card_factors_pos hn0).ne'
  have hMp : 0 < Mc * p ^ (2 * n + 1) :=
    mul_pos (by rw [hMc]; exact_mod_cast card_factors_pos hn0) (pow_pos hp0 _)
  set m := Emu (2 * n + 1) (2 * j) (Ptaylor L n j) with hm
  set ℓ := Real.log (zbar (2 * n + 1) j) - (Real.log (Mc * p ^ (2 * n + 1)) + m) with hℓ
  have hℓδ : ℓ ≤ δ := by rw [hℓ]; linarith
  set X : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => Ptaylor L n j G - m with hX
  set e4 : ℝ := (((2 * n + 1 : ℕ) : ℝ) ^ 4)⁻¹ with he4
  have he40 : 0 ≤ e4 := by positivity
  set bad : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => if NormBound 1 n j G then 0 else 1 with hbad
  set U : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => (Z G : ℝ) / zbar (2 * n + 1) j with hU
  have hU1 : Emu (2 * n + 1) (2 * j) U = 1 := by
    have : Emu (2 * n + 1) (2 * j) U = Emu (2 * n + 1) (2 * j) (fun G => (Z G : ℝ)) / zbar (2 * n + 1) j := by
      unfold Emu
      simp only [hU]
      rw [← sum_div, div_right_comm]
    rw [this]
    exact div_self hzb.ne'
  have main : ∀ G ∈ R, 1 - U G ≤ |X G| + CZ * e4 + δ + bad G := by
    intro G hG
    have nonneg : 0 ≤ |X G| + CZ * e4 + δ :=
      add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hCZ he40)) hδ
    have U0 : 0 ≤ U G := div_nonneg (Nat.cast_nonneg _) hzb.le
    by_cases hnb : NormBound 1 n j G
    swap
    · simp only [hbad, if_neg hnb]; linarith
    simp only [hbad, if_pos hnb, add_zero]
    obtain ⟨hzf, happ⟩ := hz G hG (normBound_mono (by norm_num) (by norm_num) hnb)
    have hZW : (Z G : ℝ) = Mc * p ^ (2 * n + 1) * (Wpoly G p).eval 1 := Z_eq_Wpoly G hp0.ne' hM0
    set W := (Wpoly G p).eval 1 with hW
    have W0 : 0 ≤ W := by
      have h : (0 : ℝ) ≤ Mc * p ^ (2 * n + 1) * W := hZW ▸ Nat.cast_nonneg _
      exact nonneg_of_mul_nonneg_right h hMp
    have Wne : W ≠ 0 := by
      intro h0
      refine hzf 1 ?_ ?_
      · rw [norm_one]
        exact Real.one_le_rpow (by exact_mod_cast hj1) hη.le
      · have : Polynomial.aeval (1 : ℂ) (Wpoly G p) = ((W : ℝ) : ℂ) := by
          rw [hW, ← Complex.coe_algebraMap, ← map_one (algebraMap ℝ ℂ),
            Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
        rw [this, h0, Complex.ofReal_zero]
    have Wpos : 0 < W := lt_of_le_of_ne W0 (Ne.symm Wne)
    have logU : Real.log (U G) = Real.log W - m - ℓ := by
      simp only [hU]
      rw [hZW, Real.log_div (mul_pos hMp Wpos).ne' hzb.ne', Real.log_mul hMp.ne' Wpos.ne', hℓ]
      ring
    have Upos : 0 < U G := by
      simp only [hU]
      rw [hZW]
      exact div_pos (mul_pos hMp Wpos) hzb
    have low : -(|X G| + CZ * e4 + δ) ≤ Real.log (U G) := by
      rw [logU]
      have a := (abs_le.1 happ).1
      have b := neg_abs_le (X G)
      simp only [hX] at b ⊢
      linarith
    have e := Real.add_one_le_exp (-(|X G| + CZ * e4 + δ))
    have f := (Real.le_log_iff_exp_le Upos).1 low
    linarith
  have dev := abs_dev_le hne U (fun G => |X G| + CZ * e4 + δ + bad G) hU1
    (fun G _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hCZ he40))
      hδ) (by simp only [hbad]; split <;> norm_num)) main
  refine dev.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have split : Emu (2 * n + 1) (2 * j) (fun G => |X G| + CZ * e4 + δ + bad G) =
      Emu (2 * n + 1) (2 * j) (fun G => |X G|) + (CZ * e4 + δ) + Emu (2 * n + 1) (2 * j) bad := by
    unfold Emu
    rw [← hR, sum_add_distrib, sum_add_distrib, sum_add_distrib, add_div, add_div, add_div,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel_left₀ _ hRc.ne',
      mul_div_cancel_left₀ _ hRc.ne', add_assoc (_ / _)]
  rw [split]
  have first : Emu (2 * n + 1) (2 * j) (fun G => |X G|) ≤ Real.sqrt Cv * h32 j := by
    have h := OneFactorizations.abs_avg_le R X
    unfold Emu
    rw [← hR]
    refine h.trans ?_
    have var : (∑ G ∈ R, X G ^ 2) / R.card ≤ Cv * (h32 j) ^ 2 := by
      rw [h32_sq, div_le_iff₀ hRc]
      exact hv
    refine (Real.sqrt_le_sqrt var).trans_eq ?_
    rw [Real.sqrt_mul hCv, Real.sqrt_sq (h32_nonneg j)]
  linarith

/-- **`Concentration`** from the four inputs. -/
theorem concentration (ie : TwoFactorizations.InclusionExpansion) (hNT : TwoFactorizations.NormTailRegular) (hZ : ZeroFree) (tpl : Templates) :
    Concentration := by
  obtain ⟨η, hη, L, CZ0, hz0⟩ := hZ
  have zf0 : ZeroFreeAt η L CZ0 := hz0
  obtain ⟨δ, hδ0, hδt, hδ⟩ := meanUpper ie hNT tpl hη zf0
  obtain ⟨Cv, hCv, hv⟩ := taylor_variance tpl L
  obtain ⟨C10, h1⟩ := hNT 2
  set CZ := max CZ0 0 with hCZ
  set C1 := max C10 0 with hC1
  have CZ00 : 0 ≤ CZ := le_max_right _ _
  have C100 : 0 ≤ C1 := le_max_right _ _
  set W : ℝ := Real.sqrt Cv + CZ + C1 with hW
  have W0 : 0 ≤ W := by have := Real.sqrt_nonneg Cv; positivity
  have lim : Tendsto (fun n => 2 * (∑ j ∈ Ico (bsize n) n, W * (r32 n + h32 j) + ∑ j ∈ Ico (bsize n) n, δ n j))
      atTop (𝓝 0) := by
    simpa using ((tendsto_sum_err W W0).add hδt).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ lim
  · exact sum_nonneg fun j _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  filter_upwards [zf0, hδ, hv, h1, tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0, mul_bsize_le 1]
    with n hzn hδn hvn h1n hb hn0 hbn
  have hbn' : bsize n ≤ n := by omega
  have hIcc : Icc (bsize n) n = insert n (Ico (bsize n) n) := by
    ext j; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  rw [hIcc, sum_insert (by simp), concentration_top hn0, zero_add, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hbj, hjn⟩ := mem_Ico.1 hj
  have hj1 : 1 ≤ j := hb.trans hbj
  have dev := dev_bound (C1 := C1) hη hj1 hjn.le CZ00 hCv (hδ0 n j)
    (fun G hG hnb => ⟨(hzn j hbj hjn.le G hG hnb).1, (hzn j hbj hjn.le G hG hnb).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩)
    (hvn j hbj hjn)
    ((h1n j (by omega) hjn.le).trans (mul_le_mul_of_nonneg_right (le_max_left C10 0) (by positivity)))
    (hδn j hbj hjn)
  refine dev.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) zero_le_two)
  have e1 := mul_le_mul_of_nonneg_left (inv_pow_le_r32 n 4 (by norm_num)) CZ00
  have e2 := mul_le_mul_of_nonneg_left (inv_pow_le_r32 n 2 le_rfl) C100
  have r0 := r32_nonneg n
  have h0 := h32_nonneg j
  have s0 := Real.sqrt_nonneg Cv
  rw [hW]
  nlinarith [mul_nonneg s0 r0, mul_nonneg CZ00 h0, mul_nonneg C100 h0]


end

end HamiltonDecompositions.Conc

namespace HamiltonDecompositions

/-- **`StepConcentration`**, proved. -/
theorem stepConcentration : StepConcentration := Conc.concentration

end HamiltonDecompositions
