module

public import DenseHost.Blocks.FieldRemProof
public import DenseHost.Blocks.Final7

@[expose] public section

/-!
# `FieldRem`, part 4: the parameters; `Section5` without hypotheses
-/

namespace DenseHost.Blocks

open Finset Filter Equiv MeasureTheory Matrix MvPolynomial OneFactorizations
open OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Nat Topology Classical

noncomputable section

/-- Parseval for an orthonormal family of columns. -/
lemma sum_eig_col {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → ι → ℝ) (x : ι → ℝ)
    (ho : ∀ a b, ∑ u, Q u a * Q u b = if a = b then 1 else 0) :
    ∑ u, (∑ a, x a * Q u a) ^ 2 = ∑ a, x a ^ 2 := by
  have h : ∀ u, (∑ a, x a * Q u a) ^ 2 = ∑ a, ∑ b, (x a * x b) * (Q u a * Q u b) := by
    intro u
    rw [_root_.sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [h]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← mul_sum, ho, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, _root_.sq]

set_option maxHeartbeats 2000000 in
theorem fieldRem : FieldRem := by
  intro c₀ hc δ hδ hδ1 ε hε
  set t : ℝ := δ / 10 ^ 6 with ht
  have t0 : 0 < t := by positivity
  set C : ℝ := 10000 * Real.exp 15 / c₀ + 10000 * Real.exp 15 with hC
  have E15 : 1 ≤ Real.exp 15 := Real.one_le_exp (by norm_num)
  have C0 : 10000 * Real.exp 15 ≤ C := by
    have : 0 ≤ 10000 * Real.exp 15 / c₀ := by positivity
    linarith
  have C1 : 0 < C := by
    have : 0 < 10000 * Real.exp 15 := by positivity
    linarith
  set ε' : ℝ := min ε 1 with hε'
  have ε0 : 0 < ε' := lt_min hε one_pos
  have E := ((ev_rpow (e := δ / 2 - 16 * t) (τ := ε' / (2 * (C * 2 ^ 16))) (by rw [ht]; linarith)
    (by positivity)).and (ev_rpow (e := δ / 8 - t) (τ := 1 / 16) (by rw [ht]; linarith) (by norm_num))).and
    (eventually_ge_atTop 1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 E
  refine ⟨n₀, fun n hn g G hG k hk1 hkT hk3 y hy M e s Q l E μ c hs hQ hQo hEo hμ hl hcv hc2 => ?_⟩
  obtain ⟨⟨E1, E2⟩, hn1⟩ := hn₀ n hn
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 2 ≤ 2 * n)
  have N0 : 0 < N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  have hNnat : 0 < 2 * n := by omega
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have k0 : (0 : ℝ) < k := by linarith
  have k1 : (1 : ℝ) ≤ k := by linarith
  have hkT' : (k : ℝ) ≤ 2 * N ^ t := hkT
  have gN : c₀ * N ≤ g := hG.dense
  have gR : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) gN
  have hg : 0 < g := by exact_mod_cast gR
  have gle : (g : ℝ) ≤ N := by
    obtain ⟨u⟩ : Nonempty (Fin (2 * n)) := ⟨⟨0, hNnat⟩⟩
    rw [hN]
    exact_mod_cast (hG.regular u ▸ (card_le_univ _).trans_eq (Fintype.card_fin _) : g ≤ 2 * n)
  set β : ℝ := N ^ (-δ) with hβd
  have β0 : 0 < β := Real.rpow_pos_of_pos N0 _
  have β1 : β ≤ 1 := by
    rw [hβd]; exact Real.rpow_le_one_of_one_le_of_nonpos N1 (by linarith)
  set r : ℝ := Real.sqrt β with hr
  have r0 : 0 < r := Real.sqrt_pos.2 β0
  have rr : r ^ 2 = β := Real.sq_sqrt β0.le
  have r1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.2 β1
  have βr : β ≤ r := by
    rw [← rr, _root_.sq]; exact mul_le_of_le_one_left r0.le r1
  have er : r = N ^ (-(δ / 2)) := by
    rw [hr, hβd, Real.sqrt_eq_rpow, ← Real.rpow_mul N0.le]; congr 1; ring
  set q : ℝ := C * ((k : ℝ) ^ 16 * r) with hq
  have q0 : 0 ≤ q := by positivity
  have qε : q ≤ ε' / 2 := by
    have h1 : (k : ℝ) ^ 16 ≤ 2 ^ 16 * N ^ (t * 16) := by
      have h := pow_le_pow_left₀ k0.le hkT' 16
      have e16 : (N ^ t) ^ 16 = N ^ (t * 16) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul N0.le]; norm_num
      rwa [mul_pow, e16] at h
    have h2 : (k : ℝ) ^ 16 * r ≤ 2 ^ 16 * N ^ (-(δ / 2 - 16 * t)) := by
      have h := mul_le_mul_of_nonneg_right h1 r0.le
      have e : N ^ (t * 16) * r = N ^ (-(δ / 2 - 16 * t)) := by
        rw [er, ← Real.rpow_add N0]; congr 1; ring
      rwa [mul_assoc, e] at h
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left E1 (by positivity))) C1.le
    refine h3.trans_eq ?_
    field_simp
  have q12 : q ≤ 1 / 2 := by
    have : ε' ≤ 1 := min_le_right _ _
    linarith
  have kr : (k : ℝ) ^ 16 * r ≤ 1 / (2 * (10000 * Real.exp 15)) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right C0 (show 0 ≤ (k : ℝ) ^ 16 * r by positivity)
    rw [hq] at q12
    linarith
  have krp : ∀ j : ℕ, j ≤ 16 → (k : ℝ) ^ j * r ≤ 1 / (2 * (10000 * Real.exp 15)) := fun j hj =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ k1 hj) r0.le).trans kr
  -- `y` near one
  set ρ : ℝ := N ^ (-(δ / 8)) with hρd
  have ρ0 : 0 < ρ := Real.rpow_pos_of_pos N0 _
  have hkρ : (k : ℝ) * ρ ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_right hkT' ρ0.le
    have e : N ^ t * ρ = N ^ (-(δ / 8 - t)) := by
      rw [hρd, ← Real.rpow_add N0]; congr 1; ring
    rw [mul_assoc, e] at h
    linarith
  have NY := nearY_of y ρ0.le hk3 hkρ hy
  -- orthogonality
  have hEc : ∀ a b : Fin k × Fin k, ∑ p, E p a * E p b = if a = b then 1 else 0 := by
    have h1 : (Matrix.of E) * (Matrix.of E)ᵀ = 1 := by
      ext p p'
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      convert hEo p p'
    have h2 := mul_eq_one_comm.1 h1
    intro a b
    have := congrFun (congrFun h2 a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, Matrix.of_apply] at this
    convert this
  have hQr : ∀ a b : Fin (2 * n), ∑ u, Q a u * Q b u = if a = b then 1 else 0 := by
    have h1 : (Matrix.of Q)ᵀ * (Matrix.of Q) = 1 := by
      ext p p'
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      convert hQo p p'
    have h2 := mul_eq_one_comm.1 h1
    intro a b
    have := congrFun (congrFun h2 a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, Matrix.of_apply] at this
    convert this
  -- the covariance
  set A : Fin M → Fin M → ℝ := fun i j => Q (e.symm i).1 (e.symm j).1 * E (e.symm i).2 (e.symm j).2 with hA
  have Apair : ∀ (f : Fin (2 * n) × (Fin k × Fin k) → ℝ), ∑ j, f (e.symm j) = ∑ a, ∑ p, f (a, p) := by
    intro f
    rw [← e.sum_comp, ← Fintype.sum_prod_type]
    simp only [e.symm_apply_apply]
  have eqp : ∀ i j : Fin M, ((e.symm i).1 = (e.symm j).1 ∧ (e.symm i).2 = (e.symm j).2) ↔ i = j := by
    intro i j
    rw [← Prod.ext_iff]; exact e.symm.injective.eq_iff
  have δδ : ∀ i j : Fin M, (if (e.symm i).1 = (e.symm j).1 then (1 : ℝ) else 0) *
      (if (e.symm i).2 = (e.symm j).2 then 1 else 0) = if i = j then 1 else 0 := by
    intro i j
    rw [ite_zero_mul_ite_zero, mul_one]
    exact if_congr (eqp i j) rfl rfl
  have Arow : ∀ i i', ∑ j, A i j * A i' j = if i = i' then 1 else 0 := by
    intro i i'
    rw [← δδ, ← hQr, ← hEo, sum_mul_sum]
    simp only [hA]
    rw [Apair (fun x => Q (e.symm i).1 x.1 * E (e.symm i).2 x.2 * (Q (e.symm i').1 x.1 * E (e.symm i').2 x.2))]
    exact sum_congr rfl fun a _ => sum_congr rfl fun p _ => by ring
  have Acol : ∀ j j', ∑ i, A i j * A i j' = if j = j' then 1 else 0 := by
    intro j j'
    rw [← δδ, ← hQo, ← hEc, sum_mul_sum]
    simp only [hA]
    rw [Apair (fun x => Q x.1 (e.symm j).1 * E x.2 (e.symm j).2 * (Q x.1 (e.symm j').1 * E x.2 (e.symm j').2))]
    exact sum_congr rfl fun a _ => sum_congr rfl fun p _ => by ring
  set d : Fin M → ℂ := fun j => s (e.symm j).1 / (Real.sqrt (1 - c j) : ℂ) with hd
  set lam : Fin M → ℝ := fun j => l (e.symm j).1 / (1 - c j) with hlam
  have c1 : ∀ j, 1 / 2 ≤ 1 - c j := fun j => by
    have := (abs_le.1 (hc2 j)).2; linarith
  have d2 : ∀ j, d j ^ 2 = (lam j : ℂ) := by
    intro j
    simp only [hd, hlam]
    rw [div_pow, hs, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith [c1 j]), Complex.ofReal_div]
  have dn : ∀ j, ‖d j‖ ^ 2 = |lam j| := by
    intro j
    rw [← norm_pow, d2, Complex.norm_real, Real.norm_eq_abs]
  have lamb : ∀ j, |lam j| ≤ 2 * (k * β) := by
    intro j
    simp only [hlam]
    have h0 : 0 < 1 - c j := by linarith [c1 j]
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    refine (hl _).trans ?_
    have := mul_le_mul_of_nonneg_left (c1 j) (show 0 ≤ 2 * ((k : ℝ) * β) by positivity)
    linarith
  set B : Fin M → Fin M → ℂ := fun i j => (A i j : ℂ) * d j with hB
  set Γ : Fin M → Fin M → ℂ := fun i j => ∑ x, B i x * B j x with hΓ
  have Γlam : ∀ i j, Γ i j = ((∑ x, lam x * (A i x * A j x) : ℝ) : ℂ) := by
    intro i j
    simp only [hΓ, hB]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [← d2]; ring
  -- Parseval
  set L : ℝ := 2 * (k * β) with hL
  have L0 : 0 ≤ L := by positivity
  have hpars : ∀ h : Fin M → ℝ, ∑ i, ‖∑ j, B i j * (h j : ℂ)‖ ^ 2 ≤ L * ∑ j, h j ^ 2 := by
    intro h
    have H := orth_norm (fun j i => A i j) Acol (fun j => d j * (h j : ℂ))
    have e1 : ∀ i, ∑ j, B i j * (h j : ℂ) = ∑ j, (A i j : ℂ) * (d j * (h j : ℂ)) := fun i =>
      sum_congr rfl fun j _ => by simp only [hB, mul_assoc]
    simp only [e1]
    rw [H, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul, mul_pow, dn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (lamb j) (sq_nonneg _)
  have hLs : ((k : ℝ) ^ 2 + 1) * L ≤ 1 / 4 := by
    have h1 : ((k : ℝ) ^ 2 + 1) * L ≤ 4 * ((k : ℝ) ^ 3 * r) := by
      have h2 : ((k : ℝ) ^ 2 + 1) * L ≤ (2 * (k : ℝ) ^ 2) * (2 * (k * r)) := by
        rw [hL]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · have := one_le_pow₀ (n := 2) k1
          linarith
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left βr k0.le) zero_le_two
      refine h2.trans_eq (by ring)
    have h3 := krp 3 (by norm_num)
    have h4 : 1 / (2 * (10000 * Real.exp 15)) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  -- global bound
  have glob : Bd Γ L := by
    intro w
    have e1 : ∑ a, ∑ b, Γ a b * (w a * w b) = ∑ x, (lam x : ℂ) * (∑ a, (A a x : ℂ) * w a) ^ 2 := by
      have h1 : ∀ x, (lam x : ℂ) * (∑ a, (A a x : ℂ) * w a) ^ 2 =
          ∑ a, ∑ b, B a x * B b x * (w a * w b) := by
        intro x
        rw [_root_.sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        simp only [hB, ← d2]; ring
      simp only [h1, hΓ, sum_mul]
      rw [sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    rw [e1]
    have H := orth_norm A Arow w
    refine (norm_sum_le _ _).trans ?_
    rw [← H, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (lamb x) (sq_nonneg _)
  -- entries
  set W : Fin (2 * n) → Fin (2 * n) → ℝ := fun u v => (k : ℝ) * centred G g u v with hW
  have Wsym : ∀ u v, W u v = W v u := fun u v => by simp only [hW, sym_centred G g u v]
  obtain ⟨_, c2, _⟩ := sum_centred G hG.regular hNnat hg
  have rowc : ∀ u, ∑ v, centred G g u v ^ 2 ≤ 1 / g := by
    intro u
    have deg : ∑ v, (if G.Adj u v then (1 : ℝ) else 0) = g := by
      rw [sum_boole, hG.regular u]
    have h : ∀ v, centred G g u v ^ 2 =
        (if G.Adj u v then (1 : ℝ) else 0) * (1 / (g : ℝ) ^ 2 - 2 / (g * N)) + 1 / N ^ 2 := by
      intro v
      rw [hN]
      simp only [centred, adj, Matrix.of_apply]
      split_ifs <;> ring
    have e : ∑ v, centred G g u v ^ 2 = 1 / g - 1 / N := by
      simp only [h, sum_add_distrib, ← sum_mul, deg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hN]
      have : (g : ℝ) ≠ 0 := gR.ne'
      have : N ≠ 0 := N0.ne'
      field_simp
      ring
    rw [e]
    have : 0 ≤ 1 / N := by positivity
    linarith
  have centb : ∀ u v, |centred G g u v| ≤ 1 / g := by
    intro u v
    have h1 : 1 / N ≤ 1 / g := one_div_le_one_div_of_le gR gle
    have h2 : 0 ≤ 1 / N := by positivity
    have h3 : centred G g u v = (if G.Adj u v then (1 : ℝ) else 0) / g - 1 / N := by
      rw [hN]; simp [centred, adj]
    rw [h3, abs_le]
    split_ifs
    · constructor <;> linarith
    · rw [zero_div]; constructor <;> linarith
  have Wsq : ∀ v, ∑ a, l a ^ 2 * Q v a ^ 2 = ∑ u, W v u ^ 2 := by
    intro v
    have h1 : ∀ u, W v u = ∑ a, (l a * Q v a) * Q u a := fun u => by
      simp only [hW, ← hQ]
    have h2 := sum_eig_col Q (fun a => l a * Q v a) (fun a b => by convert hQo a b)
    simp only [← h1] at h2
    rw [h2]
    exact sum_congr rfl fun a _ => by ring
  have Wsqb : ∀ v, ∑ a, l a ^ 2 * Q v a ^ 2 ≤ (k : ℝ) ^ 2 / g := by
    intro v
    rw [Wsq]
    simp only [hW, mul_pow, ← mul_sum]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (rowc v) (sq_nonneg _)
  have μb : ∀ r, |μ r| ≤ (k : ℝ) ^ 2 := by
    intro a
    have hEc' : ∀ a b : Fin k × Fin k, ∑ u, E u a * E u b = if a = b then 1 else 0 := hEc
    have S := (sum_eig (VV y) E μ hμ (fun a b => by convert hEc' a b)).2
    refine abs_le_of_sq_le_sq ?_ (sq_nonneg _)
    refine (single_le_sum (f := fun r => μ r ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans ?_
    rw [S]
    have h : ∀ p r, VV y p r ^ 2 ≤ 1 := fun p r => by
      have := pow_le_pow_left₀ (abs_nonneg _) (NY.V1 p r) 2
      rwa [sq_abs, one_pow] at this
    refine (sum_le_sum fun p _ => sum_le_sum fun r _ => h p r).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  set κ : ℝ := 3 * (k : ℝ) ^ 4 / (c₀ * N) with hκ
  have entry : ∀ i j, ‖Γ i j‖ ≤ κ := by
    intro i j
    set v := (e.symm i).1 with hv
    set w := (e.symm j).1 with hw
    set p := (e.symm i).2 with hp
    set p' := (e.symm j).2 with hp'
    set lm : Fin (2 * n) → Fin k × Fin k → ℝ := fun a r => l a / (1 - l a * μ r) with hlm
    set P : Fin k × Fin k → ℝ := fun r => ∑ a, lm a r * (Q v a * Q w a) with hP
    have eΓ : ∑ x, lam x * (A i x * A j x) = ∑ r, (E p r * E p' r) * P r := by
      have h1 := Apair (fun x => lm x.1 x.2 * (Q v x.1 * E p x.2 * (Q w x.1 * E p' x.2)))
      have h2 : ∀ x, lam x * (A i x * A j x) = lm (e.symm x).1 (e.symm x).2 *
          (Q v (e.symm x).1 * E p (e.symm x).2 * (Q w (e.symm x).1 * E p' (e.symm x).2)) := by
        intro x
        have : c x = l (e.symm x).1 * μ (e.symm x).2 := by
          have := hcv (e.symm x).1 (e.symm x).2
          rwa [Prod.mk.eta, e.apply_symm_apply] at this
        simp only [hlam, hlm, hA, this, ← hv, ← hw, ← hp, ← hp']
      rw [sum_congr rfl fun x _ => h2 x, h1, Finset.sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [hP]
      dsimp only
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    have Pb : ∀ r, |P r| ≤ 3 * (k : ℝ) ^ 4 / g := by
      intro r
      have cb : ∀ a, 1 / 2 ≤ 1 - l a * μ r := fun a => by
        have h := c1 (e (a, r))
        rwa [hcv] at h
      have diff : ∀ a, |lm a r - l a| ≤ 2 * |μ r| * l a ^ 2 := by
        intro a
        have h0 : 0 < 1 - l a * μ r := by linarith [cb a]
        have e1 : lm a r - l a = μ r * l a ^ 2 / (1 - l a * μ r) := by
          simp only [hlm]; field_simp; ring
        rw [e1, abs_div, abs_of_pos h0, abs_mul, abs_of_nonneg (sq_nonneg (l a)), div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left (cb a) (show 0 ≤ 2 * |μ r| * l a ^ 2 by positivity)
        linarith
      have split : P r = W v w + ∑ a, (lm a r - l a) * (Q v a * Q w a) := by
        have h1 : W v w = ∑ a, l a * (Q v a * Q w a) := by
          simp only [hW, ← hQ]
          exact sum_congr rfl fun a _ => by ring
        rw [hP, h1, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
      have h2 : |∑ a, (lm a r - l a) * (Q v a * Q w a)| ≤
          |μ r| * (∑ a, l a ^ 2 * Q v a ^ 2 + ∑ a, l a ^ 2 * Q w a ^ 2) := by
        rw [← sum_add_distrib, mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right (diff a) (abs_nonneg _)).trans ?_
        have h3 : 2 * |Q v a * Q w a| ≤ Q v a ^ 2 + Q w a ^ 2 := by
          rw [abs_mul, ← sq_abs (Q v a), ← sq_abs (Q w a), ← mul_assoc]
          exact two_mul_le_add_sq _ _
        have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |μ r| * l a ^ 2 by positivity)
        linarith
      have Wb : |W v w| ≤ k / g := by
        simp only [hW, abs_mul, Nat.abs_cast]
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (centb v w) k0.le
      have h5 := h2.trans (mul_le_mul (μb r) (add_le_add (Wsqb v) (Wsqb w))
        (add_nonneg (sum_nonneg fun a _ => by positivity) (sum_nonneg fun a _ => by positivity))
        (sq_nonneg _))
      rw [split]
      refine (abs_add_le _ _).trans ((add_le_add Wb h5).trans ?_)
      have h6 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ k1 (by norm_num)
      have e2 : (k : ℝ) / g + (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 / g + (k : ℝ) ^ 2 / g) =
          (k + 2 * (k : ℝ) ^ 4) / g := by ring
      rw [e2]
      exact div_le_div_of_nonneg_right (by linarith) gR.le
    rw [Γlam, Complex.norm_real, Real.norm_eq_abs, eΓ]
    have Esum : ∑ r, |E p r * E p' r| ≤ 1 := by
      have h1 : ∀ x : Fin k × Fin k, ∑ r, E x r ^ 2 = 1 := fun x => by
        have := hEo x x
        rw [if_pos rfl] at this
        simpa only [_root_.sq] using this
      have h2 : ∑ r, |E p r * E p' r| ≤ ∑ r, (E p r ^ 2 + E p' r ^ 2) / 2 := by
        refine sum_le_sum fun r _ => ?_
        have := two_mul_le_add_sq (|E p r|) (|E p' r|)
        rw [sq_abs, sq_abs] at this
        rw [abs_mul]; linarith
      rw [← sum_div, sum_add_distrib, h1, h1] at h2
      linarith
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h7 : ∀ r, |E p r * E p' r * P r| ≤ |E p r * E p' r| * (3 * (k : ℝ) ^ 4 / g) := fun r => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Pb r) (abs_nonneg _)
    refine (sum_le_sum fun r _ => h7 r).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right Esum (by positivity)).trans ?_
    rw [one_mul, hκ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) gN
  -- norms on supports
  set μt : ℕ → ℝ := fun m => min L (κ * ((m : ℝ) * (k : ℝ) ^ 2)) with hμt
  have κ0 : 0 < κ := by positivity
  have Lpos : 0 < L := by positivity
  have μpos : ∀ m, 1 ≤ m → m ≤ 2 * n → 0 < μt m := by
    intro m hm _
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact lt_min Lpos (by positivity)
  have hbd : ∀ J : Finset (Fin (2 * n)), J.Nonempty →
      Bd (fun a b => if (e.symm a).1 ∈ J ∧ (e.symm b).1 ∈ J then Γ a b else 0) (μt J.card) := by
    intro J _ w
    set S : Finset (Fin M) := univ.filter fun a => (e.symm a).1 ∈ J with hS
    set w' : Fin M → ℂ := fun a => if (e.symm a).1 ∈ J then w a else 0 with hw'
    have e1 : ∑ a, ∑ b, (if (e.symm a).1 ∈ J ∧ (e.symm b).1 ∈ J then Γ a b else 0) * (w a * w b) =
        ∑ a, ∑ b, Γ a b * (w' a * w' b) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [hw']
      by_cases ha : (e.symm a).1 ∈ J <;> by_cases hb : (e.symm b).1 ∈ J <;> simp [ha, hb]
    have sq' : ∑ a, ‖w' a‖ ^ 2 ≤ ∑ a, ‖w a‖ ^ 2 := by
      refine sum_le_sum fun a _ => ?_
      simp only [hw']
      split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
    have B1 : ‖∑ a, ∑ b, Γ a b * (w' a * w' b)‖ ≤ L * ∑ a, ‖w a‖ ^ 2 :=
      (glob w').trans (mul_le_mul_of_nonneg_left sq' L0)
    have cardS : S.card = J.card * (k * k) := by
      have h1 : S.card = (J ×ˢ (univ : Finset (Fin k × Fin k))).card := by
        refine card_equiv e.symm fun a => ?_
        simp [hS, mem_product]
      rw [h1, card_product, card_univ, Fintype.card_prod, Fintype.card_fin]
    have w'S : ∑ a, ‖w' a‖ = ∑ a ∈ S, ‖w' a‖ := by
      symm
      refine sum_subset (subset_univ _) fun a _ ha => ?_
      have : (e.symm a).1 ∉ J := fun h => ha (mem_filter.2 ⟨mem_univ _, h⟩)
      simp only [hw', if_neg this, norm_zero]
    have B2 : ‖∑ a, ∑ b, Γ a b * (w' a * w' b)‖ ≤ κ * ((J.card : ℝ) * (k : ℝ) ^ 2) * ∑ a, ‖w a‖ ^ 2 := by
      have h1 : ‖∑ a, ∑ b, Γ a b * (w' a * w' b)‖ ≤ κ * (∑ a, ‖w' a‖) ^ 2 := by
        rw [_root_.sq, sum_mul_sum, mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
        rw [mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (entry a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun a => ‖w' a‖)
      rw [← w'S, cardS] at h2
      have h3 : ∑ a ∈ S, ‖w' a‖ ^ 2 ≤ ∑ a, ‖w a‖ ^ 2 :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans sq'
      have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
      refine h1.trans ((mul_le_mul_of_nonneg_left h4 κ0.le).trans_eq ?_)
      push_cast; ring
    rw [e1]
    simp only [hμt]
    rcases le_total L (κ * ((J.card : ℝ) * (k : ℝ) ^ 2)) with h | h
    · rw [min_eq_left h]; exact B1
    · rw [min_eq_right h]; exact B2
  -- the sizes
  have sq1 : ∀ m, Real.sqrt (Real.exp 1 * μt m) ≤ 3 * (k * r) := by
    intro m
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h1 : μt m ≤ 2 * (k * β) := min_le_left _ _
    have h2 : Real.exp 1 * μt m ≤ 3 * (2 * (k * β)) := by
      refine mul_le_mul e3 h1 (le_min L0 (by positivity)) (by norm_num)
    refine h2.trans ?_
    have h3 : (k : ℝ) * β ≤ (k : ℝ) ^ 2 * β := mul_le_mul_of_nonneg_right (le_self_pow₀ k1 two_ne_zero) β0.le
    have h4 : (3 * ((k : ℝ) * r)) ^ 2 = 9 * ((k : ℝ) ^ 2 * β) := by rw [← rr]; ring
    rw [h4]
    have h5 : 0 ≤ (k : ℝ) ^ 2 * β := by positivity
    linarith
  have e4 : Real.exp 4 ≤ Real.exp 15 := Real.exp_le_exp.2 (by norm_num)
  have hx : ∀ m, 1 ≤ m → m ≤ 2 * n →
      2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * Real.sqrt (Real.exp 1 * μt m)) ≤ 1 := by
    intro m _ _
    have h1 : 2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * Real.sqrt (Real.exp 1 * μt m)) ≤
        2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * (3 * (k * r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sq1 m) (by positivity)) (by positivity)
    have h2 : 2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * (3 * (k * r))) = 6 * Real.exp 4 * ((k : ℝ) ^ 4 * r) := by ring
    have h3 := mul_le_mul (show 6 * Real.exp 4 ≤ 6 * Real.exp 15 by linarith) (krp 4 (by norm_num))
      (by positivity) (by positivity)
    have h4 : 6 * Real.exp 15 * (1 / (2 * (10000 * Real.exp 15))) ≤ 1 := by
      have : Real.exp 15 ≠ 0 := (Real.exp_pos _).ne'
      field_simp
      norm_num
    linarith
  have hbq : ∀ m, 1 ≤ m → m ≤ 2 * n → Real.exp 1 * ((2 * n : ℕ) : ℝ) *
      (3 * (2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * Real.sqrt (Real.exp 1 * μt m))) ^ 3) / m ≤ q := by
    intro m hm hmn
    have mR : (0 : ℝ) < m := by exact_mod_cast hm
    rw [← hN, div_le_iff₀ mR]
    set R : ℝ := Real.sqrt (Real.exp 1 * μt m) with hR
    have R0 : 0 ≤ R := Real.sqrt_nonneg _
    have μ0 : 0 ≤ μt m := (μpos m hm hmn).le
    have R2 : R ^ 2 = Real.exp 1 * μt m := Real.sq_sqrt (mul_nonneg (Real.exp_nonneg _) μ0)
    have R3 : R ^ 3 ≤ Real.exp 1 * (κ * ((m : ℝ) * (k : ℝ) ^ 2)) * (3 * (k * r)) := by
      rw [show R ^ 3 = R ^ 2 * R by ring, R2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_nonneg _)) (sq1 m) R0
        (by positivity)
    have h1 : Real.exp 1 * N * (3 * (2 * (k : ℝ) ^ 2 * (Real.exp 4 * k * R)) ^ 3) =
        24 * Real.exp 1 * Real.exp 4 ^ 3 * N * (k : ℝ) ^ 9 * R ^ 3 := by ring
    have h2 := mul_le_mul_of_nonneg_left R3 (show 0 ≤ 24 * Real.exp 1 * Real.exp 4 ^ 3 * N * (k : ℝ) ^ 9 by positivity)
    have ex : Real.exp 1 * Real.exp 4 ^ 3 * Real.exp 1 = Real.exp 14 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; norm_num
    have h3 : 24 * Real.exp 1 * Real.exp 4 ^ 3 * N * (k : ℝ) ^ 9 *
        (Real.exp 1 * (κ * ((m : ℝ) * (k : ℝ) ^ 2)) * (3 * (k * r))) =
        216 * Real.exp 14 / c₀ * ((k : ℝ) ^ 16 * r) * m := by
      rw [← ex, hκ]
      have : c₀ ≠ 0 := hc.ne'
      have : N ≠ 0 := N0.ne'
      field_simp
      ring
    have h4 : 216 * Real.exp 14 / c₀ ≤ C := by
      have h5 : Real.exp 14 ≤ Real.exp 15 := Real.exp_le_exp.2 (by norm_num)
      have h6 : 216 * Real.exp 14 / c₀ ≤ 10000 * Real.exp 15 / c₀ :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_nonneg 14]) hc.le
      have h7 : 0 ≤ 10000 * Real.exp 15 := by positivity
      linarith
    have h8 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (k : ℝ) ^ 16 * r * m by positivity)
    rw [h1, hq]
    refine h2.trans (h3.le.trans ?_)
    linarith
  have main := rem_bound e B Γ (fun _ _ => rfl) y NY (by omega) L L0 hLs hpars μt μpos hbd hx q q0 q12 hbq
  have eZ : (fun h : Fin M → ℝ => ∏ v, uu y (zv e s Q E (fun i => h i / Real.sqrt (1 - c i)) v)) =
      fun h => ∏ v, uu y (fun p => ∑ j, B (e (v, p)) j * (h j : ℂ)) := by
    funext h
    refine prod_congr rfl fun v _ => congrArg _ (funext fun p => ?_)
    unfold zv
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    simp only [hB, hA, hd, Prod.mk.eta, e.symm_apply_apply]
    push_cast
    ring
  rw [eZ]
  refine main.trans ?_
  have : ε' ≤ ε := min_le_left _ _
  linarith

/-- **Proposition 5.1**, without hypotheses. -/
theorem section5 : DenseHost.Section5 := section5_of_fieldRem fieldRem

end

end DenseHost.Blocks
