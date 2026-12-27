module

public import HamBip.Zero.Ident
public import HamiltonDecompositions.HamZeroSaddle

/-!
# Two saddle points

`disc`: if `AL` has no zero for `|z|, |w| ≤ r₁` and the remainder is small, then the sum over the Hamiltonian pairs does not vanish for
`|t| ≤ r₁ / (4 K²)`. The saddle point `HamiltonDecompositions.saddleStep` for polynomials without zeros is applied twice, once for each
colour.
-/

@[expose] public section

namespace HamBip.Zero

open Finset Equiv Polynomial
open HamiltonDecompositions (PInj Closed acArcs mem_acArcs)
open LatinSeq.ZeroFree (lft rgt Ad side_cases lft_ne_rgt lft_inj rgt_inj)
open scoped Classical

noncomputable section

/-- The conclusion of the saddle point lemma, for one `n`. -/
def Sad (δ : ℝ) (N : ℕ) : Prop :=
  ∀ (l : ℂ[X]) (F : ℂ → ℂ) (R : ℝ) (t : ℂ), l.natDegree ≤ N - 1 → 4 * ‖t‖ ≤ R →
    (∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ F z ∧ l.eval z = Complex.exp (F z) ∧ ‖F z‖ ≤ δ * N) →
    ∀ r : ℂ, ‖r‖ ≤ Real.exp (-(2 * N)) →
      (∑ s ∈ range N, l.coeff s * t ^ s * ((N - 1 - s).factorial : ℂ) / (N : ℂ) ^ (N - s)) + r ≠ 0

/-- `t^k (n - 1 - k)! / n^(n - k)`. -/
def wm (n : ℕ) (t : ℂ) (k : ℕ) : ℂ := t ^ k * ((n - 1 - k).factorial : ℂ) / (n : ℂ) ^ (n - k)

/-- The saddle point for a sum of monomials without zero. -/
theorem saddle_apply {δ K : ℝ} {n : ℕ} (hS : Sad δ n) (hK : 2 ≤ K) (hKδ : 2 / K ≤ δ) {ι : Type*} (S : Finset ι) (c : ι → ℂ) (k : ι → ℕ)
    (hk : ∀ i ∈ S, k i < n) {R : ℝ} (hR : 0 < R) {t : ℂ} (ht : 4 * ‖t‖ ≤ R) (nz : ∀ z : ℂ, ‖z‖ ≤ K * R → ∑ i ∈ S, c i * z ^ k i ≠ 0) {r : ℂ}
    (hr : ‖r‖ ≤ Real.exp (-(2 * n)) * ‖∑ i ∈ S, c i * 0 ^ k i‖) : ∑ i ∈ S, c i * wm n t (k i) + r ≠ 0 := by
  set p : ℂ[X] := ∑ i ∈ S, C (c i) * X ^ k i with hp
  have ev : ∀ z, p.eval z = ∑ i ∈ S, c i * z ^ k i := fun z => by rw [hp]; simp [eval_finsetSum]
  have hd : p.natDegree ≤ n - 1 := natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := hk i hi; omega)
  obtain ⟨F, hF⟩ := exists_log (p := p) (n := n) (hd.trans (Nat.sub_le _ _)) hK hR fun z hz => by rw [ev]; exact nz z hz
  have p0 : p.eval 0 ≠ 0 := by rw [ev]; exact nz 0 (by rw [norm_zero]; positivity)
  have np : 0 < ‖p.eval 0‖ := norm_pos_iff.2 p0
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h := hS (C (p.eval 0)⁻¹ * p) F R t ((natDegree_C_mul_le _ _).trans hd) ht (fun z hz => by
    obtain ⟨f1, f2, f3⟩ := hF z hz
    refine ⟨f1, ?_, f3.trans (mul_le_mul_of_nonneg_right hKδ n0)⟩
    rw [eval_mul, eval_C, f2, ← mul_assoc, inv_mul_cancel₀ p0, one_mul]) ((p.eval 0)⁻¹ * r) (by
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ np, mul_comm, ev]; exact hr)
  -- the linear form on the coefficients
  have lin : ∑ s ∈ range n, (C (p.eval 0)⁻¹ * p).coeff s * t ^ s * ((n - 1 - s).factorial : ℂ) / (n : ℂ) ^ (n - s) =
      (p.eval 0)⁻¹ * ∑ i ∈ S, c i * wm n t (k i) := by
    have e1 : ∀ s, (C (p.eval 0)⁻¹ * p).coeff s = (p.eval 0)⁻¹ * ∑ i ∈ S, if s = k i then c i else 0 := by
      intro s
      rw [coeff_C_mul, hp, finsetSum_coeff]
      congr 1
      exact sum_congr rfl fun i _ => coeff_C_mul_X_pow _ _ _
    have e2 : ∀ s, (C (p.eval 0)⁻¹ * p).coeff s * t ^ s * ((n - 1 - s).factorial : ℂ) / (n : ℂ) ^ (n - s) =
        (p.eval 0)⁻¹ * ∑ i ∈ S, if s = k i then c i * wm n t s else 0 := by
      intro s
      have : (C (p.eval 0)⁻¹ * p).coeff s * t ^ s * ((n - 1 - s).factorial : ℂ) / (n : ℂ) ^ (n - s) =
          (C (p.eval 0)⁻¹ * p).coeff s * wm n t s := by unfold wm; ring
      rw [this, e1, mul_assoc, sum_mul]
      congr 1
      exact sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [sum_congr rfl fun s _ => e2 s, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [sum_ite_eq', if_pos (mem_range.2 (hk i hi))]
  rw [lin, ← mul_add] at h
  exact right_ne_zero_of_mul h

section disc
variable {n : ℕ} (B : Fin n → Fin n → ℝ)

theorem empty_mem (hn : 1 ≤ n) : (∅ : Finset (Fin (n + n) × Fin (n + n))) ∈ Ai n ∧ aa (∅ : Finset (Fin (n + n) × Fin (n + n))) = n := by
  have h1 : (∅ : Finset (Fin (n + n) × Fin (n + n))) ∈ acArcs := by
    refine mem_acArcs.2 ⟨⟨by simp, by simp, by simp⟩, fun R hR => ?_⟩
    by_contra ne
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 ne
    obtain ⟨w, _, h⟩ := hR v hv
    exact notMem_empty _ h
  have o1u : o1 (∅ : Finset (Fin (n + n) × Fin (n + n))) = univ := eq_univ_iff_forall.2 fun c => mem_o1.2 fun w => notMem_empty _
  have o2u : o2 (∅ : Finset (Fin (n + n) × Fin (n + n))) = univ := eq_univ_iff_forall.2 fun c => mem_o2.2 fun w => notMem_empty _
  have sc0 : sc (∅ : Finset (Fin (n + n) × Fin (n + n))) = ∅ := by
    refine eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨_, c, hc⟩ := mem_filter.1 hs
    rw [(en_spec h1).self _ fun w => notMem_empty _] at hc
    exact lft_ne_rgt _ _ hc.symm
  refine ⟨mem_filter.2 ⟨mem_Ac.2 ⟨h1, fun q hq => absurd hq (notMem_empty _)⟩, ?_⟩, ?_⟩
  · rw [o1u, o2u, card_univ, Fintype.card_fin]; exact ⟨hn, hn⟩
  · unfold aa; rw [o1u, sc0, card_univ, Fintype.card_fin, card_empty]; simp

theorem eq_empty_of {E : Finset (Fin (n + n) × Fin (n + n))} (h1 : k1 E = 0) (h2 : k2 E = 0) : E = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  rcases side q.1 with h | h
  · have : q ∈ E1 E := mem_filter.2 ⟨hq, h⟩
    rw [card_eq_zero.1 h1] at this; exact notMem_empty _ this
  · have : q ∈ E2 E := mem_filter.2 ⟨hq, h⟩
    rw [card_eq_zero.1 h2] at this; exact notMem_empty _ this

/-- `n! / n^n ≥ e^(-n)`. -/
theorem stirling_low (hn : 1 ≤ n) : Real.exp (-n) ≤ (n.factorial : ℝ) / (n : ℝ) ^ n := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg _) n
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have n0 : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  rw [div_le_iff₀ f0] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div, div_le_iff₀ f0]
  exact h

/-- **No zero of the sum over the Hamiltonian pairs.** -/
theorem disc (hn : 1 ≤ n) {δ K : ℝ} (hS : Sad δ n) (hK : 2 ≤ K) (hKδ : 2 / K ≤ δ) {r₁ : ℝ} (hr : 0 < r₁)
    (hAL : ∀ z w : ℂ, ‖z‖ ≤ r₁ → ‖w‖ ≤ r₁ → AL B z w ≠ 0) {t : ℂ} (ht : ‖t‖ ≤ r₁ / (4 * K ^ 2))
    (hRm : ‖Rm fun c u => t * n * (B c u : ℂ)‖ ≤ (n : ℝ) ^ (2 * n) * Real.exp (-(4 * n))) :
    ∑ q ∈ hp n, (∏ c, (1 + t * n * (B c (q.1 c) : ℂ))) * ∏ c, (1 + t * n * (B c (q.2 c) : ℂ)) ≠ 0 := by
  have K0 : 0 < K := by linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have nC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set R₂ : ℝ := r₁ / K with hR₂
  have R20 : 0 < R₂ := by positivity
  have KR : K * R₂ = r₁ := by rw [hR₂]; field_simp
  set Φ : ℂ → ℂ → ℂ := fun z w => ∑ E ∈ Ai n, aa E * z ^ k1 E * pB B E * wm n w (k2 E) with hΦ
  have lt1 : ∀ E ∈ Ai n, k1 E < n := fun E hE => (Nh_eq hE).2.1
  have lt2 : ∀ E ∈ Ai n, k2 E < n := fun E hE => (Nh_eq hE).2.2
  -- the first saddle point
  have st1 : ∀ z w : ℂ, ‖z‖ ≤ r₁ → 4 * ‖w‖ ≤ R₂ → Φ z w ≠ 0 := by
    intro z w hz hw
    have h := saddle_apply hS hK hKδ (Ai n) (fun E => aa E * z ^ k1 E * pB B E) k2 lt2 R20 hw (fun u hu => by
      have := hAL z u hz (by rw [← KR]; exact hu)
      rw [AL_Ai] at this
      refine fun q => this ?_
      rw [← q]; exact sum_congr rfl fun E _ => by ring) (r := 0) (by rw [norm_zero]; positivity)
    rwa [add_zero] at h
  -- the lower bound at `z = 0`
  set R₃ : ℝ := r₁ / (4 * K ^ 2) with hR₃
  have R30 : 0 < R₃ := by positivity
  have R32 : 4 * (K * R₃) = R₂ := by rw [hR₃, hR₂]; field_simp
  have t2 : 4 * ‖t‖ ≤ R₂ := by
    have : R₃ ≤ K * R₃ := le_mul_of_one_le_left R30.le (by linarith)
    linarith
  have base : Φ 0 0 = (n.factorial : ℂ) / (n : ℂ) ^ n := by
    obtain ⟨m1, m2⟩ := empty_mem hn
    rw [hΦ]
    dsimp only
    rw [sum_eq_single_of_mem _ m1 fun E _ hE => ?_]
    · have e1 : k1 (∅ : Finset (Fin (n + n) × Fin (n + n))) = 0 := by unfold k1 E1; simp
      have e2 : k2 (∅ : Finset (Fin (n + n) × Fin (n + n))) = 0 := by unfold k2 E2; simp
      have e3 : pB B ∅ = 1 := by unfold pB; simp
      rw [m2, e1, e2, e3]
      unfold wm
      rw [pow_zero, Nat.sub_zero, Nat.sub_zero, ← Nat.mul_factorial_pred (by omega : n ≠ 0)]
      push_cast; ring
    · by_cases h1 : k1 E = 0
      · have h2 : k2 E ≠ 0 := fun h2 => hE (eq_empty_of h1 h2)
        unfold wm; rw [zero_pow h2]; ring
      · rw [zero_pow h1]; ring
  have low : Real.exp (-(2 * n)) ≤ ‖Φ 0 t‖ := by
    obtain ⟨p, hd, ev, _⟩ := mono_sum (n := n) (Ai n) (fun E => aa E * 0 ^ k1 E * pB B E * (((n - 1 - k2 E).factorial : ℂ) / (n : ℂ) ^ (n - k2 E))) k2
      fun E hE => (lt2 E hE).le
    have ev' : ∀ w, p.eval w = Φ 0 w := fun w => by
      rw [ev, hΦ]; exact sum_congr rfl fun E _ => by unfold wm; ring
    obtain ⟨F, hF⟩ := exists_log hd hK R30 fun z hz => by
      rw [ev']; exact st1 0 z (by rw [norm_zero]; exact hr.le) (by linarith)
    obtain ⟨_, f2, f3⟩ := hF t ht
    rw [ev', ev', base] at f2
    rw [f2, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_exp]
    have g1 : -(n : ℝ) ≤ (F t).re := by
      have h1 := (abs_le.1 (Complex.abs_re_le_norm (F t))).1
      have h2 : 2 / K * (n : ℝ) ≤ 1 * n := mul_le_mul_of_nonneg_right (by rw [div_le_one K0]; exact hK) n0.le
      linarith
    calc Real.exp (-(2 * n)) = Real.exp (-n) * Real.exp (-n) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul (stirling_low hn) (Real.exp_le_exp.2 g1) (Real.exp_pos _).le (by positivity)
  -- the second saddle point
  have np : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by positivity
  have npC : (n : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ nC
  have sm : ∀ z : ℂ, ∑ E ∈ Ai n, aa E * pB B E * wm n t (k2 E) * z ^ k1 E = Φ z t := fun z => by
    rw [hΦ]; exact sum_congr rfl fun E _ => by ring
  have st2 := saddle_apply hS hK hKδ (Ai n) (fun E => aa E * pB B E * wm n t (k2 E)) k1 lt1 R20 t2 (fun z hz => by
    rw [sm]; exact st1 z t (by rw [← KR]; exact hz) t2) (r := (Rm fun c u => t * n * (B c u : ℂ)) / (n : ℂ) ^ (2 * n)) (by
    rw [sm, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ np]
    refine hRm.trans ?_
    have h1 : Real.exp (-(4 * n)) = Real.exp (-(2 * n)) * Real.exp (-(2 * n)) := by rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left low (Real.exp_pos (-(2 * (n : ℝ)))).le
    calc (n : ℝ) ^ (2 * n) * (Real.exp (-(2 * n)) * Real.exp (-(2 * n))) ≤ (n : ℝ) ^ (2 * n) * (Real.exp (-(2 * n)) * ‖Φ 0 t‖) :=
          mul_le_mul_of_nonneg_left h2 np.le
      _ = _ := by ring)
  intro h
  rw [ident B (t * n)] at h
  refine st2 ?_
  have key : (∑ E ∈ Ai n, (Nh E : ℂ) * ((t * n) ^ k1 E * (t * n) ^ k2 E * pB B E)) / (n : ℂ) ^ (2 * n) =
      ∑ E ∈ Ai n, aa E * pB B E * wm n t (k2 E) * wm n t (k1 E) := by
    rw [sum_div]
    refine sum_congr rfl fun E hE => ?_
    obtain ⟨e1, e2, e3⟩ := Nh_eq hE
    rw [e1]
    unfold wm
    have p1 : (n : ℂ) ^ (2 * n) = ((n : ℂ) ^ (n - k1 E) * (n : ℂ) ^ k1 E) * ((n : ℂ) ^ (n - k2 E) * (n : ℂ) ^ k2 E) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [p1, mul_pow, mul_pow]
    have q1 : (n : ℂ) ^ (n - k1 E) ≠ 0 := pow_ne_zero _ nC
    have q2 : (n : ℂ) ^ (n - k2 E) ≠ 0 := pow_ne_zero _ nC
    have q3 : (n : ℂ) ^ k1 E ≠ 0 := pow_ne_zero _ nC
    have q4 : (n : ℂ) ^ k2 E ≠ 0 := pow_ne_zero _ nC
    field_simp
  rw [← key, ← add_div, h, zero_div]

end disc

end

end HamBip.Zero
