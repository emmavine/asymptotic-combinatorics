module

public import DenseHost.Blocks.OneMain

@[expose] public section

/-!
# `StepTyp`, part 1: an upper bound for the perfect matchings of every induced subgraph of the host
-/

namespace DenseHost.Blocks

open Finset Matrix OneFactorizations OneFactorizations.Common
open OneFactorizations.ClusterExpansion
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

/-- `(2m-2j-1)!! / (2m-1)!! ≤ (e/m)^j`. -/
lemma df_ratio (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) :
    ((2 * m - 2 * j - 1).doubleFactorial : ℝ) ≤ (2 * m - 1).doubleFactorial * (Real.exp 1 / m) ^ j := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := prod_ge m j hj
  have h2 := df_split m j hj
  rw [h2, Nat.cast_mul, Nat.cast_prod, mul_assoc]
  refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
  rw [div_pow, mul_div_assoc', one_le_div (pow_pos m0 _), mul_comm]
  exact h1

/-- **Matchings of an induced subgraph.** -/
lemma pm_le {N g : ℕ} {β : ℝ} (G : SimpleGraph (Fin N)) (hN : 0 < N) (hg : 0 < g) (hβ : 0 < β)
    (hnorm : opNorm (centred G g) ≤ β) (S : Finset (Fin N)) :
    ‖mh (fun u v => if G.Adj u v then (1 : ℂ) else 0) S‖ ≤
      (S.card - 1).doubleFactorial * ((g : ℝ) / N) ^ (S.card / 2) * Real.exp (6 * N * Real.sqrt β) := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have gR : (0 : ℝ) < g := by exact_mod_cast hg
  have hrhs : (0 : ℝ) ≤ (S.card - 1).doubleFactorial * ((g : ℝ) / N) ^ (S.card / 2) *
      Real.exp (6 * N * Real.sqrt β) := by positivity
  set R : Matrix (Fin N) (Fin N) ℝ := centred G g with hR
  set Rc : Matrix (Fin N) (Fin N) ℂ := R.map Complex.ofReal with hRc
  have Rsym : ∀ a b, Rc a b = Rc b a := fun a b => by
    simp only [hRc, hR, Matrix.map_apply, centred, adj, of_apply, G.adj_comm]
  have eA : ∀ a b : Fin N, (if G.Adj a b then (1 : ℂ) else 0) = (g : ℂ) / N + (g : ℂ) * Rc a b := by
    intro a b
    have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [hRc, hR, Matrix.map_apply, centred, adj, of_apply]
    push_cast [apply_ite Complex.ofReal]
    field_simp
    ring
  rcases Nat.even_or_odd S.card with ⟨m, hm⟩ | hodd
  swap
  · have : mh (fun u v => if G.Adj u v then (1 : ℂ) else 0) S = 0 := by
      have h0 : mOn S = ∅ := by
        rw [← card_eq_zero, card_mOn, if_neg (Nat.not_even_iff_odd.2 hodd)]
      rw [mh, h0, sum_empty]
    rw [this, norm_zero]; exact hrhs
  rcases Nat.eq_zero_or_pos m with h0 | hm1
  · have : S = ∅ := card_eq_zero.1 (by omega)
    subst this
    rw [mh_empty, norm_one, card_empty]
    simp only [Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one, Nat.zero_div, pow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  have hS : S.card = 2 * m := by omega
  have mN : m ≤ N := by
    have := (card_le_univ S).trans_eq (Fintype.card_fin N)
    omega
  set ρ : ℝ := Real.sqrt (Real.exp 1 * β) with hρ
  have ρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have nRc : ‖Rc‖ ≤ β := norm_map_le R hβ.le hnorm
  have hhaf : ∀ T : Finset (Fin N), ‖haf Rc (ind T)‖ ≤ ρ ^ T.card := by
    intro T
    have h := haf_bound (W := fun a b => Rc a b) hβ (bd_of_norm _ nRc) le_rfl (ind T)
    refine h.trans_eq ?_
    have : ∀ a, beta ρ (ind T a) = if a ∈ T then ρ else 1 := fun a => by
      unfold ind
      split_ifs <;> simp [beta]
    simp only [← hρ, this, prod_ite_mem, univ_inter, prod_const]
  set X : ℝ := Real.sqrt (Real.exp 1 * N / m) * ρ with hX
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have X0 : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) ρ0
  set p : ℝ := (g : ℝ) / N with hp
  have p0 : 0 < p := div_pos gR NR
  rw [show (fun u v => if G.Adj u v then (1 : ℂ) else 0) =
      (fun u v => (g : ℂ) / N + (g : ℂ) * Rc u v) from funext fun u => funext fun v => eA u v,
    mh_add (fun _ _ => (g : ℂ) / N) (fun a b => (g : ℂ) * Rc a b) (fun _ _ => rfl)
      (fun a b => by rw [Rsym])]
  have hterm : ∀ T ∈ S.powerset, ‖mh (fun _ _ => (g : ℂ) / N) (S \ T) * mh (fun a b => (g : ℂ) * Rc a b) T‖ ≤
      (S.card - 1).doubleFactorial * p ^ (S.card / 2) * X ^ T.card := by
    intro T hT
    rw [mem_powerset] at hT
    have hsub : (S \ T).card = S.card - T.card := card_sdiff_of_subset hT
    have hTS := card_le_card hT
    have hrhs' : (0 : ℝ) ≤ (S.card - 1).doubleFactorial * p ^ (S.card / 2) * X ^ T.card := by positivity
    rw [mh_const, ← haf_ind (fun a b => (g : ℂ) * Rc a b) (fun a b => by rw [Rsym]) T,
      show haf (fun a b => (g : ℂ) * Rc a b) (ind T) = (g : ℂ) ^ (sz (ind T) / 2) * haf Rc (ind T) from
        haf_smul (fun a b => Rc a b) _ _]
    have hsz : sz (ind T) = T.card := by
      simp only [sz, ind, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
    rw [hsz]
    split_ifs with he
    swap
    · rw [zero_mul, norm_zero]; exact hrhs'
    by_cases hTe : T.card % 2 = 0
    swap
    · rw [haf_odd Rc (p := ind T) (by rw [hsz]; exact hTe), mul_zero, mul_zero, norm_zero]; exact hrhs'
    obtain ⟨j, hj⟩ : ∃ j, T.card = 2 * j := ⟨T.card / 2, by omega⟩
    have hjm : j ≤ m := by omega
    have e1 : (S \ T).card / 2 = m - j := by omega
    have e2 : (S \ T).card - 1 = 2 * m - 2 * j - 1 := by omega
    have e3 : T.card / 2 = j := by omega
    have e4 : S.card / 2 = m := by omega
    rw [e1, e2, e3, e4, hS, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_div,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    have h1 := df_ratio m j hm1 hjm
    have h2 := hhaf T
    rw [hj] at h2 ⊢
    have eX : X ^ (2 * j) = (Real.exp 1 / m) ^ j * (N : ℝ) ^ j * ρ ^ (2 * j) := by
      rw [hX, mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity), ← mul_pow (Real.exp 1 / m)]
      congr 2
      ring
    have ep : (g : ℝ) ^ j = p ^ j * (N : ℝ) ^ j := by
      rw [← mul_pow, hp, div_mul_cancel₀ _ NR.ne']
    have epm : p ^ (m - j) * p ^ j = p ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
    change p ^ (m - j) * ((2 * m - 2 * j - 1).doubleFactorial : ℝ) * ((g : ℝ) ^ j * ‖haf Rc (ind T)‖) ≤ _
    rw [eX, ep, ← epm]
    have key := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ p ^ (m - j) * p ^ j * (N : ℝ) ^ j * ((2 * m - 2 * j - 1).doubleFactorial : ℝ) by positivity)
    have key2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ p ^ (m - j) * p ^ j * (N : ℝ) ^ j * ρ ^ (2 * j) by positivity)
    calc p ^ (m - j) * ((2 * m - 2 * j - 1).doubleFactorial : ℝ) * (p ^ j * (N : ℝ) ^ j * ‖haf Rc (ind T)‖)
        = p ^ (m - j) * p ^ j * (N : ℝ) ^ j * ((2 * m - 2 * j - 1).doubleFactorial : ℝ) *
          ‖haf Rc (ind T)‖ := by ring
      _ ≤ p ^ (m - j) * p ^ j * (N : ℝ) ^ j * ((2 * m - 2 * j - 1).doubleFactorial : ℝ) * ρ ^ (2 * j) := key
      _ = p ^ (m - j) * p ^ j * (N : ℝ) ^ j * ρ ^ (2 * j) * ((2 * m - 2 * j - 1).doubleFactorial : ℝ) := by ring
      _ ≤ p ^ (m - j) * p ^ j * (N : ℝ) ^ j * ρ ^ (2 * j) *
          (((2 * m - 1).doubleFactorial : ℝ) * (Real.exp 1 / m) ^ j) := key2
      _ = ((2 * m - 1).doubleFactorial : ℝ) * (p ^ (m - j) * p ^ j) *
          ((Real.exp 1 / m) ^ j * (N : ℝ) ^ j * ρ ^ (2 * j)) := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∑ T ∈ S.powerset, X ^ T.card = (X + 1) ^ S.card := by
    rw [← sum_pow_mul_eq_add_pow]
    exact sum_congr rfl fun T _ => by rw [one_pow, mul_one]
  rw [h1]
  have h2 : (X + 1) ^ S.card ≤ Real.exp (S.card * X) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp X) _
  refine h2.trans (Real.exp_le_exp.2 ?_)
  -- `2m X ≤ 6 N √β`
  have h3 : X = Real.exp 1 * Real.sqrt β * Real.sqrt (N / m) := by
    rw [hX, hρ, show Real.exp 1 * (N : ℝ) / m = Real.exp 1 * (N / m) by ring,
      Real.sqrt_mul (Real.exp_nonneg _), Real.sqrt_mul (Real.exp_nonneg _)]
    have := Real.mul_self_sqrt (Real.exp_nonneg 1)
    calc Real.sqrt (Real.exp 1) * Real.sqrt (N / m) * (Real.sqrt (Real.exp 1) * Real.sqrt β)
        = (Real.sqrt (Real.exp 1) * Real.sqrt (Real.exp 1)) * Real.sqrt β * Real.sqrt (N / m) := by ring
      _ = _ := by rw [this]
  have h4 : (m : ℝ) * Real.sqrt (N / m) ≤ N := by
    have h5 : (m : ℝ) * Real.sqrt (N / m) = Real.sqrt (m * N) := by
      rw [show (m : ℝ) * N = (m : ℝ) ^ 2 * (N / m) by field_simp, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq m0.le]
    rw [h5, Real.sqrt_le_left NR.le, sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mN) NR.le
  have h6 := Real.exp_one_lt_d9
  rw [h3, hS]
  push_cast
  calc 2 * (m : ℝ) * (Real.exp 1 * Real.sqrt β * Real.sqrt (N / m))
      = 2 * Real.exp 1 * Real.sqrt β * (m * Real.sqrt (N / m)) := by ring
    _ ≤ 6 * Real.sqrt β * N := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) h4
          (by positivity) (by positivity)
    _ = 6 * N * Real.sqrt β := by ring

end

end DenseHost.Blocks
