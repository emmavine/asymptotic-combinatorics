module

public import TwoFactorizations.Product

/-!
# Regular graphs on an odd number of vertices

The steps `SparseCount` and `InclusionExpansion`, proved. The counting of the library `OneFactorizations` is stated for
`N` vertices and the degree `r` with `N r` even; only its last statements are specialized to `N = 2n`. Here `N = 2n + 1`
and the degree is even.
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter
open OneFactorizations (regs Emu Ymat Word)
open scoped Classical Topology

noncomputable section

section Sparse

open OneFactorizations.SparseUpper hiding Asc tendsto_Asc Asc_pow card_regs_le_sparse
open OneFactorizations OneFactorizations.Common

def Asc (n : ℕ) : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200)

lemma tendsto_Asc : Tendsto Asc atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id))

lemma Asc_pow (n : ℕ) : Asc n ^ 200 = ((2 * n + 1 : ℕ) : ℝ) := by
  unfold Asc
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- The sparse upper bound for the degrees `k ≤ 4b` such that `N k` is even, `N = 2n + 1`. -/
theorem card_regs_le_sparse {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ 4 * bsize n → Even k →
      ((regs (2 * n + 1) k).card : ℝ) ≤ (1 + τ) *
        ((((2 * n + 1) * k - 1).doubleFactorial : ℝ) / (k.factorial : ℝ) ^ (2 * n + 1) *
          Real.exp (-(((k : ℝ) ^ 2 - 1) / 4))) := by
  set δ : ℝ := Real.log (1 + τ) / 2 with hδ
  have δ0 : 0 < δ := by
    have := Real.log_pos (show 1 < 1 + τ by linarith)
    positivity
  have e1 : Real.exp (-δ / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - Real.exp (-δ / 2) by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set q : ℝ := (1 / 2) ^ T with hq
  have q0 : 0 ≤ q := by positivity
  set K : ℝ := 836 + 24 * T with hK
  have K0 : 0 < K := by positivity
  have ev : ∀ᶠ n in atTop, 4 * K / Asc n ≤ min δ 1 :=
    (tendsto_Asc.const_div_atTop (4 * K)).eventually_le_const (lt_min δ0 one_pos)
  filter_upwards [ev, tendsto_Asc.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with n hn hA hn1 k hk1 hk2 hkev
  set A := Asc n with hAdef
  have A0 : 0 < A := by linarith
  set N := 2 * n + 1 with hNdef
  have N0 : 0 < N := by omega
  have kA : (k : ℝ) ≤ 4 * A := by
    have h1 : (bsize n : ℝ) ≤ A := Nat.floor_le A0.le
    have h2 : (k : ℝ) ≤ 4 * (bsize n : ℝ) := by exact_mod_cast hk2
    linarith
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set L : ℕ := 2 * k ^ 2 + T with hL
  set ρ : ℝ := 24 * (L : ℝ) + 3 * (k : ℝ) ^ 2 + 4 * k + 4 with hρ
  set M : ℝ := ((N * k : ℕ) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.mul_pos N0 hk1
  have NM : (N : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast Nat.le_mul_of_pos_right N hk1
  have ρ0 : 0 ≤ ρ := by positivity
  have k2 : (k : ℝ) ^ 2 ≤ 16 * A ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ k) kA 2
    nlinarith
  have A2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have ρA : ρ ≤ K * A ^ 2 := by
    have eL : (L : ℝ) = 2 * (k : ℝ) ^ 2 + T := by rw [hL]; push_cast; ring
    have h1 : 4 * (k : ℝ) ≤ 16 * A ^ 2 := by
      have : A ≤ A ^ 2 := le_self_pow₀ hA (by norm_num)
      linarith
    have h2 : (24 * (T : ℝ) + 4) ≤ (24 * T + 4) * A ^ 2 :=
      le_mul_of_one_le_right (by positivity) A2
    rw [hρ, eL, hK]
    nlinarith
  have main : 4 * K * A ^ 4 / M ≤ 4 * K / A := by
    have h1 : A ^ 5 ≤ M := by
      refine le_trans ?_ NM
      rw [← Asc_pow n]
      exact pow_le_pow_right₀ hA (by norm_num)
    rw [div_le_div_iff₀ M0 A0, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  set ε : ℝ := ρ / M with hε
  have ε0 : 0 ≤ ε := div_nonneg ρ0 M0.le
  have εle : 4 * A ^ 2 * ε ≤ min δ 1 := by
    refine le_trans ?_ (main.trans hn)
    rw [hε, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ M0.le
    have := mul_le_mul_of_nonneg_left ρA (sq_nonneg A)
    calc 4 * A ^ 2 * ρ = 4 * (A ^ 2 * ρ) := by ring
      _ ≤ 4 * (A ^ 2 * (K * A ^ 2)) := by linarith
      _ = 4 * K * A ^ 4 := by ring
  have ε1 : ε ≤ 1 := by
    have := le_mul_of_one_le_left ε0 (show 1 ≤ 4 * A ^ 2 by linarith)
    exact this.trans (εle.trans (min_le_right _ _))
  set lam : ℝ := ((k : ℝ) - 1) / 2 with hlam
  have lam0 : 0 ≤ lam := by rw [hlam]; linarith
  set a : ℝ := lam * (1 - ε) with ha
  set b : ℝ := lam ^ 2 * (1 - ε) with hb
  have a0 : 0 ≤ a := mul_nonneg lam0 (by linarith)
  have b0 : 0 ≤ b := mul_nonneg (sq_nonneg _) (by linarith)
  have lamk : lam ≤ (k : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ k1 (by norm_num)
    rw [hlam]; linarith
  have lam2k : lam ^ 2 ≤ (k : ℝ) ^ 2 := by
    refine pow_le_pow_left₀ lam0 ?_ 2
    rw [hlam]; linarith
  have aL : 2 * a + T ≤ L := by
    have : a ≤ lam := mul_le_of_le_one_right lam0 (by linarith)
    have eL : (L : ℝ) = 2 * (k : ℝ) ^ 2 + T := by rw [hL]; push_cast; ring
    rw [eL]; linarith
  have bL : 2 * b + T ≤ L := by
    have : b ≤ lam ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith)
    have eL : (L : ℝ) = 2 * (k : ℝ) ^ 2 + T := by rw [hL]; push_cast; ring
    rw [eL]; linarith
  have bound : ∀ l ≤ L, ∀ m ≤ L,
      ((3 * (2 * l + 4 * m) + 4 + 2 * ((k + 1) * k) + k : ℕ) : ℝ) ≤ ρ ∧
      ((4 * (2 * l + 4 * m) + 3 * k ^ 2 + 4 * k : ℕ) : ℝ) ≤ ρ := by
    intro l hl m hm
    have hl' : (l : ℝ) ≤ L := by exact_mod_cast hl
    have hm' : (m : ℝ) ≤ L := by exact_mod_cast hm
    have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have kk : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
    constructor <;> · rw [hρ]; push_cast; linarith only [hl', hm', L0, kk, k1]
  have S := double_sum (fun l m => ((cls N k l m).card : ℝ)) a b ((Om N k).card : ℝ) a0 b0 L
    (fun l hl => loop_ratio N0 hk1 (bound l hl.le 0 (Nat.zero_le _)).1)
    (fun l hl m hm => dbl_ratio N0 hk1 (bound l hl m hm.le).2)
    (by exact_mod_cast sum_cls_le N k L)
  have Ta := exp_partial a0 L T aL
  have Tb := exp_partial b0 L T bL
  have q1 : Real.exp (-δ / 2) ≤ 1 - q := by linarith
  have q2 : 0 ≤ 1 - q := le_trans (Real.exp_pos _).le q1
  set c : ℝ := ((cls N k 0 0).card : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have S' : c * (Real.exp a * (1 - q)) * (Real.exp b * (1 - q)) ≤ (Om N k).card := by
    refine le_trans ?_ S
    exact mul_le_mul (mul_le_mul_of_nonneg_left Ta c0) Tb
      (mul_nonneg (Real.exp_pos _).le q2)
      (mul_nonneg c0 (sum_nonneg fun i _ => div_nonneg (pow_nonneg a0 _) (Nat.cast_nonneg _)))
  set Λ : ℝ := ((k : ℝ) ^ 2 - 1) / 4 with hΛ
  have sumlam : lam + lam ^ 2 = Λ := by rw [hlam, hΛ]; ring
  have expo : Λ - δ ≤ a + b := by
    have e : a + b = Λ - Λ * ε := by rw [ha, hb, ← sumlam]; ring
    have : Λ * ε ≤ 4 * A ^ 2 * ε := by
      refine mul_le_mul_of_nonneg_right ?_ ε0
      rw [hΛ]; linarith
    have := this.trans (εle.trans (min_le_left _ _))
    linarith
  have low : Real.exp (Λ - 2 * δ) ≤ Real.exp a * (1 - q) * (Real.exp b * (1 - q)) := by
    have e : Real.exp (Λ - 2 * δ)
        = Real.exp (Λ - δ) * (Real.exp (-δ / 2) * Real.exp (-δ / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp a * (1 - q) * (Real.exp b * (1 - q))
        = Real.exp (a + b) * ((1 - q) * (1 - q)) := by rw [Real.exp_add]; ring
    rw [e, e2]
    exact mul_le_mul (Real.exp_le_exp.2 expo) (mul_le_mul q1 q1 (Real.exp_pos _).le q2)
      (by positivity) (Real.exp_pos _).le
  have c1 : c * Real.exp (Λ - 2 * δ) ≤ (Om N k).card := by
    refine le_trans (mul_le_mul_of_nonneg_left low c0) ?_
    rw [← mul_assoc]; exact S'
  have c2 : c ≤ (1 + τ) * (Om N k).card * Real.exp (-Λ) := by
    have e2 : Real.exp (2 * δ) = 1 + τ := by
      rw [hδ, show 2 * (Real.log (1 + τ) / 2) = Real.log (1 + τ) by ring,
        Real.exp_log (by linarith)]
    have e : (1 + τ) * ((Om N k).card : ℝ) * Real.exp (-Λ)
        = (Om N k).card / Real.exp (Λ - 2 * δ) := by
      rw [← e2, Real.exp_sub, Real.exp_neg]
      field_simp
    rw [e, le_div_iff₀ (Real.exp_pos _)]
    exact c1
  have cOm : (Om N k).card = (N * k - 1).doubleFactorial := by
    have h : (univ : Finset (HE N k)).card = N * k := by simp
    rw [OneFactorizations.SparseUpper.Om, card_mOn, h, if_pos]
    exact hkev.mul_left N
  have f0 : (0 : ℝ) < (k.factorial : ℝ) ^ N := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have r : ((regs N k).card : ℝ) * (k.factorial : ℝ) ^ N ≤ c := by
    rw [hc]; exact_mod_cast regs_mul_le N k
  have := r.trans c2
  rw [← le_div_iff₀ f0, cOm] at this
  refine this.trans_eq ?_
  ring

end Sparse

/-- **`SparseCount`**, proved. -/
theorem sparseCount : SparseCount := by
  intro τ hτ
  filter_upwards [card_regs_le_sparse hτ] with n h k hk1 hk2
  have := h (2 * k) (by omega) (by omega) (even_two_mul k)
  refine this.trans (le_of_eq ?_)
  have e : (2 * n + 1) * (2 * k) - 1 = 2 * (2 * n + 1) * k - 1 := by
    congr 1; ring
  rw [e]
  push_cast
  congr 4
  ring

section Inclusion

open OneFactorizations.Inclusion hiding inclusionExpansion all_densities

/-- The complementary degree has the same parity property. -/
lemma even_compl {N j : ℕ} (h : Even (N * j)) (hj : j + 1 ≤ N) : Even (N * (N - 1 - j)) := by
  have h1 : Even (N * (N - 1)) := Nat.even_mul_pred_self N
  have h2 : N * (N - 1) = N * j + N * (N - 1 - j) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [h2, Nat.even_add] at h1
  exact h1.1 h

set_option maxHeartbeats 2000000 in
/-- The expansion for every edge set, all densities. -/
lemma all_densities (M0 : ℕ) : ∃ C : ℝ, ∃ A : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ j : ℕ, Even (N * j) → A ≤ j → j + 1 ≤ N →
    ∀ (V : Finset (Fin N)) (E : Finset (Sym2 (Fin N))), V.card ≤ M0 → Good V E →
      |W j E - pr N j ^ E.card * (1 - (iota E : ℝ) * de N j)
          * W j (∅ : Finset (Sym2 (Fin N)))|
        ≤ pr N j ^ E.card * (C * er N j) * W j (∅ : Finset (Sym2 (Fin N))) := by
  obtain ⟨C, A, C0, A1, h⟩ := sparse M0
  set m := M0 ^ 2 with hm
  set K : ℝ := 2 * C + 4 * (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) with hK
  have K0 : 0 ≤ K := by positivity
  set C' : ℝ := max C (2 ^ m * 2 ^ m * K) with hC'
  refine ⟨C', A, ?_⟩
  filter_upwards [eventually_log, eventually_ge_atTop (max (A ^ 4) (max A (16 + 8 * M0 ^ 3)))]
    with N hlog hN j hpar hAj hjN V E hV hG
  have NA4 : A ^ 4 ≤ N := (le_max_left _ _).trans hN
  have NA : A ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have N16 : 16 + 8 * M0 ^ 3 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast (by omega : 16 ≤ N)
  have hN8 : 8 * (M0 : ℝ) ^ 3 ≤ N := by
    exact_mod_cast (by omega : 8 * M0 ^ 3 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hj1 : 1 ≤ j := A1.trans hAj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have hp : 0 < pr N j := div_pos hj0 hd
  have R0 : 0 ≤ W j (∅ : Finset (Sym2 (Fin N))) := W_nonneg _
  have e0 := er_nonneg N j
  rcases le_or_gt (pr N j) (1 / 2) with hp2 | hp2
  · refine (h N j NA hAj hjN hpar hp2 hlog V E hV hG).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)) R0
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) e0
  -- the dense half
  set j' := N - 1 - j with hj'
  have jj : j' + j + 1 = N := by omega
  have jj' : (j' : ℝ) + j + 1 = N := by exact_mod_cast jj
  set q := pr N j' with hq
  set p := pr N j with hpd
  have pq : p = 1 - q := by
    rw [hpd, hq, pr, pr, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hd.ne']
    linarith
  have q0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hd.le
  have q2 : q ≤ 1 / 2 := by linarith
  have j'N : j' + 1 ≤ N := by omega
  have par' : Even (N * j') := even_compl hpar hjN
  set R := W j (∅ : Finset (Sym2 (Fin N))) with hR
  have RR : W j' (∅ : Finset (Sym2 (Fin N))) = R := by
    have := W_compl (N := N) (j := j) hjN (E := ∅) (by simp)
    rw [← hj'] at this
    simp only [powerset_empty, sum_singleton, card_empty, pow_zero, one_mul] at this
    exact this.symm
  set δ := de N j with hδd
  set δ' := de N j' with hδ'
  have rel : δ' * q ^ 2 = δ * (1 - q) ^ 2 ∨ j' = 0 := by
    rcases eq_or_ne j' 0 with h0 | h0
    · exact Or.inr h0
    left
    have h0' : (j' : ℝ) ≠ 0 := by exact_mod_cast h0
    have ej : (j' : ℝ) = (N : ℝ) - 1 - j := by linarith
    rw [← pq, hδ', hδd, hq, hpd, de, de, pr, pr]
    field_simp
    rw [ej]; ring
  have nM : E.card ≤ m := by
    have sub : E ⊆ V.sym2 := by
      intro x hx
      exact mem_sym2_iff.2 fun y hy => (hG x hx).2 y hy
    rcases E.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · rw [h0]; simp
    have V1 : 1 ≤ V.card := by
      induction x using Sym2.inductionOn with
      | hf a b => exact card_pos.2 ⟨a, (hG _ hx).2 a (Sym2.mem_mk_left _ _)⟩
    have h1 := card_le_card sub
    rw [card_sym2, Nat.choose_two_right, Nat.add_sub_cancel] at h1
    refine h1.trans ((Nat.div_le_of_le_mul ?_).trans (Nat.pow_le_pow_left hV 2))
    nlinarith
  have rp0 : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
  have inv0 : 0 ≤ ((j : ℝ) ^ 2)⁻¹ := by positivity
  have rpe : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ er N j := by unfold er; linarith
  -- `q² ≤ 4 N^{-3/2}` when `j'` is small, and `(q/j')² ≤ N^{-3/2}`
  set x : ℝ := (N : ℝ) ^ (1 / 4 : ℝ) with hx
  have x1 : 1 ≤ x := Real.one_le_rpow (by linarith) (by norm_num)
  have x0 : 0 < x := by linarith
  have xN : x ^ 4 = (N : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have xr : (N : ℝ) ^ (-(3 / 2 : ℝ)) = (x ^ 6)⁻¹ := by
    rw [hx, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hN0.le,
      show (1 / 4 : ℝ) * ((6 : ℕ) : ℝ) = 3 / 2 by norm_num, Real.rpow_neg hN0.le]
  have half : x ^ 4 / 2 ≤ (N : ℝ) - 1 := by rw [xN]; linarith
  have each : ∀ S ∈ E.powerset,
      |W j' S - q ^ S.card * (1 - (iota S : ℝ) * δ') * R| ≤ K * er N j * R := by
    intro S hS
    rw [mem_powerset] at hS
    have gS : Good V S := fun e he => hG e (hS he)
    have RHS0 : 0 ≤ K * er N j * R := mul_nonneg (mul_nonneg K0 e0) R0
    have Sm : S.card ≤ m := (card_le_card hS).trans nM
    rcases Nat.lt_or_ge S.card 2 with h2 | h2
    · rw [iota_small (by omega : S.card ≤ 1), Nat.cast_zero, zero_mul, sub_zero, mul_one]
      rcases Nat.lt_or_ge S.card 1 with h1 | h1
      · have : S = ∅ := card_eq_zero.1 (by omega)
        rw [this, card_empty, pow_zero, one_mul, RR, sub_self, abs_zero]
        exact RHS0
      · obtain ⟨f, rfl⟩ := card_eq_one.1 (by omega : S.card = 1)
        have hg := gS f (mem_singleton_self _)
        induction f using Sym2.inductionOn with
        | hf a b =>
          have hab : a ≠ b := by simpa using hg.1
          have one := W_single (j := j') (N := N) (by omega) hab
          rw [RR] at one
          have : W j' {s(a, b)} = q * R := by
            rw [hq, pr, div_mul_eq_mul_div, eq_div_iff hd.ne', mul_comm]; exact one
          rw [card_singleton, pow_one, this, sub_self, abs_zero]
          exact RHS0
    have qS : q ^ S.card ≤ q ^ 2 := pow_le_pow_of_le_one q0 (by linarith) h2
    have ioS : iota S ≤ M0 ^ 3 * 4 := by
      have out : ∀ y ∉ V, (dg' S y).choose 2 = 0 := by
        intro y hy
        rw [dg'_out gS hy]; rfl
      unfold iota
      rw [← sum_subset (subset_univ V) fun y _ hy => out y hy]
      have : ∀ y ∈ V, (dg' S y).choose 2 ≤ M0 ^ 2 := by
        intro y hy
        refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ 2)
        have := dg'_lt gS hy
        omega
      refine (sum_le_sum this).trans ?_
      rw [sum_const, smul_eq_mul]
      have := Nat.mul_le_mul_right (M0 ^ 2) hV
      have e : M0 * M0 ^ 2 = M0 ^ 3 := by ring
      omega
    have iob : (iota S : ℝ) ≤ (M0 : ℝ) ^ 3 * 4 := by exact_mod_cast ioS
    by_cases hbig : N ≤ j' ^ 4
    · -- the sparse expansion for the complement
      have Aj' : A ≤ j' := (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).1 (NA4.trans hbig)
      have j'0 : (0 : ℝ) < j' := by exact_mod_cast (A1.trans Aj')
      have sp := h N j' NA Aj' j'N par' q2 hlog V S hV gS
      rw [RR, ← hq, ← hδ'] at sp
      refine sp.trans (mul_le_mul_of_nonneg_right ?_ R0)
      have t1 : q ^ S.card * ((j' : ℝ) ^ 2)⁻¹ ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine (mul_le_mul_of_nonneg_right qS (by positivity)).trans ?_
        have e1 : q ^ 2 * ((j' : ℝ) ^ 2)⁻¹ = (((N : ℝ) - 1) ^ 2)⁻¹ := by
          rw [hq, pr]; field_simp
        rw [e1, xr]
        refine inv_anti₀ (by positivity) ?_
        have h1 := pow_le_pow_left₀ (by positivity) half 2
        have x2 : 4 ≤ x ^ 2 := by
          refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
          rw [← pow_mul, show 2 * 2 = 4 from rfl, xN]; linarith
        refine le_trans ?_ h1
        have := mul_le_mul_of_nonneg_left x2 (pow_nonneg x0.le 6)
        have e2 : (x ^ 4 / 2) ^ 2 = x ^ 6 * x ^ 2 / 4 := by ring
        rw [e2]; linarith
      have t2 : q ^ S.card * (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) :=
        mul_le_of_le_one_left rp0 (pow_le_one₀ q0 (by linarith))
      have : q ^ S.card * (C * er N j') ≤ C * (2 * (N : ℝ) ^ (-(3 / 2 : ℝ))) := by
        have e : q ^ S.card * (C * er N j') = C * (q ^ S.card * ((j' : ℝ) ^ 2)⁻¹
            + q ^ S.card * (N : ℝ) ^ (-(3 / 2 : ℝ))) := by unfold er; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (by linarith) C0
      refine this.trans ?_
      have h1 := mul_le_mul_of_nonneg_left rpe (show 0 ≤ 2 * C by positivity)
      have h2' : 2 * C * er N j ≤ K * er N j := by
        refine mul_le_mul_of_nonneg_right ?_ e0
        have : 0 ≤ 4 * (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) := by positivity
        rw [hK]; linarith
      linarith
    · -- the complement is very sparse: trivial bounds
      rw [not_le] at hbig
      have j'x : (j' : ℝ) ≤ x := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) x0.le ?_
        rw [xN]; exact_mod_cast hbig.le
      have q4 : q ^ 2 ≤ 4 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have h1 : q ≤ x / (x ^ 4 / 2) := by
          rw [hq, pr]
          exact div_le_div₀ x0.le j'x (by positivity) half
        refine (pow_le_pow_left₀ q0 h1 2).trans_eq ?_
        rw [xr]; field_simp; ring
      have δ'1 : |δ'| ≤ 1 := by
        have d1 : 1 / ((N : ℝ) - 1) ≤ 1 := by rw [div_le_one hd]; linarith
        have d0 : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
        have a : 0 ≤ 1 / (j' : ℝ) ∧ 1 / (j' : ℝ) ≤ 1 := by
          refine ⟨by positivity, ?_⟩
          rcases Nat.eq_zero_or_pos j' with h0 | h0
          · rw [h0]; simp
          have : (1 : ℝ) ≤ j' := by exact_mod_cast h0
          rw [div_le_one (by linarith)]; exact this
        rw [hδ', de, abs_le]; constructor <;> linarith [a.1, a.2]
      have small : W j' S ≤ 64 ^ m * q ^ 2 * R := by
        rcases Nat.eq_zero_or_pos j' with h0 | h0
        · obtain ⟨f, hf⟩ := card_pos.1 (by omega : 0 < S.card)
          have hg := gS f hf
          induction f using Sym2.inductionOn with
          | hf a b =>
            have hab : a ≠ b := by simpa using hg.1
            have one := W_single (j := j') (N := N) (by omega) hab
            have z : W j' {s(a, b)} = 0 := by
              rw [h0, Nat.cast_zero, zero_mul] at one
              rw [h0]
              exact (mul_eq_zero.1 one).resolve_left hd.ne'
            have le : W j' S ≤ W j' {s(a, b)} := by
              refine sum_le_sum fun G _ => ?_
              have e : has G S = ind G s(a, b) * has G (S.erase s(a, b)) := by
                rw [← has_insert, insert_erase hf]
              have e1 : has G {s(a, b)} = ind G s(a, b) := by simp [has]
              rw [e, e1]
              exact mul_le_of_le_one_right (ind_nonneg _ _) (has_le_one _ _)
            rw [z] at le
            exact le.trans (mul_nonneg (by positivity) R0)
        have hB : Big N j' (M0 + 4) := by
          refine ⟨h0, j'N, ?_, by omega⟩
          have : M0 ≤ M0 ^ 3 := Nat.le_self_pow (by norm_num) _
          have : 8 * (M0 + 4) + 8 ≤ 40 + 8 * M0 := by omega
          rcases Nat.lt_or_ge M0 2 with h | h
          · interval_cases M0 <;> omega
          have : 4 * M0 ≤ M0 ^ 3 := by
            have := Nat.mul_le_mul_right M0 (Nat.mul_le_mul h h)
            have e : M0 * M0 * M0 = M0 ^ 3 := by ring
            omega
          omega
        have crude : ∀ T : Finset (Sym2 (Fin N)), Good V T → W j' T ≤ (64 * q) ^ T.card * R := by
          intro T
          induction T using Finset.induction with
          | empty => intro _; simp [RR]
          | insert f T hfT ih =>
            intro gT
            have gT' : Good V T := fun e he => gT e (mem_insert_of_mem he)
            have hg := gT f (mem_insert_self _ _)
            induction f using Sym2.inductionOn with
            | hf a b =>
              have hab : a ≠ b := by simpa using hg.1
              have c := chord_crude (j := j') hB (by omega : V.card + 4 ≤ M0 + 4) gT'
                (hg.2 a (Sym2.mem_mk_left _ _)) (hg.2 b (Sym2.mem_mk_right _ _)) hab hfT
              rw [card_insert_of_notMem hfT, pow_succ', mul_assoc]
              exact c.trans (mul_le_mul_of_nonneg_left (ih gT') (by positivity))
        refine (crude S gS).trans (mul_le_mul_of_nonneg_right ?_ R0)
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) Sm) qS (pow_nonneg q0 _)
          (by positivity)
      have W0 : 0 ≤ W j' S := W_nonneg _
      have mainb : |q ^ S.card * (1 - (iota S : ℝ) * δ') * R|
          ≤ q ^ 2 * (1 + (M0 : ℝ) ^ 3 * 4) * R := by
        rw [abs_mul, abs_mul, abs_of_nonneg R0, abs_of_nonneg (pow_nonneg q0 _)]
        refine mul_le_mul_of_nonneg_right (mul_le_mul qS ?_ (abs_nonneg _) (sq_nonneg _)) R0
        refine (abs_sub _ _).trans ?_
        rw [abs_one, abs_mul, Nat.abs_cast]
        have := mul_le_mul iob δ'1 (abs_nonneg _) (by positivity)
        linarith
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg W0]
      refine (add_le_add small mainb).trans ?_
      have e : 64 ^ m * q ^ 2 * R + q ^ 2 * (1 + (M0 : ℝ) ^ 3 * 4) * R
          = (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) * q ^ 2 * R := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ R0
      have h1 := mul_le_mul_of_nonneg_left (q4.trans (mul_le_mul_of_nonneg_left rpe
        (by norm_num : (0 : ℝ) ≤ 4)))
        (show (0 : ℝ) ≤ 64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4 by positivity)
      refine h1.trans ?_
      have : (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) * (4 * er N j)
          = 4 * (64 ^ m + 1 + (M0 : ℝ) ^ 3 * 4) * er N j := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ e0
      rw [hK]; linarith
  have first : ∑ S ∈ E.powerset, (-q) ^ S.card * (1 - (iota S : ℝ) * δ')
      = p ^ E.card * (1 - (iota E : ℝ) * δ) := by
    rcases rel with r | r
    · rw [pq]; exact sum_first_order q δ δ' r
    have q00 : q = 0 := by rw [hq, r, pr, Nat.cast_zero, zero_div]
    have δ0 : δ = 0 := by
      have : (j : ℝ) = (N : ℝ) - 1 := by
        rw [r, Nat.cast_zero] at jj'; linarith
      rw [hδd, de, this, sub_self]
    rw [pq, q00, δ0, sum_eq_single ∅]
    · simp [iota_small (S := (∅ : Finset (Sym2 (Fin N)))) (by simp)]
    · intro S _ hS
      rw [neg_zero, zero_pow (card_pos.2 (nonempty_iff_ne_empty.2 hS)).ne', zero_mul]
    · exact fun h => absurd (empty_mem_powerset _) h
  have expand : W j E = ∑ S ∈ E.powerset, (-1) ^ S.card * W j' S :=
    W_compl hjN fun e he => (hG e he).1
  have diff : W j E - p ^ E.card * (1 - (iota E : ℝ) * δ) * R
      = ∑ S ∈ E.powerset, (-1) ^ S.card
          * (W j' S - q ^ S.card * (1 - (iota S : ℝ) * δ') * R) := by
    rw [expand, ← first, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [neg_pow q]; ring
  have total : |W j E - p ^ E.card * (1 - (iota E : ℝ) * δ) * R|
      ≤ 2 ^ m * (K * er N j * R) := by
    rw [diff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ S ∈ E.powerset, |(-1) ^ S.card
        * (W j' S - q ^ S.card * (1 - (iota S : ℝ) * δ') * R)| ≤ K * er N j * R := by
      intro S hS
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact each S hS
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_powerset, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg K0 e0) R0)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) nM
  refine total.trans ?_
  have pm : 1 ≤ 2 ^ m * p ^ E.card := by
    have h1 : (1 : ℝ) / 2 ^ m ≤ p ^ E.card := by
      rw [← one_div_pow]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hp2.le E.card)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) nM
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h2 := mul_le_mul_of_nonneg_left pm
    (show 0 ≤ 2 ^ m * K * er N j * R from
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) K0) e0) R0)
  have h3 : p ^ E.card * (2 ^ m * 2 ^ m * K * er N j) * R
      ≤ p ^ E.card * (C' * er N j) * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_right _ _) e0) (pow_nonneg hp.le _)) R0
  refine le_trans ?_ h3
  refine le_of_eq_of_le (by ring) (h2.trans_eq (by ring))

set_option maxHeartbeats 1000000 in
/-- **`InclusionExpansion`**, proved: the recursion of the library is valid whenever `N r` is even. -/
theorem inclusionExpansion : InclusionExpansion := by
  intro v H
  obtain ⟨C, A, h⟩ := all_densities v
  refine ⟨max C 0, ?_⟩
  have two : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp; omega) tendsto_id
  filter_upwards [two.eventually h, tendsto_bsize.eventually_ge_atTop (max A 1),
    eventually_gt_atTop 0] with n hn hb hn0 j hbj hjd
  have Aj : A ≤ j := ((le_max_left _ _).trans hb).trans hbj
  have j1 : 1 ≤ j := ((le_max_right _ _).trans hb).trans hbj
  have jN : 2 * j + 1 ≤ 2 * n + 1 := by omega
  set N := 2 * n + 1 with hN
  intro φ
  set E : Finset (Sym2 (Fin N)) := H.edgeFinset.image (Sym2.map φ) with hE
  set V : Finset (Fin N) := univ.image φ with hV
  have Vv : V.card ≤ v := card_image_le.trans (by simp)
  have G : Good V E := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    rw [SimpleGraph.mem_edgeFinset] at hf
    refine ⟨fun hd => H.not_isDiag_of_mem_edgeSet hf
      ((Sym2.isDiag_map φ.injective).1 hd), fun x hx => ?_⟩
    obtain ⟨a, _, rfl⟩ := Sym2.mem_map.1 hx
    exact mem_image_of_mem φ (mem_univ a)
  have Ec : E.card = H.edgeFinset.card :=
    card_image_of_injective _ (Sym2.map.injective φ.injective)
  have deg : ∀ y, dg' E (φ y) = H.degree y := by
    intro y
    have : E.filter (fun e => φ y ∈ e)
        = (H.edgeFinset.filter fun e => y ∈ e).image (Sym2.map φ) := by
      rw [hE, filter_image]
      congr 1
      refine filter_congr fun e _ => ?_
      rw [Sym2.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ => φ.injective h ▸ ha, fun h => ⟨y, h, rfl⟩⟩
    rw [dg', this, card_image_of_injective _ (Sym2.map.injective φ.injective),
      ← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
  have io : iota E = ∑ y, (H.degree y).choose 2 := by
    unfold iota
    rw [← sum_subset (subset_univ V) fun x _ hx => by rw [dg'_out G hx]; rfl, hV,
      sum_image fun a _ b _ h => φ.injective h]
    exact sum_congr rfl fun y _ => by rw [deg]
  have sub : ∀ Gr : SimpleGraph (Fin N), (if H.map φ ≤ Gr then (1 : ℝ) else 0) = has Gr E := by
    intro Gr
    have iff : H.map φ ≤ Gr ↔ ∀ e ∈ E, e ∈ Gr.edgeSet := by
      rw [SimpleGraph.map_le_iff_le_comap]
      constructor
      · intro h e he
        obtain ⟨f, hf, rfl⟩ := mem_image.1 he
        induction f using Sym2.inductionOn with
        | hf a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hf
          exact h hf
      · intro h a b hab
        exact h s(φ a, φ b) (mem_image.2 ⟨s(a, b), SimpleGraph.mem_edgeFinset.2 hab, rfl⟩)
    by_cases h : H.map φ ≤ Gr
    · rw [if_pos h]
      exact (prod_eq_one fun e he => if_pos (iff.1 h e he)).symm
    · rw [if_neg h]
      have : ∃ e ∈ E, e ∉ Gr.edgeSet := by
        by_contra hc
        push Not at hc
        exact h (iff.2 hc)
      obtain ⟨e, he, hne⟩ := this
      exact (prod_eq_zero he (if_neg hne)).symm
  have hR : (0 : ℝ) < (regs N (2 * j)).card := card_regs_pos hjd
  have key := hn (2 * j) ((even_two_mul j).mul_left N) (by omega) jN V E Vv G
  rw [W_empty, Ec] at key
  have emu : Emu N (2 * j) (fun Gr => if H.map φ ≤ Gr then 1 else 0) = W (2 * j) E / (regs N (2 * j)).card := by
    unfold Emu W
    exact congrArg (· / _) (sum_congr rfl fun Gr _ => sub Gr)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hj' : (0 : ℝ) < j := by exact_mod_cast j1
  have N1 : (N : ℝ) - 1 = 2 * n := by rw [hN]; push_cast; ring
  have pd : pdens n j = pr N (2 * j) := by
    rw [pdens, pr, N1]; push_cast; field_simp
  have hp : 0 < pr N (2 * j) := by rw [← pd]; unfold pdens; positivity
  have cast : (∑ x, ((H.degree x).choose 2 : ℝ)) = (iota E : ℝ) := by
    rw [io, Nat.cast_sum]
  have dde : (1 / (2 * (j : ℝ)) - 1 / (2 * (n : ℝ))) = de N (2 * j) := by
    rw [de, N1]; push_cast; ring
  rw [pd, cast, dde]
  have goal : |W (2 * j) E / (regs N (2 * j)).card / pr N (2 * j) ^ H.edgeFinset.card
      - (1 - (iota E : ℝ) * de N (2 * j))| ≤ C * er N (2 * j) := by
    set R : ℝ := ((regs N (2 * j)).card : ℝ) with hRd
    set pe := pr N (2 * j) ^ H.edgeFinset.card with hpe
    have pe0 : 0 < pe := pow_pos hp _
    have e : W (2 * j) E / R / pe - (1 - (iota E : ℝ) * de N (2 * j))
        = (W (2 * j) E - pe * (1 - (iota E : ℝ) * de N (2 * j)) * R) / (R * pe) := by
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hR pe0), div_le_iff₀ (mul_pos hR pe0)]
    refine key.trans_eq ?_
    ring
  rw [← emu] at goal
  refine goal.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (er_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left ?_ (le_max_right C 0)))
  unfold er
  refine add_le_add ?_ le_rfl
  refine inv_anti₀ (by positivity) ?_
  push_cast
  nlinarith [sq_nonneg (j : ℝ)]

end Inclusion

end

end TwoFactorizations
