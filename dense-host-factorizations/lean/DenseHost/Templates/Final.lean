module

public import DenseHost.Templates.Main

@[expose] public section

/-!
# Lemma 4.2 (`Section4b`)
-/

namespace DenseHost.Templates

open Finset Filter MvPolynomial SimpleGraph OneFactorizations OneFactorizations.Cumulants SF
open OneFactorizations.Sequential (inj Ptaylor)
open scoped Classical Topology

noncomputable section

/-- The Taylor coefficient of order `i`, for an arbitrary graph. -/
lemma taylor_formula {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (j : ℕ) (G : SimpleGraph (Fin (2 * n))) :
    iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial =
      ∑ R : Setoid (Fin i × Fin 2), if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
        ∑ S ∈ (univ : Finset (Fin i)).powerset,
          (cum (Mx (2 * n) (qm R)) univ * (pdens n j)⁻¹ ^ S.card *
            (-1) ^ (univ \ S).card / i.factorial) * inj (HG R S) G
      else 0 := by
  have z : Fin (2 * n) := ⟨0, by omega⟩
  rw [taylor_eq G (pdens n j) z hi hin, sum_maps_eq, sum_div]
  refine sum_congr rfl fun R _ => ?_
  have hM : ∀ φ : Fin (cl R) ↪ Fin (2 * n), Mx (2 * n) (φ ∘ qm R) = Mx (2 * n) (qm R) := by
    intro φ
    refine SF.ext fun S => ?_
    have : InjS (φ ∘ qm R) S ↔ InjS (qm R) S := by
      unfold InjS
      simp only [Function.comp_apply, φ.injective.eq_iff]
    simp only [Mx, rho, this]
  simp only [hM]
  split_ifs with hR
  swap
  · rw [div_eq_zero_iff]
    left
    refine sum_eq_zero fun φ _ => ?_
    push Not at hR
    obtain ⟨e, he⟩ := hR
    rw [prod_eq_zero (mem_univ e), zero_mul]
    simp [Ymat, he]
  set p := pdens n j with hp
  have hprod : ∀ φ : Fin (cl R) ↪ Fin (2 * n),
      ∏ e, Ymat G p ((φ ∘ qm R) (e, 0)) ((φ ∘ qm R) (e, 1))
        = ∑ S ∈ (univ : Finset (Fin i)).powerset, p⁻¹ ^ S.card * (-1) ^ (univ \ S).card *
          (if (HG R S).map φ ≤ G then 1 else 0) := by
    intro φ
    have h1 : ∀ e : Fin i, Ymat G p ((φ ∘ qm R) (e, 0)) ((φ ∘ qm R) (e, 1))
        = p⁻¹ * (if G.Adj (φ (qm R (e, 0))) (φ (qm R (e, 1))) then 1 else 0) + (-1) := by
      intro e
      unfold Ymat
      rw [Function.comp_apply, Function.comp_apply, if_neg (fun h => hR e (φ.injective h))]
      split_ifs <;> ring
    rw [prod_congr rfl fun e _ => h1 e, prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const, prod_boole]
    have h2 : (∀ e ∈ S, G.Adj (φ (qm R (e, 0))) (φ (qm R (e, 1)))) ↔ (HG R S).map φ ≤ G := by
      constructor
      · intro h x y hxy
        rw [SimpleGraph.map_adj] at hxy
        obtain ⟨u, w, huw, rfl, rfl⟩ := hxy
        unfold HG at huw
        rw [SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image] at huw
        obtain ⟨⟨e, he, heq⟩, -⟩ := huw
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h e he
        · exact (h e he).symm
      · intro h e he
        refine h ?_
        rw [SimpleGraph.map_adj]
        refine ⟨_, _, ?_, rfl, rfl⟩
        unfold HG
        rw [SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image]
        exact ⟨⟨e, he, rfl⟩, hR e⟩
    simp only [h2]
    ring
  simp only [hprod, sum_mul]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  unfold inj
  rw [← sum_boole, mul_sum, sum_div]
  refine sum_congr rfl fun φ _ => ?_
  ring

variable {L : ℕ}

/-- One term of the Taylor coefficient, divided by `N`. -/
lemma bp_term {i : ℕ} (hi : 1 ≤ i) (hiL : i ≤ L) (R : Setoid (Fin i × Fin 2))
    (hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)) (S : Finset (Fin i)) :
    BP L fun n j H => (cum (Mx (2 * n) (qm R)) univ * (pdens n j)⁻¹ ^ S.card *
      (-1) ^ (univ \ S).card / i.factorial) * inj (HG R S) H / (2 * n : ℕ) := by
  have hSi : S.card ≤ i := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have he : (HG R S).edgeFinset.card ≤ S.card := by
    refine le_trans (le_of_eq ?_) (HG_edges_le R S)
    congr!
  obtain ⟨C, hC0, hC⟩ := kappa_bound hi hR
  set c : ℕ → ℝ := fun n => cum (Mx (2 * n) (qm R)) univ * (dg n : ℝ) ^ S.card *
    (-1) ^ (univ \ S).card / i.factorial * ((2 * n : ℕ) : ℝ) ^ chiG (HG R S) / (2 * n : ℕ) with hc
  have cb : ∀ᶠ n in atTop, |c n| ≤ C := by
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
    have N1 : 1 ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n)
    have N0 : 0 < N := lt_of_lt_of_le one_pos N1
    set κ := cum (Mx (2 * n) (qm R)) univ with hκ
    have hd : ((dg n : ℕ) : ℝ) ≤ N := by
      rw [hN]; exact_mod_cast (by unfold dg; omega : dg n ≤ 2 * n)
    have h1 : |c n| ≤ |κ| * N ^ (S.card + chiG (HG R S)) / N := by
      simp only [hc, ← hN, ← hκ]
      rw [abs_div, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
        mul_one, Nat.abs_cast, Nat.abs_cast, abs_of_pos N0, pow_add, ← mul_assoc]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) N0.le
      refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos i)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd _) (abs_nonneg _)
    have h2 : S.card + chiG (HG R S) ≤ i + chiG (HG R univ) := by
      have := HG_chi_le R S
      omega
    refine h1.trans ?_
    rw [div_le_iff₀ N0]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ N1 h2) (abs_nonneg _)).trans hn
  refine bp_congr (bp_mul (bp_mul (bp_const c C cb) (bp_pow (bp_X none) (S.card - (HG R S).edgeFinset.card)))
    (bp_nc _ (HG R S) (he.trans (hSi.trans hiL)))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn j hj _ H _
  have j0 : (j : ℝ) ≠ 0 := by positivity
  have N0 : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he
  have p1 : (pdens n j)⁻¹ = (dg n : ℝ) / j := by unfold pdens; rw [inv_div]
  have e1 : S.card - (HG R S).edgeFinset.card = d := by omega
  have e3 : pt L n j H none = 1 / (j : ℝ) := rfl
  have e4 : c n = cum (Mx (2 * n) (qm R)) univ * (dg n : ℝ) ^ S.card *
      (-1) ^ (univ \ S).card / i.factorial * ((2 * n : ℕ) : ℝ) ^ chiG (HG R S) / (2 * n : ℕ) := by rw [hc]
  rw [e3, e4]
  unfold nc
  rw [p1, e1, div_pow, one_div_pow]
  have e2 : (j : ℝ) ^ S.card = (j : ℝ) ^ (HG R S).edgeFinset.card * (j : ℝ) ^ d := by
    rw [← pow_add, ← hd]
  rw [e2]
  have F0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
  have alg : ∀ (κ A B F I M J K : ℝ), F ≠ 0 → M ≠ 0 → J ≠ 0 → K ≠ 0 → ∀ (P : ℝ), P ≠ 0 →
      κ * (A / (J * K)) * B / F * I / M = κ * A * B / F * P / M * (1 / K) * (I / (J * P)) := by
    intro κ A B F I M J K hF hM hJ hK P hP
    field_simp
  exact alg _ _ _ _ _ _ _ _ F0 N0 (pow_ne_zero _ j0) (pow_ne_zero _ j0) _ (pow_ne_zero _ N0)

/-- **Lemma 4.2.** -/
theorem section4b : DenseHost.Section4b := by
  intro L
  have h : BP L fun n j H => Ptaylor L n j H / (2 * n : ℕ) := by
    have h0 : BP L fun n j H => ∑ i ∈ Icc 1 L, ∑ R : Setoid (Fin i × Fin 2),
        if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
          ∑ S ∈ (univ : Finset (Fin i)).powerset,
            (cum (Mx (2 * n) (qm R)) univ * (pdens n j)⁻¹ ^ S.card *
              (-1) ^ (univ \ S).card / i.factorial) * inj (HG R S) H / (2 * n : ℕ)
        else 0 := by
      refine bp_sum _ fun i hi => ?_
      rw [mem_Icc] at hi
      refine bp_sum _ fun R _ => ?_
      by_cases hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)
      · simp only [if_pos hR]
        exact bp_sum _ fun S _ => bp_term hi.1 hi.2 R hR S
      · simp only [if_neg hR]
        exact bp_const (fun _ => 0) 0 (Eventually.of_forall fun _ => by simp)
    refine bp_congr h0 ?_
    filter_upwards [eventually_ge_atTop L] with n hn j _ _ H _
    unfold Ptaylor
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    rw [taylor_formula hi.1 (hi.2.trans hn) j H, sum_div]
    refine sum_congr rfl fun R _ => ?_
    split_ifs
    · rw [sum_div]
    · rw [zero_div]
  obtain ⟨S, C, p, hp⟩ := h
  refine ⟨S, max C 0, fun n s => if |(p n).coeff s| ≤ max C 0 then (p n).coeff s else 0, fun n s => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · rw [abs_zero]; exact le_max_right _ _
  filter_upwards [hp, eventually_ge_atTop 1] with n hn hn1 j hj hjd H hH
  have N0 : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e := hn.2.2 j hj hjd H hH
  rw [div_eq_iff N0] at e
  rw [e, mul_comm, eval_eq']
  congr 1
  have ha : ∀ s, (if |(p n).coeff s| ≤ max C 0 then (p n).coeff s else 0) = (p n).coeff s := fun s =>
    if_pos ((hn.2.1 s).trans (le_max_left _ _))
  simp only [ha]
  rw [sum_subset hn.1 fun s _ hs => by rw [notMem_support_iff.1 hs, zero_mul]]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_option]
  rfl

end

end DenseHost.Templates
