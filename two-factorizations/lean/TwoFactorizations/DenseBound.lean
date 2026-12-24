module

public import TwoFactorizations.Moments
public import TwoFactorizations.NormTail
public import TwoFactorizations.TemplatesReduction
public import OneFactorizations.MeanExpansion.Large

/-!
# The mean of a pattern sum at dense degrees, and the Taylor coefficients of order at least five
-/

@[expose] public section

namespace TwoFactorizations.Dense

open Finset Filter
open OneFactorizations (regs Emu Ymat)
open OneFactorizations.Inclusion (pr ind)
open OneFactorizations.CentredMoments (Mo NonLoop cen)
open OneFactorizations.MeanExpansion (pg mult simp1 pat s0 t0 chiR LF)
open OneFactorizations.Cumulants (cl qm chiG HG)
open scoped Classical Topology

noncomputable section

variable {v : ℕ} {ι : Type*} [Fintype ι]

/-- Powers of a variable taking the values `κ` and `-1` are affine in it. -/
lemma pow_affine {κ y : ℝ} (hκ0 : 0 ≤ κ) (hy : y = κ ∨ y = -1) (m : ℕ) (hκ1 : κ ≤ 1) :
    ∃ α β : ℝ, |α| ≤ 2 ∧ |β| ≤ 3 ∧ (m = 1 → β = 0) ∧
      α = (κ ^ m - (-1) ^ m) / (κ + 1) ∧ β = κ ^ m - α * κ ∧ y ^ m = α * y + β := by
  have h1 : (0 : ℝ) < κ + 1 := by linarith
  set α := (κ ^ m - (-1) ^ m) / (κ + 1) with hα
  have hpow : |κ ^ m| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hκ0 _)]
    exact pow_le_one₀ hκ0 hκ1
  have hα2 : |α| ≤ 2 := by
    rw [hα, abs_div, abs_of_pos h1, div_le_iff₀ h1]
    have : |κ ^ m - (-1) ^ m| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow]
      linarith
    linarith
  refine ⟨α, κ ^ m - α * κ, hα2, ?_, ?_, rfl, rfl, ?_⟩
  · refine (abs_sub _ _).trans ?_
    have : |α * κ| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hκ0]
      exact (mul_le_mul hα2 hκ1 hκ0 zero_le_two).trans_eq (by ring)
    linarith
  · rintro rfl
    have : α = 1 := by
      rw [hα]
      simp only [pow_one, sub_neg_eq_add]
      exact div_self h1.ne'
    rw [this]; ring
  · have e : α * (κ + 1) = κ ^ m - (-1) ^ m := div_mul_cancel₀ _ h1.ne'
    clear_value α
    rcases hy with rfl | rfl
    · ring
    · linear_combination e

/-- The mean of the product of a pattern at fixed distinct vertices. -/
lemma moment_bound (s t : ι → Fin v) (h : ∀ e, s e ≠ t e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j + 1 ≤ n → ∀ φ : Fin v ↪ Fin (2 * n + 1),
      |Emu (2 * n + 1) (2 * j) fun G => ∏ e, Ymat G (pdens n j) (φ (s e)) (φ (t e))| ≤
        C * ((((2 * n + 1 : ℕ) : ℝ))⁻¹) ^ ((simp1 s t + 1) / 2) := by
  set E := (pg s t).edgeFinset with hE
  set σ := (simp1 s t + 1) / 2 with hσ
  obtain ⟨C, A, hC, hM⟩ := Moments.moment_count E.card
  set K : ℝ := ∑ S ∈ E.powerset, (2 : ℝ) ^ S.card * 3 ^ (E \ S).card with hK
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => by positivity
  refine ⟨K * (C * 6 ^ σ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max A 2)] with n hn j hj hjd φ
  have hj1 : 1 ≤ j := by omega
  set p := pdens n j with hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hp0 : 0 < p := div_pos hj0 hn0
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n + 1)
  set κ := p⁻¹ - 1 with hκ
  have hp1 : p ≤ 1 := by
    rw [hp]; unfold pdens; rw [div_le_one hn0]; exact_mod_cast (by omega : j ≤ n)
  have hκ0 : 0 ≤ κ := by
    have : 1 ≤ p⁻¹ := one_le_inv_iff₀.2 ⟨hp0, hp1⟩
    linarith
  have hκ1 : κ ≤ 1 := by
    have h2 : (1 : ℝ) / 2 ≤ p := by
      rw [hp]; unfold pdens
      rw [div_le_div_iff₀ two_pos hn0]
      exact_mod_cast (by omega : 1 * n ≤ j * 2)
    have : p⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hp0 two_pos]; linarith
    linarith
  -- the values of the affine reductions
  set α : Sym2 (Fin v) → ℝ := fun z => (κ ^ mult s t z - (-1) ^ mult s t z) / (κ + 1) with hα
  set β : Sym2 (Fin v) → ℝ := fun z => κ ^ mult s t z - α z * κ with hβ
  have hbd : ∀ z, |α z| ≤ 2 ∧ |β z| ≤ 3 ∧ (mult s t z = 1 → β z = 0) := by
    intro z
    obtain ⟨a, b, ha, hb, h1, ea, eb, -⟩ := pow_affine (y := -1) hκ0 (Or.inr rfl) (mult s t z) hκ1
    have e1 : α z = a := by rw [ea]
    have e2 : β z = b := by rw [eb]; simp only [hβ, e1, ea]
    rw [e1, e2]
    exact ⟨ha, hb, h1⟩
  -- the edge variable
  have hpr : pr (2 * n + 1) (2 * j) = p := by
    rw [hp, pdens_eq_pr (by omega)]
  set Yv : SimpleGraph (Fin (2 * n + 1)) → Sym2 (Fin v) → ℝ :=
    fun G z => cen (2 * j) G (Sym2.map φ z) / p with hYv
  have hY : ∀ G : SimpleGraph (Fin (2 * n + 1)), ∀ a b : Fin v, a ≠ b →
      Ymat G p (φ a) (φ b) = Yv G s(a, b) := by
    intro G a b hab
    simp only [hYv, cen, ind, Sym2.map_mk, SimpleGraph.mem_edgeSet, hpr]
    unfold Ymat
    rw [if_neg (φ.injective.ne hab)]
    split_ifs <;> field_simp
    ring
  have hprod : ∀ G : SimpleGraph (Fin (2 * n + 1)), ∏ e, Ymat G p (φ (s e)) (φ (t e)) =
      ∑ S ∈ E.powerset, ((∏ z ∈ S, α z) * ∏ z ∈ E \ S, β z) * ∏ z ∈ S, Yv G z := by
    intro G
    have h1 : ∏ e, Ymat G p (φ (s e)) (φ (t e)) = ∏ z ∈ E, Yv G z ^ mult s t z := by
      rw [prod_congr rfl fun e _ => hY G (s e) (t e) (h e), hE]
      exact OneFactorizations.MeanExpansion.prod_labels s t h (Yv G)
    have h2 : ∀ z ∈ E, Yv G z ^ mult s t z = α z * Yv G z + β z := by
      intro z hz
      have hz' : ¬z.IsDiag := by
        rw [hE, SimpleGraph.mem_edgeFinset] at hz
        exact SimpleGraph.not_isDiag_of_mem_edgeSet _ hz
      have hy : Yv G z = κ ∨ Yv G z = -1 := by
        induction z using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa using hz'
          rw [← hY G a b hab]
          unfold Ymat
          rw [if_neg (φ.injective.ne hab)]
          split_ifs
          · exact Or.inl rfl
          · exact Or.inr (zero_sub _)
      obtain ⟨a, b, -, -, -, ea, eb, e⟩ := pow_affine hκ0 hy (mult s t z) hκ1
      have e1 : α z = a := by rw [ea]
      have e2 : β z = b := by rw [eb]; simp only [hβ, e1, ea]
      rw [e1, e2]; exact e
    rw [h1, prod_congr rfl h2, prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib]; ring
  set R : ℝ := ((regs (2 * n + 1) (2 * j)).card : ℝ) with hR
  have hterm : ∀ S ∈ E.powerset, |((∏ z ∈ S, α z) * ∏ z ∈ E \ S, β z) * Emu (2 * n + 1) (2 * j) (fun G => ∏ z ∈ S, Yv G z)| ≤
      (2 ^ S.card * 3 ^ (E \ S).card) * (C * 6 ^ σ * (N⁻¹) ^ σ) := by
    intro S hS
    rw [mem_powerset] at hS
    by_cases hs : (E.filter fun z => mult s t z = 1) ⊆ S
    swap
    · obtain ⟨z, hz, hzS⟩ := not_subset.1 hs
      rw [mem_filter] at hz
      have : ∏ z ∈ E \ S, β z = 0 :=
        prod_eq_zero (mem_sdiff.2 ⟨hz.1, hzS⟩) ((hbd z).2.2 hz.2)
      rw [this, mul_zero, zero_mul, abs_zero]
      positivity
    have hsS : simp1 s t ≤ S.card := card_le_card hs
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_prod, abs_prod]
      refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      · exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun z _ => (hbd z).1).trans_eq (prod_const _)
      · exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun z _ => (hbd z).2.1).trans_eq (prod_const _)
    set H : Finset (Sym2 (Fin (2 * n + 1))) := S.image (Sym2.map φ) with hH
    have hinj := Sym2.map.injective φ.injective
    have hHc : H.card = S.card := card_image_of_injective _ hinj
    have hNL : NonLoop H := by
      intro e he
      obtain ⟨z, hz, rfl⟩ := mem_image.1 he
      have hz' := hS hz
      rw [hE, SimpleGraph.mem_edgeFinset] at hz'
      rw [Sym2.isDiag_map φ.injective]
      exact SimpleGraph.not_isDiag_of_mem_edgeSet _ hz'
    have e1 : (∑ G ∈ regs (2 * n + 1) (2 * j), ∏ z ∈ S, Yv G z) = Mo (2 * j) H / p ^ S.card := by
      have : Mo (2 * j) H = ∑ G ∈ regs (2 * n + 1) (2 * j), ∏ e ∈ H, cen (2 * j) G e := by
        unfold Mo OneFactorizations.CentredMoments.S
        exact sum_congr rfl fun G _ => OneFactorizations.CentredMoments.F_nil H G
      rw [this, sum_div]
      refine sum_congr rfl fun G _ => ?_
      rw [hH, prod_image hinj.injOn]
      simp only [hYv]
      rw [prod_div_distrib, prod_const]
    have hMo := hM n (2 * j) (le_trans (le_max_left _ _) hn) (by omega) (by omega) (even_two_mul j) H hNL
      (by rw [hHc]; exact card_le_card hS)
    rw [hpr, hHc] at hMo
    unfold Emu
    rw [e1, ← hR, abs_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ R from Nat.cast_nonneg _),
      abs_of_pos (pow_pos hp0 S.card)]
    have h2j : (((2 * j : ℕ) : ℝ))⁻¹ ≤ 6 * N⁻¹ := by
      have h6 : N ≤ 6 * ((2 * j : ℕ) : ℝ) := by
        rw [hN]; exact_mod_cast (by omega : 2 * n + 1 ≤ 6 * (2 * j))
      have h2j0 : (0 : ℝ) < ((2 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * j)
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h2j0 hN0]
      linarith
    have h2j1 : (((2 * j : ℕ) : ℝ))⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * j))
    have hσS : σ ≤ (S.card + 1) / 2 := by omega
    have hpow : (((2 * j : ℕ) : ℝ))⁻¹ ^ ((S.card + 1) / 2) ≤ 6 ^ σ * (N⁻¹) ^ σ := by
      refine (pow_le_pow_of_le_one (by positivity) h2j1 hσS).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2j _
    have hR0 : 0 ≤ R := Nat.cast_nonneg _
    have key : |Mo (2 * j) H| / p ^ S.card ≤ C * (6 ^ σ * (N⁻¹) ^ σ) * R := by
      rw [div_le_iff₀ (pow_pos hp0 _)]
      refine hMo.trans ?_
      have := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC (pow_nonneg hp0.le S.card))
      refine (mul_le_mul_of_nonneg_right this hR0).trans_eq ?_
      ring
    refine div_le_of_le_mul₀ hR0 (by positivity) ?_
    exact key.trans_eq (by ring)
  have e : (Emu (2 * n + 1) (2 * j) fun G => ∏ e, Ymat G p (φ (s e)) (φ (t e))) =
      ∑ S ∈ E.powerset, ((∏ z ∈ S, α z) * ∏ z ∈ E \ S, β z) *
        Emu (2 * n + 1) (2 * j) (fun G => ∏ z ∈ S, Yv G z) := by
    unfold Emu
    rw [sum_congr rfl fun G _ => hprod G, sum_comm, sum_div]
    refine sum_congr rfl fun S _ => ?_
    rw [← mul_sum, mul_div_assoc]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans_eq ?_)
  rw [← sum_mul, ← hK]
  ring

/-- The mean of a pattern sum. -/
lemma pat_bound (s t : ι → Fin v) (h : ∀ e, s e ≠ t e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j + 1 ≤ n →
      |Emu (2 * n + 1) (2 * j) fun G => pat s t (Ymat G (pdens n j))| ≤
        C * (((2 * n + 1 : ℕ) : ℝ)) ^ v * ((((2 * n + 1 : ℕ) : ℝ))⁻¹) ^ ((simp1 s t + 1) / 2) := by
  obtain ⟨C, hC0, hC⟩ := moment_bound s t h
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with n hn j hj hjd
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
  set B : ℝ := C * (N⁻¹) ^ ((simp1 s t + 1) / 2) with hB
  have hB0 : 0 ≤ B := by rw [hB, hN]; positivity
  set f : (Fin v → Fin (2 * n + 1)) → ℝ := fun x =>
    Emu (2 * n + 1) (2 * j) fun G => ∏ e, Ymat G (pdens n j) (x (s e)) (x (t e)) with hf
  have hm : (Emu (2 * n + 1) (2 * j) fun G => pat s t (Ymat G (pdens n j))) =
      ∑ x : Fin v → Fin (2 * n + 1), if Function.Injective x then f x else 0 := by
    simp only [hf]
    unfold Emu pat
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · simp
  rw [hm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ x : Fin v → Fin (2 * n + 1), |if Function.Injective x then f x else 0| ≤ B := by
    intro x
    split_ifs with hx
    · exact hn j hj hjd ⟨x, hx⟩
    · simpa using hB0
  refine (sum_le_card_nsmul _ _ _ fun x _ => h1 x).trans_eq ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, hB, hN]
  push_cast; ring

/-- A pattern of `i ≥ 5` edges: its number of vertices is small compared with `i` plus its number of components. -/
lemma count_ineq {i : ℕ} (hi : 5 ≤ i) {R : Setoid (Fin i × Fin 2)} (hR : LF R) :
    cl R + 3 ≤ i + chiR R + (simp1 (s0 R) (t0 R) + 1) / 2 := by
  have h1 := OneFactorizations.MeanExpansion.cl_le_edges hR
  have key : ∀ (E : Finset (Sym2 (Fin (cl R)))) (m : Sym2 (Fin (cl R)) → ℕ), (∀ z ∈ E, 1 ≤ m z) →
      2 * E.card ≤ ∑ z ∈ E, m z + (E.filter fun z => m z = 1).card := by
    intro E m hm
    have h3 : ∑ z ∈ E, 2 ≤ ∑ z ∈ E, (m z + if m z = 1 then 1 else 0) := by
      refine sum_le_sum fun z hz => ?_
      have := hm z hz
      split_ifs <;> omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at h3
    omega
  have h2 : 2 * (pg (s0 R) (t0 R)).edgeFinset.card ≤ i + simp1 (s0 R) (t0 R) := by
    have h := key (pg (s0 R) (t0 R)).edgeFinset (mult (s0 R) (t0 R))
      (fun z hz => OneFactorizations.MeanExpansion.mult_pos' hR hz)
    rw [OneFactorizations.MeanExpansion.sum_mult hR] at h
    unfold simp1
    convert h
  omega

/-- **The Taylor coefficients of order at least five are negligible in mean.** -/
theorem high_order (tf : TaylorForm) (i : ℕ) (hi : 5 ≤ i) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j + 1 ≤ n →
      |Emu (2 * n + 1) (2 * j) fun G => iteratedDeriv i
          (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial| ≤
        C * ((((2 * n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
  obtain ⟨k, hk, heq⟩ := tf i (by omega)
  have hR : ∀ R : Setoid (Fin i × Fin 2), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j + 1 ≤ n →
      |(if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
          k R n * Emu (2 * n + 1) (2 * j) (fun G => ∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
            ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1))))
        else 0)| ≤ C * ((((2 * n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
    intro R
    by_cases hL : ∀ e, qm R (e, 0) ≠ qm R (e, 1)
    swap
    · refine ⟨0, Eventually.of_forall fun n j _ _ => ?_⟩
      rw [if_neg hL, abs_zero, zero_mul]
    obtain ⟨C1, hC10, hC1⟩ := hk R hL
    obtain ⟨C2, hC20, hC2⟩ := pat_bound (s0 R) (t0 R) hL
    refine ⟨C1 * C2, ?_⟩
    filter_upwards [hC1, hC2] with n h1 h2 j hj hjd
    rw [if_pos hL]
    set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
    have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
    have hN0 : (0 : ℝ) < N := by linarith
    have esum : ∀ G : SimpleGraph (Fin (2 * n + 1)), (∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
        ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1)))) =
        pat (s0 R) (t0 R) (Ymat G (pdens n j)) := by
      intro G
      unfold pat
      rw [← sum_filter]
      symm
      refine sum_bij' (fun x hx => ⟨x, (mem_filter.1 hx).2⟩) (fun φ _ => (φ : Fin (cl R) → Fin (2 * n + 1)))
        (fun _ _ => mem_univ _) (fun φ _ => mem_filter.2 ⟨mem_univ _, φ.injective⟩) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [esum]
    have h2' := h2 j hj hjd
    have hci := count_ineq hi hL
    have hchi : chiR R = chiG (HG R univ) := rfl
    set χ := chiG (HG R univ) with hχ
    set σ := (simp1 (s0 R) (t0 R) + 1) / 2 with hσ
    rw [hchi] at hci
    rw [abs_mul]
    have hX : 0 < N ^ (i + χ) := pow_pos hN0 _
    refine le_of_mul_le_mul_right ?_ hX
    have h3 := mul_le_mul h1 h2' (abs_nonneg _) (mul_nonneg hC10 hN0.le)
    refine le_trans (le_of_eq (by ring)) (h3.trans ?_)
    have key : N * (N ^ cl R * (N⁻¹) ^ σ) ≤ (N⁻¹) ^ 2 * N ^ (i + χ) := by
      have e1 : N * (N ^ cl R * (N⁻¹) ^ σ) = N ^ (cl R + 1) / N ^ σ := by
        rw [inv_pow, pow_succ]; ring
      have e2 : (N⁻¹) ^ 2 * N ^ (i + χ) = N ^ (i + χ) / N ^ 2 := by
        rw [inv_pow]; ring
      rw [e1, e2, div_le_div_iff₀ (pow_pos hN0 _) (pow_pos hN0 _), ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hN1 (by omega)
    have := mul_le_mul_of_nonneg_left key (mul_nonneg hC10 hC20)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  choose C hC using hR
  refine ⟨∑ R, C R, ?_⟩
  filter_upwards [heq, eventually_all.2 hC, mul_bsize_le 4, eventually_ge_atTop 4] with n h1 h2 hb hbn j hj hjd
  have hbj : bsize n ≤ j := by omega
  have e : (Emu (2 * n + 1) (2 * j) fun G => iteratedDeriv i
        (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial) =
      ∑ R : Setoid (Fin i × Fin 2), if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
          k R n * Emu (2 * n + 1) (2 * j) (fun G => ∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
            ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1))))
        else 0 := by
    unfold Emu
    rw [sum_congr rfl fun G hG => h1 j hbj (by omega) G hG, sum_comm, sum_div]
    refine sum_congr rfl fun R _ => ?_
    by_cases hL : ∀ e, qm R (e, 0) ≠ qm R (e, 1)
    · simp only [if_pos hL]
      rw [← mul_sum, mul_div_assoc]
    · simp only [if_neg hL, sum_const_zero, zero_div]
  rw [e, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R _ => h2 R j hj hjd)

end

end TwoFactorizations.Dense
