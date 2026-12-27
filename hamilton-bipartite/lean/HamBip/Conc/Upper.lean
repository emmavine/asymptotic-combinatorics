module

public import HamBip.Conc.Pairs

/-!
# The upper bound for `log y_j` at the sparse degrees

The proof follows `LatinSeq.MeanUpper`, with a Hamiltonian pair in place of a perfect matching.
-/

@[expose] public section

namespace HamBip.Conc

open Finset Filter Equiv LatinSeq.Moments LatinSeq.MeanUpper
open LatinSeq (Bip regs Emu bsize Pat inj comps pdens Ymat NormBound IsCopy tendsto_bsize)
open LatinSeq.DenseCase (card_pos')
open scoped Classical Topology

noncomputable section

variable {n j m : ℕ}

section Copies
variable {v w : ℕ}

/-! ## The new copies -/

/-- The number of copies created by the edges of `R`. -/
def newR (H : Pat v w) (G R : Bip n) : ℝ := inj H (G ⊔ R) - inj H G

theorem newR_nonneg (H : Pat v w) (G R : Bip n) : 0 ≤ newR H G R := by
  unfold newR
  rw [inj_eq_sum, inj_eq_sum, sub_nonneg]
  refine sum_le_sum fun Φ _ => ?_
  by_cases h : IsCopy H Φ.1 Φ.2 G
  · rw [if_pos h, if_pos (copy_mono le_sup_left h)]
  · rw [if_neg h]; split_ifs <;> norm_num

def NewCR (H : Pat v w) (G R : Bip n) (Φ : Emb v w n) : Prop :=
  (∀ e ∈ Eg H Φ, G e.1 e.2 ∨ R e.1 e.2) ∧ ∃ e ∈ Eg H Φ, R e.1 e.2

theorem newR_le (H : Pat v w) (G R : Bip n) : newR H G R ≤ ∑ Φ : Emb v w n, if NewCR H G R Φ then (1 : ℝ) else 0 := by
  unfold newR
  rw [inj_eq_sum, inj_eq_sum, ← sum_sub_distrib]
  refine sum_le_sum fun Φ _ => ?_
  by_cases h2 : IsCopy H Φ.1 Φ.2 G
  · rw [if_pos h2, if_pos (copy_mono le_sup_left h2), sub_self]; split_ifs <;> norm_num
  by_cases h1 : IsCopy H Φ.1 Φ.2 (G ⊔ R)
  · have hn : NewCR H G R Φ := by
      refine ⟨fun e he => ?_, ?_⟩
      · obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
        exact h1 e' he'
      · by_contra hc
        push Not at hc
        exact h2 fun e he => (h1 e he).resolve_right fun h => hc _ (mem_map_of_mem _ he) h
    rw [if_pos h1, if_neg h2, if_pos hn, sub_zero]
  · rw [if_neg h1, if_neg h2, sub_zero]; split_ifs <;> norm_num

theorem newR_four (H : Pat v w) (G R : Bip n) : newR H G R ^ 4 ≤
    ∑ Ψ : Fin 4 → Emb v w n, ∑ S ∈ Tr H Ψ, hs (Un H Ψ \ S) G * if ∀ e ∈ S, R e.1 e.2 then 1 else 0 := by
  refine (pow_le_pow_left₀ (newR_nonneg H G R) (newR_le H G R) 4).trans ?_
  rw [Fintype.sum_pow (fun Φ : Emb v w n => if NewCR H G R Φ then (1 : ℝ) else 0) 4]
  refine sum_le_sum fun Ψ _ => ?_
  have nn : ∀ S ∈ Tr H Ψ, 0 ≤ hs (Un H Ψ \ S) G * if ∀ e ∈ S, R e.1 e.2 then (1 : ℝ) else 0 := fun S _ =>
    mul_nonneg (hs_nonneg _ _) (by split_ifs <;> norm_num)
  by_cases h : ∀ i, NewCR H G R (Ψ i)
  · rw [prod_congr rfl fun i _ => if_pos (h i), prod_const_one]
    set S := (Un H Ψ).filter fun e => R e.1 e.2 with hS
    have hmem : S ∈ Tr H Ψ := by
      refine Finset.mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩
      have cov : Un H Ψ \ S ⊆ univ.biUnion fun i => Eg H (Ψ i) \ S := by
        intro e he
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
        obtain ⟨i, hi, h3⟩ := mem_biUnion.1 h1
        exact mem_biUnion.2 ⟨i, hi, Finset.mem_sdiff.2 ⟨h3, h2⟩⟩
      refine (card_le_card cov).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (H.card - 1) fun i _ => ?_).trans_eq
        (by simp)))
      obtain ⟨e, he, hσ⟩ := (h i).2
      have heS : e ∈ S := Finset.mem_filter.2 ⟨mem_biUnion.2 ⟨i, mem_univ _, he⟩, hσ⟩
      rw [← card_Eg H (Ψ i), ← card_erase_of_mem he]
      refine card_le_card fun x hx => mem_erase.2
        ⟨fun h => (Finset.mem_sdiff.1 hx).2 (h ▸ heS), (Finset.mem_sdiff.1 hx).1⟩
    refine le_trans (le_of_eq ?_) (single_le_sum nn hmem)
    have u : ∀ e ∈ S, R e.1 e.2 := fun e he => (Finset.mem_filter.1 he).2
    have o : hs (Un H Ψ \ S) G = 1 := by
      refine prod_eq_one fun e he => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
      obtain ⟨i, _, h3⟩ := mem_biUnion.1 h1
      have := ((h i).1 e h3).resolve_right fun h => h2 (Finset.mem_filter.2 ⟨h1, h⟩)
      unfold LatinSeq.Moments.ix; rw [if_pos this]
    rw [if_pos u, o, mul_one]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (if_neg hi)]
    exact sum_nonneg nn

/-- The constant of the fourth moment. -/
def CwH (M : ℝ) {v w : ℕ} (H : Pat v w) : ℝ :=
  16 ^ H.card * M ^ (4 * H.card) * (((4 * H.card : ℕ) + 1 : ℝ) ^ (v + w)) ^ 4

theorem CwH_nonneg {M : ℝ} (M0 : 0 ≤ M) {v w : ℕ} (H : Pat v w) : 0 ≤ CwH M H := by unfold CwH; positivity

/-- **The fourth moment of the number of new copies.** -/
theorem new_momentH {H : Pat v w} (hH : v + w + 1 ≤ H.card + comps H) (hH1 : 1 ≤ H.card) (hj : 3 ≤ j) (hjn : 4 * j ≤ n)
    (hn : 32 * H.card ≤ n) {M : ℝ} (M8 : 8 ≤ M)
    (dense : ∀ K ∈ regs n (n + 2 - j), ∀ S : Finset (Fin n × Fin n), S.card ≤ 4 * H.card →
      (((hpIn K).filter fun q => ∀ e ∈ S, edg q e.1 e.2).card : ℝ) ≤ (M / n) ^ S.card * HP K) :
    EL n (n + 2 - j) (fun K => PH K fun q => newR H Kᶜ (Pg q) ^ 4) ≤
      CwH M H * ((n : ℝ) ^ comps H * (j : ℝ) ^ H.card / n / j) ^ 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have M0 : (0 : ℝ) ≤ M := le_trans (by norm_num) M8
  set e := H.card with he
  have one : ∀ K ∈ regs n (n + 2 - j), PH K (fun q => newR H Kᶜ (Pg q) ^ 4) ≤
      ∑ Ψ : Fin 4 → Emb v w n, ∑ S ∈ Tr H Ψ, (M / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) Kᶜ := by
    intro K hK
    refine (PH_mono fun q _ => newR_four H Kᶜ (Pg q)).trans ?_
    rw [PH_sum K univ fun (Ψ : Fin 4 → Emb v w n) q =>
      ∑ S ∈ Tr H Ψ, hs (Un H Ψ \ S) Kᶜ * if ∀ e ∈ S, (Pg q) e.1 e.2 then (1 : ℝ) else 0]
    refine sum_le_sum fun Ψ _ => ?_
    rw [PH_sum K (Tr H Ψ) fun S q => hs (Un H Ψ \ S) Kᶜ * if ∀ e ∈ S, (Pg q) e.1 e.2 then (1 : ℝ) else 0]
    refine sum_le_sum fun S hS => ?_
    rw [PH_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hs_nonneg _ _)
    have h1 := card_le_card (mem_powerset.1 (Finset.mem_filter.1 hS).1)
    have h2 := card_Un H Ψ
    have d := dense K hK S (by omega)
    unfold PH
    rw [sum_boole]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (pow_nonneg (div_nonneg M0 hn0.le) _) ?_
    exact d
  refine (EL_mono one).trans ?_
  rw [EL_compl2 (by omega) (by omega) fun G => ∑ Ψ : Fin 4 → Emb v w n, ∑ S ∈ Tr H Ψ,
    (M / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G]
  rw [P_sum _ _ fun (Ψ : Fin 4 → Emb v w n) G => ∑ S ∈ Tr H Ψ, (M / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G]
  set Y : ℝ := M ^ (4 * e) * ((j : ℝ) ^ e / j) ^ 4 with hY
  have Y0 : 0 ≤ Y := by positivity
  have each : ∀ Ψ : Fin 4 → Emb v w n,
      EL n (j - 2) (fun G => ∑ S ∈ Tr H Ψ, (M / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G) ≤
        16 ^ e * Y * ((n : ℝ) ^ (Un H Ψ).card)⁻¹ := by
    intro Ψ
    have cU : (Un H Ψ).card ≤ 4 * e := card_Un H Ψ
    rw [P_sum _ _ fun S G => (M / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G]
    have t : ∀ S ∈ Tr H Ψ, EL n (j - 2) (fun G => (M / (n : ℝ)) ^ S.card * hs (Un H Ψ \ S) G) ≤
        Y * ((n : ℝ) ^ (Un H Ψ).card)⁻¹ := by
      intro S hS
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
      have hsub := mem_powerset.1 h1
      have hc : S.card + (Un H Ψ \ S).card = (Un H Ψ).card := by
        rw [card_sdiff_of_subset hsub]; have := card_le_card hsub; omega
      rw [P_mul _ _ (hs (Un H Ψ \ S))]
      have mm := hs_moment (n := n) (j := j - 2) (by omega) (by omega) (Un H Ψ \ S) (by omega)
      have pj : 8 * pdens n (j - 2) ≤ M / n * j := by
        have : ((j - 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le _ _
        rw [pdens, mul_div_assoc', div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hn0.le
        exact mul_le_mul M8 this (Nat.cast_nonneg _) M0
      have p0 : 0 ≤ 8 * pdens n (j - 2) := mul_nonneg (by norm_num) LatinSeq.Moments.pdens_nonneg
      calc (M / (n : ℝ)) ^ S.card * EL n (j - 2) (hs (Un H Ψ \ S))
          ≤ (M / (n : ℝ)) ^ S.card * (M / n * j) ^ (Un H Ψ \ S).card := by
            exact mul_le_mul_of_nonneg_left (mm.trans (pow_le_pow_left₀ p0 pj _)) (by positivity)
        _ = M ^ (Un H Ψ).card * (j : ℝ) ^ (Un H Ψ \ S).card * ((n : ℝ) ^ (Un H Ψ).card)⁻¹ := by
            rw [mul_pow, ← mul_assoc, ← pow_add, hc, div_pow, div_eq_mul_inv]; ring
        _ ≤ M ^ (4 * e) * (j : ℝ) ^ (4 * (e - 1)) * ((n : ℝ) ^ (Un H Ψ).card)⁻¹ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ (le_trans (by norm_num) M8) cU)
              (pow_le_pow_right₀ hj1 h2) (by positivity) (by positivity)) (by positivity)
        _ = _ := by
            have : (j : ℝ) ^ e / j = (j : ℝ) ^ (e - 1) := by
              rw [div_eq_iff hj0.ne', ← pow_succ]; congr 1; omega
            rw [hY, this, ← pow_mul, mul_comm (e - 1) 4]
    refine (sum_le_card_nsmul _ _ _ t).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ Y0) (by positivity)
    have h1 : (Tr H Ψ).card ≤ 2 ^ (4 * e) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) cU
    calc ((Tr H Ψ).card : ℝ) ≤ 2 ^ (4 * e) := by exact_mod_cast h1
      _ = 16 ^ e := by rw [pow_mul]; norm_num
  refine (sum_le_sum fun Ψ _ => each Ψ).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_union_weight (by omega) hH 4 4 le_rfl) (by positivity)).trans_eq ?_
  rw [hY, CwH, ← he]
  ring

end Copies

variable {v w : Fin m → ℕ}

/-! ## The exceptional graphs -/

theorem lin_decH (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (n2 : 2 ≤ n) (j : ℕ) (K : Bip n) (q : Pr n) :
    lin H c j (fl K q) = lin H c (j - 2) Kᶜ +
      (∑ a, c a * (EL n (j - 2) (inj (H a)) - EL n j (inj (H a))) + ∑ a, c a * newR (H a) Kᶜ (Pg q)) := by
  unfold lin
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold newR fl
  ring

theorem exc_pointH (n2 : 2 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n) (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ)
    (shift : ∑ a, |c a| * |EL n (j - 2) (inj (H a)) - EL n j (inj (H a))| ≤ 1 / 3) {K : Bip n} {q : Pr n}
    (hq : q ∈ hpIn K) : (if Exc H c j (fl K q) then (1 : ℝ) else 0) ≤
      ((if NormBound (1 / 2) n (j - 2) Kᶜ then 0 else 1) + 9 * lin H c (j - 2) Kᶜ ^ 2) +
        81 * (m : ℝ) ^ 3 * ∑ a, |c a| ^ 4 * newR (H a) Kᶜ (Pg q) ^ 4 := by
  set X := lin H c (j - 2) Kᶜ with hX
  have r1 : (0 : ℝ) ≤ if NormBound (1 / 2) n (j - 2) Kᶜ then 0 else 1 := by split_ifs <;> norm_num
  have r2 : 0 ≤ 9 * X ^ 2 := by positivity
  have r3 : 0 ≤ 81 * (m : ℝ) ^ 3 * ∑ a, |c a| ^ 4 * newR (H a) Kᶜ (Pg q) ^ 4 :=
    mul_nonneg (by positivity) (sum_nonneg fun a _ => mul_nonneg (by positivity) (pow_nonneg (newR_nonneg _ _ _) _))
  by_cases he : Exc H c j (fl K q)
  swap
  · rw [if_neg he]; linarith
  rw [if_pos he]
  rcases he with he | he
  · have : ¬NormBound (1 / 2) n (j - 2) Kᶜ := fun h => by
      obtain ⟨hp', sub⟩ := Finset.mem_filter.1 hq
      exact he (norm_transfer2 n2 hj hjn hp' (fun c s e h' => h' (sub c s e)) h)
    rw [if_neg this]; linarith
  set y := ∑ a, |c a| * newR (H a) Kᶜ (Pg q) with hy
  have b1 : |∑ a, c a * (EL n (j - 2) (inj (H a)) - EL n j (inj (H a)))| ≤ 1 / 3 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) shift)
    exact sum_congr rfl fun a _ => abs_mul _ _
  have b2 : |∑ a, c a * newR (H a) Kᶜ (Pg q)| ≤ y := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (newR_nonneg _ _ _)]
  have b3 : 1 < |X| + (1 / 3 + y) := by
    rw [lin_decH H c n2, ← hX] at he
    exact he.trans_le ((abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add b1 b2))))
  by_cases h1 : 1 / 3 < |X|
  · have : 1 ≤ 9 * X ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  · have h2 : 1 / 3 ≤ y := by push Not at h1; linarith
    have h3 : (1 / 3 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
    have h4 := sum_pow_four fun a => |c a| * newR (H a) Kᶜ (Pg q)
    rw [Fintype.card_fin] at h4
    simp only [mul_pow] at h4
    rw [← hy] at h4
    have h5 : (1 / 3 : ℝ) ^ 4 = 1 / 81 := by norm_num
    rw [h5] at h3
    have : 1 ≤ 81 * (m : ℝ) ^ 3 * ∑ a, |c a| ^ 4 * newR (H a) Kᶜ (Pg q) ^ 4 := by
      rw [mul_assoc]; linarith
    linarith

theorem new_sumH (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hj : 3 ≤ j) (hjn : 4 * j ≤ n) {CT : ℝ}
    (hcT : ∀ a, |c a| * sz n j (H a) ≤ CT) (hex : ∀ a, v a + w a + 1 ≤ (H a).card + comps (H a))
    (e1 : ∀ a, 1 ≤ (H a).card) (hn : ∀ a, 32 * (H a).card ≤ n) (M : Fin m → ℝ) (M8 : ∀ a, 8 ≤ M a)
    (dense : ∀ a, ∀ K ∈ regs n (n + 2 - j), ∀ S : Finset (Fin n × Fin n), S.card ≤ 4 * (H a).card →
      (((hpIn K).filter fun q => ∀ e ∈ S, edg q e.1 e.2).card : ℝ) ≤ (M a / n) ^ S.card * HP K) :
    ∑ a, EL n (n + 2 - j) (fun K => |c a| ^ 4 * PH K fun q => newR (H a) Kᶜ (Pg q) ^ 4) ≤
      (∑ a, CT ^ 4 * CwH (M a) (H a)) * ((j : ℝ)⁻¹) ^ 3 := by
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [P_mul _ _ fun K : Bip n => PH K fun q => newR (H a) Kᶜ (Pg q) ^ 4]
  have g : EL n (n + 2 - j) (fun K => PH K fun q => newR (H a) Kᶜ (Pg q) ^ 4) ≤
      CwH (M a) (H a) * (sz n j (H a) / j) ^ 4 :=
    new_momentH (hex a) (e1 a) hj hjn (hn a) (M8 a) (dense a)
  have g2 : (|c a| * sz n j (H a)) ^ 4 ≤ CT ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (sz_nonneg _ _ _)) (hcT a) 4
  have g3 : ((j : ℝ)⁻¹) ^ 4 ≤ ((j : ℝ)⁻¹) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hj1r) (by norm_num)
  have w0 := CwH_nonneg (le_trans (by norm_num) (M8 a)) (H a)
  calc |c a| ^ 4 * EL n (n + 2 - j) (fun K => PH K fun q => newR (H a) Kᶜ (Pg q) ^ 4)
      ≤ |c a| ^ 4 * (CwH (M a) (H a) * (sz n j (H a) / j) ^ 4) := mul_le_mul_of_nonneg_left g (by positivity)
    _ = (|c a| * sz n j (H a)) ^ 4 * (CwH (M a) (H a) * ((j : ℝ)⁻¹) ^ 4) := by rw [div_eq_mul_inv _ (j : ℝ)]; ring
    _ ≤ CT ^ 4 * (CwH (M a) (H a) * ((j : ℝ)⁻¹) ^ 3) :=
        mul_le_mul g2 (mul_le_mul_of_nonneg_left g3 w0) (by positivity) (by positivity)
    _ = _ := by ring

/-- **The probability of the exceptional graphs**, two degrees below. -/
theorem exc_probH (n2 : 2 ≤ n) (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hj : 3 ≤ j) (hjn : 4 * j ≤ n) {CT : ℝ}
    (hcT : ∀ a, |c a| * sz n j (H a) ≤ CT) (hex : ∀ a, v a + w a + 1 ≤ (H a).card + comps (H a))
    (e1 : ∀ a, 1 ≤ (H a).card) (hn : ∀ a, 32 * (H a).card ≤ n)
    (shift : ∑ a, |c a| * |EL n (j - 2) (inj (H a)) - EL n j (inj (H a))| ≤ 1 / 3)
    {Dv : Fin m → ℝ} (hD0 : ∀ a, 0 ≤ Dv a)
    (hDv : ∀ a, EL n (j - 2) (fun G => (inj (H a) G - EL n (j - 2) (inj (H a))) ^ 2) ≤
      Dv a * sz n (j - 2) (H a) ^ 2 * (((j - 2 : ℕ) : ℝ)⁻¹) ^ 3)
    {CN : ℝ} (hCN : 0 ≤ CN)
    (nt : (EL n (j - 2) fun G => if NormBound (1 / 2) n (j - 2) G then (0 : ℝ) else 1) ≤ CN * ((n : ℝ) ^ 4)⁻¹)
    (M : Fin m → ℝ) (M8 : ∀ a, 8 ≤ M a)
    (dense : ∀ a, ∀ K ∈ regs n (n + 2 - j), ∀ S : Finset (Fin n × Fin n), S.card ≤ 4 * (H a).card →
      (((hpIn K).filter fun q => ∀ e ∈ S, edg q e.1 e.2).card : ℝ) ≤ (M a / n) ^ S.card * HP K) :
    (EL n (n + 2 - j) fun K => PH K fun q => if Exc H c j (fl K q) then (1 : ℝ) else 0) ≤
      (CN + 243 * (m * ∑ a, CT ^ 2 * Dv a) + 81 * ((m : ℝ) ^ 3 * ∑ a, CT ^ 4 * CwH (M a) (H a))) *
        (((n : ℝ) ^ 4)⁻¹ + ((j : ℝ)⁻¹) ^ 3) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hi0 : (0 : ℝ) < ((j - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 2)
  have hi2 : (j : ℝ) ≤ 3 * ((j - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 3 * (j - 2))
  have T3 : (((j - 2 : ℕ) : ℝ)⁻¹) ^ 3 ≤ 27 * ((j : ℝ)⁻¹) ^ 3 := by
    have : ((j - 2 : ℕ) : ℝ)⁻¹ ≤ 3 * (j : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_comm₀ hi0 (by positivity), inv_div, div_le_iff₀ three_pos]; linarith
    refine (pow_le_pow_left₀ (by positivity) this 3).trans_eq ?_
    ring
  set X2 := ∑ a, CT ^ 2 * Dv a with hX2
  set X4 := ∑ a, CT ^ 4 * CwH (M a) (H a) with hX4
  have X20 : 0 ≤ X2 := sum_nonneg fun a _ => mul_nonneg (by positivity) (hD0 a)
  have X40 : 0 ≤ X4 := sum_nonneg fun a _ =>
    mul_nonneg (by positivity) (CwH_nonneg (le_trans (by norm_num) (M8 a)) _)
  have s1 : (EL n (n + 2 - j) fun K => PH K fun q => if Exc H c j (fl K q) then (1 : ℝ) else 0) ≤
      EL n (n + 2 - j) fun K =>
        ((if NormBound (1 / 2) n (j - 2) Kᶜ then (0 : ℝ) else 1) + 9 * lin H c (j - 2) Kᶜ ^ 2) +
          81 * (m : ℝ) ^ 3 * ∑ a, |c a| ^ 4 * PH K fun q => newR (H a) Kᶜ (Pg q) ^ 4 := by
    refine EL_mono fun K hK => ?_
    have h := PH_mono fun q (hq : q ∈ hpIn K) => exc_pointH n2 hj (by omega) H c shift hq
    refine h.trans ?_
    rw [PH_add, PH_mul, PH_sum]
    refine add_le_add (PH_const K ?_) (le_of_eq ?_)
    · have : (0 : ℝ) ≤ if NormBound (1 / 2) n (j - 2) Kᶜ then 0 else 1 := by split_ifs <;> norm_num
      positivity
    · simp only [PH_mul]
  refine s1.trans ?_
  rw [P_add _ fun K : Bip n => (if NormBound (1 / 2) n (j - 2) Kᶜ then (0 : ℝ) else 1) + 9 * lin H c (j - 2) Kᶜ ^ 2,
    EL_compl2 (by omega) (by omega)
      fun G => (if NormBound (1 / 2) n (j - 2) G then (0 : ℝ) else 1) + 9 * lin H c (j - 2) G ^ 2,
    P_add _ (fun G : Bip n => if NormBound (1 / 2) n (j - 2) G then (0 : ℝ) else 1),
    P_mul _ _ fun G => lin H c (j - 2) G ^ 2,
    P_mul _ _ fun K : Bip n => ∑ a, |c a| ^ 4 * PH K fun q => newR (H a) Kᶜ (Pg q) ^ 4,
    P_sum _ _ fun a (K : Bip n) => |c a| ^ 4 * PH K fun q => newR (H a) Kᶜ (Pg q) ^ 4]
  have q2 := (lin_sq H c (Nat.sub_le j 2) hcT hD0 hDv).trans (mul_le_mul_of_nonneg_left T3 (by positivity))
  have q3 := mul_le_mul_of_nonneg_left (new_sumH H c hj hjn hcT hex e1 hn M M8 dense)
    (by positivity : (0 : ℝ) ≤ 81 * (m : ℝ) ^ 3)
  rw [← hX2] at q2
  rw [← hX4] at q3
  have z1 : 0 ≤ CN * ((j : ℝ)⁻¹) ^ 3 := by positivity
  have z2 : 0 ≤ (243 * (m * X2) + 81 * ((m : ℝ) ^ 3 * X4)) * ((n : ℝ) ^ 4)⁻¹ := by positivity
  have e : (CN + 243 * (m * X2) + 81 * ((m : ℝ) ^ 3 * X4)) * (((n : ℝ) ^ 4)⁻¹ + ((j : ℝ)⁻¹) ^ 3) =
      CN * ((n : ℝ) ^ 4)⁻¹ + 9 * (m * X2 * (27 * ((j : ℝ)⁻¹) ^ 3)) + 81 * (m : ℝ) ^ 3 * (X4 * ((j : ℝ)⁻¹) ^ 3) +
        (CN * ((j : ℝ)⁻¹) ^ 3 + (243 * (m * X2) + 81 * ((m : ℝ) ^ 3 * X4)) * ((n : ℝ) ^ 4)⁻¹) := by ring
  rw [e]
  linarith

/-! ## The upper bound -/

theorem taylor_linH (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hjn : j ≤ n) {L : ℕ} {κ : ℝ}
    (hP : ∀ G ∈ regs n j, TaylorH L n j G = κ + ∑ a, c a * inj (H a) G) :
    ∀ G ∈ regs n j, TaylorH L n j G - EL n j (TaylorH L n j) = lin H c j G := by
  intro G hG
  have mean : EL n j (TaylorH L n j) = κ + ∑ a, c a * EL n j (inj (H a)) := by
    rw [EL_congr hP, P_add _ (fun _ => κ), EL_const hjn, P_sum _ _ fun a G => c a * inj (H a) G]
    congr 1
    exact sum_congr rfl fun a _ => P_mul _ _ _
  rw [hP G hG, mean, add_sub_add_left_eq_sub, ← sum_sub_distrib, lin]
  exact sum_congr rfl fun a _ => by ring

/-- The upper bound for `log y_j` at the degrees `4 j < n`. -/
def MeanUpperH : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ δ : ℕ → ℕ → ℝ, (∀ n j, 0 ≤ δ n j) ∧
    Tendsto (fun n => ∑ j ∈ (Icc (bsize n) n).filter (fun j => 4 * j < n), δ n j) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ j, bsize n < j → 4 * j < n →
      Real.log (hbar n j) ≤ Real.log ((n.factorial : ℝ) * (n - 1).factorial * pdens n j ^ (2 * n)) +
        Emu n j (TaylorH L n j) + δ n j

set_option maxHeartbeats 1000000 in
theorem meanUpperH (zf : ZeroFreeH) (cont : ContainDense) (tpl : TemplatesH) (dm : DenseMainH) : MeanUpperH := by
  have mom := LatinSeq.Moments.stepMoments LatinSeq.NormExp.normTailExp
  have ie := LatinSeq.Moments.stepInclusion mom
  have nt := LatinSeq.Moments.stepNormRegular mom
  have cv := countVariance
  have tv := taylorVarianceH cv tpl
  obtain ⟨η, hη, L₀, CZ, zf⟩ := zf
  obtain ⟨Ld, dm⟩ := dm
  obtain ⟨CD, dm⟩ := dm Ld le_rfl
  refine ⟨L₀, fun L hL => ?_⟩
  have zfL := zf L hL
  obtain ⟨m, v, w, H, hcyc, hex, CT, tp⟩ := tpl L
  have e1 : ∀ a, 1 ≤ (H a).card := by
    intro a
    obtain ⟨q, hq, x, y, h⟩ := hcyc a
    exact card_pos.2 ⟨_, (h ⟨0, by omega⟩).1⟩
  choose Dv hDv0 hDv using fun a => cv (v a) (w a) (H a) (hex a)
  choose Cs hCs0 hCs using fun a => mean_shift ie (hex a)
  choose Cc hCc0 hCc using fun a => cont (4 * (H a).card)
  set M : Fin m → ℝ := fun a => max (Cc a) 8 with hM
  have M8 : ∀ a, 8 ≤ M a := fun a => le_max_right _ _
  obtain ⟨CN, nt⟩ := nt (1 / 2) (by norm_num) 4
  obtain ⟨CV, hCV0, tv⟩ := tv L
  have X20 : 0 ≤ ∑ a, |CT| ^ 2 * Dv a := sum_nonneg fun a _ => mul_nonneg (by positivity) (hDv0 a)
  have X40 : 0 ≤ ∑ a, |CT| ^ 4 * CwH (M a) (H a) := sum_nonneg fun a _ =>
    mul_nonneg (by positivity) (CwH_nonneg (le_trans (by norm_num) (M8 a)) _)
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = |CN| + 243 * (m * ∑ a, |CT| ^ 2 * Dv a) +
    81 * ((m : ℝ) ^ 3 * ∑ a, |CT| ^ 4 * CwH (M a) (H a)) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = Real.sqrt (2 * C1) := ⟨_, rfl⟩
  have c'0 : 0 ≤ c' := hc' ▸ Real.sqrt_nonneg _
  refine ⟨fun n j => (|CZ| + CV + 2 * c') * (((n : ℝ) ^ 2)⁻¹ + sj j), fun n j => mul_nonneg (by positivity)
    (add_nonneg (by positivity) (sj_nonneg j)), tendsto_delta _, ?_⟩
  obtain ⟨N1, hN1⟩ := exists_nat_ge (max |CD| (max (24 * ∑ a, |CT| * Cs a) (4 * c')))
  filter_upwards [zfL, tp, eventually_all.2 hDv, eventually_all.2 hCs, eventually_all.2 hCc, nt, tv, dm,
    tendsto_bsize.eventually_ge_atTop (max 4 N1), eventually_ge_atTop (max N1 (32 * ∑ a, (H a).card))]
    with n zfL tp hDv hCs hCc nt tv dm hb hn j hbj hjn4
  have hj5 : max 4 N1 ≤ j := hb.trans hbj.le
  have hj4 : 4 ≤ j := (le_max_left _ _).trans hj5
  have hj3 : 3 ≤ j := by omega
  have hjN1 : (N1 : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj5
  have hnN1 : (N1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hjn : j ≤ n := by omega
  have hj1 : 1 ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  have n2 : 2 ≤ n := by omega
  have n1 : 1 ≤ n := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨κ, c, hc, hP⟩ := tp j hbj.le hjn
  have hcT : ∀ a, |c a| * sz n j (H a) ≤ |CT| := by
    intro a
    rw [sz, ← mul_div_assoc, div_le_iff₀ hn0, ← mul_assoc]
    exact (hc a).trans (mul_le_mul_of_nonneg_right (le_abs_self CT) hn0.le)
  have hlin := taylor_linH H c hjn hP
  -- the shift of the means over two degrees
  have CsT : 0 ≤ ∑ a, |CT| * Cs a := sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hCs0 a)
  have many : 24 * ∑ a, |CT| * Cs a ≤ j :=
    (le_max_left _ (4 * c')).trans ((le_max_right _ _).trans (hN1.trans hjN1))
  have big : 3 * ∑ a, (2 * |CT|) * Cs a ≤ j := by
    have h : 6 * ∑ a, |CT| * Cs a ≤ j := by linarith
    have e : ∑ a, (2 * |CT|) * Cs a = 2 * ∑ a, |CT| * Cs a := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [e]; linarith
  have big' : 3 * ∑ a, (2 * |CT|) * Cs a ≤ ((j - 1 : ℕ) : ℝ) * 2 := by
    have : (j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * 2 := by exact_mod_cast (by omega : j ≤ (j - 1) * 2)
    linarith
  have half : ∀ (i : ℕ), 1 ≤ i → i ≤ j → bsize n ≤ i → (6 * ∑ a, |CT| * Cs a ≤ i) →
      ∑ a, |c a| * |EL n (i - 1) (inj (H a)) - EL n i (inj (H a))| ≤ 1 / 6 := by
    intro i i1 ij bi bg
    have h := shift_le (n := n) (j := i) H (fun a => 2 * c a) i1 (CT := 2 * |CT|) (fun a => by
      rw [abs_mul, abs_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (sz_mono ij _) (abs_nonneg _)).trans (hcT a))
        (by norm_num)) hCs0 (fun a => hCs a i bi (ij.trans hjn)) (by
      have e : ∑ a, (2 * |CT|) * Cs a = 2 * ∑ a, |CT| * Cs a := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
      rw [e]; linarith)
    have e : ∑ a, |2 * c a| * |EL n (i - 1) (inj (H a)) - EL n i (inj (H a))| =
        2 * ∑ a, |c a| * |EL n (i - 1) (inj (H a)) - EL n i (inj (H a))| := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by rw [abs_mul, abs_two]; ring
    rw [e] at h
    linarith
  have six : 6 * ∑ a, |CT| * Cs a ≤ (j : ℝ) := by linarith
  have shift : ∑ a, |c a| * |EL n (j - 2) (inj (H a)) - EL n j (inj (H a))| ≤ 1 / 3 := by
    have s1 := half j hj1 le_rfl hbj.le six
    have s2 : ∑ a, |c a| * |EL n (j - 2) (inj (H a)) - EL n (j - 1) (inj (H a))| ≤ 1 / 6 := by
      have h := shift_le (n := n) (j := j - 1) H (fun a => 4 * c a) (by omega) (CT := 4 * |CT|) (fun a => by
        rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (sz_mono (Nat.sub_le _ _) _)
          (abs_nonneg _)).trans (hcT a)) (by norm_num)) hCs0
        (fun a => hCs a (j - 1) (by omega) (by omega)) (by
          have e : ∑ a, (4 * |CT|) * Cs a = 4 * ∑ a, |CT| * Cs a := by
            rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
          have : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * (j - 1))
          rw [e]; linarith)
      rw [show j - 1 - 1 = j - 2 by omega] at h
      have e : ∑ a, |4 * c a| * |EL n (j - 2) (inj (H a)) - EL n (j - 1) (inj (H a))| =
          4 * ∑ a, |c a| * |EL n (j - 2) (inj (H a)) - EL n (j - 1) (inj (H a))| := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]; ring
      rw [e] at h
      linarith
    have tri : ∑ a, |c a| * |EL n (j - 2) (inj (H a)) - EL n j (inj (H a))| ≤
        (∑ a, |c a| * |EL n (j - 2) (inj (H a)) - EL n (j - 1) (inj (H a))|) +
          ∑ a, |c a| * |EL n (j - 1) (inj (H a)) - EL n j (inj (H a))| := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (abs_nonneg _)
    linarith
  have hn32 : ∀ a, 32 * (H a).card ≤ n := by
    intro a
    have h1 : (H a).card ≤ ∑ a, (H a).card := single_le_sum (f := fun a => (H a).card) (fun _ _ => Nat.zero_le _)
      (mem_univ a)
    have h2 := (le_max_right N1 _).trans hn
    omega
  have dense : ∀ a, ∀ K ∈ regs n (n + 2 - j), ∀ S : Finset (Fin n × Fin n), S.card ≤ 4 * (H a).card →
      (((hpIn K).filter fun q => ∀ e ∈ S, edg q e.1 e.2).card : ℝ) ≤ (M a / n) ^ S.card * HP K := by
    intro a K hK S hS
    refine (hCc a (n + 2 - j) (by omega) (by omega) K hK S hS).trans ?_
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (hCc0 a) hn0.le) ?_ _) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (le_max_left _ _) hn0.le
  have prob := exc_probH n2 H c hj3 (by omega : 4 * j ≤ n) hcT hex e1 hn32 shift hDv0
    (fun a => hDv a (j - 2) (by omega) (by omega)) (abs_nonneg CN)
    ((nt (j - 2) (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    M M8 dense
  rw [← hC1] at prob
  have hrel : Emu n (n + 2 - j) (fun G => ((HP G : ℝ) / hbar n (n + 2 - j) - 1) ^ 2) ≤ 1 := by
    refine (dm (n + 2 - j) (by omega) (by omega)).1.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have : CD ≤ n := (le_abs_self CD).trans ((le_max_left _ _).trans (hN1.trans hnN1))
    exact this.trans (le_self_pow₀ hn1 (by norm_num))
  -- the exceptional part
  set ν : ℝ := EL n j (fun G => (HP G : ℝ) * if Exc H c j G then 1 else 0) / hbar n j with hν
  have hz := hbar_pos hj2 hjn
  have ν0 : 0 ≤ ν := by
    refine div_nonneg ?_ hz.le
    have := EL_mono (n := n) (j := j) (f := fun _ => 0) (g := fun G => (HP G : ℝ) * if Exc H c j G then 1 else 0)
      fun G _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)
    rwa [P_zero] at this
  have νs : ν ≤ c' * (((n : ℝ) ^ 2)⁻¹ + sj j) := by
    have h1 := nu_bound n2 hj2 hjn (Exc H c j)
    change ν ^ 2 ≤ _ at h1
    have sj0 := sj_nonneg j
    have n20 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
    have p0 : 0 ≤ EL n (n + 2 - j) fun K => PH K fun q => if Exc H c j (fl K q) then (1 : ℝ) else 0 := by
      have := EL_mono (n := n) (j := n + 2 - j) (f := fun _ => 0)
        (g := fun K => PH K fun q => if Exc H c j (fl K q) then (1 : ℝ) else 0)
        fun K _ => PH_nonneg fun σ => by split_ifs <;> norm_num
      rwa [P_zero] at this
    refine le_of_sq_le_sq (h1.trans ((mul_le_mul (by linarith : _ ≤ (2 : ℝ)) prob p0 zero_le_two).trans ?_))
      (mul_nonneg c'0 (add_nonneg n20 sj0))
    rw [mul_pow, hc', Real.sq_sqrt (by positivity), ← sj_sq hj1]
    have e : ((n : ℝ) ^ 4)⁻¹ = (((n : ℝ) ^ 2)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
    have : ((n : ℝ) ^ 4)⁻¹ + sj j ^ 2 ≤ (((n : ℝ) ^ 2)⁻¹ + sj j) ^ 2 := by
      rw [e]; nlinarith [mul_nonneg n20 sj0]
    calc 2 * (C1 * (((n : ℝ) ^ 4)⁻¹ + sj j ^ 2)) = 2 * C1 * (((n : ℝ) ^ 4)⁻¹ + sj j ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- the rest of the mean
  set A : ℝ := n.factorial * (n - 1).factorial * pdens n j ^ (2 * n) with hA
  have hp := pdens_pos hj1 hjn
  have A0 : 0 < A := by
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have : (0 : ℝ) < (n - 1).factorial := by exact_mod_cast (n - 1).factorial_pos
    positivity
  set Λ := TaylorH L n j with hΛ
  set Λb := EL n j Λ with hΛb
  set ε : ℝ := CZ * ((n : ℝ) ^ 4)⁻¹ with hε
  have key : hbar n j ≤ A * Real.exp (Λb + ε) * (1 + EL n j fun G => (Λ G - Λb) ^ 2) + ν * hbar n j := by
    have pt : ∀ G ∈ regs n j, (HP G : ℝ) ≤ A * Real.exp (Λb + ε) * (1 + ((Λ G - Λb) + (Λ G - Λb) ^ 2)) +
        (HP G : ℝ) * if Exc H c j G then 1 else 0 := by
      intro G hG
      have hl := hlin G hG
      set x := Λ G - Λb with hx
      have pos : 0 ≤ 1 + (x + x ^ 2) := by nlinarith [sq_nonneg (x + 1)]
      by_cases he : Exc H c j G
      · rw [if_pos he, mul_one]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg A0.le (Real.exp_pos _).le) pos)
      · rw [if_neg he, mul_zero, add_zero]
        have he' : NormBound 2 n j G ∧ |x| ≤ 1 := by
          rw [hl]; unfold Exc at he; push Not at he; exact he
        obtain ⟨zfree, z1⟩ := zfL j hbj.le hjn G hG he'.1
        have hR : (2 : ℝ) ≤ (j : ℝ) ^ η ∨ (j : ℝ) ^ η < 2 := le_or_gt _ _
        have Wp : 0 < (WH G (pdens n j)).eval 1 := by
          refine lt_of_le_of_ne ?_ (Ne.symm ?_)
          · rw [WH_eval_one hj1 hjn]
            positivity
          · intro h
            refine zfree 1 (by rw [norm_one]; exact Real.one_le_rpow hj1r hη.le) ?_
            have : Polynomial.aeval ((1 : ℝ) : ℂ) (WH G (pdens n j)) =
                (((WH G (pdens n j)).eval 1 : ℝ) : ℂ) := by
              rw [Polynomial.aeval_def]
              exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) 1
            rw [Complex.ofReal_one] at this
            rw [this, h, Complex.ofReal_zero]
        have zq : (HP G : ℝ) = A * (WH G (pdens n j)).eval 1 := by
          rw [WH_eval_one hj1 hjn, ← hA]
          field_simp
        have z2 := (abs_le.1 z1).2
        have z3 : (WH G (pdens n j)).eval 1 ≤ Real.exp (Λb + ε) * Real.exp x := by
          have z2' : Real.log ((WH G (pdens n j)).eval 1) - Λ G ≤ ε :=
            z2.trans_eq hε.symm
          rw [← Real.exp_add, ← Real.log_le_iff_le_exp Wp, hx]; linarith
        have z4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le he'.2)).2
        rw [zq, mul_assoc A]
        refine mul_le_mul_of_nonneg_left (z3.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)) A0.le
        linarith
    have h1 := EL_mono pt
    rw [P_add _ fun G => A * Real.exp (Λb + ε) * (1 + ((Λ G - Λb) + (Λ G - Λb) ^ 2)),
      P_mul _ _ fun G => 1 + ((Λ G - Λb) + (Λ G - Λb) ^ 2), P_add _ (fun _ => 1), EL_const hjn,
      P_add _ (fun G => Λ G - Λb), P_sub _ Λ fun _ => Λb, EL_const hjn, ← hΛb, sub_self, zero_add] at h1
    have h2 : EL n j (fun G => (HP G : ℝ) * if Exc H c j G then 1 else 0) = ν * hbar n j := by
      rw [hν, div_mul_cancel₀ _ hz.ne']
    rw [h2] at h1
    exact h1
  set s : ℝ := ((n : ℝ) ^ 2)⁻¹ + sj j with hs
  have sj0 := sj_nonneg j
  have n20 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
  have νh : ν ≤ 1 / 2 := by
    refine νs.trans ?_
    have h1 : s ≤ 2 * (j : ℝ)⁻¹ := by
      have a1 : ((n : ℝ) ^ 2)⁻¹ ≤ (j : ℝ)⁻¹ := by
        refine inv_anti₀ hj0 ?_
        have : (j : ℝ) ≤ n := by exact_mod_cast hjn
        nlinarith
      have := sj_le hj1
      rw [hs]; linarith
    have h2 : 4 * c' ≤ j :=
      (le_max_right (24 * ∑ a, |CT| * Cs a) (4 * c')).trans ((le_max_right _ _).trans (hN1.trans hjN1))
    refine (mul_le_mul_of_nonneg_left h1 c'0).trans ?_
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hj0]
    linarith
  have fin := log_bound hz A0 key ν0 νh
  refine fin.trans ?_
  have f1 : ε ≤ |CZ| * s := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self CZ) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have : ((n : ℝ) ^ 4)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))
    linarith
  have f2 : (EL n j fun G => (Λ G - Λb) ^ 2) ≤ CV * s := by
    have VV : (EL n j fun G => (Λ G - Λb) ^ 2) ≤ CV * ((j : ℝ)⁻¹) ^ 3 := tv j hbj.le hjn
    refine VV.trans (mul_le_mul_of_nonneg_left ?_ hCV0)
    rw [← sj_sq hj1]
    have : sj j ≤ 1 := (sj_le hj1).trans (inv_le_one_of_one_le₀ hj1r)
    nlinarith
  have e : Λb = Emu n j (TaylorH L n j) := rfl
  rw [← e]
  change _ ≤ _ + (|CZ| + CV + 2 * c') * s
  linarith

end

end HamBip.Conc
