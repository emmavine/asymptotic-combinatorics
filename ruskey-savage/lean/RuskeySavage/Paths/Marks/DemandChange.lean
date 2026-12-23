module

public import RuskeySavage.Paths.Marks.Weight
public import RuskeySavage.Paths.Marks.TestFamilies

@[expose] public section

/-!
# The marking proposition, the change of the demands as a random variable

`q = ε / log n`. The change at `v` is `(1 - ε') ∑ (t_g - q)` over the edges of `F` at `v` (`chg_eq`), `t_g`
being the indicator of the removal of `g`. The quantity received at `v` is a sum of independent terms with
nonnegative coefficients (`recv_eq`); `recv_family` is the first test of the article, `|e_v|` small.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- Probability of removal, `π = ε / log n`. -/
noncomputable def piP (n : ℕ) : ℝ := 10 * deltaP n / Real.log n

open Classical in
/-- Edges of `F` with an end at distance at most `R` from `v`. -/
noncomputable def locE (F : Finset (Sym2 (V n))) (v : V n) (R : ℕ) : Finset (Sym2 (V n)) :=
  F.filter fun g => ∃ w ∈ g, hammingDist v w ≤ R

lemma mem_locE {F : Finset (Sym2 (V n))} {v : V n} {R : ℕ} {g : Sym2 (V n)} :
    g ∈ locE F v R ↔ g ∈ F ∧ ∃ w ∈ g, hammingDist v w ≤ R := by
  classical
  unfold locE; rw [mem_filter]

lemma card_locE_le {F : Finset (Sym2 (V n))} (hF : ∀ v, deg F v ≤ 2) (v : V n) (R : ℕ) :
    (locE F v R).card ≤ 2 * (n + 1) ^ R := by
  classical
  have h1 : locE F v R ⊆ (ball v R).biUnion fun w => F.filter fun g => w ∈ g := fun g hg => by
    obtain ⟨hgF, w, hw, hd⟩ := mem_locE.1 hg
    exact mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, hd⟩, mem_filter.2 ⟨hgF, hw⟩⟩
  have h3 : (ball v R).card ≤ (n + 1) ^ R := RuskeySavage.card_ball_le v R
  calc _ ≤ _ := card_le_card h1
    _ ≤ (ball v R).card * 2 := card_biUnion_le_card_mul _ _ _ fun w _ => hF w
    _ ≤ _ := by omega

lemma locE_mono {F : Finset (Sym2 (V n))} {v w : V n} {R S : ℕ} (h : hammingDist v w + R ≤ S) :
    locE F w R ⊆ locE F v S := fun g hg => by
  obtain ⟨hgF, x, hx, hd⟩ := mem_locE.1 hg
  exact mem_locE.2 ⟨hgF, x, hx, by have := hammingDist_triangle v w x; omega⟩

/-- `d'_v - d_v` in terms of the removals. -/
lemma chg_eq (hq : piP n < 1) (F : Finset (Sym2 (V n))) (ω : Sym2 (V n) → Bool) (v : V n) :
    chg F (kept F ω) v = (1 - epsCut n) * ∑ g ∈ F, if v ∈ g then gone g ω - piP n else 0 := by
  classical
  have h1 : 1 - 10 * deltaP n = (1 - epsCut n) * (1 - piP n) := by
    have h2 : 1 - epsCut n = (1 - 10 * deltaP n) / (1 - piP n) := by unfold epsCut piP; ring
    rw [h2, div_mul_cancel₀ _ (by linarith)]
  have h2 : (deg F v : ℝ) = ∑ g ∈ F, if v ∈ g then (1 : ℝ) else 0 := by
    unfold deg; rw [card_filter]; push_cast; rfl
  have h3 : (deg (kept F ω) v : ℝ) = ∑ g ∈ F, if v ∈ g then 1 - gone g ω else 0 := by
    unfold deg kept
    rw [filter_filter, card_filter]; push_cast
    refine sum_congr rfl fun g _ => ?_
    unfold gone
    cases h : ω g <;> by_cases hv : v ∈ g <;> simp [h, hv]
  unfold chg
  rw [h1, h2, h3, mul_assoc, mul_sum, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  split_ifs <;> ring

/-- The change at `v` reads the edges of `F` at `v`. -/
lemma chg_congr {F : Finset (Sym2 (V n))} {ω η : Sym2 (V n) → Bool} {v : V n}
    (h : ∀ g ∈ locE F v 0, ω g = η g) : chg F (kept F ω) v = chg F (kept F η) v := by
  classical
  have h1 : deg (kept F ω) v = deg (kept F η) v := by
    unfold deg kept
    congr 1
    rw [filter_filter, filter_filter]
    refine filter_congr fun g hg => ?_
    by_cases hv : v ∈ g
    · rw [h g (mem_locE.2 ⟨hg, v, hv, by simp⟩)]
    · simp [hv]
  unfold chg; rw [h1]

section Recv

variable {a B : ℝ} {M F : Finset (Sym2 (V n))} {o : Option (Fin n)} {Y : Sym2 (V n) → ℝ}

/-- Coefficient of the edge `g` in the quantity received at `v`. -/
noncomputable def rcoef (o : Option (Fin n)) (M F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) (v : V n)
    (g : Sym2 (V n)) : ℝ := ∑ u, if u ∈ g then spr o M F Y u v else 0

lemma recv_eq (hq : piP n < 1) (ω : Sym2 (V n) → Bool) (v : V n) :
    recv o M F Y (chg F (kept F ω)) v =
      (1 - epsCut n) * ∑ g ∈ F, rcoef o M F Y v g * (gone g ω - piP n) := by
  unfold recv rcoef
  simp only [chg_eq hq]
  rw [mul_sum]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

/-- Data used by the tests on the received quantities. -/
structure RecvData (a ε : ℝ) (M F : Finset (Sym2 (V n))) (o : Option (Fin n)) (Y : Sym2 (V n) → ℝ) :
    Prop where
  forest : IsLinearForest (M ∪ F)
  weight : IsWeight (freeE M) Y
  eps_pos : 0 < ε
  low : ∀ v, ε ≤ wdeg Y v
  high : ∀ v, wdeg Y v ≤ 2
  quot : QuotLe Y ((n : ℝ) ^ (-a))
  small : 12 * (n : ℝ) ^ (-a) ≤ 1
  degF : ∀ v, deg F v ≤ 2

variable {ε : ℝ} (h : RecvData a ε M F o Y)

include h

lemma RecvData.pos (v : V n) : 0 < wdeg Y v := h.eps_pos.trans_le (h.low v)

lemma RecvData.spr0 (u v : V n) : 0 ≤ spr o M F Y u v :=
  spr_nonneg h.forest h.weight h.pos h.high h.quot h.small u v

/-- Total share received at `v`. -/
lemma RecvData.sum_spr_col (v : V n) : ∑ u, spr o M F Y u v ≤ 2 / ε * wdeg Y v := by
  unfold wdeg; rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  refine (spr_le h.forest h.weight h.pos h.high h.quot h.small u v).trans ?_
  have h1 := h.weight.nonneg s(u, v)
  rw [Sym2.eq_swap (a := v), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by linarith) h.eps_pos (h.low u)

lemma RecvData.rcoef0 (v : V n) (g : Sym2 (V n)) : 0 ≤ rcoef o M F Y v g :=
  sum_nonneg fun u _ => by split_ifs <;> [exact h.spr0 u v; exact le_rfl]

lemma RecvData.rcoef_le (v : V n) (g : Sym2 (V n)) :
    rcoef o M F Y v g ≤ 4 * (n : ℝ) ^ (-a) * wdeg Y v := by
  classical
  have h0 : 0 ≤ 2 * (n : ℝ) ^ (-a) * wdeg Y v := by have := (h.pos v).le; positivity
  unfold rcoef
  rw [← sum_filter]
  calc _ ≤ ∑ _u ∈ univ.filter (fun u => u ∈ g), 2 * (n : ℝ) ^ (-a) * wdeg Y v :=
        sum_le_sum fun u _ => spr_le' h.forest h.weight h.pos h.high h.quot h.small u v
    _ = (univ.filter fun u => u ∈ g).card * (2 * (n : ℝ) ^ (-a) * wdeg Y v) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * (n : ℝ) ^ (-a) * wdeg Y v) := by
        refine mul_le_mul_of_nonneg_right ?_ h0
        exact_mod_cast card_filter_mem_sym2_le g
    _ = _ := by ring

lemma RecvData.sum_rcoef (v : V n) : ∑ g ∈ F, rcoef o M F Y v g ≤ 4 / ε * wdeg Y v := by
  classical
  unfold rcoef
  rw [sum_comm]
  calc ∑ u, ∑ g ∈ F, (if u ∈ g then spr o M F Y u v else 0) = ∑ u, (deg F u : ℝ) * spr o M F Y u v :=
        sum_congr rfl fun u _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    _ ≤ ∑ u, 2 * spr o M F Y u v := sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.degF u) (h.spr0 u v)
    _ = 2 * ∑ u, spr o M F Y u v := by rw [mul_sum]
    _ ≤ 2 * (2 / ε * wdeg Y v) := mul_le_mul_of_nonneg_left (h.sum_spr_col v) two_pos.le
    _ = _ := by ring

/-- The received quantity reads the edges at distance at most one. -/
lemma RecvData.recv_congr {ω η : Sym2 (V n) → Bool} {v : V n} (he : ∀ g ∈ locE F v 1, ω g = η g) :
    recv o M F Y (chg F (kept F ω)) v = recv o M F Y (chg F (kept F η)) v := by
  unfold recv
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : spr o M F Y u v = 0
  · rw [hu, mul_zero, mul_zero]
  · have h1 : hammingDist v u ≤ 1 := by
      rw [hammingDist_comm]
      exact le_of_eq (freeE_adj (h.weight.mem_of_ne (spr_ne h.weight hu).1))
    rw [chg_congr fun g hg => he g (locE_mono (by omega) hg)]

/-- **First test** (`‖e‖_∞` small): it fails with probability at most `2 exp(-t² n^a / 16)`. -/
lemma RecvData.recv_prob (hw0 : 0 ≤ 1 - epsCut n) (hw1 : 1 - epsCut n ≤ 1) (h0 : 0 ≤ piP n)
    (h1 : piP n < 1) (hpi : piP n * (4 / ε) ≤ 1) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (v : V n) :
    (coin n (piP n) h0 h1.le).prob (fun ω => t * wdeg Y v < |recv o M F Y (chg F (kept F ω)) v|) ≤
      2 * Real.exp (-(t ^ 2 / (4 * (4 * (n : ℝ) ^ (-a))))) := by
  classical
  have hd := h.pos v
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := coin n (piP n) h0 h1.le with hP
  set f : Sym2 (V n) → P.Outcome → ℝ := fun g ω => rcoef o M F Y v g / wdeg Y v * gone g ω with hf
  have hc0 : ∀ g, 0 ≤ rcoef o M F Y v g / wdeg Y v := fun g => div_nonneg (h.rcoef0 v g) hd.le
  have hc1 : ∀ g, rcoef o M F Y v g / wdeg Y v ≤ 4 * (n : ℝ) ^ (-a) := fun g => by
    rw [div_le_iff₀ hd]; exact h.rcoef_le v g
  have hE : ∀ g, P.expect (f g) = rcoef o M F Y v g / wdeg Y v * piP n := fun g => by
    simp only [hf]; rw [expect_smul]; congr 1; exact expect_gone h0 h1.le g
  have hdep : ∀ g ∈ F, P.DependsOn (f g) {g} := fun g _ ω η he => by
    have h2 : gone g ω = gone g η := gone_dep h0 h1.le g ω η he
    simp only [hf]; rw [h2]
  have h3 := small_sums P F f hdep (h := 4 * (n : ℝ) ^ (-a)) (by positivity)
    (fun g _ ω => mul_nonneg (hc0 g) (gone_nonneg g ω)) (fun g _ ω => by
      calc f g ω ≤ rcoef o M F Y v g / wdeg Y v * 1 :=
            mul_le_mul_of_nonneg_left (gone_le_one g ω) (hc0 g)
        _ ≤ _ := by rw [mul_one]; exact hc1 g) (by
      simp only [hE]
      rw [← sum_mul, ← sum_div]
      have h4 : (∑ g ∈ F, rcoef o M F Y v g) / wdeg Y v ≤ 4 / ε := by
        rw [div_le_iff₀ hd]; exact h.sum_rcoef v
      calc _ ≤ 4 / ε * piP n := mul_le_mul_of_nonneg_right h4 h0
        _ ≤ 1 := by rw [mul_comm]; exact hpi) ht ht1
  refine (P.prob_mono fun ω hω => ?_).trans h3
  have h4 : ∑ g ∈ F, f g ω - ∑ g ∈ F, P.expect (f g) =
      (∑ g ∈ F, rcoef o M F Y v g * (gone g ω - piP n)) / wdeg Y v := by
    simp only [hE]
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun g _ => ?_
    simp only [hf]; ring
  rw [h4, abs_div, abs_of_pos hd, lt_div_iff₀ hd]
  have h5 : |recv o M F Y (chg F (kept F ω)) v| ≤ |∑ g ∈ F, rcoef o M F Y v g * (gone g ω - piP n)| := by
    rw [recv_eq h1, abs_mul, abs_of_nonneg hw0]
    exact mul_le_of_le_one_left (abs_nonneg _) hw1
  exact lt_of_lt_of_le hω h5

/-- Crude bound on the received quantity. -/
lemma RecvData.recv_abs (hc : ∀ (ω : Sym2 (V n) → Bool) (u : V n), |chg F (kept F ω) u| ≤ 2)
    (ω : Sym2 (V n) → Bool) (v : V n) :
    |recv o M F Y (chg F (kept F ω)) v| ≤ 4 / ε * wdeg Y v := by
  unfold recv
  calc _ ≤ ∑ u, |chg F (kept F ω) u * spr o M F Y u v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, 2 * spr o M F Y u v := sum_le_sum fun u _ => by
        rw [abs_mul, abs_of_nonneg (h.spr0 u v)]
        exact mul_le_mul_of_nonneg_right (hc ω u) (h.spr0 u v)
    _ = 2 * ∑ u, spr o M F Y u v := by rw [mul_sum]
    _ ≤ 2 * (2 / ε * wdeg Y v) := mul_le_mul_of_nonneg_left (h.sum_spr_col v) two_pos.le
    _ = _ := by ring

omit h in
/-- The change is centered. -/
lemma expect_chg (h0 : 0 ≤ piP n) (h1 : piP n < 1) (v : V n) :
    (coin n (piP n) h0 h1.le).expect (fun ω => chg F (kept F ω) v) = 0 := by
  classical
  simp only [chg_eq h1]
  rw [expect_smul, expect_sum]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun g _ => ?_)
  split_ifs
  · rw [expect_sub, FinProd.expect_const, sub_eq_zero]; exact expect_gone h0 h1.le g
  · rw [FinProd.expect_const]

omit h in
lemma expect_recv (h0 : 0 ≤ piP n) (h1 : piP n < 1) (v : V n) :
    (coin n (piP n) h0 h1.le).expect (fun ω => recv o M F Y (chg F (kept F ω)) v) = 0 := by
  unfold recv
  rw [expect_sum]
  refine sum_eq_zero fun u _ => ?_
  have h2 := expect_smul (coin n (piP n) h0 h1.le) (spr o M F Y u v) fun ω => chg F (kept F ω) u
  rw [expect_chg h0 h1, mul_zero] at h2
  rw [← h2]
  exact FinProd.expect_congr _ fun ω => mul_comm _ _

end Recv

end Combined.Proofs.Mk
