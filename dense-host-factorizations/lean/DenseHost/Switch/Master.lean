module

public import DenseHost.Switch.TrailMain

@[expose] public section

/-!
# One step of the recursion on prescribed edges

For a weight `ρ` on the `k`-factors `A` of the host (`l = g - k`), `W(E)` is the weight of the factors containing `E`. Let
`F = E ∪ {xy}`, `xy ∈ G \ E`. Comparing the two counts of alternating trails through the exchange gives (`master`)

`|(k/l) (1 - d(x)/k)(1 - d(y)/k) (W(E) - W(F)) - W(F)| ≤ Def + e (W(F) + (k/l) W(E)) + C (1 + k/l) W_bad`.

This is identity (8.1) of the article together with the evaluation of both sides.
-/

namespace DenseHost.Switch

open Finset OneFactorizations
open scoped Classical

noncomputable section

variable {N n g k l : ℕ}

/-- The alternating products of `A` and `G \ A` are within `η` of `1/N`. -/
def GoodA (n : ℕ) (G A : SimpleGraph (Fin N)) (l k : ℕ) (η : ℝ) : Prop :=
  (∀ v w, |mprod (nM (G \ A) A l k) 1 (n - 1) v w - 1 / N| ≤ η) ∧
    ∀ v w, |mprod (nM A (G \ A) k l) 1 (n - 1) v w - 1 / N| ≤ η

/-- The weight of the factors which are not good. -/
def wBad (n : ℕ) (G : SimpleGraph (Fin N)) (k l : ℕ) (η : ℝ) (ρ : SimpleGraph (Fin N) → ℝ) : ℝ :=
  ∑ A ∈ (factors G k).filter (fun A => ¬GoodA n G A l k η), ρ A

/-- The defect: change of the weight along the exchanges which remove `xy`. -/
def defect (n : ℕ) (G : SimpleGraph (Fin N)) (k l : ℕ) (ρ : SimpleGraph (Fin N) → ℝ) (E : Finset (Sym2 (Fin N)))
    (x y : Fin N) : ℝ :=
  N / dprod l k 0 (n + 1) * ∑ A ∈ fIn G k E, ∑ z ∈ univ.filter (fun z : Fin n → Fin N => Valid true G A E x y z),
    |ρ (toggle A (cyc x z y)) - ρ A|

/-- The error constant of the counts. -/
def Kc (n m : ℕ) : ℝ := 2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) * (m + 1)

lemma Kc_nonneg (n m : ℕ) : 0 ≤ Kc n m := by unfold Kc; positivity

lemma sdiff_disjoint_adj (G A : SimpleGraph (Fin N)) (u v : Fin N) (h : (G \ A).Adj u v) : ¬A.Adj u v := h.2

/-- A crude bound for the number of trails. -/
lemma trail_crude {H₀ H₁ : SimpleGraph (Fin N)} {h₀ h₁ : ℕ} (hr₀ : IsRegular H₀ h₀) (hr₁ : IsRegular H₁ h₁) (h0 : 0 < h₀)
    (h1 : 0 < h₁) (hn4 : 4 ≤ n) (E₀ E₁ : Finset (Sym2 (Fin N))) (x y : Fin N) :
    ((univ.filter fun z : Fin n → Fin N => TV H₀ H₁ E₀ E₁ x y z).card : ℝ) / dprod h₀ h₁ 0 (n + 1) ≤ tau h₀ h₁ := by
  have hD0 : 0 < dprod h₀ h₁ 0 (n + 1) := dprod_pos h0 h1 _ _
  refine le_trans ?_ (mprod_le_tau hr₀ hr₁ h0 h1 (i := 0) (m := n + 1) (by omega) x y)
  rw [div_le_iff₀ hD0, mul_comm, ← mprod_scale H₀ H₁ h0 h1, ← sum_pe]
  simp only [pe_indicator]
  rw [sum_boole]
  have : (univ.filter fun z : Fin n → Fin N => TV H₀ H₁ E₀ E₁ x y z) ⊆ univ.filter fun z : Fin n → Fin N =>
      ∀ r : Fin (n + 1), (Even r.val → H₀.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
        (¬Even r.val → H₁.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) := by
    intro z hz
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩
  exact_mod_cast card_le_card this

/-- The counts of valid sequences, in the scale where the main term is one. -/
lemma valid_counts {G A : SimpleGraph (Fin N)} (hG : IsRegular G g) (hA : A ∈ factors G k) (hk : 0 < k) (hkg : k < g)
    (hl : l = g - k) {c₀ : ℝ} (hc : 0 < c₀) (hgN : c₀ * N ≤ g) (hN : 0 < N) (hn : Even n) (hn4 : 4 ≤ n) {η : ℝ} (hη : 0 ≤ η)
    {m : ℕ} {E : Finset (Sym2 (Fin N))} (hEm : E.card ≤ m) (hE : ∀ e ∈ E, e ∈ A.edgeSet) {x y : Fin N} (hxy : G.Adj x y)
    (hxyE : s(x, y) ∉ E) :
    |N * ((univ.filter fun z : Fin n → Fin N => Valid true G A E x y z).card : ℝ) / dprod l k 0 (n + 1) -
        (if A.Adj x y then 1 else 0)| ≤
      (N * (η + Kc n m * (tau l k * ((l : ℝ)⁻¹ * (k : ℝ)⁻¹))) + (if GoodA n G A l k η then 0 else 2 / c₀ + 1)) *
        (if A.Adj x y then 1 else 0) ∧
    |N * ((univ.filter fun z : Fin n → Fin N => Valid false G A E x y z).card : ℝ) / dprod k l 0 (n + 1) -
        (if A.Adj x y then 0 else 1) * ((1 - (degE E x : ℝ) / k) * (1 - (degE E y : ℝ) / k))| ≤
      N * (η + Kc n m * (tau l k * ((l : ℝ)⁻¹ * (k : ℝ)⁻¹))) + (if GoodA n G A l k η then 0 else 2 / c₀ + 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hAr := isRegular_iff.2 (mem_factors.1 hA).1
  have hAG := (mem_factors.1 hA).2
  have hBr : IsRegular (G \ A) l := hl ▸ regular_sdiff hG hA
  have hl0 : 0 < l := by omega
  have htau0 : (0 : ℝ) ≤ tau l k := tau_nonneg
  have hKB : 0 ≤ Kc n m * (tau l k * ((l : ℝ)⁻¹ * (k : ℝ)⁻¹)) := mul_nonneg (Kc_nonneg _ _) (mul_nonneg htau0 (by positivity))
  have htauN : (N : ℝ) * tau l k ≤ 2 / c₀ := by
    have h1 : (g : ℝ) ≤ 2 * ((max l k : ℕ) : ℝ) := by
      have : g ≤ 2 * max l k := by have := le_max_left l k; have := le_max_right l k; omega
      exact_mod_cast this
    have h2 : (0 : ℝ) < ((max l k : ℕ) : ℝ) := by exact_mod_cast lt_max_of_lt_left hl0
    unfold tau
    rw [mul_inv_le_iff₀ h2, div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have htausym : tau k l = tau l k := by unfold tau; rw [max_comm]
  have hbd0 : (0 : ℝ) ≤ 2 / c₀ + 1 := by positivity
  have hdE : ∀ u, (0 : ℝ) ≤ 1 - (degE E u : ℝ) / k ∧ 1 - (degE E u : ℝ) / k ≤ 1 := by
    intro u
    have h1 := sum_out hAr hk hE u
    constructor
    · rw [← h1]; exact sum_nonneg fun v _ => mul_nonneg ((ds_nadj hAr hk).nonneg _ _) (outE_nonneg _ _ _)
    · have : (0 : ℝ) ≤ (degE E u : ℝ) / k := by positivity
      linarith
  have hxne : x ≠ y := hxy.ne
  constructor
  · by_cases hadj : A.Adj x y
    · have hset : (univ.filter fun z : Fin n → Fin N => Valid true G A E x y z) =
          univ.filter fun z : Fin n → Fin N => TV (G \ A) A ∅ (insert s(x, y) E) x y z :=
        filter_congr fun z _ => valid_true_iff hn hAG hadj hxyE z
      rw [hset, if_pos hadj, mul_one, mul_div_assoc]
      set T := ((univ.filter fun z : Fin n → Fin N => TV (G \ A) A ∅ (insert s(x, y) E) x y z).card : ℝ) /
        dprod l k 0 (n + 1) with hT
      have hT0 : 0 ≤ T := div_nonneg (Nat.cast_nonneg _) (dprod_pos hl0 hk _ _).le
      by_cases hgood : GoodA n G A l k η
      · rw [if_pos hgood, add_zero]
        have h1 := trail_count hBr hAr hl0 hk (sdiff_disjoint_adj G A) hn hn4 (E₀ := ∅) (E₁ := insert s(x, y) E)
          (by simp) (by
            intro e he
            rcases mem_insert.1 he with rfl | he
            · exact hadj
            · exact hE e he) hxne (fun h => h.2 hadj) hgood.1
        have e0 : (1 / (N : ℝ)) * ((1 - (degE (∅ : Finset (Sym2 (Fin N))) x : ℝ) / l) * (1 - (degE (∅ : Finset (Sym2 (Fin N))) y : ℝ) / l)) = 1 / N := by
          simp [degE]
        rw [e0, card_empty, card_insert_of_notMem hxyE] at h1
        have h2 : N * T - 1 = N * (T - 1 / N) := by field_simp
        rw [h2, abs_mul, abs_of_pos hN']
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hN'.le
        have : (E.card : ℝ) ≤ m := by exact_mod_cast hEm
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (mul_nonneg htau0 (by positivity)))
        unfold Kc; push_cast
        have h3 : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by positivity
        nlinarith
      · rw [if_neg hgood]
        have h1 := mul_le_mul_of_nonneg_left (trail_crude hBr hAr hl0 hk hn4 ∅ (insert s(x, y) E) x y) hN'.le
        have h2 : 0 ≤ (N : ℝ) * T := mul_nonneg hN'.le hT0
        have h3 : (N : ℝ) * T ≤ 2 / c₀ := h1.trans htauN
        have h4 : 0 ≤ (N : ℝ) * (η + Kc n m * (tau l k * ((l : ℝ)⁻¹ * (k : ℝ)⁻¹))) := mul_nonneg hN'.le (by linarith)
        rw [abs_le]; constructor <;> linarith
    · have hset : (univ.filter fun z : Fin n → Fin N => Valid true G A E x y z) = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        exact hadj ((valid_closing hn hz).2.2 rfl)
      rw [hset, if_neg hadj]; simp
  · by_cases hadj : A.Adj x y
    · have hset : (univ.filter fun z : Fin n → Fin N => Valid false G A E x y z) = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        exact absurd ((valid_closing hn hz).2.1 hadj) (by simp)
      rw [hset, if_pos hadj]
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_div, zero_mul, sub_zero, abs_zero]
      split_ifs
      · rw [add_zero]; exact mul_nonneg hN'.le (by linarith)
      · exact add_nonneg (mul_nonneg hN'.le (by linarith)) hbd0
    · have hset : (univ.filter fun z : Fin n → Fin N => Valid false G A E x y z) =
          univ.filter fun z : Fin n → Fin N => TV A (G \ A) E {s(x, y)} x y z :=
        filter_congr fun z _ => valid_false_iff hn hAG hxy hadj z
      rw [hset, if_neg hadj, one_mul, mul_div_assoc]
      set T := ((univ.filter fun z : Fin n → Fin N => TV A (G \ A) E {s(x, y)} x y z).card : ℝ) /
        dprod k l 0 (n + 1) with hT
      set q := (1 - (degE E x : ℝ) / k) * (1 - (degE E y : ℝ) / k) with hq
      have hq0 : 0 ≤ q := mul_nonneg (hdE x).1 (hdE y).1
      have hq1 : q ≤ 1 := mul_le_one₀ (hdE x).2 (hdE y).1 (hdE y).2
      have hT0 : 0 ≤ T := div_nonneg (Nat.cast_nonneg _) (dprod_pos hk hl0 _ _).le
      by_cases hgood : GoodA n G A l k η
      · rw [if_pos hgood, add_zero]
        have h1 := trail_count hAr hBr hk hl0 (fun u v h h' => h'.2 h) hn hn4 (E₀ := E) (E₁ := {s(x, y)}) hE
          (by intro e he; rw [mem_singleton.1 he]; exact ⟨hxy, hadj⟩) hxne hadj hgood.2
        have h2 : N * T - q = N * (T - 1 / N * q) := by field_simp
        rw [h2, abs_mul, abs_of_pos hN']
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hN'.le
        rw [htausym, card_singleton, mul_comm ((k : ℝ)⁻¹)]
        have : (E.card : ℝ) ≤ m := by exact_mod_cast hEm
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (mul_nonneg htau0 (by positivity)))
        unfold Kc; push_cast
        have h3 : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by positivity
        nlinarith
      · rw [if_neg hgood]
        have h1 := mul_le_mul_of_nonneg_left (trail_crude hAr hBr hk hl0 hn4 E {s(x, y)} x y) hN'.le
        rw [htausym] at h1
        have h2 : 0 ≤ (N : ℝ) * T := mul_nonneg hN'.le hT0
        have h3 : (N : ℝ) * T ≤ 2 / c₀ := h1.trans htauN
        have h4 : 0 ≤ (N : ℝ) * (η + Kc n m * (tau l k * ((l : ℝ)⁻¹ * (k : ℝ)⁻¹))) := mul_nonneg hN'.le (by linarith)
        rw [abs_le]; constructor <;> linarith

/-- **The recursion step.** -/
theorem master {G : SimpleGraph (Fin N)} (hG : IsRegular G g) (hk : 0 < k) (hkg : k < g) (hl : l = g - k) {c₀ : ℝ}
    (hc : 0 < c₀) (hgN : c₀ * N ≤ g) (hN : 0 < N) (hn : Even n) (hn4 : 4 ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (ρ : SimpleGraph (Fin N) → ℝ) (hρ : ∀ A, 0 ≤ ρ A) {m : ℕ} {E : Finset (Sym2 (Fin N))} (hEm : E.card ≤ m)
    {x y : Fin N} (hxy : G.Adj x y) (hxyE : s(x, y) ∉ E) :
    |(k : ℝ) / l * ((1 - (degE E x : ℝ) / k) * (1 - (degE E y : ℝ) / k)) * (wIn G k ρ E - wIn G k ρ (insert s(x, y) E)) -
        wIn G k ρ (insert s(x, y) E)| ≤
      defect n G k l ρ E x y +
        N * (η + Kc n m * (tau l k * ((l : ℝ)⁻¹ * (k : ℝ)⁻¹))) * (wIn G k ρ (insert s(x, y) E) + k / l * wIn G k ρ E) +
        (2 / c₀ + 1) * (1 + k / l) * wBad n G k l η ρ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hl0 : 0 < l := by omega
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set Dm := dprod l k 0 (n + 1) with hDm
  set Dp := dprod k l 0 (n + 1) with hDp
  have hDm0 : 0 < Dm := dprod_pos hl0 hk _ _
  have hDp0 : 0 < Dp := dprod_pos hk hl0 _ _
  have hratio : Dp / Dm = k / l := by
    obtain ⟨t, ht⟩ := hn
    have ht' : n = 2 * t := by omega
    rw [hDm, hDp, ht', dprod_odd, dprod_odd, mul_comm (k : ℝ) l]
    field_simp
  set q := (1 - (degE E x : ℝ) / k) * (1 - (degE E y : ℝ) / k) with hq
  set e0 := N * (η + Kc n m * (tau l k * ((l : ℝ)⁻¹ * (k : ℝ)⁻¹))) with he0
  have he00 : 0 ≤ e0 := mul_nonneg hN'.le (add_nonneg hη (mul_nonneg (Kc_nonneg _ _) (mul_nonneg tau_nonneg (by positivity))))
  set cb := 2 / c₀ + 1 with hcb
  have hcb0 : 0 ≤ cb := by positivity
  set Vt : SimpleGraph (Fin N) → ℝ := fun A => ((univ.filter fun z : Fin n → Fin N => Valid true G A E x y z).card : ℝ) with hVt
  set Vf : SimpleGraph (Fin N) → ℝ := fun A => ((univ.filter fun z : Fin n → Fin N => Valid false G A E x y z).card : ℝ) with hVf
  set ia : SimpleGraph (Fin N) → ℝ := fun A => if A.Adj x y then 1 else 0 with hia
  set bd : SimpleGraph (Fin N) → ℝ := fun A => if GoodA n G A l k η then 0 else cb with hbd
  have hia0 : ∀ A, 0 ≤ ia A ∧ ia A ≤ 1 := fun A => by simp only [hia]; split_ifs <;> norm_num
  have hbd0 : ∀ A, 0 ≤ bd A := fun A => by simp only [hbd]; split_ifs <;> first | exact hcb0 | exact le_rfl
  have hcounts : ∀ A ∈ fIn G k E, |N * Vt A / Dm - ia A| ≤ (e0 + bd A) * ia A ∧ |N * Vf A / Dp - (1 - ia A) * q| ≤ e0 + bd A := by
    intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.1 hA
    have h3 := valid_counts hG h1 hk hkg hl hc hgN hN hn hn4 hη hEm h2 hxy hxyE
    refine ⟨h3.1, ?_⟩
    have e1 : (1 - ia A) = if A.Adj x y then 0 else 1 := by simp only [hia]; split_ifs <;> norm_num
    rw [e1]; exact h3.2
  -- the exchange
  have hid := switch_identity (n := n) hn G k ρ E hxyE
  have hdef : |∑ A ∈ fIn G k E, ρ A * Vf A - ∑ A ∈ fIn G k E, ρ A * Vt A| ≤ Dm / N * defect n G k l ρ E x y := by
    have h1 : ∑ A ∈ fIn G k E, ρ A * Vt A = ∑ A ∈ fIn G k E, ∑ z ∈ univ.filter (fun z : Fin n → Fin N => Valid true G A E x y z), ρ A := by
      refine sum_congr rfl fun A _ => ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
    simp only [hVf]
    rw [hid, h1, ← sum_sub_distrib]
    unfold defect
    rw [← mul_assoc, ← hDm, show Dm / N * (N / Dm) = 1 by field_simp, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => ?_)
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  -- the weights
  have hWF : wIn G k ρ (insert s(x, y) E) = ∑ A ∈ fIn G k E, ρ A * ia A := by
    unfold wIn fIn
    simp only [hia, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_filter]
    refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
    simp only [mem_insert, forall_eq_or_imp, SimpleGraph.mem_edgeSet]
    exact and_comm
  have hWE : wIn G k ρ E = ∑ A ∈ fIn G k E, ρ A := rfl
  have hWb : ∑ A ∈ fIn G k E, ρ A * bd A ≤ cb * wBad n G k l η ρ := by
    unfold wBad
    rw [mul_sum]
    calc _ ≤ ∑ A ∈ factors G k, ρ A * bd A :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => mul_nonneg (hρ A) (hbd0 A)
      _ = _ := by
          rw [sum_filter]
          refine sum_congr rfl fun A _ => ?_
          simp only [hbd]
          by_cases h : GoodA n G A l k η <;> simp [h, mul_comm]
  -- both sides
  have hR : |N / Dm * ∑ A ∈ fIn G k E, ρ A * Vt A - wIn G k ρ (insert s(x, y) E)| ≤
      e0 * wIn G k ρ (insert s(x, y) E) + cb * wBad n G k l η ρ := by
    rw [hWF, mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ A ∈ fIn G k E, ρ A * ((e0 + bd A) * ia A) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A hA => ?_)
          have : N / Dm * (ρ A * Vt A) - ρ A * ia A = ρ A * (N * Vt A / Dm - ia A) := by ring
          rw [this, abs_mul, abs_of_nonneg (hρ A)]
          exact mul_le_mul_of_nonneg_left (hcounts A hA).1 (hρ A)
      _ ≤ ∑ A ∈ fIn G k E, (e0 * (ρ A * ia A) + ρ A * bd A) := by
          refine sum_le_sum fun A _ => ?_
          have := mul_le_mul_of_nonneg_left (hia0 A).2 (mul_nonneg (hρ A) (hbd0 A))
          nlinarith
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; exact add_le_add le_rfl hWb
  have hL : |N / Dp * ∑ A ∈ fIn G k E, ρ A * Vf A - q * (wIn G k ρ E - wIn G k ρ (insert s(x, y) E))| ≤
      e0 * wIn G k ρ E + cb * wBad n G k l η ρ := by
    rw [hWF, hWE, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ A ∈ fIn G k E, ρ A * (e0 + bd A) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A hA => ?_)
          have : N / Dp * (ρ A * Vf A) - q * (ρ A - ρ A * ia A) = ρ A * (N * Vf A / Dp - (1 - ia A) * q) := by ring
          rw [this, abs_mul, abs_of_nonneg (hρ A)]
          exact mul_le_mul_of_nonneg_left (hcounts A hA).2 (hρ A)
      _ = e0 * ∑ A ∈ fIn G k E, ρ A + ∑ A ∈ fIn G k E, ρ A * bd A := by
          rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun A _ => by ring
      _ ≤ _ := add_le_add le_rfl hWb
  -- conclusion
  set S1 := ∑ A ∈ fIn G k E, ρ A * Vt A with hS1
  set S2 := ∑ A ∈ fIn G k E, ρ A * Vf A with hS2
  have hkl : (0 : ℝ) ≤ k / l := by positivity
  have h1 : |k / l * (N / Dp * S2) - N / Dm * S1| ≤ defect n G k l ρ E x y := by
    have e1 : k / l * (N / Dp * S2) - N / Dm * S1 = N / Dm * (S2 - S1) := by rw [← hratio]; field_simp
    rw [e1, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ N / Dm * (Dm / N * defect n G k l ρ E x y) := mul_le_mul_of_nonneg_left hdef (by positivity)
      _ = _ := by field_simp
  have h2 : |k / l * (N / Dp * S2) - k / l * (q * (wIn G k ρ E - wIn G k ρ (insert s(x, y) E)))| ≤
      k / l * (e0 * wIn G k ρ E + cb * wBad n G k l η ρ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hkl]
    exact mul_le_mul_of_nonneg_left hL hkl
  have e2 : (k : ℝ) / l * q * (wIn G k ρ E - wIn G k ρ (insert s(x, y) E)) = k / l * (q * (wIn G k ρ E - wIn G k ρ (insert s(x, y) E))) := by ring
  rw [e2]
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  obtain ⟨c1, c2⟩ := abs_le.1 hR
  have e3 : k / l * (e0 * wIn G k ρ E + cb * wBad n G k l η ρ) = e0 * (k / l * wIn G k ρ E) + k / l * (cb * wBad n G k l η ρ) := by ring
  have e4 : cb * (1 + (k : ℝ) / l) * wBad n G k l η ρ = cb * wBad n G k l η ρ + k / l * (cb * wBad n G k l η ρ) := by ring
  rw [e3] at b1 b2
  rw [e4, mul_add, abs_le]
  constructor <;> linarith

end

end DenseHost.Switch
