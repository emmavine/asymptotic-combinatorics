module

public import Intercalates.Process

@[expose] public section

/-!
# First and second moments of a number of motifs (`StepMotif`)
-/

namespace Intercalates.Coloured

open Finset Equiv
open Schedules (Kern)

variable {n : ℕ}

/-- Probability of the family `H` within the first `T` rows. -/
noncomputable def prH (T : ℕ) (H : Finset (Cons n)) : ℝ := (qKern n).pr T (fun h => ∀ c ∈ H, Holds c h)

/-- The constraints which hold together in a Latin rectangle are compatible. -/
theorem compat_of_holds {h : List (Perm (Fin n))} (hh : Rect h) {H : Finset (Cons n)} (len : ∀ c ∈ H, c.1 < h.length)
    (all : ∀ c ∈ H, Holds c h) : Compat H := by
  intro c hc d hd ne
  have a : row h c.1 c.2.1 = c.2.2 := all c hc
  have b : row h d.1 d.2.1 = d.2.2 := all d hd
  refine ⟨fun q => ?_, fun q r => ?_⟩
  · rw [← q] at b
    refine ⟨fun e => ne (Prod.ext q (Prod.ext e ?_)), fun e => ne (Prod.ext q (Prod.ext ?_ e))⟩
    · rw [← a, ← b, e]
    · exact (row h c.1).injective (by rw [a, b, e])
  · refine row_ne hh (len c hc) (len d hd) q c.2.1 ?_
    rw [a]
    rw [← r] at b
    exact b.symm

theorem prH_of_not_compat {T : ℕ} (s : 2 * T ≤ n) {H : Finset (Cons n)} (hT : ∀ c ∈ H, c.1 < T) (bad : ¬Compat H) :
    prH T H = 0 := by
  classical
  unfold prH Kern.pr
  refine (E_congr_rect (T := T) s (g := fun _ => (0 : ℝ)) T [] rect_nil (by simp) fun l hl sl => ?_).trans
    ((qKern n).E_const T (0 : ℝ) _)
  rw [List.nil_append] at sl ⊢
  exact if_neg fun all => bad (compat_of_holds sl (fun c hc => hl ▸ hT c hc) all)

theorem motif_eq {ι : Type*} (I : Finset ι) (H : ι → Finset (Cons n)) (h : List (Perm (Fin n))) :
    (motif I H h : ℝ) = ∑ i ∈ I, if ∀ c ∈ H i, Holds c h then 1 else 0 := by
  unfold motif; rw [sum_boole]

theorem E_motif {ι : Type*} (I : Finset ι) (H : ι → Finset (Cons n)) (T : ℕ) :
    (qKern n).E T (fun h => (motif I H h : ℝ)) [] = ∑ i ∈ I, prH T (H i) := by
  classical
  have : (fun h => (motif I H h : ℝ)) = fun h => ∑ i ∈ I, if ∀ c ∈ H i, Holds c h then (1 : ℝ) else 0 :=
    funext fun h => motif_eq I H h
  rw [this, (qKern n).E_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold prH Kern.pr
  congr 1
  funext h
  split_ifs <;> rfl

/-- What is used about the family. -/
structure Motif {ι : Type*} (T r : ℕ) (I : Finset ι) (H : ι → Finset (Cons n)) : Prop where
  compat : ∀ i ∈ I, Compat (H i)
  card : ∀ i ∈ I, (H i).card = r
  per : ∀ i ∈ I, ∀ k, ((H i).filter fun c => c.1 = k).card ≤ 2
  rounds : ∀ i ∈ I, ∀ c ∈ H i, c.1 < T

/-- Lemma 6 for one `n` and one `T`, with relative error `δ`. -/
def Col (n T : ℕ) (δ : ℝ) : Prop := ∀ H : Finset (Cons n), Compat H → H.card ≤ 12 →
  (∀ i, (H.filter fun c => c.1 = i).card ≤ 4) → (∀ c ∈ H, c.1 < T) → |(n : ℝ) ^ H.card * prH T H - 1| ≤ δ

theorem abs_E_motif_sub_le {ι : Type*} {T r : ℕ} {I : Finset ι} {H : ι → Finset (Cons n)} (n0 : (0 : ℝ) < n) {δ : ℝ}
    (col : Col n T δ) (m : Motif T r I H) (r6 : r ≤ 6) :
    |(qKern n).E T (fun h => (motif I H h : ℝ)) [] - I.card / (n : ℝ) ^ r| ≤ δ * (I.card / (n : ℝ) ^ r) := by
  have pw : (0 : ℝ) < (n : ℝ) ^ r := pow_pos n0 _
  have each : ∀ i ∈ I, |prH T (H i) - 1 / (n : ℝ) ^ r| ≤ δ / (n : ℝ) ^ r := by
    intro i hi
    have a := col (H i) (m.compat i hi) (by rw [m.card i hi]; omega) (fun k => (m.per i hi k).trans (by norm_num))
      (m.rounds i hi)
    rw [m.card i hi] at a
    have e : prH T (H i) - 1 / (n : ℝ) ^ r = ((n : ℝ) ^ r * prH T (H i) - 1) / (n : ℝ) ^ r := by field_simp
    rw [e, abs_div, abs_of_pos pw]
    exact div_le_div_of_nonneg_right a pw.le
  have e : (qKern n).E T (fun h => (motif I H h : ℝ)) [] - I.card / (n : ℝ) ^ r =
      ∑ i ∈ I, (prH T (H i) - 1 / (n : ℝ) ^ r) := by
    rw [E_motif, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one_div]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
  rw [nsmul_eq_mul]; ring

/-- The second moment about the expected value. -/
theorem E_motif_sq_le {ι : Type*} {T r : ℕ} {I : Finset ι} {H : ι → Finset (Cons n)} (s : 2 * T ≤ n)
    (n0 : (0 : ℝ) < n) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (col : Col n T δ) (m : Motif T r I H) (r6 : r ≤ 6) {M : ℝ}
    (M0 : 0 ≤ M)
    (share : ∀ h : List (Perm (Fin n)), h.length = T → Rect h → ∀ i ∈ I, (∀ c ∈ H i, Holds c h) →
      ((I.filter fun i' => (∀ c ∈ H i', Holds c h) ∧ ¬Disjoint (H i) (H i')).card : ℝ) ≤ M) :
    (qKern n).E T (fun h => ((motif I H h : ℝ) - I.card / (n : ℝ) ^ r) ^ 2) [] ≤
      4 * δ * (I.card / (n : ℝ) ^ r) ^ 2 + M * (2 * (I.card / (n : ℝ) ^ r)) := by
  classical
  have pw : (0 : ℝ) < (n : ℝ) ^ r := pow_pos n0 _
  have first := abs_E_motif_sub_le n0 col m r6
  set μ := (I.card : ℝ) / (n : ℝ) ^ r with hμ
  have μ0 : 0 ≤ μ := by positivity
  set Φ : List (Perm (Fin n)) → ℝ := fun h => (motif I H h : ℝ) with hΦ
  set far : List (Perm (Fin n)) → ℝ := fun h => ∑ i ∈ I, ∑ i' ∈ I,
    if Disjoint (H i) (H i') then (if ∀ c ∈ H i ∪ H i', Holds c h then (1 : ℝ) else 0) else 0 with hfar
  have split : (qKern n).E T (fun h => Φ h ^ 2) [] ≤ (qKern n).E T far [] + M * (qKern n).E T Φ [] := by
    rw [← (qKern n).E_mul, ← (qKern n).E_add]
    refine E_mono_rect s fun h hl sh => ?_
    have sq : Φ h ^ 2 = ∑ i ∈ I, ∑ i' ∈ I, (if ∀ c ∈ H i, Holds c h then (1 : ℝ) else 0) *
        (if ∀ c ∈ H i', Holds c h then 1 else 0) := by
      simp only [hΦ, motif_eq]; rw [sq, sum_mul_sum]
    have mΦ : M * Φ h = ∑ i ∈ I, M * (if ∀ c ∈ H i, Holds c h then 1 else 0) := by
      simp only [hΦ, motif_eq]; rw [mul_sum]
    rw [sq, mΦ, hfar, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    by_cases pi : ∀ c ∈ H i, Holds c h
    swap
    · simp only [if_neg pi, zero_mul, sum_const_zero, mul_zero, add_zero]
      exact sum_nonneg fun i' _ => by split_ifs <;> norm_num
    simp only [if_pos pi, one_mul, mul_one]
    have each : ∀ i' ∈ I, (if ∀ c ∈ H i', Holds c h then (1 : ℝ) else 0) ≤
        (if Disjoint (H i) (H i') then (if ∀ c ∈ H i ∪ H i', Holds c h then 1 else 0) else 0) +
        (if (∀ c ∈ H i', Holds c h) ∧ ¬Disjoint (H i) (H i') then 1 else 0) := by
      intro i' _
      by_cases pi' : ∀ c ∈ H i', Holds c h
      · have u : ∀ c ∈ H i ∪ H i', Holds c h := fun c hc => (mem_union.1 hc).elim (pi c) (pi' c)
        by_cases d : Disjoint (H i) (H i')
        · rw [if_pos pi', if_pos d, if_pos u, if_neg fun q => q.2 d, add_zero]
        · rw [if_pos pi', if_neg d, if_pos ⟨pi', d⟩, zero_add]
      · rw [if_neg pi']
        exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, sum_boole]
    exact add_le_add le_rfl (share h hl sh i hi pi)
  have farbound : (qKern n).E T far [] ≤ (1 + δ) * μ ^ 2 := by
    have e : (qKern n).E T far [] = ∑ i ∈ I, ∑ i' ∈ I, if Disjoint (H i) (H i') then prH T (H i ∪ H i') else 0 := by
      rw [hfar, (qKern n).E_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [(qKern n).E_sum]
      refine sum_congr rfl fun i' _ => ?_
      split_ifs with d
      · unfold prH Kern.pr
        congr 1
        funext h
        split_ifs <;> rfl
      · exact (qKern n).E_const T (0 : ℝ) _
    rw [e]
    have each : ∀ i ∈ I, ∀ i' ∈ I, (if Disjoint (H i) (H i') then prH T (H i ∪ H i') else 0) ≤
        (1 + δ) / ((n : ℝ) ^ r) ^ 2 := by
      intro i hi i' hi'
      have z : (0 : ℝ) ≤ (1 + δ) / ((n : ℝ) ^ r) ^ 2 := div_nonneg (by linarith) (by positivity)
      split_ifs with d
      swap
      · exact z
      have rounds : ∀ c ∈ H i ∪ H i', c.1 < T := fun c hc =>
        (mem_union.1 hc).elim (m.rounds i hi c) (m.rounds i' hi' c)
      by_cases co : Compat (H i ∪ H i')
      swap
      · rw [prH_of_not_compat s rounds co]; exact z
      have cu : (H i ∪ H i').card = r + r := by rw [card_union_of_disjoint d, m.card i hi, m.card i' hi']
      have a := (abs_le.1 (col _ co (by omega) (fun k => by
        rw [filter_union]
        refine (card_union_le _ _).trans ?_
        have := m.per i hi k; have := m.per i' hi' k; omega) rounds)).2
      rw [cu, show ((n : ℝ)) ^ (r + r) = ((n : ℝ) ^ r) ^ 2 by ring] at a
      rw [le_div_iff₀ (by positivity), mul_comm]; linarith
    refine (sum_le_card_nsmul _ _ (I.card * ((1 + δ) / ((n : ℝ) ^ r) ^ 2)) fun i hi => ?_).trans (le_of_eq ?_)
    · exact (sum_le_card_nsmul _ _ _ (each i hi)).trans (le_of_eq (by rw [nsmul_eq_mul]))
    · rw [nsmul_eq_mul, hμ]; field_simp
  have e1 : (qKern n).E T (fun h => (Φ h - μ) ^ 2) [] =
      (qKern n).E T (fun h => Φ h ^ 2) [] - 2 * μ * (qKern n).E T Φ [] + μ ^ 2 := by
    have : (fun h => (Φ h - μ) ^ 2) = fun h => (Φ h ^ 2 - 2 * μ * Φ h) + μ ^ 2 := funext fun h => by ring
    rw [this, (qKern n).E_add, (qKern n).E_sub, (qKern n).E_mul, (qKern n).E_const]
  rw [e1]
  have f := abs_le.1 first
  have Eup : (qKern n).E T Φ [] ≤ 2 * μ := by
    have := mul_le_of_le_one_left μ0 δ1
    linarith [f.2]
  have Elo : (1 - δ) * μ ≤ (qKern n).E T Φ [] := by linarith [f.1]
  have a := mul_le_mul_of_nonneg_left Elo (show 0 ≤ 2 * μ by linarith)
  have b := mul_le_mul_of_nonneg_left Eup M0
  have z : 0 ≤ δ * μ ^ 2 := by positivity
  nlinarith

/-- Proof of `StepMotif`. -/
theorem stepMotif : StepMotif := by
  rintro ⟨C, n₀, hC⟩
  set K := max C 0 with hK
  have K0 : 0 ≤ K := le_max_right _ _
  obtain ⟨n₁, h1⟩ := exists_nat_ge (K + 1)
  refine ⟨4 * K, max n₀ n₁, fun n hn T hT ι I H r r6 hI M M0 share => ?_⟩
  have big : K + 1 ≤ n := h1.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have n0 : (0 : ℝ) < n := by linarith
  have col : Col n T (K / n) := fun H' c r12 per lt =>
    (hC n ((le_max_left _ _).trans hn) T hT H' c r12 per lt).trans (div_le_div_of_nonneg_right (le_max_left _ _) n0.le)
  have m : Motif T r I H := ⟨fun i hi => (hI i hi).1, fun i hi => (hI i hi).2.1, fun i hi => (hI i hi).2.2.1,
    fun i hi => (hI i hi).2.2.2⟩
  have δ0 : 0 ≤ K / (n : ℝ) := by positivity
  have e : 4 * K / (n : ℝ) = 4 * (K / n) := by ring
  constructor
  · refine (abs_E_motif_sub_le n0 col m r6).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [e]; linarith
  · rw [e]
    exact E_motif_sq_le (by omega) n0 δ0 (by rw [div_le_one n0]; linarith) col m r6 M0 share

end Intercalates.Coloured
