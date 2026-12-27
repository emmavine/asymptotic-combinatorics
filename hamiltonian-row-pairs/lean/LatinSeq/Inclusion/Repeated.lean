module

public import LatinSeq.Moments.Basic

@[expose] public section

/-!
# Centred moments with repeated edges

`mom_all`: the bound of `CentredMoments` for all degrees `1 ≤ j ≤ n`. `Mm.prod_pow`: a product of powers of centred
variables, `s` distinct edges, `u` of them with exponent one, is `O (p^s j^(-⌈u/2⌉))`.
-/

namespace LatinSeq.Moments

open Finset Equiv
open scoped Classical

noncomputable section

variable {n j : ℕ}

/-- The bound of the centred moments of at most `E` edges, with the constant `C`. -/
def Mm (C : ℝ) (E n j : ℕ) : Prop :=
  ∀ H : Finset (Fin n × Fin n), H.card ≤ E →
    |EL n j (aH j H)| ≤ C * (pdens n j ^ H.card * ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2))

lemma cen_top {G : Bip n} (hG : G ∈ regs n n) (e : Fin n × Fin n) : cen n G e = 0 := by
  have h := (mem_regs.1 hG).1 e.1
  have hu : univ.filter (G e.1) = univ := by
    rw [← card_eq_iff_eq_univ, h, Fintype.card_fin]
  have : G e.1 e.2 := (mem_filter.1 (hu ▸ mem_univ e.2)).2
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos e.1).ne'
  rw [cen, if_pos this, pdens, div_self hn, sub_self]

lemma mom_all (cm : CentredMoments) (E : ℕ) :
    ∃ C : ℝ, ∃ A : ℕ, 1 ≤ C ∧ ∀ n j : ℕ, A ≤ n → 1 ≤ j → j ≤ n → Mm C E n j := by
  obtain ⟨C, A, hC, h⟩ := cm E
  refine ⟨max C 1, A, le_max_right _ _, fun n j hn hj1 hj H hH => ?_⟩
  have hp0 := pdens_nonneg (n := n) (j := j)
  have T0 : 0 ≤ pdens n j ^ H.card * ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2) := by positivity
  rcases Nat.lt_or_ge j n with hlt | hge
  · refine (h n j hn hj1 hlt H hH).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) T0
  · obtain rfl : j = n := le_antisymm hj hge
    rcases H.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · have : aH j (∅ : Finset (Fin j × Fin j)) = fun _ => 1 := by ext G; exact aH_empty G
      rw [this, EL_const le_rfl]; simp
    · have : EL j j (aH j H) = 0 := by
        have z : EL j j (aH j H) = EL j j fun _ => 0 := EL_congr fun G hG => prod_eq_zero he (cen_top hG e)
        rw [z, P_zero]
      rw [this, abs_zero]
      exact mul_nonneg (zero_le_one.trans (le_max_right _ _)) T0

/-- `a^m = α a + β` with `|α| ≤ 1`, `|β| ≤ p`, and `β = 0` for `m = 1`. -/
lemma cen_pow (hjn : j ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    ∃ α β : ℝ, |α| ≤ 1 ∧ |β| ≤ pdens n j ∧ (m = 1 → β = 0) ∧
      ∀ (G : Bip n) (e), cen j G e ^ m = α * cen j G e + β := by
  have hp0 := pdens_nonneg (n := n) (j := j)
  have hp1 := pdens_le_one hjn
  set p := pdens n j with hp
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · obtain rfl : m = 1 := by omega
    exact ⟨1, 0, by simp, by simpa using hp0, fun _ => rfl, fun G e => by simp⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have q0 : 0 ≤ 1 - p := by linarith
  have pw : ∀ i, 1 ≤ i → (1 - p) ^ i + p ^ i ≤ 1 := by
    intro i hi
    have a := pow_le_of_le_one q0 (by linarith : 1 - p ≤ 1) (show i ≠ 0 by omega)
    have b := pow_le_of_le_one hp0 hp1 (show i ≠ 0 by omega)
    linarith
  have ab : ∀ i, |(1 - p) ^ i - (-p) ^ i| ≤ (1 - p) ^ i + p ^ i := by
    intro i
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_pow, abs_pow, abs_neg, abs_of_nonneg q0, abs_of_nonneg hp0]
  refine ⟨(1 - p) ^ (k + 2) - (-p) ^ (k + 2),
    p * (1 - p) * ((1 - p) ^ (k + 1) - (-p) ^ (k + 1)),
    (ab _).trans (pw _ (by omega)), ?_, fun h => by omega, fun G e => ?_⟩
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hp0 q0)]
    refine (mul_le_of_le_one_right (mul_nonneg hp0 q0) ((ab _).trans (pw _ (by omega)))).trans ?_
    exact mul_le_of_le_one_right hp0 (by linarith)
  · unfold cen
    rw [← hp]
    split_ifs
    · ring
    · rw [zero_sub]; ring

lemma Mm.prod_pow {C : ℝ} {E : ℕ} (h : Mm C E n j) (hC : 0 ≤ C) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (H : Finset (Fin n × Fin n)) (hH : H.card ≤ E) (μ : Fin n × Fin n → ℕ) (hμ : ∀ e ∈ H, 1 ≤ μ e) :
    |EL n j fun G => ∏ e ∈ H, cen j G e ^ μ e| ≤
      2 ^ H.card * (C * (pdens n j ^ H.card * ((j : ℝ)⁻¹) ^ (((H.filter fun e => μ e = 1).card + 1) / 2))) := by
  have hp0 := pdens_nonneg (n := n) (j := j)
  have hi0 : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have hi1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj1)
  have ex : ∀ e : Fin n × Fin n, ∃ α β : ℝ, e ∈ H → |α| ≤ 1 ∧ |β| ≤ pdens n j ∧ (μ e = 1 → β = 0) ∧
      ∀ (G : Bip n), cen j G e ^ μ e = α * cen j G e + β := by
    intro e
    by_cases he : e ∈ H
    · obtain ⟨α, β, a1, a2, a3, a4⟩ := cen_pow (n := n) hjn (hμ e he)
      exact ⟨α, β, fun _ => ⟨a1, a2, a3, fun G => a4 G e⟩⟩
    · exact ⟨0, 0, fun h => absurd h he⟩
  choose α β hab using ex
  have exp : (fun G : Bip n => ∏ e ∈ H, cen j G e ^ μ e) = fun G =>
      ∑ S ∈ H.powerset, ((∏ e ∈ S, α e) * ∏ e ∈ H \ S, β e) * aH j S G := by
    ext G
    rw [prod_congr rfl fun e he => (hab e he).2.2.2 G, prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, aH]; ring
  rw [exp, P_sum _ _ fun S G => ((∏ e ∈ S, α e) * ∏ e ∈ H \ S, β e) * aH j S G]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
    (C * (pdens n j ^ H.card * ((j : ℝ)⁻¹) ^ (((H.filter fun e => μ e = 1).card + 1) / 2))) fun S hS => ?_).trans_eq
    (by rw [card_powerset, nsmul_eq_mul]; push_cast; rfl))
  have hsub := mem_powerset.1 hS
  rw [P_mul _ _ (aH j S), abs_mul, abs_mul, abs_prod, abs_prod]
  by_cases hS1 : ∃ e ∈ H \ S, μ e = 1
  · obtain ⟨e, he, h1⟩ := hS1
    rw [prod_eq_zero (i := e) (s := H \ S) he (by rw [(hab e (mem_sdiff.1 he).1).2.2.1 h1, abs_zero]), mul_zero,
      zero_mul]
    positivity
  push Not at hS1
  have c1 : ((H.filter fun e => μ e = 1).card + 1) / 2 ≤ (S.card + 1) / 2 := by
    have : (H.filter fun e => μ e = 1).card ≤ S.card := by
      refine card_le_card fun e he => ?_
      obtain ⟨a, b⟩ := mem_filter.1 he
      by_contra hn
      exact hS1 e (mem_sdiff.2 ⟨a, hn⟩) b
    omega
  have a1 : ∏ e ∈ S, |α e| ≤ 1 := prod_le_one₀ (fun _ _ => abs_nonneg _) fun e he => (hab e (hsub he)).1
  have a2 : ∏ e ∈ H \ S, |β e| ≤ pdens n j ^ (H \ S).card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e he => (hab e (mem_sdiff.1 he).1).2.1
  have hc : (H \ S).card + S.card = H.card := by
    rw [card_sdiff_of_subset hsub]; have := card_le_card hsub; omega
  have a3 := h S ((card_le_card hsub).trans hH)
  calc (∏ e ∈ S, |α e|) * (∏ e ∈ H \ S, |β e|) * |EL n j (aH j S)|
      ≤ 1 * pdens n j ^ (H \ S).card * (C * (pdens n j ^ S.card * ((j : ℝ)⁻¹) ^ ((S.card + 1) / 2))) := by
        refine mul_le_mul (mul_le_mul a1 a2 (prod_nonneg fun _ _ => abs_nonneg _) zero_le_one) a3 (abs_nonneg _) ?_
        positivity
    _ = C * (pdens n j ^ H.card * ((j : ℝ)⁻¹) ^ ((S.card + 1) / 2)) := by rw [← hc, pow_add]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)) hC
        exact pow_le_pow_of_le_one hi0 hi1 c1

end

end LatinSeq.Moments
