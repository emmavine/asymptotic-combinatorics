module

public import DenseHost.Norm.Tools
public import OneFactorizations.Sequential.Chain

@[expose] public section

/-!
# The process which removes a uniform perfect matching of the current factor of a host

Generic facts on the uniform laws `ν_j` of the `j`-factors of a `g`-regular graph.
-/

namespace DenseHost.Host

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential DenseHost.Exceptional
open scoped Classical Topology

noncomputable section

variable {N g i j : ℕ} {G : SimpleGraph (Fin N)}

/-- `z*_j = E_{ν_j} Z`. -/
def zs (G : SimpleGraph (Fin N)) (j : ℕ) : ℝ := Enu G j fun H => (Z H : ℝ)

/-- `E_{ν_j} |Z/z*_j - 1|`. -/
def er (G : SimpleGraph (Fin N)) (j : ℕ) : ℝ := Enu G j fun H => |(Z H : ℝ) / zs G j - 1|

/-- The uniform law on the `j`-factors. -/
def nu (G : SimpleGraph (Fin N)) (j : ℕ) (H : SimpleGraph (Fin N)) : ℝ :=
  if H ∈ factors G j then ((factors G j).card : ℝ)⁻¹ else 0

lemma nu_nonneg (H : SimpleGraph (Fin N)) : 0 ≤ nu G j H := by
  unfold nu; split <;> positivity

lemma sum_nu_mul (f : SimpleGraph (Fin N) → ℝ) : ∑ H, nu G j H * f H = Enu G j f := by
  unfold nu Enu
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum, inv_mul_eq_div]

lemma er_nonneg : 0 ≤ er G j := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

lemma zs_nonneg : 0 ≤ zs G j := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A small deviation in mean forces `z*_j > 0`. -/
lemma zs_pos (hne : 0 < (factors G j).card) (h : er G j < 1) : 0 < zs G j := by
  refine lt_of_le_of_ne zs_nonneg fun h0 => ?_
  have e : er G j = 1 := by
    have hc : ((factors G j).card : ℝ) ≠ 0 := by positivity
    unfold er Enu
    rw [← h0]
    simp only [div_zero, zero_sub, abs_neg, abs_one, sum_const, nsmul_eq_mul, mul_one]
    exact div_self hc
  linarith

lemma sum_compl (hG : IsRegular G g) (hi : i ≤ g) (f : SimpleGraph (Fin N) → ℝ) :
    ∑ K ∈ factors G i, f (G \ K) = ∑ H ∈ factors G (g - i), f H := by
  have key : ∀ k, k ≤ g → ∀ K ∈ factors G k, G \ K ∈ factors G (g - k) := by
    intro k _ K hK
    have h := mem_factors.1 hK
    exact mem_factors.2 ⟨isRegular_iff.1 (deg_sdiff hG (isRegular_iff.2 h.1) h.2), sdiff_le⟩
  have inv : ∀ k, ∀ K ∈ factors G k, G \ (G \ K) = K := fun k K hK => by
    rw [sdiff_sdiff_right_self, inf_eq_right.2 (mem_factors.1 hK).2]
  refine sum_nbij' (fun K => G \ K) (fun H => G \ H) (fun K hK => key i hi K hK) (fun H hH => ?_)
    (fun K hK => inv _ K hK) (fun H hH => inv _ H hH) (fun _ _ => rfl)
  have h := key (g - i) (Nat.sub_le _ _) H hH
  rwa [show g - (g - i) = i by omega] at h

lemma card_compl (hG : IsRegular G g) (hi : i ≤ g) : (factors G i).card = (factors G (g - i)).card := by
  have h := sum_compl hG hi (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- The image of the size-biased law. -/
lemma T_size (c : ℝ) (K : SimpleGraph (Fin N)) :
    T (fun H => if H ∈ factors G (i + 1) then (Z H : ℝ) * c else 0) K =
      if K ∈ factors G i then (Z (G \ K) : ℝ) * c else 0 := by
  rw [T_eq_sum]
  have hiff : ∀ σ ∈ PM Kᶜ, (K ⊔ Sequential.mg σ ∈ factors G (i + 1) ↔
      K ∈ factors G i ∧ σ ∈ PM (G \ K)) := by
    intro σ hσ
    have hσ' := mem_PM.1 hσ
    constructor
    · intro h
      have h' := mem_factors.1 h
      have h1 := sdiff_regs h'.1 (sup_sdiff_mg hσ).1
      rw [(sup_sdiff_mg hσ).2] at h1
      refine ⟨mem_factors.2 ⟨h1, le_sup_left.trans h'.2⟩, mem_PM.2 ⟨hσ'.1, fun v => ?_⟩⟩
      refine ⟨h'.2 (Or.inr ((Sequential.mg_adj hσ'.1 _ _).2 rfl)), fun hK => ?_⟩
      exact (hσ'.2 v).2 hK
    · rintro ⟨hK, hσG⟩
      have hσG' := mem_PM.1 hσG
      refine mem_factors.2 ⟨?_, sup_le (mem_factors.1 hK).2 fun u v h => ?_⟩
      · rw [mem_regs]
        intro v
        rw [card_nbr_sup hσ rfl, (mem_regs.1 (mem_factors.1 hK).1) v]
      · have h1 := (Sequential.mg_adj hσ'.1 _ _).1 h
        exact h1 ▸ (hσG'.2 u).1
  have hterm : ∀ σ ∈ PM Kᶜ, (if K ⊔ Sequential.mg σ ∈ factors G (i + 1) then
      (Z (K ⊔ Sequential.mg σ) : ℝ) * c else 0) / Z (K ⊔ Sequential.mg σ) =
      if K ∈ factors G i ∧ σ ∈ PM (G \ K) then c else 0 := by
    intro σ hσ
    have hZ : (Z (K ⊔ Sequential.mg σ) : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.2 ⟨σ, (sup_sdiff_mg hσ).1⟩).ne'
    by_cases h : K ⊔ Sequential.mg σ ∈ factors G (i + 1)
    · rw [if_pos h, if_pos ((hiff σ hσ).1 h), mul_div_cancel_left₀ _ hZ]
    · rw [if_neg h, if_neg (fun h' => h ((hiff σ hσ).2 h')), zero_div]
  rw [sum_congr rfl hterm]
  by_cases hK : K ∈ factors G i
  swap
  · rw [if_neg hK]
    exact sum_eq_zero fun σ _ => if_neg fun h => hK h.1
  rw [if_pos hK]
  simp only [hK, true_and]
  have hsub : PM (G \ K) ⊆ PM Kᶜ := by
    intro σ hσ
    have h := mem_PM.1 hσ
    exact mem_PM.2 ⟨h.1, fun v => ⟨(h.2 v).1.ne, (h.2 v).2⟩⟩
  rw [sum_ite_mem, inter_eq_right.2 hsub, sum_const, nsmul_eq_mul, card_PM]

/-- `∑_{K ∈ F_i} Z(G ∖ K) = |F_{i+1}| z*_{i+1}`. -/
lemma sum_Z_compl (i : ℕ) : ∑ K ∈ factors G i, (Z (G \ K) : ℝ) =
    (factors G (i + 1)).card * zs G (i + 1) := by
  have h := sum_T_eq (ρ := fun H => if H ∈ factors G (i + 1) then (Z H : ℝ) * 1 else 0)
    (fun H h => by simp [h])
  rw [sum_congr rfl (fun K (_ : K ∈ univ) => T_size (G := G) (i := i) 1 K)] at h
  simp only [mul_one] at h
  rw [sum_ite_mem, univ_inter] at h
  try rw [sum_ite_mem, univ_inter] at h
  rw [h]
  unfold zs Enu
  rcases Nat.eq_zero_or_pos (factors G (i + 1)).card with h0 | h0
  · rw [card_eq_zero.1 h0]; simp
  rw [mul_div_cancel₀]
  positivity

/-- The image of `ν_{i+1}` is close to `ν_i`. -/
lemma T_nu (hG : IsRegular G g) (hi : i + 1 ≤ g) (h1 : 0 < (factors G (i + 1)).card)
    (h2 : 0 < (factors G (g - i)).card) (hz : 0 < zs G (i + 1)) (hz' : 0 < zs G (g - i)) :
    ∑ K, |T (nu G (i + 1)) K - nu G i K| ≤ er G (i + 1) + er G (g - i) := by
  have hc1 : (0 : ℝ) < (factors G (i + 1)).card := by exact_mod_cast h1
  have hc2 : (0 : ℝ) < (factors G (g - i)).card := by exact_mod_cast h2
  obtain ⟨A, hA⟩ : ∃ A : SimpleGraph (Fin N) → ℝ,
      A = fun H => nu G (i + 1) H * ((Z H : ℝ) / zs G (i + 1)) := ⟨_, rfl⟩
  have hA' : A = fun H => if H ∈ factors G (i + 1) then
      (Z H : ℝ) * (((factors G (i + 1)).card : ℝ) * zs G (i + 1))⁻¹ else 0 := by
    rw [hA]; funext H; unfold nu
    split
    · rw [mul_inv, div_eq_mul_inv]; ring
    · rw [zero_mul]
  have htot : ((factors G (i + 1)).card : ℝ) * zs G (i + 1) = ((factors G (g - i)).card : ℝ) * zs G (g - i) := by
    rw [← sum_Z_compl, sum_compl hG (by omega) fun H => (Z H : ℝ)]
    unfold zs Enu
    rw [mul_div_cancel₀ _ hc2.ne']
  have h3 : ∑ K, |T A K - nu G i K| = er G (g - i) := by
    have hpt : ∀ K, |T A K - nu G i K| = if K ∈ factors G i then
        ((factors G (g - i)).card : ℝ)⁻¹ * |(Z (G \ K) : ℝ) / zs G (g - i) - 1| else 0 := by
      intro K
      rw [hA', T_size]
      unfold nu
      split
      · rw [htot, card_compl hG (show i ≤ g by omega)]
        have hp : (0 : ℝ) < ((factors G (g - i)).card : ℝ)⁻¹ := inv_pos.2 hc2
        rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
        congr 1
        rw [mul_sub, mul_one, mul_inv, div_eq_mul_inv]; ring
      · simp
    simp only [hpt]
    rw [sum_ite_mem, univ_inter, ← mul_sum,
      sum_compl hG (show i ≤ g by omega) fun H => |(Z H : ℝ) / zs G (g - i) - 1|]
    unfold er Enu
    rw [inv_mul_eq_div]
  have h4 : ∑ K, |T (nu G (i + 1)) K - T A K| ≤ er G (i + 1) := by
    obtain ⟨D, hD⟩ : ∃ D : SimpleGraph (Fin N) → ℝ, D = fun H => |nu G (i + 1) H - A H| := ⟨_, rfl⟩
    have hpt : ∀ K, |T (nu G (i + 1)) K - T A K| ≤ T D K := by
      intro K
      rw [abs_sub_le_iff]
      constructor
      · rw [sub_le_iff_le_add', ← T_add]
        refine T_mono (fun H => ?_) K
        have := le_abs_self (nu G (i + 1) H - A H)
        simp only [hD]; linarith
      · rw [sub_le_iff_le_add', ← T_add]
        refine T_mono (fun H => ?_) K
        have := neg_abs_le (nu G (i + 1) H - A H)
        simp only [hD]; linarith
    refine (sum_le_sum fun K _ => hpt K).trans ((sum_T_le fun H => by rw [hD]; exact abs_nonneg _).trans_eq ?_)
    unfold er
    rw [← sum_nu_mul]
    refine sum_congr rfl fun H _ => ?_
    have e : D H = nu G (i + 1) H * |1 - (Z H : ℝ) / zs G (i + 1)| := by
      conv_rhs => arg 1; rw [← abs_of_nonneg (nu_nonneg (G := G) (j := i + 1) H)]
      rw [← abs_mul, mul_sub, mul_one, hD, hA]
    rw [e, abs_sub_comm]
  calc ∑ K, |T (nu G (i + 1)) K - nu G i K|
      ≤ ∑ K, (|T (nu G (i + 1)) K - T A K| + |T A K - nu G i K|) := sum_le_sum fun K _ => abs_sub_le _ _ _
    _ ≤ er G (i + 1) + er G (g - i) := by rw [sum_add_distrib, h3]; linarith

/-- `S_m = ∑_{K ∈ F_m} Col(K)`, peeled once. -/
lemma sum_Col_succ (m : ℕ) : ∑ K ∈ factors G (m + 1), (Col (m + 1) K : ℝ) =
    ∑ K ∈ factors G m, (Col m K : ℝ) * Z (G \ K) := by
  have h := sum_T_mul (fun H => if H ∈ factors G (m + 1) then (Z H : ℝ) * 1 else 0) (fun K => (Col m K : ℝ))
  rw [sum_congr rfl (fun K (_ : K ∈ univ) =>
    congrArg (fun t => t * (Col m K : ℝ)) (T_size (G := G) (i := m) 1 K))] at h
  simp only [mul_one, ite_mul, zero_mul] at h
  rw [sum_ite_mem, univ_inter] at h
  have e : ∑ K ∈ factors G m, (Col m K : ℝ) * Z (G \ K) =
      ∑ K ∈ factors G m, (Z (G \ K) : ℝ) * Col m K := sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, h]
  have e' : ∀ H, (if H ∈ factors G (m + 1) then (Z H : ℝ) else 0) / Z H * ∑ σ ∈ PM H, (Col m (H \ Sequential.mg σ) : ℝ) =
      if H ∈ factors G (m + 1) then (Col (m + 1) H : ℝ) else 0 := by
    intro H
    split
    · rw [Col_succ, Nat.cast_sum]
      rcases Nat.eq_zero_or_pos (Z H) with h0 | h0
      · have : PM H = ∅ := card_eq_zero.1 (by rw [card_PM, h0])
        simp [this]
      · rw [div_self (by exact_mod_cast h0.ne'), one_mul]
    · rw [zero_div, zero_mul]
  simp only [e']
  rw [sum_ite_mem, univ_inter]

end

end DenseHost.Host
