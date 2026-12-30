module

public import SteinerMatchings.Exposure.Prices

@[expose] public section

/-! A deterministic cost for each row in a fixed order. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

variable {β a H : ℝ} {D : Fin n → ℝ} {s : Finset (Fin d)}

def internal (β : ℝ) (P : Fin n → ℝ) (s : Finset (Fin d)) (x : Word d n) :=
  (β⁻¹)^(2 * ties s x) * ∏ y ∈ s.image x, P y

def conditional (β H a : ℝ) (D : Fin n → ℝ) (E : Finset (Fin n))
    (s : Finset (Fin d)) (x : Word d n) :=
  (β⁻¹)^(2 * ties s x) * (∏ y ∈ keep s x, cost β (H^6) D E y) *
    (if s.card = 2 ∧ ties s x ≠ 0 then a^6 else 1) +
    if s.card = 2 then H^6 else 0

theorem conditional_nonneg (h : Charge β (H^6) D) (E : Finset (Fin n))
    (a : ℝ) (s : Finset (Fin d)) (x : Word d n) : 0 ≤ conditional β H a D E s x := by
  have ht := prod_nonneg (s := keep s x) fun y _ => h.pos_cost E y
  have hp := h.pos
  unfold conditional
  split_ifs <;> positivity

variable (S : I → Finset (Fin d)) (v : I → Word d n) (i : I) (σ : Ranking I)

theorem basic_cost (h : Charge β (H^6) D) :
    (β⁻¹)^(earned S v i σ) * isolatedWeight β D (marked S v i) ≤
    (β⁻¹)^(2 * ties (S i) (v i)) *
    ∏ y ∈ keep (S i) (v i), cost β (H^6) D (seen (supports S v) σ i) y := by
  have hh : keep (S i) (v i) ⊆ supports S v i := keep_sub _ _
  have hu : marked S v i ⊆ lone (supports S v) i :=
    inter_subset_right.trans inter_subset_left
  rw [earned,add_assoc,pow_add,mul_assoc]
  refine mul_le_mul_of_nonneg_left (pay h inter_subset_left inter_subset_left
    inter_subset_right ?_) (pow_nonneg (inv_nonneg.mpr h.pos.le) _)
  exact (old_disjoint (supports S v) σ i).mono (inter_subset_inter hh Subset.rfl) hu

theorem row_fixed (h : Charge β (H^6) D) (b : Allow β H a (S i).card) :
    exp (logGain β a S v i σ) * isolatedWeight β D (marked S v i) ≤
    conditional β H a D (seen (supports S v) σ i) (S i) (v i) := by
  let E := seen (supports S v) σ i
  have hc := basic_cost S v i σ h
  have hp := b.apos
  have ht := b.pos
  have hh : a^6 ≤ H^6 := pow_le_pow_left₀ hp.le b.le _
  have hn : 0 ≤ if (S i).card = 2 then H^6 else 0 := by split <;> positivity
  rw [exp_gain S v i b σ,mul_right_comm,conditional]
  by_cases hr : (S i).card = 2 ∧ ties (S i) (v i) ≠ 0
  · rw [if_pos hr,if_pos (show extra S v i σ from ⟨hr.1,.inl hr.2⟩)]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_add_of_nonneg_right hn)
  rw [if_neg hr,mul_one]
  by_cases hx : extra S v i σ
  · obtain ⟨h₂,ho⟩ := hx
    have hz : ties (S i) (v i) = 0 := Classical.byContradiction fun hh => hr ⟨h₂,hh⟩
    have hu := ho.resolve_left (not_not.mpr hz)
    have he : (keep (S i) (v i) ∩ E).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_le_card
        (inter_subset_inter (keep_sub (S i) (v i)) (Subset.refl E))).trans hu.le)
    have hb := extra_cost h E (marked S v i)
    have ha := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) (marked S v i).card)
        (h.weight_nonneg (marked S v i)))
    have hl := enlarge h E (show marked S v i ⊆ keep (S i) (v i) from inter_subset_left)
    unfold E at he
    rw [if_pos (show extra S v i σ from ⟨h₂,ho⟩),earned,hz,he,mul_zero,
      zero_add,zero_add,pow_zero,one_mul,if_pos h₂,mul_comm _ (a^6),add_comm]
    exact (ha.trans hb).trans (add_le_add le_rfl hl)
  rw [if_neg hx,mul_one]
  exact hc.trans (le_add_of_nonneg_right hn)

theorem row_bound (h : Charge β (H^6) D) (b : Allow β H a (S i).card) :
    exp (logGain β a S v i σ) * isolatedWeight β D (unique S v i) ≤
    4^d * conditional β H a D (seen (supports S v) σ i) (S i) (v i) := by
  have hc : (unique S v i).card ≤ d := by
    refine (card_le_card (show unique S v i ⊆ (S i).image (v i) from
      inter_subset_left.trans (lone_subset _ _))).trans (card_image_le.trans ?_)
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have he := omit_weight h hc (show marked S v i ⊆ unique S v i from inter_subset_right)
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (row_fixed S v i σ h b) (by positivity)

end Exposure

end

end SteinerMatchings
