module

public import GrayFine.Room.Graph
public import GrayFine.Cycles.Asymp

/-!
# Lemma 5.1: the horizontal edges at `B`
-/

@[expose] public section

open SimpleGraph Finset Filter
open RuskeySavage (V FinProd)
open RuskeySavage renaming flip → bitFlip
open GrayFine.Cycles (ev_log ev_const ev_large ev_log_large)
open scoped Classical

noncomputable section

namespace GrayFine.Sat

variable {d : ℕ} {B H S : Finset (V d)}

/-- Room implies that every vertex has many neighbors outside `S`. -/
lemma room_nbrs (hd : 0 < d) (hS : HasRoom S) (v : V d) :
    alpha * d ≤ ((univ.filter fun j => bitFlip j v ∉ S).card : ℝ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h := hS v ⟨0, hd⟩
  set F := univ.filter fun j : Fin d => bitFlip j v ∉ S
  have h1 : ((triples (⟨0, hd⟩ : Fin d)).filter fun t => Disjoint (six v ⟨0, hd⟩ t.1 t.2.1 t.2.2) S).card ≤ F.card * d ^ 2 := by
    have h2 : ((triples (⟨0, hd⟩ : Fin d)).filter fun t => Disjoint (six v ⟨0, hd⟩ t.1 t.2.1 t.2.2) S) ⊆
        F ×ˢ (univ : Finset (Fin d × Fin d)) := by
      intro t ht
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
      refine Finset.disjoint_left.mp (mem_filter.mp ht).2 ?_
      simp [six]
    refine (card_le_card h2).trans (le_of_eq ?_)
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, pow_two]
  have h3 : alpha * d ^ 3 ≤ (F.card : ℝ) * d ^ 2 := h.trans (by exact_mod_cast h1)
  have h4 : alpha * d * d ^ 2 ≤ (F.card : ℝ) * d ^ 2 := by linarith [show alpha * (d : ℝ) * d ^ 2 = alpha * d ^ 3 by ring]
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- The number of the allowed directions. -/
lemma allow_card (v : V d) : (d : ℝ) ≤ (allow B S v).card + ((nbrs B v).card + (nbrs S v).card) := by
  have h : (univ : Finset (Fin d)) ⊆ allow B S v ∪ (nbrs B v ∪ nbrs S v) := by
    intro i _
    by_cases h1 : bitFlip i v ∈ B
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
    · by_cases h2 : bitFlip i v ∈ S
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)
  have h1 := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_univ, Fintype.card_fin] at h1
  exact_mod_cast h1

lemma allow_card' (v : V d) : ((univ.filter fun j => bitFlip j v ∉ S).card : ℝ) ≤ (allow B S v).card + (nbrs B v).card := by
  have h : (univ.filter fun j => bitFlip j v ∉ S) ⊆ allow B S v ∪ nbrs B v := by
    intro i hi
    by_cases h1 : bitFlip i v ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1, (mem_filter.mp hi).2⟩)
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

/-- The number of slots. -/
lemma slots_card (hHB : H ⊆ B) : (Fintype.card (Sl B H) : ℝ) = 2 * B.card - H.card := by
  have h1 : Fintype.card (Sl B H) = (univ.filter fun s : V d × Bool => s.1 ∈ B ∧ (s.1 ∈ H → s.2 = false)).card :=
    Fintype.card_subtype _
  have h2 : (univ.filter fun s : V d × Bool => s.1 ∈ B ∧ (s.1 ∈ H → s.2 = false)) = B ×ˢ {false} ∪ (B \ H) ×ˢ {true} := by
    ext ⟨v, b⟩
    cases b <;> simp
  have h3 : Disjoint (B ×ˢ ({false} : Finset Bool)) ((B \ H) ×ˢ {true}) := by
    rw [Finset.disjoint_left]
    rintro ⟨v, b⟩ h h'
    have h4 := (mem_product.mp h).2
    have h5 := (mem_product.mp h').2
    rw [mem_singleton] at h4 h5
    simp only at h4 h5
    rw [h4] at h5
    exact Bool.false_ne_true h5
  have h6 := card_sdiff_add_card_eq_card hHB
  rw [h1, h2, card_union_of_disjoint h3, card_product, card_product, card_singleton, card_singleton, mul_one, mul_one]
  have h7 : ((B \ H).card : ℝ) + H.card = B.card := by exact_mod_cast h6
  push_cast
  linarith

/-- The number of outcomes in an event. -/
lemma card_event {hne : ∀ v, (allow B S v).Nonempty} (A : (slotsP B H S hne).Outcome → Prop) :
    ∃ 𝒪 : Finset (slotsP B H S hne).Outcome, (∀ ω ∈ 𝒪, A ω) ∧
      (𝒪.card : ℝ) = (slotsP B H S hne).prob A * ∏ s : Sl B H, ((allow B S s.v).card : ℝ) := by
  refine ⟨univ.filter A, fun ω h => (mem_filter.mp h).2, ?_⟩
  have h1 : (slotsP B H S hne).prob A = ((univ.filter A).card : ℝ) * ∏ s : Sl B H, ((allow B S s.v).card : ℝ)⁻¹ := by
    unfold FinProd.prob
    rw [← sum_filter]
    refine (sum_congr rfl fun ω _ => ?_).trans ((sum_const _).trans (nsmul_eq_mul _ _))
    rfl
  rw [h1, mul_assoc, ← prod_mul_distrib, prod_eq_one fun s _ => ?_, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (hne s.v).card_pos.ne')

/-- The logarithm of the number of all choices. -/
lemma log_choices {K b : ℝ} (hd : 0 < d) (hK0 : 0 ≤ K) (hK : Wide B S K) (hne : ∀ v, (allow B S v).Nonempty)
    (hHB : H ⊆ B) (hb0 : 0 ≤ b) (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) :
    (2 * B.card - H.card) * Real.log d - 2 * K * b / d * (B.card + S.card) ≤
      Real.log (∏ s : Sl B H, ((allow B S s.v).card : ℝ)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos (v : V d) : (0 : ℝ) < (allow B S v).card := by exact_mod_cast (hne v).card_pos
  rw [Real.log_prod fun s _ => (hpos s.v).ne', ← slots_card hHB]
  have h1 (v : V d) : Real.log d - K / d * ((nbrs B v).card + (nbrs S v).card) ≤ Real.log (allow B S v).card := by
    have h2 : Real.log (d / (allow B S v).card) ≤ d / (allow B S v).card - 1 := Real.log_le_sub_one_of_pos (by have := hpos v; positivity)
    rw [Real.log_div hdr.ne' (hpos v).ne'] at h2
    have h3 : (d : ℝ) / (allow B S v).card - 1 ≤ K / d * ((nbrs B v).card + (nbrs S v).card) := by
      have h4 : (d : ℝ) / (allow B S v).card - 1 = (d - (allow B S v).card) / (allow B S v).card := by
        have := (hpos v).ne'
        field_simp
      rw [h4]
      have h5 : (d : ℝ) - (allow B S v).card ≤ (nbrs B v).card + (nbrs S v).card := by linarith [allow_card (B := B) (S := S) v]
      have h6 : ((allow B S v).card : ℝ)⁻¹ ≤ K / d := by
        rw [inv_eq_one_div, div_le_div_iff₀ (hpos v) hdr, one_mul]
        exact hK v
      have h0 : (0 : ℝ) ≤ (nbrs B v).card + (nbrs S v).card := by positivity
      calc (d - ((allow B S v).card : ℝ)) / (allow B S v).card ≤ ((nbrs B v).card + (nbrs S v).card) / (allow B S v).card :=
            div_le_div_of_nonneg_right h5 (hpos v).le
        _ = ((allow B S v).card : ℝ)⁻¹ * ((nbrs B v).card + (nbrs S v).card) := by rw [div_eq_inv_mul]
        _ ≤ _ := by gcongr
    linarith
  have h2 : ∑ s : Sl B H, (Real.log d - K / d * ((nbrs B s.v).card + (nbrs S s.v).card)) ≤
      ∑ s : Sl B H, Real.log (allow B S s.v).card := sum_le_sum fun s _ => h1 s.v
  refine le_trans ?_ h2
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  refine sub_le_sub_left ?_ _
  rw [← mul_sum]
  have h3 := slots_sum (B := B) (H := H) (fun v => ((nbrs B v).card + (nbrs S v).card : ℝ)) fun v => by positivity
  have h4 : ∑ v ∈ B, ((nbrs B v).card + (nbrs S v).card : ℝ) ≤ b * (B.card + S.card) := by
    rw [sum_add_distrib]
    have h5 : ∑ v ∈ B, ((nbrs B v).card : ℝ) ≤ B.card * b := (sum_le_card_nsmul _ _ b fun v _ => hb v).trans_eq (nsmul_eq_mul _ _)
    have h6 : ∑ v ∈ B, ((nbrs S v).card : ℝ) ≤ S.card * b := by
      have h7 : ∑ v ∈ B, (nbrs S v).card = ∑ v ∈ S, (nbrs B v).card := by
        simp_rw [← Cycles.contacts_eq]
        exact Cycles.contacts_swap B S
      have h8 : ∑ v ∈ B, ((nbrs S v).card : ℝ) = ∑ v ∈ S, ((nbrs B v).card : ℝ) := by exact_mod_cast h7
      rw [h8]
      exact (sum_le_card_nsmul _ _ b fun v _ => hb v).trans_eq (nsmul_eq_mul _ _)
    linarith
  calc K / d * ∑ s : Sl B H, ((nbrs B s.v).card + (nbrs S s.v).card : ℝ) ≤ K / d * (2 * (b * (B.card + S.card))) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **Lemma 5.1.** -/
theorem saturation : Saturation := by
  refine eventually_atTop.mp ?_
  set K : ℝ := 200000 with hKdef
  filter_upwards [eventually_ge_atTop 1, ev_const (a := 101 / 1000) (b := 1) K (by norm_num),
    ev_const (a := -3) (b := -(899 / 1000)) 3 (by norm_num),
    ev_const (a := -(899 / 1000)) (b := 0) (68 * K ^ 2) (by norm_num),
    ev_const (a := -1) (b := 0) (8 * K ^ 2) (by norm_num),
    ev_log 1 (a := 0) (b := 203 / 1000) 18 (by norm_num),
    ev_const (a := 101 / 1000) (b := 203 / 1000) (12 * K) (by norm_num),
    ev_const (a := 202 / 1000) (b := 203 / 1000) (204 * K ^ 2) (by norm_num),
    ev_log 1 (a := 0) (b := 4 / 10) 18 (by norm_num),
    ev_const (a := 101 / 1000) (b := 4 / 10) (24 * K) (by norm_num),
    ev_const (a := 202 / 1000) (b := 4 / 10) (408 * K ^ 2) (by norm_num),
    ev_const (a := -(16 / 10)) (b := -(3 / 2)) 6 (by norm_num),
    ev_const (a := -(1798 / 1000)) (b := -(179 / 100)) (68 * K ^ 2) (by norm_num),
    ev_const (a := -5) (b := -(179 / 100)) 8 (by norm_num),
    ev_const (a := -(899 / 1000)) (b := -(89 / 100)) (2 * K) (by norm_num),
    ev_large 2 (b := 1) (by norm_num)]
    with d hd e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  intro B H S gB gH hS hSB
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrp (a b : ℝ) : (d : ℝ) ^ a * (d : ℝ) ^ b = (d : ℝ) ^ (a + b) := (Real.rpow_add hdr a b).symm
  have hrd (a : ℝ) : (d : ℝ) ^ a / d = (d : ℝ) ^ (a - 1) := by rw [Real.rpow_sub hdr, Real.rpow_one]
  have hK1 : 1 ≤ K := by rw [hKdef]; norm_num
  set b := (d : ℝ) ^ (101 / 1000 : ℝ) with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b := gB.nbr
  have hWide : Wide B S K := by
    intro v
    have h1 := room_nbrs hd hS v
    have h2 := allow_card' (B := B) (S := S) v
    have h3 := hb v
    rw [Real.rpow_one] at e1
    unfold alpha at h1
    rw [hKdef] at e1 ⊢
    linarith
  have hne : ∀ v, (allow B S v).Nonempty := by
    intro v
    rw [← card_pos]
    have h1 := hWide v
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, mul_zero] at h1
    exact absurd h1 (not_le.mpr hdr)
  -- the parameters of the local lemma
  set y := (d : ℝ) ^ (-6 : ℝ) with hydef
  have hy : 0 < y := by positivity
  have hyL : y = Real.exp (-(6 * Real.log d)) := by rw [hydef, Real.rpow_def_of_pos hdr]; congr 1; ring
  have hyd : (d : ℝ) ^ 3 * y = (d : ℝ) ^ (-3 : ℝ) := by
    rw [hydef, ← Real.rpow_natCast, hrp]; norm_num
  set Θ := 17 * K ^ 2 * (d : ℝ) ^ (-(899 / 1000) : ℝ) with hΘ
  have hbd : b / d = (d : ℝ) ^ (-(899 / 1000) : ℝ) := by rw [hbdef, hrd]; norm_num
  have hKsq : 1 ≤ K ^ 2 := one_le_pow₀ hK1
  have p1 : 16 * K ^ 2 * b / d + 3 * d ^ 3 * y ≤ Θ := by
    rw [mul_div_assoc, hbd, mul_assoc 3, hyd, hΘ]
    have : (d : ℝ) ^ (-(899 / 1000) : ℝ) ≤ K ^ 2 * (d : ℝ) ^ (-(899 / 1000) : ℝ) := le_mul_of_one_le_left (by positivity) hKsq
    linarith
  have p2 : Θ ≤ 1 / 4 := by rw [Real.rpow_zero] at e3; rw [hΘ]; linarith
  have p3 : 4 * K ^ 2 / d ≤ 1 / 2 := by
    rw [Real.rpow_zero, Real.rpow_neg_one] at e4
    rw [div_eq_mul_inv]
    linarith
  have hdbΘ : d * b * Θ = 17 * K ^ 2 * (d : ℝ) ^ (202 / 1000 : ℝ) := by
    have h1 : (d : ℝ) * b * (d : ℝ) ^ (-(899 / 1000) : ℝ) = (d : ℝ) ^ (202 / 1000 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (d : ℝ)]
      rw [hbdef, hrp, hrp]
      norm_num
    rw [hΘ, ← h1]
    ring
  rw [Real.rpow_zero, mul_one, pow_one] at e5 e8
  have p4 : Real.exp (-(d : ℝ) ^ (203 / 1000 : ℝ) + 4 * (K * b)) ≤ y * Real.exp (-(2 * (2 * (d * b) * Θ))) := by
    rw [hyL, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : 2 * (2 * (d * b) * Θ) = 4 * (d * b * Θ) := by ring
    rw [this, hdbΘ]
    linarith
  have p5 : Real.exp (-(d : ℝ) ^ (4 / 10 : ℝ) + 8 * (K * b)) ≤ y * Real.exp (-(2 * (4 * (d * b) * Θ))) := by
    rw [hyL, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : 2 * (4 * (d * b) * Θ) = 8 * (d * b * Θ) := by ring
    rw [this, hdbΘ]
    linarith
  have hy2 : y ≤ 1 / 2 := by
    have h1 : y ≤ (d : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    rw [Real.rpow_one] at e15
    rw [Real.rpow_neg_one] at h1
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) e15
    linarith
  have hprob := good_slots (H := H) (hne := hne) hd hWide hK1 hy hy2 hb0 hb p1 p2 p3 p4 p5
  obtain ⟨𝒪, hO1, hO2⟩ := card_event (H := H) (hne := hne)
    (fun ω => ∀ e, ¬ bad ((d : ℝ) ^ (203 / 1000 : ℝ)) ((d : ℝ) ^ (4 / 10 : ℝ)) e ω)
  have hgood : ∀ ω ∈ 𝒪, Good ((d : ℝ) ^ (203 / 1000 : ℝ)) ((d : ℝ) ^ (4 / 10 : ℝ)) ω := fun ω h => good_of (hO1 ω h)
  have hprodpos : (0 : ℝ) < ∏ s : Sl B H, ((allow B S s.v).card : ℝ) :=
    prod_pos fun s _ => by exact_mod_cast (hne s.v).card_pos
  have hOcard : Real.exp (-(2 * (16 * K ^ 2 * b / d * B.card + 2 ^ d * (1 + d) * y))) *
      ∏ s : Sl B H, ((allow B S s.v).card : ℝ) ≤ 𝒪.card := by
    rw [hO2]
    exact mul_le_mul_of_nonneg_right hprob hprodpos.le
  have hOpos : (0 : ℝ) < 𝒪.card := lt_of_lt_of_le (by positivity) hOcard
  have hOne : 𝒪.Nonempty := card_pos.mp (by exact_mod_cast hOpos)
  refine ⟨𝒪.image graphOf, hOne.image _, fun P hP => ?_, ?_⟩
  · obtain ⟨ω, hω, rfl⟩ := mem_image.mp hP
    have hG := hgood ω hω
    refine ⟨good_saturates hG hSB, ⟨other_nbrs hG, fun v i => (third_average hd hG hb v i).trans ?_⟩⟩
    have h1 : b ≤ (d : ℝ) ^ (4 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    have h2 : (d : ℝ) ^ (203 / 1000 : ℝ) ≤ (d : ℝ) ^ (4 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    have h3 : (d : ℝ) ^ (-(16 / 10) : ℝ) = (d : ℝ) ^ (4 / 10 : ℝ) / d ^ 2 := by
      rw [show (-(16 / 10) : ℝ) = 4 / 10 - (2 : ℕ) by norm_num, Real.rpow_sub hdr, Real.rpow_natCast]
    refine le_trans ?_ e11
    rw [h3, mul_div_assoc']
    gcongr
    linarith
  · -- the number of graphs
    have h1 := graphs_card 𝒪 hgood
    have hImpos : (0 : ℝ) < (𝒪.image graphOf).card := by exact_mod_cast (hOne.image _).card_pos
    have h2 : (𝒪.card : ℝ) ≤ (𝒪.image graphOf).card * 2 ^ (B \ H).card := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) (hOcard.trans h2)
    rw [Real.log_mul (Real.exp_pos _).ne' hprodpos.ne', Real.log_exp, Real.log_mul hImpos.ne' (by positivity), Real.log_pow] at h3
    have h4 := log_choices (H := H) hd (by linarith : (0 : ℝ) ≤ K) hWide hne gH.sub hb0 hb
    have h5 : ((B \ H).card : ℝ) = B.card - H.card := by
      rw [card_sdiff_of_subset gH.sub, Nat.cast_sub (card_le_card gH.sub)]
    rw [h5] at h3
    -- the errors
    have hV : (0 : ℝ) < 2 ^ d := by positivity
    have hBc := gB.card
    have q1 : (d : ℝ) ^ (-(899 / 1000) : ℝ) * B.card ≤ 2 ^ d * (d : ℝ) ^ (-(1798 / 1000) : ℝ) := by
      calc (d : ℝ) ^ (-(899 / 1000) : ℝ) * B.card ≤ (d : ℝ) ^ (-(899 / 1000) : ℝ) * (2 ^ d * (d : ℝ) ^ (-(899 / 1000) : ℝ)) := by gcongr
        _ = 2 ^ d * ((d : ℝ) ^ (-(899 / 1000) : ℝ) * (d : ℝ) ^ (-(899 / 1000) : ℝ)) := by ring
        _ = _ := by rw [hrp]; norm_num
    have q2 : 16 * K ^ 2 * b / d * B.card = 16 * K ^ 2 * ((d : ℝ) ^ (-(899 / 1000) : ℝ) * B.card) := by
      rw [mul_div_assoc, hbd]; ring
    have q3 : 2 * K * b / d * (B.card + S.card) = 2 * K * ((d : ℝ) ^ (-(899 / 1000) : ℝ) * B.card) +
        S.card * (2 * K * (d : ℝ) ^ (-(899 / 1000) : ℝ)) := by
      rw [mul_div_assoc, hbd]; ring
    have q4 : 2 ^ d * (1 + d) * y ≤ 2 ^ d * (2 * (d : ℝ) ^ (-5 : ℝ)) := by
      have h6 : d * y = (d : ℝ) ^ (-5 : ℝ) := by
        rw [hydef]
        nth_rw 1 [← Real.rpow_one (d : ℝ)]
        rw [hrp]
        norm_num
      have h7 : (1 + d) * y ≤ 2 * (d * y) := by
        have : 1 * y ≤ d * y := by gcongr
        linarith
      rw [mul_assoc, ← h6]
      gcongr
    have q5 : S.card * (2 * K * (d : ℝ) ^ (-(899 / 1000) : ℝ)) ≤ S.card * (d : ℝ) ^ (-(89 / 100) : ℝ) := by gcongr
    have q6 : 2 * K * ((d : ℝ) ^ (-(899 / 1000) : ℝ) * B.card) ≤ 2 * K ^ 2 * ((d : ℝ) ^ (-(899 / 1000) : ℝ) * B.card) := by
      have : K ≤ K ^ 2 := le_self_pow₀ hK1 (by norm_num)
      gcongr
    have q7 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ 34 * K ^ 2 by positivity)
    have q8 := mul_le_mul_of_nonneg_left e12 hV.le
    have q9 := mul_le_mul_of_nonneg_left e13 hV.le
    rw [q2] at h3
    rw [q3] at h4
    linarith

end GrayFine.Sat
