module

public import DesignCount.Rounding
public import DesignCount.Phase

@[expose] public section

/-!
# Stability

If most block sums of an angular function on the `t`-sets are small, the function is close to
a function with zero block sums outside a small set of coordinates (`stability`).
-/

namespace DesignCount

open Finset

noncomputable section

/-- The circle of length `2 π`. -/
abbrev Circ : Type := AddCircle (2 * Real.pi)

instance : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩

/-- A point of the circle is close to a torsion point if its multiple is small. -/
theorem exists_torsion {h : ℕ} (hh : 0 < h) (x : Circ) :
    ∃ m : ℤ, h • ((2 * Real.pi * m / h : ℝ) : Circ) = 0 ∧
      ‖x - ((2 * Real.pi * m / h : ℝ) : Circ)‖ ≤ ‖h • x‖ := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨k, hk, -⟩ := turn_rep (h * y)
  refine ⟨k, ?_, ?_⟩
  · rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, nsmul_eq_mul]
    field_simp
  · have e₁ : h • ((y : ℝ) : Circ) = ((h * y : ℝ) : Circ) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    change ‖((y : ℝ) : Circ) - _‖ ≤ ‖h • ((y : ℝ) : Circ)‖
    rw [e₁, ← AddCircle.coe_sub]
    change turn _ ≤ turn _
    rw [hk]
    refine (turn_le_abs _).trans ?_
    have e₂ : y - 2 * Real.pi * k / h = (h * y - k * (2 * Real.pi)) / h := by field_simp
    rw [e₂, abs_div, abs_of_pos hhR]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hh)

/-- Nonzero torsion points are not small. -/
theorem torsion_large {h : ℕ} (hh : 0 < h) {x : Circ} (hx : h • x = 0) (h₀ : x ≠ 0) :
    1 ≤ h * ‖x‖ := by
  have hf : IsOfFinAddOrder x := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨h, hh, hx⟩
  have h₁ := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf h₀
  have h₂ : addOrderOf x ≤ h := addOrderOf_le_of_nsmul_eq_zero hh hx
  have h₃ : (addOrderOf x : ℝ) * ‖x‖ ≤ h * ‖x‖ := by gcongr
  rw [nsmul_eq_mul] at h₁
  linarith [Real.pi_gt_three]

variable {n t q h : ℕ}

theorem sum_over_blocks (htq : t ≤ q) (f : Finset (Fin n) → ℝ) :
    ∑ B ∈ univ.powersetCard q, ∑ a ∈ B.powersetCard t, f a =
      topIndex t q n * ∑ a ∈ univ.powersetCard t, f a := by
  have h₁ : ∀ B ∈ (univ : Finset (Fin n)).powersetCard q, ∑ a ∈ B.powersetCard t, f a =
      ∑ a ∈ univ.powersetCard t, if a ⊆ B then f a else 0 := fun B _ => by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext a; simp [mem_powersetCard, and_comm]
  rw [sum_congr rfl h₁, sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hat := (mem_powersetCard.mp ha).2
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_between (subset_univ a) (by omega), hat, topIndex,
    card_univ, Fintype.card_fin]

theorem blockSum_sub {G : Type*} [AddCommGroup G] (u w : Finset (Fin n) → G) (B : Finset (Fin n)) :
    blockSum t (fun a => u a - w a) B = blockSum t u B - blockSum t w B := by
  simp only [blockSum, sum_sub_distrib]

theorem sq_norm_sum_le {ι G : Type*} [SeminormedAddCommGroup G] (s : Finset ι) (f : ι → G) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

/-- Repair of a torsion function, for a good labelling of the points. -/
theorem repair_average (htq : t < q) (hn : q + t ≤ n) (u : Finset (Fin n) → Circ) :
    ∃ ζ : Finset (Fin n) → Circ, (∀ B ∈ univ.powersetCard q, blockSum t ζ B = 0) ∧
      (topIndex t q n : ℝ) * ((univ.powersetCard t).filter fun a => ζ a ≠ u a).card ≤
        q.choose t * (q + 2 * t).choose q *
          ((univ.powersetCard q).filter fun B => blockSum t u B ≠ 0).card := by
  classical
  set V := ((univ : Finset (Fin n)).powersetCard q).filter fun B => blockSum t u B ≠ 0
  set U : Finset (Fin n) := univ.filter fun i => i.1 < q + t with hU
  have hUc : U.card = q + t := by
    have : U = (univ : Finset (Fin (q + t))).map (Fin.castLEEmb hn) := by
      ext x
      simp only [hU, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hx => ⟨⟨x.1, hx⟩, by ext; simp⟩, fun ⟨y, hy⟩ => by rw [← hy]; simp⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  have hUo : ∀ x ∈ U, ∀ y ∈ (univ : Finset (Fin n)), y ∉ U → x < y := fun x hx y _ hy => by
    simp only [hU, mem_filter, mem_univ, true_and, not_lt] at hx hy
    exact Fin.lt_def.mpr (by omega)
  choose ζ hζ hζ' using fun σ : Equiv.Perm (Fin n) =>
    exists_repair htq (subset_univ U) hUo hUc.ge fun S => u (move σ S)
  have hsum : ∀ (σ : Equiv.Perm (Fin n)) (w : Finset (Fin n) → Circ) (B : Finset (Fin n)),
      blockSum t (fun S => w (move σ S)) B = blockSum t w (move σ B) := fun σ w B =>
    blockSum_map σ.toEmbedding w B
  let bad : Equiv.Perm (Fin n) → Finset (Finset (Fin n)) := fun σ =>
    (univ.powersetCard t).filter fun a => ζ σ a ≠ u (move σ a)
  let ind : Finset (Fin n) → ℝ := fun B => if B ∈ V then 1 else 0
  have hN : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have hM : (0 : ℝ) < n.choose q := by exact_mod_cast Nat.choose_pos (by omega)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have b₁ : ∀ σ, ((bad σ).card : ℝ) ≤ ∑ a ∈ univ.powersetCard t,
      ∑ B ∈ (U ∪ a).powersetCard q, ind (move σ B) := by
    intro σ
    have : ((bad σ).card : ℝ) = ∑ a ∈ univ.powersetCard t,
        if ζ σ a ≠ u (move σ a) then (1 : ℝ) else 0 := by
      rw [card_filter]; push_cast; rfl
    rw [this]
    refine sum_le_sum fun a ha => ?_
    have hnn : ∀ B ∈ (U ∪ a).powersetCard q, 0 ≤ ind (move σ B) := fun B _ => by
      simp only [ind]; split_ifs <;> norm_num
    split_ifs with hne
    · by_contra hlt
      refine hne (hζ' σ a ha fun B hB => ?_)
      by_contra hB₀
      rw [hsum] at hB₀
      refine hlt (le_trans ?_ (single_le_sum hnn hB))
      have : move σ B ∈ V := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        (card_move _ _).trans (mem_powersetCard.mp hB).2⟩, hB₀⟩
      simp only [ind, if_pos this, le_refl]
    · exact sum_nonneg hnn
  have hind : ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, ind B = V.card := by
    simp only [ind]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext B
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  have b₂ : (n.choose q : ℝ) * ∑ σ, ((bad σ).card : ℝ) ≤
      n.choose t * ((q + 2 * t).choose q * (n.factorial * V.card)) := by
    calc _ ≤ (n.choose q : ℝ) * ∑ σ : Equiv.Perm (Fin n), ∑ a ∈ univ.powersetCard t,
          ∑ B ∈ (U ∪ a).powersetCard q, ind (move σ B) := by
            gcongr with σ; exact b₁ σ
      _ = ∑ a ∈ (univ : Finset (Fin n)).powersetCard t, ∑ B ∈ (U ∪ a).powersetCard q,
            (n.choose q : ℝ) * ∑ σ : Equiv.Perm (Fin n), ind (move σ B) := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm, mul_sum]
      _ = ∑ a ∈ (univ : Finset (Fin n)).powersetCard t, ∑ B ∈ (U ∪ a).powersetCard q,
            ((n.factorial : ℝ) * V.card) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun B hB => ?_
          rw [average (mem_powersetCard.mp hB).2, hind]
      _ ≤ ∑ a ∈ (univ : Finset (Fin n)).powersetCard t,
            (((q + 2 * t).choose q : ℝ) * (n.factorial * V.card)) := by
          refine sum_le_sum fun a ha => ?_
          rw [sum_const, card_powersetCard, nsmul_eq_mul]
          have : (U ∪ a).card ≤ q + 2 * t := by
            have := card_union_le U a
            rw [hUc, (mem_powersetCard.mp ha).2] at this
            omega
          have h₂ : ((U ∪ a).card.choose q : ℝ) ≤ (q + 2 * t).choose q := by
            exact_mod_cast Nat.choose_le_choose q this
          gcongr
      _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨σ, -, hσ⟩ : ∃ σ ∈ (univ : Finset (Equiv.Perm (Fin n))),
      (n.choose q : ℝ) * (bad σ).card ≤ n.choose t * ((q + 2 * t).choose q * V.card) := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [← mul_sum, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact b₂.trans (le_of_eq (by ring))
  refine ⟨fun S => ζ σ (move σ⁻¹ S), fun B hB => ?_, ?_⟩
  · rw [hsum]
    exact hζ σ _ (mem_powersetCard.mpr
      ⟨subset_univ _, (card_move _ _).trans (mem_powersetCard.mp hB).2⟩)
  · have hc : ((univ.powersetCard t).filter fun a => ζ σ (move σ⁻¹ a) ≠ u a).card =
        (bad σ).card := by
      refine card_nbij' (move σ⁻¹) (move σ) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨subset_univ _, (card_move _ _).trans (mem_powersetCard.mp h₁).2⟩, ?_⟩
        rwa [← move_mul, mul_inv_cancel, move_one]
      · intro a ha
        obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨subset_univ _, (card_move _ _).trans (mem_powersetCard.mp h₁).2⟩, ?_⟩
        rwa [← move_mul, inv_mul_cancel, move_one]
      · exact fun a _ => by rw [← move_mul, mul_inv_cancel, move_one]
      · exact fun a _ => by rw [← move_mul, inv_mul_cancel, move_one]
    rw [hc]
    refine le_of_mul_le_mul_left ?_ hN
    rw [← mul_assoc, choose_double htq.le (by omega)]
    calc (n.choose q : ℝ) * q.choose t * (bad σ).card =
          q.choose t * (n.choose q * (bad σ).card) := by ring
      _ ≤ q.choose t * (n.choose t * ((q + 2 * t).choose q * V.card)) := by gcongr
      _ = _ := by ring

/-- **Stability**, for functions with values in the circle. -/
theorem stability (htq : t < q) (hh : 0 < h) (hd : ∀ i ≤ t, (q - i).choose (t - i) ∣ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≥ q + t, ∀ θ : Finset (Fin n) → Circ,
      ∃ ζ : Finset (Fin n) → Circ, (∀ B ∈ univ.powersetCard q, blockSum t ζ B = 0) ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
          topIndex t q n * (r ^ 2 * ((univ.powersetCard t).filter fun a =>
            r < ‖θ a - ζ a‖).card) ≤ K * ∑ B ∈ univ.powersetCard q, ‖blockSum t θ B‖ ^ 2 := by
  classical
  obtain ⟨K, hK, H⟩ := rounding htq hd
  set b : ℝ := (q.choose t : ℝ) with hb
  set b' : ℝ := ((q + 2 * t).choose q : ℝ) with hb'
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hb'0 : 0 ≤ b' := Nat.cast_nonneg _
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  refine ⟨b * b' * (h ^ 2 * (2 + 2 * b * K)) + K, by positivity, fun n hn θ => ?_⟩
  set E := ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, ‖blockSum t θ B‖ ^ 2
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  set d : ℝ := (topIndex t q n : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  choose m hm hm' using fun a => exists_torsion hh (θ a)
  set u : Finset (Fin n) → Circ := fun a => ((2 * Real.pi * m a / h : ℝ) : Circ)
  have r₁ : d * ∑ a ∈ univ.powersetCard t, ‖θ a - u a‖ ^ 2 ≤ K * E := by
    refine le_trans ?_ (H n hn Circ θ)
    gcongr with a
    exact hm' a
  obtain ⟨ζ, hζ, hc⟩ := repair_average htq hn u
  refine ⟨ζ, hζ, fun r hr₀ hr₁ => ?_⟩
  set V := ((univ : Finset (Fin n)).powersetCard q).filter fun B => blockSum t u B ≠ 0
  have r₂ : (V.card : ℝ) ≤ h ^ 2 * (2 + 2 * b * K) * E := by
    have h₁ : ∀ B ∈ V, (1 : ℝ) ≤ h ^ 2 * ‖blockSum t u B‖ ^ 2 := fun B hB => by
      have htor : h • blockSum t u B = 0 := by
        rw [blockSum, smul_sum]; exact sum_eq_zero fun a _ => hm a
      rw [← mul_pow]
      exact one_le_pow₀ (torsion_large hh htor (mem_filter.mp hB).2)
    have h₂ : ∀ B ∈ (univ : Finset (Fin n)).powersetCard q, ‖blockSum t u B‖ ^ 2 ≤
        2 * ‖blockSum t θ B‖ ^ 2 + 2 * (b * ∑ a ∈ B.powersetCard t, ‖θ a - u a‖ ^ 2) := by
      intro B hB
      have e : blockSum t u B = blockSum t θ B - blockSum t (fun a => θ a - u a) B := by
        rw [blockSum_sub, sub_sub_cancel]
      have h₃ := sq_norm_sum_le (B.powersetCard t) fun a => θ a - u a
      rw [card_powersetCard, (mem_powersetCard.mp hB).2, ← hb] at h₃
      have h₄ := norm_sub_le (blockSum t θ B) (blockSum t (fun a => θ a - u a) B)
      rw [← e] at h₄
      have h₅ : ‖blockSum t (fun a => θ a - u a) B‖ ^ 2 ≤
          b * ∑ a ∈ B.powersetCard t, ‖θ a - u a‖ ^ 2 := h₃
      nlinarith [sq_nonneg (‖blockSum t θ B‖ - ‖blockSum t (fun a => θ a - u a) B‖),
        norm_nonneg (blockSum t u B)]
    calc (V.card : ℝ) = ∑ _B ∈ V, (1 : ℝ) := by simp
      _ ≤ ∑ B ∈ V, (h : ℝ) ^ 2 * ‖blockSum t u B‖ ^ 2 := sum_le_sum h₁
      _ ≤ ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, (h : ℝ) ^ 2 * ‖blockSum t u B‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ ∑ B ∈ (univ : Finset (Fin n)).powersetCard q, (h : ℝ) ^ 2 *
          (2 * ‖blockSum t θ B‖ ^ 2 + 2 * (b * ∑ a ∈ B.powersetCard t, ‖θ a - u a‖ ^ 2)) := by
          gcongr with B hB; exact h₂ B hB
      _ = (h : ℝ) ^ 2 * (2 * E + 2 * (b * (d * ∑ a ∈ univ.powersetCard t, ‖θ a - u a‖ ^ 2))) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
            sum_over_blocks htq.le fun a => ‖θ a - u a‖ ^ 2]
      _ ≤ (h : ℝ) ^ 2 * (2 * E + 2 * (b * (K * E))) := by gcongr
      _ = _ := by ring
  set S₁ := ((univ : Finset (Fin n)).powersetCard t).filter fun a => ζ a ≠ u a
  set S₂ := ((univ : Finset (Fin n)).powersetCard t).filter fun a => r < ‖θ a - u a‖
  have hS : (((univ.powersetCard t).filter fun a => r < ‖θ a - ζ a‖).card : ℝ) ≤
      S₁.card + S₂.card := by
    have : ((univ.powersetCard t).filter fun a => r < ‖θ a - ζ a‖) ⊆ S₁ ∪ S₂ := by
      intro a ha
      obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
      by_cases he : ζ a = u a
      · exact mem_union_right _ (mem_filter.mpr ⟨h₁, by rwa [← he]⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨h₁, he⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have r₃ : r ^ 2 * S₂.card ≤ ∑ a ∈ univ.powersetCard t, ‖θ a - u a‖ ^ 2 := by
    calc r ^ 2 * S₂.card = ∑ _a ∈ S₂, r ^ 2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ S₂, ‖θ a - u a‖ ^ 2 := sum_le_sum fun a ha =>
          pow_le_pow_left₀ hr₀ (mem_filter.mp ha).2.le 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr₀ hr₁
  calc d * (r ^ 2 * _) ≤ d * (r ^ 2 * (S₁.card + S₂.card)) := by gcongr
    _ = r ^ 2 * (d * S₁.card) + d * (r ^ 2 * S₂.card) := by ring
    _ ≤ 1 * (d * S₁.card) + d * ∑ a ∈ univ.powersetCard t, ‖θ a - u a‖ ^ 2 := by gcongr
    _ ≤ b * b' * (h ^ 2 * (2 + 2 * b * K) * E) + K * E := by
        rw [one_mul]
        refine add_le_add (hc.trans ?_) r₁
        gcongr
    _ = _ := by ring

end

end DesignCount
