module

public import HamBip.Dec.Coinc

/-!
# One more shared cell

`step`: with `N U` the number of the pairs `(τ, τ')` with `ZU U τ τ'`,
`N (U ∪ {β}) ≤ (N U + ∑ sign) / (1 - θ) + small · N U + small · N (U ∪ {β}) + e |T|²`.
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open LatinSeq.SmallBlock (cells Tup mem_cells)
open HamiltonDecompositions.Crs (PM)
open scoped Classical

noncomputable section

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))}

/-- The indicator. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_neg {P : Prop} (h : ¬P) : ind P = 0 := if_neg h
theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]
theorem sum_ind {A : Type*} (s : Finset A) (P : A → Prop) : ∑ x ∈ s, ind (P x) = ((s.filter P).card : ℝ) := by
  unfold ind; rw [card_filter]; push_cast; rfl

/-- The number of the pairs with `ZU U`. -/
def NN (π ψ : Fin n → Perm (Fin (2 * m))) (U : Finset (Ce (2 * m))) : ℝ :=
  ∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (ZU U τ τ')

/-- The sum of the signs. -/
def SN (π ψ : Fin n → Perm (Fin (2 * m))) (U : Finset (Ce (2 * m))) (β : Ce (2 * m)) : ℝ :=
  ∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (ZU U τ τ') * sgb β τ τ'

theorem NN_nonneg (U : Finset (Ce (2 * m))) : 0 ≤ NN π ψ U := sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _

theorem sgb_range (β : Ce (2 * m)) (τ τ' : Tup (cells π) (cells ψ)) : 0 ≤ 1 + sgb β τ τ' ∧ 1 + sgb β τ τ' ≤ 2 := by
  unfold sgb
  rcases Int.units_eq_one_or (Perm.sign ((τ β).trans (τ' β).symm : Perm {x // x ∈ cells π β})) with h | h <;> rw [h] <;> norm_num

/-! ## One fibre -/

theorem scalar {κ M s C₁ θ H E : ℝ} (hκ : 0 < κ) (hs0 : 0 ≤ s) (hs : s ≤ 2) (hC : 0 ≤ C₁) (hθ : θ ≤ 1 / 9)
    (hH : 0 ≤ H) (hE : 0 ≤ E) (h1 : κ / 2 ≤ M) (h2 : (1 - θ) * κ ≤ M + H + E) :
    κ / M * (s + C₁ / M) ≤ s / (1 - θ) + (6 + 4 * C₁) * (H + E + 1) / κ := by
  have M0 : 0 < M := by linarith
  have t0 : 0 < 1 - θ := by linarith
  have a1 : κ / M ≤ 1 / (1 - θ) + 3 * (H + E) / κ := by
    have : κ / M - 1 / (1 - θ) = ((1 - θ) * κ - M) / (M * (1 - θ)) := by field_simp
    have h3 : ((1 - θ) * κ - M) / (M * (1 - θ)) ≤ 3 * (H + E) / κ := by
      rw [div_le_div_iff₀ (by positivity) hκ]
      have b1 : (1 - θ) * κ - M ≤ H + E := by linarith
      have b2 : κ ≤ 3 * (M * (1 - θ)) := by nlinarith
      calc ((1 - θ) * κ - M) * κ ≤ (H + E) * κ := mul_le_mul_of_nonneg_right b1 hκ.le
        _ ≤ (H + E) * (3 * (M * (1 - θ))) := mul_le_mul_of_nonneg_left b2 (by linarith)
        _ = _ := by ring
    linarith
  have a2 : κ / M * (C₁ / M) ≤ 4 * C₁ / κ := by
    have : κ / M ≤ 2 := by rw [div_le_iff₀ M0]; linarith
    have h3 : C₁ / M ≤ 2 * C₁ / κ := by rw [div_le_div_iff₀ M0 hκ]; nlinarith
    calc κ / M * (C₁ / M) ≤ 2 * (2 * C₁ / κ) := mul_le_mul this h3 (by positivity) (by norm_num)
      _ = _ := by ring
  have a3 : κ / M * s ≤ s / (1 - θ) + 6 * (H + E) / κ := by
    have h3 := mul_le_mul_of_nonneg_right a1 hs0
    have h4 : 3 * (H + E) / κ * s ≤ 3 * (H + E) / κ * 2 := mul_le_mul_of_nonneg_left hs (by positivity)
    calc κ / M * s ≤ (1 / (1 - θ) + 3 * (H + E) / κ) * s := h3
      _ ≤ 1 / (1 - θ) * s + 3 * (H + E) / κ * 2 := by rw [add_mul]; linarith
      _ = _ := by ring
  have a4 : 0 ≤ 4 * C₁ * (H + E) / κ := by positivity
  have a5 : 0 ≤ 6 / κ := by positivity
  calc κ / M * (s + C₁ / M) = κ / M * s + κ / M * (C₁ / M) := by ring
    _ ≤ s / (1 - θ) + 6 * (H + E) / κ + 4 * C₁ / κ := add_le_add a3 a2
    _ ≤ s / (1 - θ) + 6 * (H + E) / κ + 4 * C₁ / κ + (4 * C₁ * (H + E) / κ + 6 / κ) := by linarith
    _ = _ := by ring

theorem fibre_step (hT : TwoCycles) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))} {β : Ce (2 * m)}
    {U : Finset (Ce (2 * m))} (τ τ' : Tup (cells π) (cells ψ)) {ℓ : ℕ} {θ Δ : ℝ}, β ∉ U → 1 ≤ ℓ → (cells π β).Nonempty → 0 ≤ θ → θ ≤ 1 / 9 →
      0 ≤ Δ → Δ + 4 * n / ℓ ≤ ((cells π β).card : ℝ) / 8 → ((Dr β U τ).card : ℝ) < θ * (cells π β).card + Δ →
      ((Hs β ℓ U τ τ').card : ℝ) ≤ ((cells π β).card : ℝ) / 8 →
      ∑ σ : Forth π ψ β, ∑ σ' : Forth π ψ β, ind (ZU (insert β U) (Function.update τ β σ) (Function.update τ' β σ')) ≤
        ∑ σ : Forth π ψ β, ∑ σ' : Forth π ψ β, ind (ZU U (Function.update τ β σ) (Function.update τ' β σ')) *
          ((1 + sgb β (Function.update τ β σ) (Function.update τ' β σ')) / (1 - θ) +
            C * ((Hs β ℓ U τ τ').card + (Δ + 4 * n / ℓ) + 1) / (cells π β).card) := by
  obtain ⟨C₁, C₁0, H⟩ := hT
  refine ⟨6 + 4 * C₁, by positivity, ?_⟩
  intro n m π ψ β U τ τ' ℓ θ Δ hb hℓ hne hθ0 hθ hΔ hsmall hDr hHs
  have κ1 : 1 ≤ (cells π β).card := card_pos.2 hne
  set κ : ℝ := ((cells π β).card : ℝ) with hκ
  have κ0 : 0 < κ := by rw [hκ]; exact_mod_cast κ1
  rcases pair_fibre hb hne τ τ' with h | ⟨r₁, r₂, p1, p2, h⟩
  · rw [sum_eq_zero fun σ _ => sum_eq_zero fun σ' _ => ind_neg (h σ σ').2]
    refine sum_nonneg fun σ _ => sum_nonneg fun σ' _ => ?_
    rw [ind_neg (h σ σ').1, zero_mul]
  -- the number of the moved points
  have co := coinc (ℓ := ℓ) p1 p2
  have lg := card_Lg β ℓ τ
  have ℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have lg' : ((Lg β ℓ τ).card : ℝ) ≤ 4 * n / ℓ := by rw [le_div_iff₀ ℓ0]; exact_mod_cast lg
  have co' : κ ≤ mov r₁ r₂ + (((Dr β U τ).card : ℝ) + (Hs β ℓ U τ τ').card + (Lg β ℓ τ).card) := by rw [hκ]; exact_mod_cast co
  set M : ℝ := (mov r₁ r₂ : ℝ) with hM
  set Hc : ℝ := ((Hs β ℓ U τ τ').card : ℝ) with hHc
  have Hc0 : 0 ≤ Hc := Nat.cast_nonneg _
  have E0 : 0 ≤ Δ + 4 * n / ℓ := by positivity
  have θκ : θ * κ ≤ 1 / 9 * κ := mul_le_mul_of_nonneg_right hθ κ0.le
  have M1 : κ / 2 ≤ M := by linarith
  have M0 : 0 < M := by linarith
  have M2 : (1 - θ) * κ ≤ M + Hc + (Δ + 4 * n / ℓ) := by linarith
  have rne : r₁ ≠ r₂ := by
    rintro rfl
    have : mov r₁ r₁ = 0 := by
      unfold mov; rw [card_eq_zero, filter_eq_empty_iff]
      intro x _ q; exact q (by simp [dif])
    rw [hM, this, Nat.cast_zero] at M0; exact lt_irrefl _ M0
  have cX : Fintype.card {x // x ∈ cells π β} = (cells π β).card := Fintype.card_coe _
  -- the counts of the bijections
  set F : ℝ := ((Fintype.card {x // x ∈ cells π β}).factorial : ℝ) with hF
  have F0 : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
  have cF : (Fintype.card (Forth π ψ β) : ℝ) = F := by
    rw [hF, Fintype.card_equiv r₁.symm]
  have one : ∀ r : Back π ψ β, ∑ σ : Forth π ψ β, ind (Long (σ.trans r)) = F / κ := by
    intro r
    have h1 := (H _ _ r r (by rw [cX]; exact κ1)).2.1 rfl
    have h2 : Clo r r = univ.filter fun σ : Forth π ψ β => Long (σ.trans r) := by
      unfold Clo; exact filter_congr fun σ _ => and_self_iff
    rw [h2] at h1
    rw [sum_ind, eq_div_iff κ0.ne', hF, ← h1, hκ, Nat.cast_mul, cX, mul_comm]
  have lhs : ∑ σ : Forth π ψ β, ∑ σ' : Forth π ψ β, ind (ZU (insert β U) (Function.update τ β σ) (Function.update τ' β σ')) =
      F * (Clo r₁ r₂).card := by
    have e : ∀ σ : Forth π ψ β, ∑ σ' : Forth π ψ β, ind (ZU (insert β U) (Function.update τ β σ) (Function.update τ' β σ')) =
        F * ind (Long (σ.trans r₁) ∧ Long (σ.trans r₂)) := by
      intro σ
      rw [sum_congr rfl fun σ' _ => ind_congr (h σ σ').2, sum_const, card_univ, nsmul_eq_mul, cF]
    rw [sum_congr rfl fun σ _ => e σ, ← mul_sum, sum_ind]; unfold Clo; congr
  set s : ℝ := 1 + ((Perm.sign (dif r₁ r₂) : ℤ) : ℝ) with hs
  have s0 : 0 ≤ s ∧ s ≤ 2 := by
    rw [hs]; rcases Int.units_eq_one_or (Perm.sign (dif r₁ r₂)) with q | q <;> rw [q] <;> norm_num
  set v : ℝ := s / (1 - θ) + (6 + 4 * C₁) * (Hc + (Δ + 4 * n / ℓ) + 1) / κ with hv
  have sg : ∀ σ σ' : Forth π ψ β, Long (σ.trans r₁) → Long (σ'.trans r₂) →
      1 + sgb β (Function.update τ β σ) (Function.update τ' β σ') = s := by
    intro σ σ' l1 l2
    have hX : Nonempty {x // x ∈ cells π β} := ⟨⟨_, hne.choose_spec⟩⟩
    have a1 := sign_long (σ := (σ.trans r₁ : Perm {x // x ∈ cells π β})) l1
    have a2 := sign_long (σ := (σ'.trans r₂ : Perm {x // x ∈ cells π β})) l2
    have e : (σ.trans r₁ : Perm {x // x ∈ cells π β})⁻¹ * (σ.trans r₁ : Perm {x // x ∈ cells π β}) = 1 := inv_mul_cancel _
    have e1 : dif r₁ r₂ = (σ'.trans r₂ : Perm {x // x ∈ cells π β}) * (σ.trans σ'.symm : Perm {x // x ∈ cells π β}) *
        (σ.trans r₁ : Perm {x // x ∈ cells π β})⁻¹ := by
      refine Equiv.ext fun x => ?_
      change r₂ (r₁.symm x) = r₂ (σ' (σ'.symm (σ (σ.symm (r₁.symm x)))))
      rw [σ'.apply_symm_apply, σ.apply_symm_apply]
    have e2 : Perm.sign (dif r₁ r₂) = Perm.sign (σ.trans σ'.symm : Perm {x // x ∈ cells π β}) := by
      rw [e1, Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, a1, a2, mul_comm, ← mul_assoc]
      have : ∀ z : ℤˣ, z * z = 1 := fun z => Int.units_mul_self z
      rw [this, one_mul]
    rw [hs, e2]; unfold sgb; rw [Function.update_self, Function.update_self]
  have rhs : ∑ σ : Forth π ψ β, ∑ σ' : Forth π ψ β, ind (ZU U (Function.update τ β σ) (Function.update τ' β σ')) *
          ((1 + sgb β (Function.update τ β σ) (Function.update τ' β σ')) / (1 - θ) +
            (6 + 4 * C₁) * (Hc + (Δ + 4 * n / ℓ) + 1) / κ) = F / κ * (F / κ) * v := by
    rw [← one r₁]
    nth_rewrite 2 [one r₁]
    rw [← one r₂, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun σ' _ => ?_
    rw [ind_congr (h σ σ').1]
    by_cases l1 : Long (σ.trans r₁)
    · by_cases l2 : Long (σ'.trans r₂)
      · rw [sg σ σ' l1 l2, ind_pos ⟨l1, l2⟩, ind_pos l1, ind_pos l2]; ring
      · rw [ind_neg fun q => l2 q.2, ind_neg l2]; ring
    · rw [ind_neg fun q => l1 q.1, ind_neg l1]; ring
  rw [lhs, rhs]
  -- the estimate
  have t := (H _ _ r₁ r₂ (by rw [cX]; exact κ1)).2.2 rne
  rw [← hF, cX, ← hκ, ← hM, ← hs] at t
  have t1 : κ * M * (Clo r₁ r₂).card / F ≤ s + C₁ / M := by linarith [(abs_le.1 t).2]
  have t2 : ((Clo r₁ r₂).card : ℝ) ≤ F / (κ * M) * (s + C₁ / M) := by
    rw [div_le_iff₀ F0] at t1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have t3 := scalar κ0 s0.1 s0.2 C₁0 hθ Hc0 E0 M1 M2
  calc F * ((Clo r₁ r₂).card : ℝ) ≤ F * (F / (κ * M) * (s + C₁ / M)) := mul_le_mul_of_nonneg_left t2 F0.le
    _ = F / κ * (F / κ) * (κ / M * (s + C₁ / M)) := by field_simp
    _ ≤ F / κ * (F / κ) * v := mul_le_mul_of_nonneg_left t3 (by positivity)

/-! ## The first moment, summed -/

theorem card_HDs (β : Ce (2 * m)) : (HD π ψ {β}).card ≤ (cells π β).card + (cells ψ β).card := by
  have : HD π ψ {β} ⊆ ((cells π β).image fun u => ((β, .inl u) : HE (2 * m) n)) ∪ (cells ψ β).image fun v => ((β, .inr v) : HE (2 * m) n) := by
    rintro ⟨c, x⟩ hp
    obtain ⟨a, b⟩ := mem_HDs.1 hp
    dsimp only at a b
    subst a
    rcases x with u | v
    · exact mem_union_left _ (mem_image.2 ⟨u, in_inl.1 b, rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨v, in_inr.1 b, rfl⟩)
  exact (card_le_card this).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

theorem moment (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))} (β : Ce (2 * m))
    (V : Finset (Ce (2 * m))) (ℓ : ℕ) (Km : ℝ), 0 < Km → (∀ c, Km ≤ (cells π c).card) → (∀ c, 2 * ℓ + 2 ≤ (cells π c).card) →
      (cells ψ β).card = (cells π β).card →
      ∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (ZU V τ τ') * (Hs β ℓ V τ τ').card ≤
        2 * (cells π β).card * (C * ℓ / Km) * NN π ψ V := by
  obtain ⟨C, C0, H⟩ := hit_moment hE
  refine ⟨C, C0, fun {n m π ψ} β V ℓ Km hKm hK hℓ hc => ?_⟩
  have e1 : ∀ τ τ' : Tup (cells π) (cells ψ), ind (ZU V τ τ') * ((Hs β ℓ V τ τ').card : ℝ) =
      ∑ p ∈ HD π ψ {β}, ind (ZU V τ τ' ∧ Ht β ℓ V τ τ' p) := by
    intro τ τ'
    unfold Hs
    rw [← sum_ind, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases a : ZU V τ τ'
    · rw [ind_pos a, one_mul]; exact ind_congr (by rw [and_iff_right a])
    · rw [ind_neg a, zero_mul, ind_neg fun q => a q.1]
  have e2 : ∀ τ', ∑ p ∈ HD π ψ {β}, ∑ τ : Tup (cells π) (cells ψ), ind (ZU V τ τ' ∧ Ht β ℓ V τ τ' p) ≤
      2 * (cells π β).card * (C * ℓ / Km) * ∑ τ : Tup (cells π) (cells ψ), ind (ZU V τ τ') := by
    intro τ'
    have h1 : ∀ p ∈ HD π ψ {β}, ∑ τ : Tup (cells π) (cells ψ), ind (ZU V τ τ' ∧ Ht β ℓ V τ τ' p) ≤
        C * ℓ / Km * ∑ τ : Tup (cells π) (cells ψ), ind (ZU V τ τ') := by
      intro p hp
      rw [sum_ind, sum_ind]
      convert H n m π ψ β V τ' p ℓ Km hKm hK hℓ hp
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h2 : ((HD π ψ {β}).card : ℝ) ≤ 2 * (cells π β).card := by
      have := card_HDs (π := π) (ψ := ψ) β
      rw [hc] at this
      exact_mod_cast this.trans (by omega)
    have h3 : 0 ≤ C * ℓ / Km * ∑ τ : Tup (cells π) (cells ψ), ind (ZU V τ τ') :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => ind_nonneg _)
    refine (mul_le_mul_of_nonneg_right h2 h3).trans (le_of_eq (by ring))
  unfold NN
  rw [sum_comm, sum_comm (f := fun τ τ' => ind (ZU V τ τ')), mul_sum]
  refine sum_le_sum fun τ' _ => ?_
  rw [sum_congr rfl fun τ _ => e1 τ τ', sum_comm]
  exact e2 τ'

/-! ## One step -/

/-- **One more shared cell.** -/
theorem step (hT : TwoCycles) (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))} (β : Ce (2 * m))
    (U : Finset (Ce (2 * m))) (ℓ : ℕ) (Km θ Δ e : ℝ), β ∉ U → 1 ≤ ℓ → 0 < Km → (∀ c, Km ≤ (cells π c).card) →
      (∀ c, 2 * ℓ + 2 ≤ (cells π c).card) → (∀ c, (cells ψ c).card = (cells π c).card) → 0 ≤ θ → θ ≤ 1 / 9 → 0 ≤ Δ →
      Δ + 4 * n / ℓ ≤ ((cells π β).card : ℝ) / 8 →
      ((univ.filter fun τ : Tup (cells π) (cells ψ) => θ * (cells π β).card + Δ ≤ ((Dr β U τ).card : ℝ)).card : ℝ) ≤
        e * Fintype.card (Tup (cells π) (cells ψ)) →
      NN π ψ (insert β U) ≤ (NN π ψ U + SN π ψ U β) / (1 - θ) + C * (ℓ / Km + (Δ + 4 * n / ℓ + 1) / Km) * NN π ψ U +
        C * (ℓ / Km) * NN π ψ (insert β U) + e * (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) ^ 2 := by
  obtain ⟨C₁, C₁0, H1⟩ := fibre_step hT
  obtain ⟨C₂, C₂0, H2⟩ := moment hE
  refine ⟨16 * C₂ + 2 * C₁ * C₂ + C₁, by positivity, ?_⟩
  intro n m π ψ β U ℓ Km θ Δ e hb hℓ hKm hK hKℓ hc hθ0 hθ hΔ hsmall hX
  have κ1 : 1 ≤ (cells π β).card := by have := hKℓ β; omega
  have hne : (cells π β).Nonempty := card_pos.1 κ1
  set κ : ℝ := ((cells π β).card : ℝ) with hκ
  have κ0 : 0 < κ := by rw [hκ]; exact_mod_cast κ1
  set E : ℝ := Δ + 4 * n / ℓ with hEd
  have E0 : 0 ≤ E := by positivity
  set N : ℝ := (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) with hN
  have δ0 : 0 ≤ C₂ * ℓ / Km := by positivity
  have t0 : 0 < 1 - θ := by linarith
  let g₁ : Tup (cells π) (cells ψ) → Prop := fun τ => θ * κ + Δ ≤ ((Dr β U τ).card : ℝ)
  let V : Tup (cells π) (cells ψ) → Tup (cells π) (cells ψ) → ℝ := fun τ τ' =>
    (1 + sgb β τ τ') / (1 - θ) + C₁ * ((Hs β ℓ U τ τ').card + E + 1) / κ
  have V0 : ∀ τ τ', 0 ≤ V τ τ' := fun τ τ' =>
    add_nonneg (div_nonneg (sgb_range β τ τ').1 t0.le) (by positivity)
  let G : Tup (cells π) (cells ψ) → Tup (cells π) (cells ψ) → Prop := fun τ τ' => ¬g₁ τ ∧ ((Hs β ℓ U τ τ').card : ℝ) ≤ κ / 8
  -- the three parts
  have split : ∀ τ τ', ind (ZU (insert β U) τ τ') ≤ 8 / κ * (ind (ZU (insert β U) τ τ') * (Hs β ℓ (insert β U) τ τ').card) + ind (g₁ τ) +
      ind (G τ τ') * ind (ZU (insert β U) τ τ') := by
    intro τ τ'
    rw [Ht_ins]
    have a0 := ind_nonneg (ZU (insert β U) τ τ')
    have a1 := ind_le_one (ZU (insert β U) τ τ')
    have a2 := ind_nonneg (g₁ τ)
    have a3 : (0 : ℝ) ≤ (Hs β ℓ U τ τ').card := Nat.cast_nonneg _
    have a4 : 0 ≤ 8 / κ * (ind (ZU (insert β U) τ τ') * (Hs β ℓ U τ τ').card) := by positivity
    by_cases b1 : g₁ τ
    · rw [ind_pos b1]
      have := mul_nonneg (ind_nonneg (G τ τ')) a0
      linarith
    · by_cases b2 : ((Hs β ℓ U τ τ').card : ℝ) ≤ κ / 8
      · rw [ind_pos (show G τ τ' from ⟨b1, b2⟩), one_mul]; linarith
      · push Not at b2
        have b3 : 1 ≤ 8 / κ * ((Hs β ℓ U τ τ').card : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ κ0]; linarith
        have b4 := mul_le_mul_of_nonneg_left b3 a0
        have := mul_nonneg (ind_nonneg (G τ τ')) a0
        have b5 : ind (ZU (insert β U) τ τ') * (8 / κ * ((Hs β ℓ U τ τ').card : ℝ)) =
          8 / κ * (ind (ZU (insert β U) τ τ') * (Hs β ℓ U τ τ').card) := by ring
        linarith
  -- the third part
  have third : ∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (G τ τ') * ind (ZU (insert β U) τ τ') ≤ ∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (ZU U τ τ') * V τ τ' := by
    refine (sum_le_of_fibre (fun τ τ' => ind (G τ τ') * ind (ZU (insert β U) τ τ')) (fun τ τ' => ind (G τ τ') * (ind (ZU U τ τ') * V τ τ')) β
      fun τ τ' => ?_).trans (sum_le_sum fun τ _ => sum_le_sum fun τ' _ => ?_)
    · have inv : ∀ σ σ' : Forth π ψ β, G (Function.update τ β σ) (Function.update τ' β σ') ↔ G τ τ' := by
        intro σ σ'
        change (¬(θ * κ + Δ ≤ ((Dr β U (Function.update τ β σ)).card : ℝ)) ∧ _) ↔ _
        rw [Dr_upd, Ht_upd]
      simp only [ind_congr (inv _ _), ← mul_sum]
      by_cases hG : G τ τ'
      · refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
        refine (H1 τ τ' hb hℓ hne hθ0 hθ hΔ hsmall (not_le.1 hG.1) hG.2).trans (le_of_eq ?_)
        refine sum_congr rfl fun σ _ => sum_congr rfl fun σ' _ => ?_
        change _ = ind _ * ((1 + sgb β _ _) / (1 - θ) + C₁ * (((Hs β ℓ U (Function.update τ β σ) (Function.update τ' β σ')).card : ℝ) + E + 1) / κ)
        rw [Ht_upd]
      · rw [ind_neg hG, zero_mul, zero_mul]
    · exact mul_le_of_le_one_left (mul_nonneg (ind_nonneg _) (V0 _ _)) (ind_le_one _)
  have third' : ∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (ZU U τ τ') * V τ τ' = (NN π ψ U + SN π ψ U β) / (1 - θ) +
      C₁ / κ * (∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (ZU U τ τ') * (Hs β ℓ U τ τ').card) + C₁ * (E + 1) / κ * NN π ψ U := by
    unfold NN SN
    rw [← sum_add_distrib, sum_div, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun τ _ => ?_
    rw [← sum_add_distrib, sum_div, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun τ' _ => ?_
    change ind (ZU U τ τ') * ((1 + sgb β τ τ') / (1 - θ) + C₁ * (((Hs β ℓ U τ τ').card : ℝ) + E + 1) / κ) = _
    ring
  have mU := H2 (π := π) (ψ := ψ) β U ℓ Km hKm hK hKℓ (hc β)
  have mI := H2 (π := π) (ψ := ψ) β (insert β U) ℓ Km hKm hK hKℓ (hc β)
  rw [← hκ] at mU mI
  have second : ∑ τ : Tup (cells π) (cells ψ), ∑ _τ' : Tup (cells π) (cells ψ), ind (g₁ τ) ≤ e * N ^ 2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, sum_ind]
    have := mul_le_mul_of_nonneg_left hX (show 0 ≤ N from Nat.cast_nonneg _)
    refine this.trans (le_of_eq (by ring))
  have tot : NN π ψ (insert β U) ≤ 8 / κ * (∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (ZU (insert β U) τ τ') * (Hs β ℓ (insert β U) τ τ').card) +
      ∑ τ : Tup (cells π) (cells ψ), ∑ _τ' : Tup (cells π) (cells ψ), ind (g₁ τ) + ∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (G τ τ') * ind (ZU (insert β U) τ τ') := by
    unfold NN
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun τ _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun τ' _ => split τ τ'
  have NI := NN_nonneg (π := π) (ψ := ψ) (insert β U)
  have NU := NN_nonneg (π := π) (ψ := ψ) U
  have f1 : 8 / κ * (∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (ZU (insert β U) τ τ') * ((Hs β ℓ (insert β U) τ τ').card : ℝ)) ≤
      16 * C₂ * (ℓ / Km) * NN π ψ (insert β U) := by
    refine (mul_le_mul_of_nonneg_left mI (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have f2 : C₁ / κ * (∑ τ : Tup (cells π) (cells ψ), ∑ τ' : Tup (cells π) (cells ψ), ind (ZU U τ τ') * ((Hs β ℓ U τ τ').card : ℝ)) ≤ 2 * C₁ * C₂ * (ℓ / Km) * NN π ψ U := by
    refine (mul_le_mul_of_nonneg_left mU (by positivity)).trans (le_of_eq ?_)
    field_simp
  have f3 : C₁ * (E + 1) / κ * NN π ψ U ≤ C₁ * ((E + 1) / Km) * NN π ψ U := by
    refine mul_le_mul_of_nonneg_right ?_ NU
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) hKm (hK β)) C₁0
  have ℓK : 0 ≤ (ℓ : ℝ) / Km := by positivity
  have EK : 0 ≤ (E + 1) / Km := by positivity
  have x1 : 0 ≤ (2 * C₁ * C₂ + C₁) * ((ℓ / Km) * NN π ψ (insert β U)) := by positivity
  have x2 : 0 ≤ (16 * C₂ + C₁) * ((ℓ / Km) * NN π ψ U) := by positivity
  have x3 : 0 ≤ (16 * C₂ + 2 * C₁ * C₂) * ((E + 1) / Km * NN π ψ U) := by positivity
  rw [third'] at third
  calc NN π ψ (insert β U) ≤ 16 * C₂ * (ℓ / Km) * NN π ψ (insert β U) + e * N ^ 2 + ((NN π ψ U + SN π ψ U β) / (1 - θ) +
        2 * C₁ * C₂ * (ℓ / Km) * NN π ψ U + C₁ * ((E + 1) / Km) * NN π ψ U) := by linarith
    _ ≤ 16 * C₂ * (ℓ / Km) * NN π ψ (insert β U) + e * N ^ 2 + ((NN π ψ U + SN π ψ U β) / (1 - θ) +
        2 * C₁ * C₂ * (ℓ / Km) * NN π ψ U + C₁ * ((E + 1) / Km) * NN π ψ U) + ((2 * C₁ * C₂ + C₁) * ((ℓ / Km) * NN π ψ (insert β U)) +
          (16 * C₂ + C₁) * ((ℓ / Km) * NN π ψ U) + (16 * C₂ + 2 * C₁ * C₂) * ((E + 1) / Km * NN π ψ U)) := by linarith
    _ = _ := by ring

end

end HamBip.Dec
