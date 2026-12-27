module

public import HamBip.Dec.Step

/-!
# All the cells

The cells are shared one after the other. `D` is the set of the cells which are not yet shared, in reverse: it grows from one cell to the
set of all the cells, and every new cell has a free cell in `D`. Only the last cell (the first of `D`) gives a factor `2`.
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open LatinSeq.SmallBlock (cells Tup mem_cells)
open scoped Classical

noncomputable section

variable {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))}

/-- The pair of a cell. -/
def cp (c : Ce (2 * m)) : Finset (Ce (2 * m)) := {c, st c}

theorem cp_eq {c d : Ce (2 * m)} : cp c = cp d ↔ c = d ∨ c = st d := by
  constructor
  · intro h
    have : c ∈ cp d := by rw [← h]; exact mem_insert_self _ _
    rwa [cp, mem_insert, mem_singleton] at this
  · rintro (rfl | rfl)
    · rfl
    · unfold cp; rw [st_st, pair_comm]

/-- The number of the pairs which meet `D`. -/
def ed (D : Finset (Ce (2 * m))) : ℕ := (D.image cp).card

theorem ed_insert {D : Finset (Ce (2 * m))} {β : Ce (2 * m)} (h : β ∉ D) : ed (insert β D) = ed D + if st β ∈ D then 0 else 1 := by
  unfold ed
  rw [image_insert]
  split_ifs with hs
  · rw [insert_eq_of_mem, add_zero]
    exact mem_image.2 ⟨st β, hs, cp_eq.2 (.inr rfl)⟩
  · refine card_insert_of_notMem fun q => ?_
    obtain ⟨d, hd, e⟩ := mem_image.1 q
    rcases cp_eq.1 e with rfl | rfl
    exacts [h hd, hs hd]

theorem ed_univ : ed (univ : Finset (Ce (2 * m))) = 2 * m ^ 2 := by
  have h1 : (univ : Finset (Ce (2 * m))).card = ed (univ : Finset (Ce (2 * m))) * 2 := by
    unfold ed
    exact pairs
  have h2 : (univ : Finset (Ce (2 * m))).card = 2 * m * (2 * m) := by
    rw [card_univ]
    change Fintype.card (Fin (2 * m) × Fin (2 * m)) = _
    rw [Fintype.card_prod, Fintype.card_fin]
  have : 2 * m * (2 * m) = 2 * m ^ 2 * 2 := by ring
  omega
where
  pairs {m : ℕ} : (univ : Finset (Ce (2 * m))).card = ((univ : Finset (Ce (2 * m))).image cp).card * 2 := by
    rw [card_eq_sum_card_image cp, sum_const_nat (m := 2)]
    intro S hS
    obtain ⟨c, _, rfl⟩ := mem_image.1 hS
    have : (univ.filter fun d : Ce (2 * m) => cp d = cp c) = {c, st c} := by
      ext d; rw [mem_filter, cp_eq, mem_insert, mem_singleton]; exact and_iff_right (mem_univ _)
    rw [this, card_pair (st_ne c).symm]

theorem SN_zero {U : Finset (Ce (2 * m))} {β γ : Ce (2 * m)} (hβ : β ∉ U) (hγ : γ ∉ U) (hf : Fr β γ)
    (two : ∃ y₁ y₂, y₁ ≠ y₂ ∧ (y₁ ∈ cells ψ β ∧ y₂ ∈ cells ψ β) ∧ y₁ ∈ cells ψ γ ∧ y₂ ∈ cells ψ γ) : SN π ψ U β = 0 := by
  have h := sum_sign (π := π) hβ hγ hf two
  rw [Fintype.sum_prod_type] at h
  rw [← h]
  unfold SN ind
  refine sum_congr rfl fun τ _ => sum_congr rfl fun τ' _ => ?_
  split_ifs <;> ring

theorem SN_le (U : Finset (Ce (2 * m))) (β : Ce (2 * m)) : SN π ψ U β ≤ NN π ψ U := by
  refine sum_le_sum fun τ _ => sum_le_sum fun τ' _ => ?_
  exact mul_le_of_le_one_right (ind_nonneg _) (by linarith [(sgb_range β τ τ').2])

/-- The scalar form of a step. -/
theorem solve {x x' s t a b f : ℝ} (hx' : 0 ≤ x') (hx : 0 ≤ x) (hs0 : 0 ≤ s) (ht : 1 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) (hb : b ≤ a) (hf : 0 ≤ f)
    (h1 : 1 ≤ s) (h : x ≤ s * x' * t + a * x' + b * x + f) : x ≤ s * t * (1 + 4 * a) * x' + 2 * f := by
  have hbx : b * x ≤ a * x := mul_le_mul_of_nonneg_right hb hx
  have st1 : 1 ≤ s * t := by nlinarith
  have h2 : a * x' ≤ a * (s * t * x') := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx' st1) ha
  set z := s * t * x' with hz
  have z0 : 0 ≤ z := by positivity
  have h3 : x * (1 - a) ≤ (1 + a) * z + f := by nlinarith
  have h4 : (1 + a) * z + f ≤ ((1 + 4 * a) * z + 2 * f) * (1 - a) := by
    have : 0 ≤ a * (2 - 4 * a) * z := by have : 0 ≤ 2 - 4 * a := by linarith
                                         positivity
    nlinarith
  have h5 := le_of_mul_le_mul_right (h3.trans h4) (by linarith)
  calc x ≤ (1 + 4 * a) * z + 2 * f := h5
    _ = _ := by rw [hz]; ring

/-- **All the cells.** -/
theorem chain (hT : TwoCycles) (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} {π ψ : Fin n → Perm (Fin (2 * m))} (ℓ : ℕ)
    (Km θ Δ e : ℝ), 2 ≤ m → 1 ≤ ℓ → 0 < Km → (∀ c, Km ≤ (cells π c).card) →
      (∀ c, 2 * ℓ + 2 ≤ (cells π c).card) → (∀ c, (cells ψ c).card = (cells π c).card) → 0 ≤ θ → θ ≤ 1 / 9 → 0 < Δ → 0 ≤ e →
      (∀ c, Δ + 4 * n / ℓ ≤ ((cells π c).card : ℝ) / 8) →
      (∀ β U, ((univ.filter fun τ : Tup (cells π) (cells ψ) => θ * (cells π β).card + Δ ≤ ((Dr β U τ).card : ℝ)).card : ℝ) ≤
        e * Fintype.card (Tup (cells π) (cells ψ))) →
      (∀ β γ : Ce (2 * m), (ofLex γ).1 ≠ (ofLex β).1 → (ofLex γ).2 ≠ (ofLex β).2 →
        ∃ y₁ y₂, y₁ ≠ y₂ ∧ (y₁ ∈ cells ψ β ∧ y₂ ∈ cells ψ β) ∧ y₁ ∈ cells ψ γ ∧ y₂ ∈ cells ψ γ) →
      C * ((ℓ + (Δ + 4 * n / ℓ) + 1) / Km) ≤ 1 / 4 →
      NN π ψ univ ≤ 2 * (1 + 4 * (C * ((ℓ + (Δ + 4 * n / ℓ) + 1) / Km))) ^ (4 * m ^ 2) * ((1 - θ)⁻¹) ^ (2 * m ^ 2) * NN π ψ ∅ +
        (4 * m ^ 2 : ℕ) * (2 * (1 + 4 * (C * ((ℓ + (Δ + 4 * n / ℓ) + 1) / Km))) ^ (4 * m ^ 2) * ((1 - θ)⁻¹) ^ (4 * m ^ 2)) *
          (2 * (e * (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) ^ 2)) := by
  obtain ⟨C, C0, H⟩ := step hT hE
  refine ⟨C, C0, ?_⟩
  intro n m π ψ ℓ Km θ Δ e hm hℓ hKm hK hKℓ hc hθ0 hθ hΔ he hsmall hX two hCa
  set E : ℝ := Δ + 4 * n / ℓ with hEd
  have E0 : 0 ≤ E := by positivity
  set a : ℝ := C * ((ℓ + E + 1) / Km) with ha
  have a0 : 0 ≤ a := by positivity
  set N : ℝ := (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) with hN
  set f : ℝ := e * N ^ 2 with hf
  have f0 : 0 ≤ f := by positivity
  have t0 : 0 < 1 - θ := by linarith
  set ρ : ℝ := (1 - θ)⁻¹ with hρ
  have ρ1 : 1 ≤ ρ := (one_le_inv₀ t0).2 (by linarith)
  set G : ℝ := 1 + 4 * a with hG
  have G1 : 1 ≤ G := by linarith
  have b1 : C * (ℓ / Km) ≤ a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hKm.le) C0
  have a1 : C * (ℓ / Km + (E + 1) / Km) = a := by rw [ha]; ring
  -- the number of the cells
  have cc : (univ : Finset (Ce (2 * m))).card = 4 * m ^ 2 := by
    rw [card_univ]
    change Fintype.card (Fin (2 * m) × Fin (2 * m)) = _
    rw [Fintype.card_prod, Fintype.card_fin]; ring
  set Kc : ℕ := 4 * m ^ 2 with hKc
  have Kc0 : 0 < Kc := by rw [hKc]; positivity
  -- one step
  have one : ∀ (D : Finset (Ce (2 * m))) (β : Ce (2 * m)), β ∉ D → ∀ s : ℝ, 1 ≤ s → NN π ψ (insert β D)ᶜ + SN π ψ (insert β D)ᶜ β ≤ s * NN π ψ (insert β D)ᶜ →
      NN π ψ Dᶜ ≤ s * ρ ^ (if st β ∈ D then 0 else 1) * G * NN π ψ (insert β D)ᶜ + 2 * f := by
    intro D β hβ s hs hsum
    set U := (insert β D)ᶜ with hU
    have βU : β ∉ U := by rw [hU, mem_compl, not_not]; exact mem_insert_self _ _
    have ins : insert β U = Dᶜ := by
      ext c
      rw [hU, mem_insert, mem_compl, mem_compl, mem_insert, not_or]
      constructor
      · rintro (rfl | ⟨_, h⟩)
        exacts [hβ, h]
      · intro h
        by_cases e : c = β
        exacts [.inl e, .inr ⟨e, h⟩]
    have stU : st β ∈ U ↔ st β ∉ D := by
      rw [hU, mem_compl, mem_insert, not_or]; exact and_iff_right (st_ne β)
    obtain ⟨θ', h1, h2, h3, h4⟩ : ∃ θ' : ℝ, 0 ≤ θ' ∧ θ' ≤ 1 / 9 ∧ (1 - θ')⁻¹ = ρ ^ (if st β ∈ D then 0 else 1) ∧
        ((univ.filter fun τ : Tup (cells π) (cells ψ) => θ' * (cells π β).card + Δ ≤ ((Dr β U τ).card : ℝ)).card : ℝ) ≤ e * N := by
      by_cases hs : st β ∈ D
      · refine ⟨0, le_rfl, by norm_num, by rw [if_pos hs]; norm_num, ?_⟩
        have : ∀ τ : Tup (cells π) (cells ψ), Dr β U τ = ∅ := fun τ => by
          unfold Dr; exact filter_false_of_mem fun x _ q => (stU.1 q.1) hs
        rw [filter_false_of_mem fun τ _ q => ?_, card_empty, Nat.cast_zero]
        · positivity
        · rw [this, card_empty, Nat.cast_zero, zero_mul, zero_add] at q; linarith
      · exact ⟨θ, hθ0, hθ, by rw [if_neg hs, pow_one], hX β U⟩
    have h5 := H (π := π) (ψ := ψ) β U ℓ Km θ' Δ e βU hℓ hKm hK hKℓ hc h1 h2 hΔ.le (hsmall β) h4
    rw [ins, a1, div_eq_mul_inv, h3] at h5
    have r1 : 1 ≤ ρ ^ (if st β ∈ D then 0 else 1) := one_le_pow₀ ρ1
    refine solve (NN_nonneg _) (NN_nonneg _) (by linarith) r1 a0 hCa b1 f0 hs (h5.trans ?_)
    have := mul_le_mul_of_nonneg_right hsum (by linarith : 0 ≤ ρ ^ (if st β ∈ D then 0 else 1))
    linarith
  set A : ℝ := 2 * G ^ Kc * ρ ^ Kc with hA
  have A1 : 1 ≤ A := by
    have x1 := one_le_pow₀ G1 (n := Kc)
    have x2 := one_le_pow₀ ρ1 (n := Kc)
    nlinarith
  -- the induction on the size of `D`
  have key : ∀ j, 1 ≤ j → j ≤ Kc → ∃ D : Finset (Ce (2 * m)), D.card = j ∧
      NN π ψ univ ≤ 2 * G ^ j * ρ ^ ed D * NN π ψ Dᶜ + j * A * (2 * f) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨β, _⟩ : (univ : Finset (Ce (2 * m))).Nonempty := card_pos.1 (by rw [cc]; exact Kc0)
      refine ⟨insert β ∅, by rw [card_insert_of_notMem (notMem_empty β), card_empty], ?_⟩
      have h := one ∅ β (notMem_empty β) 2 (by norm_num) (by linarith [SN_le (π := π) (ψ := ψ) (insert β ∅)ᶜ β])
      rw [compl_empty, if_neg (notMem_empty _)] at h
      rw [ed_insert (notMem_empty β), if_neg (notMem_empty _)]
      have e0 : ed (∅ : Finset (Ce (2 * m))) = 0 := by unfold ed; rw [image_empty, card_empty]
      rw [e0, zero_add, pow_one, pow_one, Nat.cast_one, one_mul]
      have : 2 * f ≤ A * (2 * f) := le_mul_of_one_le_left (by positivity) A1
      rw [pow_one] at h
      linarith [show 2 * ρ * G * NN π ψ (insert β ∅)ᶜ = 2 * G * ρ * NN π ψ (insert β ∅)ᶜ by ring]
    | succ j hj ih =>
      intro hj'
      obtain ⟨D, hD, h⟩ := ih (by omega)
      obtain ⟨β, hβ, γ, hγ, hf⟩ := exists_free hm (D := D) (card_pos.1 (by omega)) fun q => by rw [q, cc] at hD; omega
      refine ⟨insert β D, by rw [card_insert_of_notMem hβ, hD], ?_⟩
      have ne : (ofLex γ).1 ≠ (ofLex β).1 ∧ (ofLex γ).2 ≠ (ofLex β).2 := by
        rcases hf with ⟨p, q⟩ | ⟨p, q⟩
        exacts [⟨by rw [p]; exact sw_ne _, q⟩, ⟨q, by rw [p]; exact sw_ne _⟩]
      have z := SN_zero (π := π) (U := (insert β D)ᶜ) (by rw [mem_compl, not_not]; exact mem_insert_self _ _)
        (by rw [mem_compl, not_not]; exact mem_insert_of_mem hγ) hf (two β γ ne.1 ne.2)
      have h1 := one D β hβ 1 le_rfl (by rw [z]; linarith)
      have w0 : 0 ≤ 2 * G ^ j * ρ ^ ed D := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 w0
      have h3 : 2 * G ^ j * ρ ^ ed D ≤ A := by
        have x1 : G ^ j ≤ G ^ Kc := pow_le_pow_right₀ G1 (by omega)
        have x2 : ρ ^ ed D ≤ ρ ^ Kc := pow_le_pow_right₀ ρ1 (by unfold ed; exact card_image_le.trans (by omega))
        rw [hA]; gcongr
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * f)
      rw [ed_insert hβ, pow_add ρ, pow_succ G]
      push_cast
      calc NN π ψ univ ≤ 2 * G ^ j * ρ ^ ed D * NN π ψ Dᶜ + j * A * (2 * f) := h
        _ ≤ 2 * G ^ j * ρ ^ ed D * (1 * ρ ^ (if st β ∈ D then 0 else 1) * G * NN π ψ (insert β D)ᶜ + 2 * f) + j * A * (2 * f) := by linarith
        _ ≤ 2 * G ^ j * ρ ^ ed D * (1 * ρ ^ (if st β ∈ D then 0 else 1) * G * NN π ψ (insert β D)ᶜ) + A * (2 * f) + j * A * (2 * f) := by linarith
        _ = _ := by ring
  obtain ⟨D, hD, h⟩ := key Kc Kc0 le_rfl
  have : D = univ := by
    refine eq_univ_of_card D ?_
    rw [hD, ← cc, card_univ]
  rw [this, compl_univ, ed_univ] at h
  exact h

end

end HamBip.Dec
