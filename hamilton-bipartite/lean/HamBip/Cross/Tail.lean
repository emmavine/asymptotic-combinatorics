module

public import HamBip.Dec.Direct

/-!
# Two tails for a uniform bijection

`low_tail`: the number of the points of `A` with an image in `B` is rarely below its mean. `match_tail`: a uniform bijection agrees with a
given map at `h` points or more with probability at most `3 / 2^h`.
-/

@[expose] public section

namespace HamBip.Cross

open Finset Equiv
open HamBip.Dec
open scoped Classical

noncomputable section

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem low_tail (hY : 0 < Fintype.card Y) (A : Finset X) (B : Finset Y) {L Δ N : ℝ} (hN : 0 < N) (hA : (A.card : ℝ) ≤ N) (hL : 0 ≤ L)
    (hμ : (L + Δ) * Fintype.card Y ≤ (A.card : ℝ) * B.card) (hΔ : 0 ≤ Δ) :
    ((univ.filter fun σ : X ≃ Y => ((A.filter fun x => σ x ∈ B).card : ℝ) < L).card : ℝ) ≤
      Real.exp (-(Δ ^ 2 / (4 * N))) * Fintype.card (X ≃ Y) := by
  have k0 : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = (A.card : ℝ) * B.card / Fintype.card Y := ⟨_, rfl⟩
  have m1 : L + Δ ≤ μ := by rw [hμd, le_div_iff₀ k0]; exact hμ
  have m2 : μ ≤ A.card := by
    rw [hμd, div_le_iff₀ k0]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ B) (Nat.cast_nonneg _)
  have cB : ((Bᶜ : Finset Y).card : ℝ) = Fintype.card Y - B.card := by rw [card_compl, Nat.cast_sub (card_le_univ B)]
  have t := tail (X := X) (Bᶜ : Finset Y) hY A (μ := A.card - μ) (Δ := Δ) hN (by
    rw [cB, hμd]; field_simp; exact le_rfl) (by linarith) hΔ (by linarith)
  refine le_trans ?_ t
  exact_mod_cast card_le_card fun σ hσ => by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h := (mem_filter.1 hσ).2
    have c := card_filter_add_card_filter_not (s := A) (fun x => σ x ∈ B)
    have e : (A.filter fun x => σ x ∈ (Bᶜ : Finset Y)).card = (A.filter fun x => ¬σ x ∈ B).card := by
      congr 1; exact filter_congr fun x _ => mem_compl
    rw [e]
    have c' : ((A.filter fun x => σ x ∈ B).card : ℝ) + (A.filter fun x => ¬σ x ∈ B).card = A.card := by exact_mod_cast c
    linarith

/-- The bijections which agree with `f` on `T`. -/
def pin (f : X → Y) (T : Finset X) : Finset (X ≃ Y) := univ.filter fun σ => ∀ x ∈ T, σ x = f x

theorem pin_insert (f : X → Y) {T : Finset X} {x : X} (hx : x ∉ T) :
    (pin f (insert x T)).card * (Fintype.card Y - T.card) ≤ (pin f T).card := by
  have c : Fintype.card Y - T.card ≤ ((T.image f)ᶜ : Finset Y).card := by
    rw [card_compl]; exact Nat.sub_le_sub_left card_image_le _
  refine (Nat.mul_le_mul_left _ c).trans ?_
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => q.1.trans (swap (f x) q.2)) (fun q hq => ?_) ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hq)
    have h1 := (mem_filter.1 h1).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun t ht => ?_⟩)
    change swap (f x) q.2 (q.1 t) = f t
    have e := h1 t (mem_insert_of_mem ht)
    rw [swap_apply_of_ne_of_ne, e]
    · rw [← h1 x (mem_insert_self _ _)]
      exact fun q' => hx (q.1.injective q' ▸ ht)
    · rw [e]; exact fun q' => mem_compl.1 h2 (q' ▸ mem_image_of_mem f ht)
  · rintro ⟨σ, b⟩ hσ ⟨σ', b'⟩ hσ' e
    have h1 := (mem_filter.1 (mem_product.1 (mem_coe.1 hσ)).1).2 x (mem_insert_self _ _)
    have h1' := (mem_filter.1 (mem_product.1 (mem_coe.1 hσ')).1).2 x (mem_insert_self _ _)
    dsimp only at h1 h1' e
    have e3 : b = b' := by
      have := Equiv.congr_fun e x
      change swap (f x) b (σ x) = swap (f x) b' (σ' x) at this
      rwa [h1, h1', swap_apply_left, swap_apply_left] at this
    subst e3
    refine Prod.ext (Equiv.ext fun t => ?_) rfl
    exact (swap (f x) b).injective (Equiv.congr_fun e t)

theorem pin_le (hXY : Fintype.card X = Fintype.card Y) (f : X → Y) (T : Finset X) : (pin f T).card ≤ (Fintype.card X - T.card).factorial := by
  induction T using Finset.induction_on with
  | empty =>
    rw [card_empty, Nat.sub_zero, ← Fintype.card_equiv (Fintype.equivOfCardEq hXY)]
    exact card_le_univ _
  | insert x T hx ih =>
    have h := pin_insert f hx
    have c : T.card + 1 ≤ Fintype.card X := by rw [← card_insert_of_notMem hx]; exact card_le_univ _
    rw [card_insert_of_notMem hx, ← hXY] at *
    obtain ⟨j, hj⟩ : ∃ j, Fintype.card X - T.card = j + 1 := ⟨Fintype.card X - T.card - 1, by omega⟩
    have hj' : Fintype.card X - (T.card + 1) = j := by omega
    rw [hj, Nat.factorial_succ] at ih
    rw [hj] at h
    rw [hj']
    refine Nat.le_of_mul_le_mul_right (c := j + 1) ?_ (Nat.succ_pos j)
    rw [mul_comm j.factorial]; exact h.trans ih

theorem match_tail (f : X → Y) (h : ℕ) :
    ((univ.filter fun σ : X ≃ Y => h ≤ (univ.filter fun x => σ x = f x).card).card : ℝ) ≤ 3 / 2 ^ h * Fintype.card (X ≃ Y) := by
  by_cases ne : Nonempty (X ≃ Y)
  swap
  · have : IsEmpty (X ≃ Y) := not_nonempty_iff.1 ne
    have z : (univ.filter fun σ : X ≃ Y => h ≤ (univ.filter fun x => σ x = f x).card) = ∅ := eq_empty_of_forall_notMem fun σ _ => this.false σ
    rw [z, card_empty, Nat.cast_zero]; positivity
  obtain ⟨σ₀⟩ := ne
  have hXY := Fintype.card_congr σ₀
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card X := ⟨_, rfl⟩
  have two : (2 : ℝ) ^ h * ((univ.filter fun σ : X ≃ Y => h ≤ (univ.filter fun x => σ x = f x).card).card : ℝ) ≤
      ∑ σ : X ≃ Y, (2 : ℝ) ^ (univ.filter fun x => σ x = f x).card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun σ hσ => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun σ _ _ => by positivity)
    exact pow_le_pow_right₀ (by norm_num) (mem_filter.1 hσ).2
  have ex : ∑ σ : X ≃ Y, (2 : ℝ) ^ (univ.filter fun x => σ x = f x).card = ∑ T ∈ (univ : Finset X).powerset, ((pin f T).card : ℝ) := by
    have e1 : ∀ σ : X ≃ Y, (2 : ℝ) ^ (univ.filter fun x => σ x = f x).card = ∑ T ∈ (univ : Finset X).powerset, if ∀ x ∈ T, σ x = f x then (1 : ℝ) else 0 := by
      intro σ
      have c : (2 : ℝ) ^ (univ.filter fun x => σ x = f x).card = ((univ.filter fun x => σ x = f x).powerset.card : ℝ) := by rw [card_powerset]; push_cast; rfl
      rw [c, sum_boole]
      congr 2
      ext T
      rw [mem_powerset, mem_filter, mem_powerset]
      exact ⟨fun h => ⟨subset_univ _, fun x hx => (mem_filter.1 (h hx)).2⟩, fun h x hx => mem_filter.2 ⟨mem_univ _, h.2 x hx⟩⟩
    rw [sum_congr rfl fun σ _ => e1 σ, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_boole]; rfl
  have up : ∑ T ∈ (univ : Finset X).powerset, ((pin f T).card : ℝ) ≤ 3 * N.factorial := by
    refine (sum_le_sum fun T _ => (Nat.cast_le.2 (pin_le hXY f T) : ((pin f T).card : ℝ) ≤ _)).trans ?_
    rw [sum_powerset_apply_card (fun j => (((Fintype.card X - j).factorial : ℕ) : ℝ)), card_univ, ← hN]
    have e2 : ∀ j ∈ range (N + 1), N.choose j • (((N - j).factorial : ℕ) : ℝ) = N.factorial * ((1 : ℝ) ^ j / j.factorial) := by
      intro j hj
      have c := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (mem_range.1 hj))
      have c' : (N.choose j : ℝ) * j.factorial * (N - j).factorial = N.factorial := by exact_mod_cast c
      have f0 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      rw [nsmul_eq_mul, ← c', one_pow]; field_simp
    rw [sum_congr rfl e2, ← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (Real.sum_le_exp_of_nonneg zero_le_one _).trans (by linarith [Real.exp_one_lt_d9])
  have cE : Fintype.card (X ≃ Y) = N.factorial := by rw [Fintype.card_equiv σ₀, hN]
  rw [cE, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact two.trans (ex.trans_le up)

end

end

end HamBip.Cross
