module

public import Jackson.OrdGame

/-! # From one scale to the next, and the ordinary game -/

@[expose] public section

namespace Jackson
open Function Finset

variable {N : ℕ}

lemma ord_step (b : ℕ) : ∃ S : ℕ, 4 ≤ S ∧ ∀ C N j : ℕ, S ≤ N / 2 ^ j →
    GoodRes (⊤ : SimpleGraph (Pt N)) 2 b C (j + hh (N / 2 ^ j)) → GoodRes (⊤ : SimpleGraph (Pt N)) 2 b C j := by
  obtain ⟨S1, h1⟩ := pot_blocks b
  obtain ⟨S2, h2⟩ := scale_exists (1000 * (b + 10 : ℝ))
  refine ⟨max 4 (max S1 S2), le_max_left _ _, fun C N j hS hgood => ?_⟩
  obtain ⟨-, hS1, hS2⟩ : 4 ≤ _ ∧ _ ∧ _ := by simpa only [max_le_iff] using hS
  obtain ⟨x, hX, x4, hx⟩ := h2 _ hS2
  obtain ⟨q, T, l, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := ord_numbers b hx hX
  have hK : KK (⊤ : SimpleGraph (Pt N)) 2 := Or.inl ⟨rfl, rfl⟩
  obtain ⟨Res, s1, s2, s3⟩ := hgood
  rw [nxt_level] at s2
  have hN : 0 < N := by
    by_contra h; have : N = 0 := by omega
    rw [this] at a5; simp at a5
  obtain ⟨ring, rep, Fm, hR⟩ := reserves hK j a5 Res s2 a6 (ρ := Empty) (fun l => l.elim) (fun l => l.elim) (fun l => l.elim)
    (fun l => l.elim) (fun l => l.elim) (fun l => l.elim) (κ := 0) (by simp)
  refine ⟨Fm ⊔ Res, stage_core hK x4 hx (h1 N j _ 2 x hK hS1 x4 hx) hR.isRing hR.ringc hR.f1 hR.f2 hR.f3 s1 s2 hR.f5 s3 (fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
    (T := T) (σT := 3 * T) (l := l) (u' := b + 1 + 4 * lam (N / 2 ^ j)) ?_ a7 a8 a9 a10 a11 a12 a13 a14⟩
  intro Pr dP p₀ d m Pot hw hT hps last A hA hst hu _ _
  exact phaseOrd (⟨0, hN⟩, true) Nat.one_le_two_pow (bl_lt j) hR.isRing (block_card j) hR.ringc (q := q) (l := l) (by rw [Nat.zero_add]; exact a2) hw a3 a4 hT a1 hps
    (fun A' h1 h2 h3 => last A' h1 (by rwa [Nat.zero_add] at h2) h3) hA hst hu

/-- From one scale to the next, down to a bounded size. -/
theorem good_all {b σ : ℕ} (S : ℕ) (hS4 : 4 ≤ S) (K : ∀ N, SimpleGraph (Pt N)) (hK : ∀ N, KK (K N) σ)
    (step : ∀ N j : ℕ, S ≤ N / 2 ^ j → GoodRes (K N) σ b (σ * (S + 1) + Dd S) (j + hh (N / 2 ^ j)) → GoodRes (K N) σ b (σ * (S + 1) + Dd S) j) (N : ℕ) :
    ∀ t j : ℕ, N / 2 ^ j = t → GoodRes (K N) σ b (σ * (S + 1) + Dd S) j := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro j hj
  by_cases h : S ≤ t
  · refine step N j (by rw [hj]; exact h) (ih _ ?_ _ rfl)
    rw [nxt_level, hj]
    have hl : 2 ≤ Nat.log 2 t := by
      refine (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega)
    refine Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by unfold hh; omega))
  · refine ⟨⊥, fun x y h => absurd h id, fun x => by simp [dg], fun H Γ _ _ hΓ _ _ => ?_⟩
    have h1 : Dd t ≤ Dd S := Nat.ceil_le_ceil (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (not_le.1 h).le) (by norm_num))
    have h2 : σ * (t + 1) ≤ σ * (S + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [hj] at hΓ
    rw [Nat.sub_eq_zero_of_le (by omega)]; trivial

/-- **The ordinary game**: `|V| - C` rounds can be won on the complete graph, for a constant `C` depending on `b`. -/
theorem ordinaryGame : OrdinaryGame := fun b => by
  classical
  obtain ⟨S, hS4, hS⟩ := ord_step b
  refine ⟨2 * (S + 1) + Dd S + 1, fun V _ hV => ?_⟩
  obtain ⟨N, hN⟩ := hV
  have g := good_all S hS4 (fun N => (⊤ : SimpleGraph (Pt N))) (fun N => Or.inl ⟨rfl, rfl⟩) (fun N j => hS _ N j) N _ 0 rfl
  obtain ⟨Res, -, -, h⟩ := g
  have e : Pt N ≃ V := Fintype.equivOfCardEq (by simp [Pt]; omega)
  have h' := h ⊤ (2 * N - 1) (fun x y h => h) (fun x => by
    have : (univ.filter fun y => (⊤ : SimpleGraph (Pt N)).Adj x y) = univ.erase x := by
      ext y; simp [eq_comm]
    rw [dg]
    convert (congrArg card this).trans _
    rw [card_erase_of_mem (mem_univ _), card_univ]; simp [Pt]; omega) (by simp only [pow_zero, Nat.div_one]; omega) (fun x y h => h.1) (fun x y h => h.ne)
  refine (h'.mono (k' := Fintype.card V - (2 * (S + 1) + Dd S + 1)) (by omega)).transfer e (fun x y => by simp) (fun x y => by simp)

end Jackson
