module

public import RuskeySavage.Paths.Blocks.Block

@[expose] public section

/-!
# The law of a block

A state is a pair `(c, R)`: at most one chord `c` is added, the edges `R` of `F` are removed. A chord `e` is
chosen with probability `W e`, with its own removal. Otherwise the edges of `F` are removed by a dependent
rounding, whose probabilities complete the marginals: every `g ∈ F` is removed with total probability
`ε - W g`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Pl

open Finset SimpleGraph RuskeySavage Mk

variable {n : ℕ}

/-- State of a block: the added chord and the removed edges. -/
abbrev BSt (n : ℕ) : Type := Option (Sym2 (V n)) × Finset (Sym2 (V n))

/-- Properties of the states of positive probability. -/
structure GoodSt (N : ℕ) (M F : Finset (Sym2 (V n))) (κ : Blk M F) (x : BSt n) : Prop where
  sub : x.2 ⊆ Fi M F κ
  card : x.2.card ≤ N
  chord : ∀ e, x.1 = some e → e ∈ Ch M F κ ∧ ∀ u v, e = s(u, v) →
    deg ((M ∪ F) \ x.2) u ≤ 1 ∧ deg ((M ∪ F) \ x.2) v ≤ 1 ∧ ¬ Reach ((M ∪ F) \ x.2) u v

/-- **The block law lemma.** Exact law inside the block `κ`. -/
structure BlockLaw (ε : ℝ) (N : ℕ) (M F : Finset (Sym2 (V n))) (W : Sym2 (V n) → ℝ) (κ : Blk M F)
    (p : BSt n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  good : ∀ x, p x ≠ 0 → GoodSt N M F κ x
  removed : ∀ g ∈ Fi M F κ, ∑ x : BSt n, (if g ∈ x.2 then p x else 0) = ε - W g
  added : ∀ e ∈ Ch M F κ, ∑ x : BSt n, (if x.1 = some e then p x else 0) = W e

/-- Existence of the law. -/
theorem exists_blockLaw {ε η : ℝ} {L : ℕ} {M F : Finset (Sym2 (V n))} {W : Sym2 (V n) → ℝ}
    (h : BlkData ε η L M F W) (κ : Blk M F) :
    ∃ p, BlockLaw ε (max 8 ⌈2 * ε * L⌉₊) M F W κ p := by
  classical
  have hW0 := h.weight.nonneg
  have hε := h.eps0
  have hε1 := h.eps1
  have hex : ∀ e, ∃ R, e ∈ Ch M F κ → R ⊆ Fi M F κ ∧ R.card ≤ 8 ∧
      (∀ u v, e = s(u, v) → deg ((M ∪ F) \ R) u ≤ 1 ∧ deg ((M ∪ F) \ R) v ≤ 1 ∧
        ¬ Reach ((M ∪ F) \ R) u v) ∧
      ((∀ g ∈ R, ∃ w ∈ e, deg (M ∪ F) w = 2 ∧ g ∈ near M F w) ∨
        ∃ u v, e = s(u, v) ∧ deg (M ∪ F) u = 1 ∧ deg (M ∪ F) v = 1 ∧ s(u, v) ∈ chords M F ∅) := fun e => by
    by_cases he : e ∈ Ch M F κ
    · obtain ⟨R, h1, h2⟩ := h.exists_rem κ e he
      exact ⟨R, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h' => absurd h' he⟩
  choose Rm hRm using hex
  set s : ℝ := ∑ e ∈ Ch M F κ, W e with hs
  have hs0 : 0 ≤ s := sum_nonneg fun e _ => hW0 e
  have hs1 : s ≤ 1 / 2 := h.chords_total κ
  set sg : Sym2 (V n) → ℝ := fun g => ∑ e ∈ (Ch M F κ).filter (fun e => g ∈ Rm e), W e with hsg
  have hsg0 : ∀ g, 0 ≤ sg g := fun g => sum_nonneg fun e _ => hW0 e
  have hsg1 : ∀ g, sg g ≤ ε / 10 := h.remove_le κ Rm fun e he => (hRm e he).2.2.2
  -- probabilities of removal without chord
  set r : Sym2 (V n) → ℝ := fun g => (ε - W g - sg g) / (1 - s) with hr
  have hr0 : ∀ g ∈ Fi M F κ, 0 ≤ r g := fun g hg => by
    refine div_nonneg ?_ (by linarith)
    have h1 := h.F_small (mem_Fi.1 hg).1
    linarith [hsg1 g]
  have hr1 : ∀ g, r g ≤ 2 * ε := fun g => by
    simp only [hr]
    rw [div_le_iff₀ (by linarith)]
    have h1 := hW0 g
    have h2 := hsg0 g
    nlinarith
  obtain ⟨q, hq⟩ := exists_rounding (Fi M F κ) ⌈2 * ε * L⌉₊ r hr0 (fun g _ => (hr1 g).trans (by linarith)) (by
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : ((Fi M F κ).card : ℝ) ≤ L := by exact_mod_cast (h.card_Fi κ).le
    calc ∑ g ∈ Fi M F κ, r g ≤ (Fi M F κ).card • (2 * ε) := sum_le_card_nsmul _ _ _ fun g _ => hr1 g
      _ = (Fi M F κ).card * (2 * ε) := nsmul_eq_mul _ _
      _ ≤ L * (2 * ε) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = _ := by ring)
  let p : BSt n → ℝ := fun x => match x.1 with
    | some e => if e ∈ Ch M F κ ∧ x.2 = Rm e then W e else 0
    | none => (1 - s) * q x.2
  have hpn : ∀ R, p (none, R) = (1 - s) * q R := fun R => rfl
  have hps : ∀ e R, p (some e, R) = if e ∈ Ch M F κ ∧ R = Rm e then W e else 0 := fun e R => rfl
  -- summation of a function against `p`
  have hsum : ∀ f : BSt n → ℝ, ∑ x, f x * p x = (1 - s) * ∑ R, f (none, R) * q R +
      ∑ e ∈ Ch M F κ, f (some e, Rm e) * W e := fun f => by
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    congr 1
    · rw [mul_sum]; exact sum_congr rfl fun R _ => by rw [hpn]; ring
    · rw [← sum_filter_add_sum_filter_not univ (fun e => e ∈ Ch M F κ), filter_mem_eq_inter, univ_inter,
        sum_eq_zero (s := univ.filter fun e => e ∉ Ch M F κ) fun e he => sum_eq_zero fun R _ => by
          rw [hps, if_neg fun h' => (mem_filter.1 he).2 h'.1, mul_zero], add_zero]
      refine sum_congr rfl fun e he => ?_
      rw [sum_eq_single (Rm e)]
      · rw [hps, if_pos ⟨he, rfl⟩]
      · intro R _ hne; rw [hps, if_neg fun h' => hne h'.2, mul_zero]
      · intro h'; exact absurd (mem_univ _) h'
  refine ⟨p, ⟨?_, ?_, ?_, fun g hg => ?_, fun e he => ?_⟩⟩
  · rintro ⟨_ | e, R⟩
    · rw [hpn]; exact mul_nonneg (by linarith) (hq.nonneg R)
    · rw [hps]; split_ifs <;> [exact hW0 e; exact le_rfl]
  · have h1 := hsum fun _ => 1
    simp only [one_mul] at h1
    rw [h1, hq.total]; ring
  · rintro ⟨_ | e, R⟩ hx
    · rw [hpn] at hx
      obtain ⟨h1, h2⟩ := hq.supp R fun h0 => hx (by rw [h0, mul_zero])
      exact ⟨h1, h2.trans (le_max_right _ _), fun e he => by simp at he⟩
    · rw [hps] at hx
      split_ifs at hx with h1
      · obtain ⟨he, rfl⟩ := h1
        obtain ⟨h2, h3, h4, -⟩ := hRm e he
        refine ⟨h2, h3.trans (le_max_left _ _), fun e' he' => ?_⟩
        obtain rfl := Option.some.inj he'
        exact ⟨he, h4⟩
      · exact absurd rfl hx
  · have h1 := hsum fun x => if g ∈ x.2 then 1 else 0
    simp only [ite_mul, one_mul, zero_mul] at h1
    rw [h1, hq.marg g hg, ← sum_filter]
    simp only [hr, hsg]
    rw [mul_div_cancel₀ _ (by linarith)]; ring
  · have h1 := hsum fun x => if x.1 = some e then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, reduceCtorEq, if_false, sum_const_zero, mul_zero, zero_add,
      Option.some.injEq] at h1
    rw [h1, sum_ite_eq', if_pos he]

end Combined.Proofs.Pl
