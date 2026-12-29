module

public import Decomp.Extract.Tools
public import Decomp.Extract.Energy

@[expose] public section

/-!
# Closing a family of paths: the choice of the matchings

`good_outcome`: the matchings can be chosen thin, and such that the entries of `Z` which would close a path have a small energy.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Decomp.Extract

open Finset Function Realization Realization.Slicing Realization.Reduction Decomp.Sector Decomp.Thin

noncomputable section

lemma En_QW {α β : Type} [Fintype α] [Fintype β] (W : α → β → ℝ) (f : α ⊕ β → ℝ) : En W f = QW W (fun x => f (.inl x)) fun y => f (.inr y) := rfl

lemma QW_nonneg {α β : Type} [Fintype α] [Fintype β] {W : α → β → ℝ} (h : ∀ x y, 0 ≤ W x y) (f : α → ℝ) (g : β → ℝ) : 0 ≤ QW W f g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (h _ _) (sq_nonneg _)

variable {Q Ty : Type} [Fintype Q] [DecidableEq Q] [Fintype Ty] {ρ χ : Q → Type} [∀ q, Fintype (ρ q)] [∀ q, Fintype (χ q)]
  [∀ q, DecidableEq (ρ q)] [∀ q, DecidableEq (χ q)] {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {Y : ∀ q, ρ q → χ q → ℝ} {Z : α → β → ℝ}

open Classical in
/-- The energy of the entries of `Z` which would close a path of a given type. -/
def loopE (Z : α → β → ℝ) (ψ : β ≃ α) (T : β → Prop) (f : α → ℝ) (g : β → ℝ) : ℝ :=
  ∑ y, if T y ∧ Z (ψ y) y ≠ 0 then Z (ψ y) y * (f (ψ y) - g y) ^ 2 else 0

/-- For one type, with all matchings fixed but one. -/
lemma one_type {q : Q} {a B D εn L η : ℝ} {nn : ℕ → ℕ} {n J : ℕ} (hD : 0 ≤ D) (hZ : SectorData a B D 1 nn n Z) (hZs : (Fintype.card α : ℝ) ≤ Real.exp ((n : ℝ) ^ D))
    (hn : 2 ≤ n) (hnn : nn ⌈(D + 1) * J⌉₊ ≤ n) (h4 : 4 ^ (J + 1) ≤ n) (hJ : L + B + 1 ≤ a * J) (Y0 : ∀ u v, 0 ≤ Y q u v)
    {ν : (ρ q ≃ χ q) → ℝ} (hν : SectorLaw D εn L n (Y q) ν) (η0 : 0 < η) (hY : ∀ u v, Y q u v ≤ η) (hZη : ∀ x y, Z x y ≤ η)
    {ψ : (∀ q, ρ q ≃ χ q) → β ≃ α} {T : (∀ q, ρ q ≃ χ q) → β → Prop} (hT : OneFree Y ψ T q) (m : ∀ q, ρ q ≃ χ q)
    (hm : ∀ q u, Y q u (m q u) ≠ 0) :
    prob ν (fun h => ¬ ∀ f g, loopE Z (ψ (update m q h)) (T (update m q h)) f g ≤ 20 * η * QW Z f g) ≤ Real.exp (-(n : ℝ) ^ (D + 2)) := by
  classical
  obtain ⟨E₀, al, be, i1, i2, hE⟩ := hT m hm
  have Z0 := hZ.bisto.nonneg
  set c : ρ q → χ q → ℝ := fun u v => if E₀ u v then Z (al v) (be u) else 0 with hc
  have c0 : ∀ u v, 0 ≤ c u v := fun u v => by simp only [hc]; split_ifs; exacts [Z0 _ _, le_rfl]
  have cE : ∀ u v, c u v ≠ 0 → E₀ u v := fun u v h => by by_contra e; exact h (if_neg e)
  have hE' := energy_fail_on hZ.bisto (J := J) hD hZ.gap hZ.dispersed hZs (card_eq_of_bistochastic hZ.bisto) hn hnn h4 hJ hν
    (fun _ v => al v) (fun u _ => be u) c η0 c0 (fun u v => by simp only [hc]; split_ifs; exacts [hZη _ _, η0.le]) (fun F hF => by
      have h1 : ∀ u v, Y q u v * (c u v * F (al v) (be u)) ≤ η * if E₀ u v then Z (al v) (be u) * F (al v) (be u) else 0 := by
        intro u v
        have : c u v * F (al v) (be u) = if E₀ u v then Z (al v) (be u) * F (al v) (be u) else 0 := by simp only [hc]; split_ifs <;> simp
        rw [← this]
        exact mul_le_mul_of_nonneg_right (hY u v) (mul_nonneg (c0 _ _) (hF _ _))
      refine (sum_le_sum fun u _ => sum_le_sum fun v _ => h1 u v).trans ?_
      simp only [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ η0.le
      rw [← Fintype.sum_prod_type' (f := fun u v => if E₀ u v then Z (al v) (be u) * F (al v) (be u) else 0), ← sum_filter,
        ← Fintype.sum_prod_type' (f := fun x y => Z x y * F x y)]
      refine sum_comp_le_on _ (fun e : ρ q × χ q => ((al e.2, be e.1) : α × β)) (fun e he e' he' h => ?_) (fun z => Z z.1 z.2 * F z.1 z.2)
        fun z => mul_nonneg (Z0 _ _) (hF _ _)
      have h1 := (mem_filter.1 he).2
      have h2 := (mem_filter.1 he').2
      exact Prod.ext (i2 _ _ _ _ h1 h2 (Prod.ext_iff.1 h).2) (i1 _ _ _ _ h1 h2 (Prod.ext_iff.1 h).1))
    (fun h => ⟨fun u u' h1 h2 h3 => h.injective (i1 _ _ _ _ (cE _ _ h1) (cE _ _ h2) h3), fun u u' h1 h2 h3 => i2 _ _ _ _ (cE _ _ h1) (cE _ _ h2) h3⟩)
  refine (prob_mono_supp ν hν.nonneg fun h hh hbad hgood => hbad fun f g => ?_).trans hE'
  refine le_trans ?_ (hgood f g)
  have key := hE h (hν.supp h hh)
  rcases isEmpty_or_nonempty (ρ q) with he | he
  · refine le_of_eq_of_le (sum_eq_zero fun y _ => if_neg fun h1 => ?_) (sum_nonneg fun u _ => mul_nonneg (c0 _ _) (sq_nonneg _))
    obtain ⟨u, -⟩ := key y h1.1
    exact he.elim u
  choose! u hu using key
  unfold loopE
  rw [← sum_filter]
  refine le_trans (sum_le_sum fun y hy => le_of_eq ?_) (sum_comp_le_on (univ.filter fun y => T (update m q h) y ∧ Z (ψ (update m q h) y) y ≠ 0) u
    (fun y hy y' hy' e => ?_) (fun u => c u (h u) * (f (al (h u)) - g (be u)) ^ 2) fun u => mul_nonneg (c0 _ _) (sq_nonneg _))
  · obtain ⟨e1, e2, e3⟩ := hu y (mem_filter.1 hy).2.1
    simp only [hc, if_pos e1, e2, e3]
  · have e1 := (hu y (mem_filter.1 hy).2.1).2.2
    have e2 := (hu y' (mem_filter.1 hy').2.1).2.2
    rw [← e1, ← e2, e]

/-- **The choice of the matchings.** -/
theorem good_outcome {a B D εn L η : ℝ} {nn : ℕ → ℕ} {n J : ℕ} (hD : 0 ≤ D) (hY : ∀ q, SectorData a B D 1 nn n (Y q))
    (hYs : ∀ q, (Fintype.card (ρ q) : ℝ) ≤ Real.exp ((n : ℝ) ^ D)) (hZ : SectorData a B D 1 nn n Z)
    (hZs : (Fintype.card α : ℝ) ≤ Real.exp ((n : ℝ) ^ D)) (hn : 2 ≤ n) (hnn : nn ⌈(D + 1) * J⌉₊ ≤ n) (h4 : 4 ^ (J + 1) ≤ n) (hJ : L + B + 1 ≤ a * J)
    {ν : ∀ q, (ρ q ≃ χ q) → ℝ} (hν : ∀ q, SectorLaw D εn L n (Y q) (ν q)) (η0 : 0 < η) (hYη : ∀ q u v, Y q u v ≤ η) (hZη : ∀ x y, Z x y ≤ η)
    {ψ : (∀ q, ρ q ≃ χ q) → β ≃ α} {T : Ty → (∀ q, ρ q ≃ χ q) → β → Prop} {free : Ty → Q} (hT : ∀ t, OneFree Y ψ (T t) (free t))
    (hcover : ∀ m, (∀ q u, Y q u (m q u) ≠ 0) → ∀ y, Z (ψ m y) y ≠ 0 → ∃ t, T t m y)
    (hrisk : ((Fintype.card Q : ℝ) + Fintype.card Ty) * Real.exp (-(n : ℝ) ^ (D + 2)) < 1) :
    ∃ m : ∀ q, ρ q ≃ χ q, (∀ q u, Y q u (m q u) ≠ 0) ∧ (∀ q f g, ∑ u, (f u - g (m q u)) ^ 2 ≤ 20 * QW (Y q) f g) ∧
      ∀ f g, ∑ y, Z (ψ m y) y * (f (ψ m y) - g y) ^ 2 ≤ 20 * (Fintype.card Ty * η) * QW Z f g := by
  classical
  set P : (∀ q, ρ q ≃ χ q) → ℝ := fun h => ∏ q, ν q (h q) with hP
  have P0 : ∀ h, 0 ≤ P h := fun h => prod_nonneg fun q _ => (hν q).nonneg _
  have P1 : ∑ h, P h = 1 := sum_prod_law ν fun q => (hν q).sum_one
  have split := prob_prod_split ν fun q => (hν q).sum_one
  have Psupp : ∀ h, P h ≠ 0 → ∀ q u, Y q u (h q u) ≠ 0 := fun h hh q => (hν q).supp _ fun c => hh (prod_eq_zero (mem_univ q) c)
  set b := Real.exp (-(n : ℝ) ^ (D + 2)) with hb
  have b0 : 0 ≤ b := (Real.exp_pos _).le
  -- the matchings are thin
  have thin : ∀ q, prob P (fun h => ¬ ∀ f g, ∑ u, (f u - g (h q u)) ^ 2 ≤ 20 * QW (Y q) f g) ≤ b := by
    intro q
    have h := energy_fail (hY q).bisto (J := J) hD (hY q).gap (hY q).dispersed (hYs q) (card_eq_of_bistochastic (hY q).bisto) hn hnn h4 hJ (hν q)
      (fun u _ => u) (fun _ v => v) (fun _ _ => 1) (κ := 1) one_pos (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
      (fun F _ => by simp only [one_mul]; exact le_rfl) (fun g => ⟨injective_id, g.injective⟩)
    change prob (fun h : ∀ q, ρ q ≃ χ q => ∏ q, ν q (h q)) _ ≤ b
    rw [split q]
    refine le_trans (sum_le_sum fun h' _ => mul_le_mul_of_nonneg_left (?_ : _ ≤ b) (P0 h')) ?_
    · simp only [update_self]
      refine (prob_mono _ (hν q).nonneg fun g hg c => hg fun f f' => ?_).trans h
      simpa only [one_mul, mul_one] using c f f'
    · rw [← sum_mul, P1, one_mul]
  -- the loops are light
  have light : ∀ t, prob P (fun h => ¬ ∀ f g, loopE Z (ψ h) (T t h) f g ≤ 20 * η * QW Z f g) ≤ b := by
    intro t
    change prob (fun h : ∀ q, ρ q ≃ χ q => ∏ q, ν q (h q)) _ ≤ b
    rw [split (free t)]
    refine le_trans (sum_le_sum fun h' _ => (?_ : _ ≤ P h' * b)) ?_
    · by_cases c : P h' = 0
      · change P h' * _ ≤ _
        rw [c, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (one_type hD hZ hZs hn hnn h4 hJ (hY _).bisto.nonneg (hν _) η0 (hYη _) hZη (hT t) h' (Psupp h' c)) (P0 h')
    · rw [← sum_mul, P1, one_mul]
  -- one good outcome
  obtain ⟨m, hm0, hm1, hm2⟩ := exists_of_prob_lt P0 P1
    (E := fun h => (∀ q f g, ∑ u, (f u - g (h q u)) ^ 2 ≤ 20 * QW (Y q) f g) ∧ ∀ t f g, loopE Z (ψ h) (T t h) f g ≤ 20 * η * QW Z f g) (by
      refine lt_of_le_of_lt ?_ hrisk
      have h1 := prob_union P P0 (fun (i : Q ⊕ Ty) h => i.elim (fun q => ¬ ∀ f g, ∑ u, (f u - g (h q u)) ^ 2 ≤ 20 * QW (Y q) f g)
        fun t => ¬ ∀ f g, loopE Z (ψ h) (T t h) f g ≤ 20 * η * QW Z f g) (fun _ => False)
        (fun h => ¬ ((∀ q f g, ∑ u, (f u - g (h q u)) ^ 2 ≤ 20 * QW (Y q) f g) ∧ ∀ t f g, loopE Z (ψ h) (T t h) f g ≤ 20 * η * QW Z f g))
        fun h hh => by
          rcases not_and_or.1 hh with c | c
          · obtain ⟨q, hq⟩ := not_forall.1 c
            exact .inl ⟨.inl q, hq⟩
          · obtain ⟨t, ht⟩ := not_forall.1 c
            exact .inl ⟨.inr t, ht⟩
      have h2 : prob P (fun _ => False) = 0 := by unfold prob; simp
      rw [h2, add_zero, Fintype.sum_sum_type] at h1
      refine h1.trans ?_
      rw [add_mul]
      refine add_le_add ((sum_le_sum fun q _ => thin q).trans_eq ?_) ((sum_le_sum fun t _ => light t).trans_eq ?_) <;>
        rw [sum_const, card_univ, nsmul_eq_mul])
  refine ⟨m, Psupp m hm0, hm1, fun f g => ?_⟩
  have Z0 := hZ.bisto.nonneg
  calc ∑ y, Z (ψ m y) y * (f (ψ m y) - g y) ^ 2 ≤ ∑ y, ∑ t, (if T t m y ∧ Z (ψ m y) y ≠ 0 then Z (ψ m y) y * (f (ψ m y) - g y) ^ 2 else 0) := by
        refine sum_le_sum fun y _ => ?_
        have nn0 : ∀ t ∈ (univ : Finset Ty), 0 ≤ if T t m y ∧ Z (ψ m y) y ≠ 0 then Z (ψ m y) y * (f (ψ m y) - g y) ^ 2 else 0 := fun t _ => by
          split_ifs; exacts [mul_nonneg (Z0 _ _) (sq_nonneg _), le_rfl]
        by_cases c : Z (ψ m y) y = 0
        · simp [c]
        · obtain ⟨t, ht⟩ := hcover m (Psupp m hm0) y c
          refine le_trans (le_of_eq ?_) (single_le_sum nn0 (mem_univ t))
          rw [if_pos ⟨ht, c⟩]
    _ = ∑ t, loopE Z (ψ m) (T t m) f g := by rw [sum_comm]; rfl
    _ ≤ ∑ _t : Ty, 20 * η * QW Z f g := sum_le_sum fun t _ => hm2 t f g
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end

end Decomp.Extract
