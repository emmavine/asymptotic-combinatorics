module

public import RuskeySavage.Foundations

@[expose] public section

/-!
# The block law lemma, dependent rounding of small probabilities

`exists_rounding`: given probabilities `r g`, `g ∈ T`, of sum at most the integer `N`, there is a law on the
subsets of `T` with at most `N` elements that contains each `g` with probability `r g`.
-/

set_option linter.unusedSectionVars false

namespace Combined.Proofs.Pl

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `q` is a law on the subsets of `T` with at most `N` elements and marginals `r`. -/
structure IsRounding (T : Finset α) (r : α → ℝ) (N : ℕ) (q : Finset α → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ q S
  total : ∑ S, q S = 1
  supp : ∀ S, q S ≠ 0 → S ⊆ T ∧ S.card ≤ N
  marg : ∀ g ∈ T, ∑ S, (if g ∈ S then q S else 0) = r g

/-- Mixture of two laws. -/
lemma IsRounding.mix {T : Finset α} {r r₁ r₂ : α → ℝ} {N : ℕ} {q₁ q₂ : Finset α → ℝ} {l : ℝ}
    (h₁ : IsRounding T r₁ N q₁) (h₂ : IsRounding T r₂ N q₂) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hr : ∀ g ∈ T, r g = l * r₁ g + (1 - l) * r₂ g) :
    IsRounding T r N fun S => l * q₁ S + (1 - l) * q₂ S where
  nonneg S := add_nonneg (mul_nonneg hl0 (h₁.nonneg S)) (mul_nonneg (by linarith) (h₂.nonneg S))
  total := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h₁.total, h₂.total]; ring
  supp S hS := by
    by_cases h : q₁ S = 0
    · refine h₂.supp S fun h' => hS ?_
      rw [h, h']; ring
    · exact h₁.supp S h
  marg g hg := by
    rw [hr g hg, ← h₁.marg g hg, ← h₂.marg g hg, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun S _ => by split_ifs <;> ring

/-- Law concentrated at one subset. -/
lemma isRounding_dirac {T : Finset α} {r : α → ℝ} {N : ℕ} (S₀ : Finset α) (hS : S₀ ⊆ T)
    (hN : S₀.card ≤ N) (hr : ∀ g ∈ T, r g = if g ∈ S₀ then 1 else 0) :
    IsRounding T r N fun S => if S = S₀ then 1 else 0 where
  nonneg S := by split_ifs <;> norm_num
  total := by rw [sum_ite_eq' univ S₀]; simp
  supp S h := by
    have : S = S₀ := by by_contra hne; exact h (if_neg hne)
    rw [this]; exact ⟨hS, hN⟩
  marg g hg := by
    rw [hr g hg]
    have : ∀ S : Finset α, (if g ∈ S then (if S = S₀ then (1 : ℝ) else 0) else 0) =
        if S = S₀ then (if g ∈ S₀ then 1 else 0) else 0 := fun S => by
      by_cases h : S = S₀
      · rw [h]; simp
      · simp [h]
    simp only [this]
    rw [sum_ite_eq' univ S₀]; simp

/-- **Dependent rounding.** -/
theorem exists_rounding (T : Finset α) (N : ℕ) (r : α → ℝ) (h0 : ∀ g ∈ T, 0 ≤ r g)
    (h1 : ∀ g ∈ T, r g ≤ 1) (hN : ∑ g ∈ T, r g ≤ N) : ∃ q, IsRounding T r N q := by
  classical
  -- induction on the number of values strictly between `0` and `1`
  induction hk : (T.filter fun g => r g ≠ 0 ∧ r g ≠ 1).card using Nat.strong_induction_on
    generalizing r with
  | _ k ih =>
    set Fr := T.filter fun g => r g ≠ 0 ∧ r g ≠ 1 with hFr
    -- a modification with fewer such values
    have step : ∀ r' : α → ℝ, (∀ g ∈ T, 0 ≤ r' g ∧ r' g ≤ 1) → ∑ g ∈ T, r' g ≤ N →
        (∀ g ∈ T, g ∉ Fr → r' g = r g) → (∃ g ∈ Fr, r' g = 0 ∨ r' g = 1) →
        ∃ q, IsRounding T r' N q := by
      intro r' h2 h3 h4 ⟨g₀, hg₀, h5⟩
      refine ih _ ?_ r' (fun g hg => (h2 g hg).1) (fun g hg => (h2 g hg).2) h3 rfl
      rw [← hk]
      refine card_lt_card ⟨fun g hg => ?_, fun hsub => ?_⟩
      · obtain ⟨h6, h7⟩ := mem_filter.1 hg
        by_contra hgF
        rw [h4 g h6 hgF] at h7
        exact hgF (mem_filter.2 ⟨h6, h7⟩)
      · have h6 := (mem_filter.1 (hsub hg₀)).2
        rcases h5 with h5 | h5
        · exact h6.1 h5
        · exact h6.2 h5
    have hpos : ∀ g ∈ Fr, 0 < r g ∧ r g < 1 := fun g hg => by
      obtain ⟨h2, h3, h4⟩ := mem_filter.1 hg
      exact ⟨lt_of_le_of_ne (h0 g h2) (Ne.symm h3), lt_of_le_of_ne (h1 g h2) h4⟩
    have hFT : Fr ⊆ T := filter_subset _ _
    rcases Fr.eq_empty_or_nonempty with hE | ⟨g, hg⟩
    · -- all the values are `0` or `1`
      have h2 : ∀ g ∈ T, r g = 0 ∨ r g = 1 := fun g hg => by
        by_contra hc
        rw [not_or] at hc
        have : g ∈ Fr := mem_filter.2 ⟨hg, hc⟩
        rw [hE] at this; simp at this
      have h3 : ∀ g ∈ T, r g = if g ∈ T.filter (fun g => r g = 1) then 1 else 0 := fun g hg => by
        rcases h2 g hg with h | h
        · rw [if_neg fun h' => by rw [(mem_filter.1 h').2] at h; norm_num at h, h]
        · rw [if_pos (mem_filter.2 ⟨hg, h⟩), h]
      refine ⟨_, isRounding_dirac (T.filter fun g => r g = 1) (filter_subset _ _) ?_ h3⟩
      have h4 : ((T.filter fun g => r g = 1).card : ℝ) ≤ N := by
        refine le_trans (le_of_eq ?_) hN
        rw [sum_congr rfl h3, sum_ite_mem, inter_filter, inter_self, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast h4
    · have hgT := hFT hg
      obtain ⟨hg0, hg1⟩ := hpos g hg
      by_cases hother : ∃ h ∈ Fr, h ≠ g
      · -- transfer between two such values
        obtain ⟨h, hh, hne⟩ := hother
        have hhT := hFT hh
        obtain ⟨hh0, hh1⟩ := hpos h hh
        -- moving `t` from `h` to `g`
        let mv : ℝ → α → ℝ := fun t x => r x + if x = g then t else if x = h then -t else 0
        have hmvg : ∀ t, mv t g = r g + t := fun t => by simp [mv]
        have hmvh : ∀ t, mv t h = r h - t := fun t => by simp only [mv, if_neg hne, if_true]; ring
        have hmvo : ∀ t x, x ≠ g → x ≠ h → mv t x = r x := fun t x h2 h3 => by simp [mv, h2, h3]
        have hmvsum : ∀ t, ∑ x ∈ T, mv t x = ∑ x ∈ T, r x := fun t => by
          have h2 : ∑ x ∈ T, (if x = g then t else if x = h then -t else 0) = 0 := by
            have h3 : ∀ x, (if x = g then t else if x = h then -t else 0) =
                (if x = g then t else 0) + if x = h then -t else 0 := fun x => by
              by_cases h4 : x = g
              · subst h4; simp [hne.symm]
              · simp [h4]
            simp only [h3]
            rw [sum_add_distrib, sum_ite_eq' T g, sum_ite_eq' T h, if_pos hgT, if_pos hhT]; ring
          simp only [mv]; rw [sum_add_distrib, h2, add_zero]
        have hmv : ∀ t, -(r g) ≤ t → t ≤ 1 - r g → t ≤ r h → r h - 1 ≤ t →
            (mv t g = 0 ∨ mv t g = 1 ∨ mv t h = 0 ∨ mv t h = 1) → ∃ q, IsRounding T (mv t) N q := by
          intro t t1 t2 t3 t4 h5
          refine step (mv t) (fun x hx => ?_) (by rw [hmvsum]; exact hN) (fun x hx hxF => ?_) ?_
          · by_cases h6 : x = g
            · subst h6; rw [hmvg]; constructor <;> linarith
            · by_cases h7 : x = h
              · subst h7; rw [hmvh]; constructor <;> linarith
              · rw [hmvo t x h6 h7]; exact ⟨h0 x hx, h1 x hx⟩
          · exact hmvo t x (fun h6 => hxF (h6 ▸ hg)) fun h6 => hxF (h6 ▸ hh)
          · rcases h5 with h5 | h5 | h5 | h5
            exacts [⟨g, hg, Or.inl h5⟩, ⟨g, hg, Or.inr h5⟩, ⟨h, hh, Or.inl h5⟩, ⟨h, hh, Or.inr h5⟩]
        set t₁ := min (1 - r g) (r h) with ht₁
        set t₂ := min (r g) (1 - r h) with ht₂
        have a1 : 0 < t₁ := lt_min (by linarith) hh0
        have a2 : 0 < t₂ := lt_min hg0 (by linarith)
        obtain ⟨q₁, hq₁⟩ := hmv t₁ (by linarith) (min_le_left _ _) (min_le_right _ _) (by linarith) (by
          rcases min_choice (1 - r g) (r h) with h5 | h5
          · right; left; rw [hmvg, ht₁, h5]; ring
          · right; right; left; rw [hmvh, ht₁, h5]; ring)
        obtain ⟨q₂, hq₂⟩ := hmv (-t₂) (by have := min_le_left (r g) (1 - r h); linarith) (by linarith)
          (by linarith) (by have := min_le_right (r g) (1 - r h); linarith) (by
          rcases min_choice (r g) (1 - r h) with h5 | h5
          · left; rw [hmvg, ht₂, h5]; ring
          · right; right; right; rw [hmvh, ht₂, h5]; ring)
        have a3 : 0 < t₁ + t₂ := by linarith
        refine ⟨_, hq₁.mix hq₂ (l := t₂ / (t₁ + t₂)) (by positivity)
          (by rw [div_le_one a3]; linarith) fun x _ => ?_⟩
        by_cases h6 : x = g
        · subst h6; rw [hmvg, hmvg]; field_simp; ring
        · by_cases h7 : x = h
          · subst h7; rw [hmvh, hmvh]; field_simp; ring
          · rw [hmvo _ x h6 h7, hmvo _ x h6 h7]; ring
      · -- a single such value: the others have an integral sum
        push Not at hother
        have h2 : ∀ x ∈ T.erase g, r x = 0 ∨ r x = 1 := fun x hx => by
          obtain ⟨h3, h4⟩ := mem_erase.1 hx
          by_contra hc
          rw [not_or] at hc
          exact h3 (hother x (mem_filter.2 ⟨h4, hc⟩))
        have h3 : ∑ x ∈ T.erase g, r x = ((T.erase g).filter fun x => r x = 1).card := by
          rw [card_filter]; push_cast
          refine sum_congr rfl fun x hx => ?_
          rcases h2 x hx with h | h <;> rw [h] <;> norm_num
        have h4 : ∑ x ∈ T, r x = r g + ∑ x ∈ T.erase g, r x := (add_sum_erase T r hgT).symm
        have h5 : ∑ x ∈ T.erase g, r x + 1 ≤ N := by
          rw [h4, h3] at hN
          have h6 : (((T.erase g).filter fun x => r x = 1).card : ℝ) < N := by linarith
          have h7 : ((T.erase g).filter fun x => r x = 1).card + 1 ≤ N := by
            have : ((T.erase g).filter fun x => r x = 1).card < N := by exact_mod_cast h6
            omega
          rw [h3]; exact_mod_cast h7
        have hset : ∀ c : ℝ, c = 0 ∨ c = 1 → ∃ q, IsRounding T (Function.update r g c) N q := by
          intro c hc
          have hc01 : 0 ≤ c ∧ c ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
          refine step _ (fun x hx => ?_) ?_ (fun x hx hxF => ?_) ⟨g, hg, ?_⟩
          · by_cases h6 : x = g
            · subst h6; rw [Function.update_self]; exact hc01
            · rw [Function.update_of_ne h6]; exact ⟨h0 x hx, h1 x hx⟩
          · rw [← add_sum_erase T _ hgT, Function.update_self, sum_congr rfl fun x hx =>
              Function.update_of_ne (mem_erase.1 hx).1 _ _]
            linarith [hc01.2]
          · exact Function.update_of_ne (fun h6 : x = g => hxF (h6 ▸ hg)) _ _
          · rw [Function.update_self]; exact hc
        obtain ⟨q₁, hq₁⟩ := hset 1 (Or.inr rfl)
        obtain ⟨q₂, hq₂⟩ := hset 0 (Or.inl rfl)
        refine ⟨_, hq₁.mix hq₂ (l := r g) hg0.le hg1.le fun x _ => ?_⟩
        by_cases h6 : x = g
        · subst h6; rw [Function.update_self, Function.update_self]; ring
        · rw [Function.update_of_ne h6, Function.update_of_ne h6]; ring

end Combined.Proofs.Pl
