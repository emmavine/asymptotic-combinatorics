module

public import HamiltonDecompositions.LemmaHRec

/-!
# Lemma H: `R` is bounded on the types without part one (section 3 of the first written proof)
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset
open scoped Classical

noncomputable section

/-- All the parts are at least one, at least two. -/
def Val (t : Multiset ℕ) : Prop := ∀ c ∈ t, 1 ≤ c
def Big (t : Multiset ℕ) : Prop := ∀ c ∈ t, 2 ≤ c

variable {t ρ σ : Multiset ℕ} {a b c j : ℕ}

theorem Big.val (h : Big t) : Val t := fun c hc => le_trans (by norm_num) (h c hc)
theorem val_cons : Val (a ::ₘ ρ) ↔ 1 ≤ a ∧ Val ρ := by unfold Val; simp
theorem big_cons : Big (a ::ₘ ρ) ↔ 2 ≤ a ∧ Big ρ := by unfold Big; simp
theorem Val.erase (h : Val ρ) (c : ℕ) : Val (ρ.erase c) := fun d hd => h d (Multiset.mem_of_mem_erase hd)
theorem Big.erase (h : Big ρ) (c : ℕ) : Big (ρ.erase c) := fun d hd => h d (Multiset.mem_of_mem_erase hd)

theorem sum_erase (h : c ∈ ρ) : (ρ.erase c).sum + c = ρ.sum := by
  conv_rhs => rw [← Multiset.cons_erase h, Multiset.sum_cons]
  ring

theorem Val.sum_pos (h : Val t) (h0 : t ≠ 0) : 1 ≤ t.sum := by
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero h0
  exact (h c hc).trans (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) c hc)

theorem ne_zero_of_sum (h : 1 ≤ t.sum) : t ≠ 0 := by rintro rfl; simp at h

theorem theta_pos (hj : 2 ≤ j) : 0 < theta j := by
  have : (2 : ℝ) ≤ j := by exact_mod_cast hj
  unfold theta
  exact div_pos (by linarith) (pow_pos (by linarith) 2)

theorem theta_le (hj : 2 ≤ j) : theta j ≤ 1 / (2 * j - 3) := by
  have h : (2 : ℝ) ≤ j := by exact_mod_cast hj
  unfold theta
  rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (by linarith)]
  nlinarith

theorem theta_mul (hj : 2 ≤ j) : theta j * (2 * j - 3) = 1 - 1 / (2 * j - 2) ^ 2 := by
  have h : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have : (2 * (j : ℝ) - 2) ≠ 0 := by linarith
  unfold theta
  rw [eq_sub_iff_add_eq, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 this)]
  ring

/-- A weighted sum over the parts. -/
theorem abs_map_sum_le {u : ℕ → ℝ} {B : ℝ} : ∀ {ρ : Multiset ℕ}, (∀ c ∈ ρ, |u c| ≤ B) →
    |(ρ.map fun c : ℕ => 2 * (c : ℝ) * u c).sum| ≤ 2 * (ρ.sum : ℝ) * B := by
  intro ρ
  induction ρ using Multiset.induction_on with
  | empty => intro _; simp
  | cons d ρ ih =>
    intro h
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    have h1 := h d (Multiset.mem_cons_self _ _)
    have h2 := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    have h3 : |2 * (d : ℝ) * u d| ≤ 2 * d * B := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [Nat.cast_add]
    linarith

theorem map_sum_le {u : ℕ → ℝ} {B : ℝ} (h0 : ∀ c, 0 ≤ u c) (h : ∀ c ∈ ρ, u c ≤ B) :
    (ρ.map fun c : ℕ => 2 * (c : ℝ) * u c).sum ≤ 2 * (ρ.sum : ℝ) * B :=
  (le_abs_self _).trans (abs_map_sum_le fun c hc => by rw [abs_of_nonneg (h0 c)]; exact h c hc)

/-- (2): a part equal to one costs a factor `1 + 1/(2s)`, `s` the sum of the other parts. -/
theorem rT_ones (hρ : Val ρ) (h0 : ρ ≠ 0) : rT (1 ::ₘ ρ) = (1 + 1 / (2 * (ρ.sum : ℝ))) * rT ρ := by
  have hs := hρ.sum_pos h0
  have hs' : (1 : ℝ) ≤ ρ.sum := by exact_mod_cast hs
  rw [rT_rec le_rfl hρ (by omega)]
  have h1 : (ρ.map fun t : ℕ => 2 * (t : ℝ) * rT ((1 + t - 1) ::ₘ ρ.erase t)).sum = 2 * (ρ.sum : ℝ) * rT ρ := by
    have : ρ.map (fun t : ℕ => 2 * (t : ℝ) * rT ((1 + t - 1) ::ₘ ρ.erase t)) =
        ρ.map fun t : ℕ => 2 * (t : ℝ) * rT ρ := by
      refine Multiset.map_congr rfl fun t ht => ?_
      rw [Nat.add_sub_cancel_left, Multiset.cons_erase ht]
    rw [this, Multiset.sum_map_mul_right, Multiset.sum_map_mul_left]
    congr 2
    exact (Nat.cast_multiset_sum ρ).symm
  unfold Phi
  rw [h1]
  unfold theta
  rw [Nat.cast_add, Nat.cast_one]
  rw [show Ico 1 (1 - 1) = ∅ from rfl, sum_empty]
  have : (ρ.sum : ℝ) ≠ 0 := by linarith
  rw [show (2 * (1 + (ρ.sum : ℝ)) - 2) = 2 * ρ.sum by ring]
  field_simp
  ring

theorem exists_cons (h : t ≠ 0) : ∃ a ρ, t = a ::ₘ ρ := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  exact ⟨a, t.erase a, (Multiset.cons_erase ha).symm⟩

theorem eq_one_of_sum (h : Val t) (hs : t.sum = 1) : t = {1} := by
  obtain ⟨a, ρ, rfl⟩ := exists_cons (ne_zero_of_sum hs.ge)
  rw [Multiset.sum_cons] at hs
  obtain ⟨ha, hρ⟩ := val_cons.1 h
  have : ρ = 0 := by
    by_contra h0
    have := hρ.sum_pos h0
    omega
  subst this
  have : a = 1 := by simpa using hs
  subst this; rfl

/-- An upper bound of `Phi`, with three kinds of children. -/
theorem Phi_le {B ε : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h1 : ∀ c ∈ ρ, rT ((a + c - 1) ::ₘ ρ.erase c) ≤ B)
    (h2 : rT ((a - 1) ::ₘ ρ) ≤ if a = 2 then B + ε else B)
    (h3 : ∀ i ∈ Ico 1 (a - 1), rT (i ::ₘ (a - 1 - i) ::ₘ ρ) ≤ if i = 1 ∨ i = a - 2 then B + ε else B) :
    Phi rT a ρ ≤ (2 * (a + ρ.sum) - 3) * B + 3 * ε := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have e1 := map_sum_le (ρ := ρ) (u := fun c => rT ((a + c - 1) ::ₘ ρ.erase c)) (fun _ => rT_nonneg _) h1
  have e2 : ((a : ℝ) - 1) * rT ((a - 1) ::ₘ ρ) ≤ (a - 1) * B + ε := by
    by_cases h : a = 2
    · rw [if_pos h] at h2
      have : (a : ℝ) - 1 = 1 := by rw [h]; norm_num
      rw [this]; linarith
    · rw [if_neg h] at h2
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a - 1)
      linarith
  have e3 : ∑ i ∈ Ico 1 (a - 1), rT (i ::ₘ (a - 1 - i) ::ₘ ρ) ≤ (a - 2) * B + 2 * ε := by
    refine (sum_le_sum h3).trans ?_
    have : ∀ i ∈ Ico 1 (a - 1), (if i = 1 ∨ i = a - 2 then B + ε else B) =
        B + if i = 1 ∨ i = a - 2 then ε else 0 := by
      intro i _; split <;> ring
    rw [sum_congr rfl this, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (((Ico 1 (a - 1)).filter fun i => i = 1 ∨ i = a - 2).card : ℝ) ≤ 2 := by
      have : ((Ico 1 (a - 1)).filter fun i => i = 1 ∨ i = a - 2) ⊆ {1, a - 2} := by
        intro i hi; simpa using (mem_filter.1 hi).2
      exact_mod_cast (card_le_card this).trans card_le_two
    have hc2 : ((a - 1 - 1 : ℕ) : ℝ) = a - 2 := by
      rw [Nat.sub_sub, Nat.cast_sub ha]; norm_num
    rw [hc2]
    have := mul_le_mul_of_nonneg_right hc hε
    linarith
  unfold Phi
  linarith

/-- A crude bound. -/
theorem rT_crude : ∀ j : ℕ, ∀ t, Val t → t.sum = j + 1 → rT t ≤ 2 ^ j := by
  intro j
  induction j with
  | zero => intro t ht hs; rw [eq_one_of_sum ht hs, rT_one]; norm_num
  | succ j ih =>
    intro t ht hs
    obtain ⟨a, ρ, rfl⟩ := exists_cons (ne_zero_of_sum (by omega : 1 ≤ t.sum))
    obtain ⟨ha, hρ⟩ := val_cons.1 ht
    rw [Multiset.sum_cons] at hs
    rcases Nat.lt_or_ge a 2 with h | h
    · have : a = 1 := by omega
      subst this
      have hρs : ρ.sum = j + 1 := by omega
      rw [rT_ones hρ (ne_zero_of_sum (by omega))]
      have h1 := ih ρ hρ hρs
      have h2 : 1 / (2 * (ρ.sum : ℝ)) ≤ 1 := by
        rw [hρs, div_le_one (by positivity)]
        push_cast
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
      calc (1 + 1 / (2 * (ρ.sum : ℝ))) * rT ρ ≤ 2 * 2 ^ j :=
            mul_le_mul (by linarith) h1 (rT_nonneg _) (by norm_num)
        _ = 2 ^ (j + 1) := by ring
    · have hj2 : 2 ≤ a + ρ.sum := by omega
      rw [rT_rec ha hρ hj2]
      have hp : (0 : ℝ) ≤ 2 ^ j := by positivity
      have hΦ := Phi_le (ρ := ρ) (a := a) (B := 2 ^ j) (ε := 0) h hp le_rfl
        (fun c hc => ih _ (val_cons.2 ⟨by have := hρ c hc; omega, hρ.erase c⟩)
          (by rw [Multiset.sum_cons]; have := sum_erase hc; have := hρ c hc; omega))
        (by rw [add_zero, ite_self]; exact ih _ (val_cons.2 ⟨by omega, hρ⟩) (by rw [Multiset.sum_cons]; omega))
        (fun i hi => by
          rw [mem_Ico] at hi
          rw [add_zero, ite_self]
          exact ih _ (val_cons.2 ⟨hi.1, val_cons.2 ⟨by omega, hρ⟩⟩)
            (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega))
      have h1 := theta_mul hj2
      have h2 := theta_pos hj2
      have h3 : theta (a + ρ.sum) * (2 * ((a + ρ.sum : ℕ) : ℝ) - 3) ≤ 1 := by
        rw [h1]; have : (0 : ℝ) ≤ 1 / (2 * ((a + ρ.sum : ℕ) : ℝ) - 2) ^ 2 := by positivity
        linarith
      rw [Nat.cast_add] at h3
      calc theta (a + ρ.sum) * Phi rT a ρ ≤ theta (a + ρ.sum) * ((2 * (a + ρ.sum) - 3) * 2 ^ j + 3 * 0) :=
            mul_le_mul_of_nonneg_left hΦ h2.le
        _ = (theta (a + ρ.sum) * (2 * (a + ρ.sum) - 3)) * 2 ^ j := by ring
        _ ≤ 1 * 2 ^ j := mul_le_mul_of_nonneg_right h3 hp
        _ ≤ 2 ^ (j + 1) := by rw [pow_succ]; linarith

/-- One part equal to one, or two. -/
theorem rT_one_le {B : ℝ} {s : ℕ} (hs : 1 ≤ s) (hσ : Val σ) (h : s ≤ σ.sum) (hB : rT σ ≤ B) :
    rT (1 ::ₘ σ) ≤ (1 + 1 / (2 * (s : ℝ))) * B := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h' : (s : ℝ) ≤ σ.sum := by exact_mod_cast h
  rw [rT_ones hσ (ne_zero_of_sum (hs.trans h))]
  refine mul_le_mul ?_ hB (rT_nonneg _) (by positivity)
  have : 1 / (2 * (σ.sum : ℝ)) ≤ 1 / (2 * s) := one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-- **Section 3**: `R` is bounded on the types without part one. -/
theorem rT_bounded : ∃ K : ℝ, 1 ≤ K ∧ ∀ t, Big t → t ≠ 0 → rT t ≤ K := by
  have main : ∀ j : ℕ, 24 ≤ j → ∀ t, Big t → t ≠ 0 → t.sum ≤ j → rT t ≤ 2 ^ 25 * (1 - 12 / (j : ℝ)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro t ht h0 hs
      have h1 := ht.val.sum_pos h0
      obtain ⟨i, hi⟩ : ∃ i, t.sum = i + 1 := ⟨t.sum - 1, by omega⟩
      refine (rT_crude i t ht.val hi).trans ?_
      calc (2 : ℝ) ^ i ≤ 2 ^ 24 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 ^ 25 * (1 - 12 / ((24 : ℕ) : ℝ)) := by norm_num
    | succ j hj ih =>
      intro t ht h0 hs
      have hj' : (24 : ℝ) ≤ j := by exact_mod_cast hj
      set κ : ℝ := 2 ^ 25 * (1 - 12 / (j : ℝ)) with hκ
      have hκ0 : 0 ≤ κ := by
        have : 12 / (j : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        rw [hκ]; nlinarith
      have hmono : κ ≤ 2 ^ 25 * (1 - 12 / ((j + 1 : ℕ) : ℝ)) := by
        have : 12 / ((j + 1 : ℕ) : ℝ) ≤ 12 / (j : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by push_cast; linarith)
        rw [hκ]; linarith
      rcases Nat.lt_or_ge t.sum (j + 1) with hlt | hge
      · exact (ih t ht h0 (by omega)).trans hmono
      have hs' : t.sum = j + 1 := le_antisymm hs hge
      obtain ⟨a, ρ, rfl⟩ := exists_cons h0
      obtain ⟨ha, hρ⟩ := big_cons.1 ht
      rw [Multiset.sum_cons] at hs'
      have hj2 : 2 ≤ a + ρ.sum := by omega
      set s : ℕ := j - 2 with hsdef
      have hs1 : 1 ≤ s := by omega
      have hsR : (s : ℝ) = j - 2 := by rw [hsdef, Nat.cast_sub (by omega)]; norm_num
      set w : ℝ := 1 + 1 / (2 * (s : ℝ)) with hw
      have hsp : (0 : ℝ) < s := by rw [hsR]; linarith
      have hw1 : 1 ≤ w := by rw [hw]; have : 0 < 1 / (2 * (s : ℝ)) := by positivity
                             linarith
      set ε : ℝ := (w ^ 2 - 1) * κ with hε
      have hε0 : 0 ≤ ε := mul_nonneg (by nlinarith) hκ0
      have hwκ : w * κ ≤ κ + ε := by rw [hε]; nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ w) (by linarith : 0 ≤ w - 1)) hκ0]
      have hwwκ : w * (w * κ) = κ + ε := by rw [hε]; ring
      -- one part equal to one
      have o1 : ∀ σ, Big σ → s ≤ σ.sum → σ.sum ≤ j → rT (1 ::ₘ σ) ≤ κ + ε := fun σ h1 h2 h3 =>
        (rT_one_le hs1 h1.val h2 (ih σ h1 (ne_zero_of_sum (hs1.trans h2)) h3)).trans hwκ
      have o2 : ∀ σ, Big σ → s ≤ σ.sum → σ.sum + 1 ≤ j → rT (1 ::ₘ 1 ::ₘ σ) ≤ κ + ε := fun σ h1 h2 h3 => by
        have := rT_one_le hs1 h1.val h2 (ih σ h1 (ne_zero_of_sum (hs1.trans h2)) (by omega))
        have := rT_one_le hs1 (σ := 1 ::ₘ σ) (val_cons.2 ⟨le_rfl, h1.val⟩) (by rw [Multiset.sum_cons]; omega) this
        rw [← hwwκ]; exact this
      rw [rT_rec (by omega) hρ.val hj2]
      have hΦ := Phi_le (ρ := ρ) (a := a) (B := κ) (ε := ε) ha hκ0 hε0
        (fun c hc => by
          have := sum_erase hc
          have := hρ c hc
          exact ih _ (big_cons.2 ⟨by omega, hρ.erase c⟩) (Multiset.cons_ne_zero) (by rw [Multiset.sum_cons]; omega))
        (by
          split
          · rename_i h
            subst h
            exact o1 ρ hρ (by omega) (by omega)
          · exact ih _ (big_cons.2 ⟨by omega, hρ⟩) (Multiset.cons_ne_zero) (by rw [Multiset.sum_cons]; omega))
        (fun i hi => by
          rw [mem_Ico] at hi
          split
          · rename_i h
            rcases Nat.lt_or_ge a 4 with h4 | h4
            · have : a = 3 := by omega
              subst this
              have : i = 1 := by omega
              subst this
              exact o2 ρ hρ (by omega) (by omega)
            · have hb : Big ((a - 2) ::ₘ ρ) := big_cons.2 ⟨by omega, hρ⟩
              have := o1 _ hb (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.sum_cons]; omega)
              rcases h with rfl | rfl
              · rwa [show a - 1 - 1 = a - 2 by omega]
              · rwa [show a - 1 - (a - 2) = 1 by omega, Multiset.cons_swap]
          · rename_i h
            rw [not_or] at h
            exact ih _ (big_cons.2 ⟨by omega, big_cons.2 ⟨by omega, hρ⟩⟩) (Multiset.cons_ne_zero)
              (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega))
      have h2 := theta_pos hj2
      have h3 := theta_le hj2
      have hcast : ((a + ρ.sum : ℕ) : ℝ) = j + 1 := by rw [hs']; push_cast; ring
      have hcast' : (a : ℝ) + ρ.sum = j + 1 := by rw [← hcast, Nat.cast_add]
      rw [hcast] at h3
      rw [hcast'] at hΦ
      have hεb : ε ≤ 2 / (j : ℝ) * κ := by
        rw [hε]
        refine mul_le_mul_of_nonneg_right ?_ hκ0
        rw [hw, hsR]
        rw [show (1 + 1 / (2 * ((j : ℝ) - 2))) ^ 2 - 1 = (4 * (j - 2) + 1) / (4 * (j - 2) ^ 2) by
          have : (j : ℝ) - 2 ≠ 0 := by linarith
          field_simp; ring]
        rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      have hneg : (0 : ℝ) < 2 * (j + 1) - 3 := by linarith
      calc theta (a + ρ.sum) * Phi rT a ρ ≤ 1 / (2 * ((j : ℝ) + 1) - 3) * ((2 * (j + 1) - 3) * κ + 3 * ε) := by
            refine mul_le_mul h3 hΦ ?_ (by positivity)
            have := rT_nonneg (a ::ₘ ρ)
            rw [rT_rec (by omega) hρ.val hj2] at this
            exact nonneg_of_mul_nonneg_right (by linarith [this]) h2
        _ = κ + 3 / (2 * ((j : ℝ) + 1) - 3) * ε := by field_simp
        _ ≤ κ + 3 / (2 * ((j : ℝ) + 1) - 3) * (2 / (j : ℝ) * κ) := by
            have := mul_le_mul_of_nonneg_left hεb (by positivity : (0 : ℝ) ≤ 3 / (2 * ((j : ℝ) + 1) - 3))
            linarith
        _ ≤ 2 ^ 25 * (1 - 12 / ((j + 1 : ℕ) : ℝ)) := by
            rw [hκ]
            push_cast
            have hj0 : (j : ℝ) ≠ 0 := by linarith
            have hj1 : (j : ℝ) + 1 ≠ 0 := by linarith
            have e : 12 / (j : ℝ) - 12 / (j + 1) = 12 / (j * (j + 1)) := by field_simp; ring
            have e2 : 3 / (2 * ((j : ℝ) + 1) - 3) * (2 / j) ≤ 12 / (j * (j + 1)) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have e3 : 3 / (2 * ((j : ℝ) + 1) - 3) * (2 / j * (2 ^ 25 * (1 - 12 / (j : ℝ)))) ≤
                12 / (j * (j + 1)) * 2 ^ 25 := by
              have h0 : (0 : ℝ) ≤ 3 / (2 * ((j : ℝ) + 1) - 3) * (2 / j) := by positivity
              have h12 : (0 : ℝ) ≤ 12 / (j : ℝ) := by positivity
              calc 3 / (2 * ((j : ℝ) + 1) - 3) * (2 / j * (2 ^ 25 * (1 - 12 / (j : ℝ))))
                  = 3 / (2 * ((j : ℝ) + 1) - 3) * (2 / j) * (2 ^ 25 * (1 - 12 / (j : ℝ))) := by ring
                _ ≤ 3 / (2 * ((j : ℝ) + 1) - 3) * (2 / j) * 2 ^ 25 :=
                    mul_le_mul_of_nonneg_left (by linarith) h0
                _ ≤ _ := mul_le_mul_of_nonneg_right e2 (by positivity)
            rw [← e] at e3
            linarith
  refine ⟨2 ^ 25, by norm_num, fun t ht h0 => ?_⟩
  have h1 := main (max 24 t.sum) (le_max_left _ _) t ht h0 (le_max_right _ _)
  have h2 : (0 : ℝ) ≤ 12 / ((max 24 t.sum : ℕ) : ℝ) := by positivity
  linarith

end

end HamiltonDecompositions.LH
