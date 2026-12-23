module

public import Mathlib

/-! # A bounded degree multigraph with edge expansion, and integral flows on it -/

@[expose] public section

namespace Jackson
open Finset Function

section Perm
variable {k : ℕ}

/-- Number of permutations that map `A` into `W`. -/
def into (W A : Finset (Fin k)) : Finset (Equiv.Perm (Fin k)) := univ.filter fun σ => ∀ a ∈ A, σ a ∈ W

lemma into_insert (W A : Finset (Fin k)) (hW : 0 < k) {b : Fin k} (hb : b ∉ A) :
    ((into W (insert b A)).card : ℝ) ≤ W.card / k * (into W A).card := by
  -- symmetry
  have sym : ∀ c ∈ Aᶜ, ((into W A).filter fun σ => σ c ∈ W).card = (into W (insert b A)).card := fun c hc => by
    have hc' : c ∉ A := mem_compl.1 hc
    refine card_bij (fun σ _ => σ * Equiv.swap b c) (fun σ hσ => ?_) (fun σ _ τ _ h => mul_right_cancel h) (fun τ hτ => ⟨τ * Equiv.swap b c, ?_, ?_⟩)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
      refine mem_filter.2 ⟨mem_univ _, fun a ha => ?_⟩
      rcases mem_insert.1 ha with rfl | ha
      · simpa using h2
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun e : a = b => hb (e ▸ ha)) (fun e : a = c => hc' (e ▸ ha))]
        exact (mem_filter.1 h1).2 a ha
    · have h := (mem_filter.1 hτ).2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun a ha => ?_⟩, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun e : a = b => hb (e ▸ ha)) (fun e : a = c => hc' (e ▸ ha))]
        exact h a (mem_insert_of_mem ha)
      · simpa using h b (mem_insert_self _ _)
    · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have dc : ∑ c ∈ Aᶜ, ((into W A).filter fun σ => σ c ∈ W).card = ∑ σ ∈ into W A, (Aᶜ.filter fun c => σ c ∈ W).card := by
    simp only [card_filter]; exact sum_comm
  rw [sum_congr rfl sym, sum_const, card_compl, Fintype.card_fin, smul_eq_mul] at dc
  have each : ∀ σ ∈ into W A, (Aᶜ.filter fun c => σ c ∈ W).card + A.card = W.card := fun σ hσ => by
    have h := (mem_filter.1 hσ).2
    have h1 : ((univ : Finset (Fin k)).filter fun c => σ c ∈ W).card = W.card := by
      refine card_bij (fun c _ => σ c) (fun c hc => (mem_filter.1 hc).2) (fun _ _ _ _ h => σ.injective h) (fun w hw => ⟨σ.symm w, by simpa using hw, by simp⟩)
    rw [← h1, ← card_union_of_disjoint]
    · congr 1; ext c
      simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
      by_cases hc : c ∈ A
      · simp [hc, h c hc]
      · simp [hc]
    · rw [disjoint_left]; intro c h1 h2; exact (mem_compl.1 (mem_filter.1 h1).1) h2
  have hAk : A.card < k := by
    have := card_lt_card (ssubset_univ_iff.2 fun e : A = univ => hb (e ▸ mem_univ b))
    simpa using this
  rcases (into W A).eq_empty_or_nonempty with he | ⟨σ₀, hσ₀⟩
  · rw [he, sum_empty] at dc
    have : (into W (insert b A)).card = 0 := by
      rcases Nat.mul_eq_zero.1 dc with h | h
      · omega
      · exact h
    rw [this, he]; simp
  have hAW := each σ₀ hσ₀
  have hWk : W.card ≤ k := by simpa using card_le_univ W
  have e2 : (k - A.card) * (into W (insert b A)).card = (into W A).card * (W.card - A.card) := by
    rw [dc, ← smul_eq_mul, ← sum_const]; exact sum_congr rfl fun σ hσ => by have := each σ hσ; omega
  have e3 : ((k:ℝ) - A.card) * (into W (insert b A)).card = (into W A).card * (W.card - A.card) := by
    rw [← Nat.cast_sub hAk.le, ← Nat.cast_sub (by omega : A.card ≤ W.card)]; exact_mod_cast e2
  have k0 : (0:ℝ) < k := by exact_mod_cast hW
  have ka : (0:ℝ) < k - A.card := by rw [sub_pos]; exact_mod_cast hAk
  have i0 : (0:ℝ) ≤ (into W A).card := Nat.cast_nonneg _
  have a0 : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
  have wk : (W.card : ℝ) ≤ k := by exact_mod_cast hWk
  refine le_of_mul_le_mul_left ?_ ka
  rw [e3, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ k0]
  have : ((W.card : ℝ) - A.card) * k ≤ (k - A.card) * W.card := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this i0]

lemma into_le (W A : Finset (Fin k)) (hW : 0 < k) : ((into W A).card : ℝ) ≤ (W.card / k : ℝ) ^ A.card * k.factorial := by
  induction A using Finset.induction_on with
  | empty =>
    have : (into W ∅).card ≤ k.factorial := (card_le_univ _).trans (by rw [Fintype.card_perm, Fintype.card_fin])
    simpa using (by exact_mod_cast this : ((into W ∅).card : ℝ) ≤ k.factorial)
  | @insert b A hb ih =>
    refine (into_insert W A hW hb).trans ?_
    rw [card_insert_of_notMem hb, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

/-- Points of `W` that stay in `W`. -/
def stay (W : Finset (Fin k)) (σ : Equiv.Perm (Fin k)) : Finset (Fin k) := W.filter fun a => σ a ∈ W

lemma mgf_stay (W : Finset (Fin k)) (hW : 0 < k) {u : ℝ} (hu : 0 ≤ u) :
    ∑ σ : Equiv.Perm (Fin k), (1 + u) ^ (stay W σ).card ≤ (1 + u * (W.card / k)) ^ W.card * k.factorial := by
  have h1 : ∀ σ : Equiv.Perm (Fin k), (1 + u) ^ (stay W σ).card = ∑ A ∈ W.powerset, if σ ∈ into W A then u ^ A.card else 0 := fun σ => by
    have := Finset.sum_pow_mul_eq_add_pow u 1 (stay W σ)
    simp only [one_pow, mul_one] at this
    rw [add_comm, ← this, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [mem_powerset, mem_filter, into, mem_univ, true_and, stay]
    constructor
    · intro h; exact ⟨fun a ha => (mem_filter.1 (h ha)).1, fun a ha => (mem_filter.1 (h ha)).2⟩
    · rintro ⟨h1, h2⟩ a ha; exact mem_filter.2 ⟨h1 ha, h2 a ha⟩
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ A ∈ W.powerset, ∑ σ : Equiv.Perm (Fin k), (if σ ∈ into W A then u ^ A.card else 0) ≤ (u * (W.card / k)) ^ A.card * k.factorial := fun A _ => by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_pow, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (into_le W A hW) (by positivity)
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [← sum_mul]; congr 1
  have := Finset.sum_pow_mul_eq_add_pow (u * (W.card / k)) 1 W
  simp only [one_pow, mul_one] at this
  rw [this, add_comm]

end Perm

/-- A multigraph on `Fin k` with `12 k` arrows and edge expansion one. -/
theorem expander (k : ℕ) (hk : 0 < k) : ∃ σ : Fin 12 → Equiv.Perm (Fin k), ∀ W : Finset (Fin k), 2 * W.card ≤ k →
    W.card ≤ ((univ : Finset (Fin 12 × Fin k)).filter fun p => p.2 ∈ W ∧ σ p.1 p.2 ∉ W).card := by
  classical
  by_contra hc
  push Not at hc
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  -- a bad set for every choice
  let u : Finset (Fin k) → ℝ := fun W => 12 * k / W.card
  let wt : Finset (Fin k) → ℝ := fun W => (1 + u W) ^ (11 * W.card)
  let good : Finset (Finset (Fin k)) := univ.filter fun W => 2 * W.card ≤ k ∧ 0 < W.card
  have key : ∀ σ : Fin 12 → Equiv.Perm (Fin k), (1:ℝ) ≤ ∑ W ∈ good, (∏ l, (1 + u W) ^ (stay W (σ l)).card) / wt W := fun σ => by
    obtain ⟨W, h1, h2⟩ := hc σ
    have hW : W ∈ good := mem_filter.2 ⟨mem_univ _, h1, by omega⟩
    have hpos : ∀ W, 0 ≤ u W := fun W => by positivity
    refine le_trans ?_ (single_le_sum (f := fun W => (∏ l, (1 + u W) ^ (stay W (σ l)).card) / wt W)
      (fun W _ => div_nonneg (prod_nonneg fun l _ => pow_nonneg (by linarith [hpos W]) _) (pow_nonneg (by linarith [hpos W]) _)) hW)
    rw [le_div_iff₀ (pow_pos (by linarith [hpos W]) _), one_mul, prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ (by linarith [hpos W]) ?_
    have e : ((univ : Finset (Fin 12 × Fin k)).filter fun p => p.2 ∈ W ∧ σ p.1 p.2 ∉ W).card = ∑ l, (W.filter fun a => σ l a ∉ W).card := by
      rw [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      rw [← card_filter]; congr 1; ext a; simp
    have e2 : ∑ l, (stay W (σ l)).card + ∑ l, (W.filter fun a => σ l a ∉ W).card = 12 * W.card := by
      
      have h3 : ∀ l, (stay W (σ l)).card + (W.filter fun a => σ l a ∉ W).card = W.card := fun l => card_filter_add_card_filter_not (s := W) (fun a => σ l a ∈ W)
      rw [← sum_add_distrib, sum_congr rfl fun l _ => h3 l]; simp
    omega
  have total : ((k.factorial : ℝ)) ^ 12 ≤ ∑ W ∈ good, ((1 + u W * (W.card / k)) ^ W.card * k.factorial) ^ 12 / wt W := by
    have h1 : ((k.factorial : ℝ)) ^ 12 = ∑ _σ : Fin 12 → Equiv.Perm (Fin k), (1:ℝ) := by
      simp [Fintype.card_perm]
    rw [h1]
    refine (sum_le_sum fun σ _ => key σ).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun W hW => ?_
    have hpos : 0 ≤ u W := by positivity
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
    have h2 := (Finset.prod_univ_sum (fun _ : Fin 12 => (univ : Finset (Equiv.Perm (Fin k)))) fun _ σ => (1 + u W) ^ (stay W σ).card)
    rw [Fintype.piFinset_univ] at h2
    rw [← h2, prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg (by linarith) _) (mgf_stay W hk hpos) 12
  have f0 : (0:ℝ) < (k.factorial : ℝ) ^ 12 := by positivity
  -- each term
  have term : ∀ W ∈ good, ((1 + u W * (W.card / k)) ^ W.card * k.factorial) ^ 12 / wt W ≤
      (k.factorial : ℝ) ^ 12 * ((13:ℝ) ^ 12 * ((W.card : ℝ) / (12 * k)) ^ 11) ^ W.card := fun W hW => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hW
    have w0 : (0:ℝ) < W.card := by exact_mod_cast h2
    have e1 : u W * (W.card / k) = 12 := by simp only [u]; field_simp
    have u0 : 0 < u W := by positivity
    rw [e1, div_le_iff₀ (pow_pos (by linarith) _)]
    have e2 : ((W.card : ℝ) / (12 * k)) = 1 / u W := by simp only [u]; field_simp
    have e3 : (1:ℝ) ≤ (1 / u W * (1 + u W)) ^ (11 * W.card) := by
      refine one_le_pow₀ ?_
      rw [mul_add, mul_one, one_div_mul_cancel u0.ne']; have : 0 < 1 / u W := by positivity
      linarith
    have e4 : (((13:ℝ) ^ 12 * (1 / u W) ^ 11) ^ W.card) * wt W = (13 ^ 12) ^ W.card * (1 / u W * (1 + u W)) ^ (11 * W.card) := by
      simp only [wt]; rw [mul_pow, mul_pow _ _ (11 * W.card), ← pow_mul (1 / u W) 11]; ring
    rw [e2, mul_assoc, e4]
    have e5 : ((1 + 12 : ℝ) ^ W.card * k.factorial) ^ 12 = (k.factorial : ℝ) ^ 12 * (13 ^ 12) ^ W.card := by
      rw [mul_pow, ← pow_mul, ← pow_mul]; norm_num; ring
    rw [e5]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) e3) (by positivity)
  have t2 := total.trans (sum_le_sum term)
  rw [← mul_sum] at t2
  have t3 : (1:ℝ) ≤ ∑ W ∈ good, ((13:ℝ) ^ 12 * ((W.card : ℝ) / (12 * k)) ^ 11) ^ W.card := by
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_left h f0; linarith
  -- group by cardinality
  have t4 : ∑ W ∈ good, ((13:ℝ) ^ 12 * ((W.card : ℝ) / (12 * k)) ^ 11) ^ W.card ≤ ∑ x ∈ range k, (1 / 3 : ℝ) ^ (x + 1) := by
    rw [← sum_fiberwise_of_maps_to (s := good) (t := range k) (g := fun W => W.card - 1) (fun W hW => by
      have := (mem_filter.1 hW).2; exact mem_range.2 (by omega))]
    refine sum_le_sum fun x hx => ?_
    by_cases hx2 : 2 * (x + 1) ≤ k
    swap
    · rw [filter_eq_empty_iff.2 fun W hW h => ?_]
      · simp
      · have := (mem_filter.1 hW).2; omega
    have c1 : ∀ W ∈ good.filter (fun W => W.card - 1 = x), ((13:ℝ) ^ 12 * ((W.card : ℝ) / (12 * k)) ^ 11) ^ W.card =
        ((13:ℝ) ^ 12 * (((x + 1 : ℕ) : ℝ) / (12 * k)) ^ 11) ^ (x + 1) := fun W hW => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hW
      have := (mem_filter.1 h1).2
      rw [show W.card = x + 1 by omega]
    rw [sum_congr rfl c1, sum_const, nsmul_eq_mul]
    have c2 : ((good.filter fun W => W.card - 1 = x).card : ℝ) ≤ (k.choose (x + 1) : ℝ) := by
      have : (good.filter fun W => W.card - 1 = x) ⊆ powersetCard (x + 1) univ := fun W hW => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hW
        have := (mem_filter.1 h1).2
        exact mem_powersetCard.2 ⟨subset_univ _, by omega⟩
      have := card_le_card this
      rw [card_powersetCard, card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    set m := x + 1 with hm
    have m0 : (0:ℝ) < m := by rw [hm]; positivity
    have c3 : (k.choose m : ℝ) ≤ (3 * k / m) ^ m := by
      have a1 : (k.choose m : ℝ) ≤ k ^ m / m.factorial := Nat.choose_le_pow_div m k
      refine a1.trans ?_
      have a2 : (m:ℝ) ^ m / m.factorial ≤ Real.exp m := Real.pow_div_factorial_le_exp _ m0.le _
      have a3 : Real.exp m ≤ 3 ^ m := by
        rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
      have a4 : (m:ℝ) ^ m / m.factorial ≤ 3 ^ m := a2.trans a3
      rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
      calc (k:ℝ) ^ m / m.factorial * m ^ m = k ^ m * (m ^ m / m.factorial) := by ring
        _ ≤ k ^ m * 3 ^ m := mul_le_mul_of_nonneg_left a4 (by positivity)
        _ = _ := by ring
    have n0 : (0:ℝ) ≤ ((13:ℝ) ^ 12 * ((m : ℝ) / (12 * k)) ^ 11) := by positivity
    refine (mul_le_mul_of_nonneg_right (c2.trans c3) (by positivity)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    -- numbers
    have r1 : (m:ℝ) / k ≤ 1 / 2 := by
      rw [div_le_div_iff₀ k0 (by norm_num)]; have : ((2 * m : ℕ) : ℝ) ≤ k := by exact_mod_cast hx2
      push_cast at this; linarith
    have r0 : (0:ℝ) < (m:ℝ) / k := by positivity
    have e : 3 * (k:ℝ) / m * (13 ^ 12 * ((m:ℝ) / (12 * k)) ^ 11) = 3 * 13 ^ 12 / 12 ^ 11 * ((m:ℝ) / k) ^ 10 := by
      field_simp
    rw [e]
    have : ((m:ℝ) / k) ^ 10 ≤ (1 / 2) ^ 10 := pow_le_pow_left₀ r0.le r1 10
    calc 3 * (13:ℝ) ^ 12 / 12 ^ 11 * ((m:ℝ) / k) ^ 10 ≤ 3 * 13 ^ 12 / 12 ^ 11 * (1 / 2) ^ 10 := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 / 3 := by norm_num
  have t5 : ∑ x ∈ range k, (1 / 3 : ℝ) ^ (x + 1) < 1 := by
    have : ∀ n : ℕ, ∑ x ∈ range n, (1 / 3 : ℝ) ^ (x + 1) = 1 / 2 * (1 - (1 / 3) ^ n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; ring
    rw [this]; have : (0:ℝ) < (1 / 3) ^ k := by positivity
    linarith
  linarith

/-- Net outflow. -/
def net {ρ : Type*} [Fintype ρ] {k : ℕ} (src dst : ρ → Fin k) (φ : ρ → ℤ) (B : Fin k) : ℤ :=
  ∑ r, ((if src r = B then φ r else 0) - (if dst r = B then φ r else 0))

/-- Points reachable in `n` steps along arrows that are not saturated. -/
def Reach {ρ : Type*} {k : ℕ} (src dst : ρ → Fin k) (φ : ρ → ℤ) (z : ℤ) (B : Fin k) : ℕ → Fin k → Prop
  | 0, C => C = B
  | n + 1, C => Reach src dst φ z B n C ∨ ∃ r, (Reach src dst φ z B n (src r) ∧ dst r = C ∧ φ r < z) ∨ (Reach src dst φ z B n (dst r) ∧ src r = C ∧ -z < φ r)

/-- Augmentation along a shortest path. -/
lemma augment {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {k : ℕ} (src dst : ρ → Fin k) (φ : ρ → ℤ) {z : ℤ} (hφ : ∀ r, |φ r| ≤ z) (B : Fin k) (n : ℕ) :
    ∀ C, Reach src dst φ z B n C → ∃ φ' : ρ → ℤ, (∀ r, |φ' r| ≤ z) ∧
      (∀ D, net src dst φ' D = net src dst φ D + (if D = B then 1 else 0) - (if D = C then 1 else 0)) ∧
      ∀ r, φ' r ≠ φ r → Reach src dst φ z B n (src r) ∧ Reach src dst φ z B n (dst r) := by
  induction n with
  | zero =>
    rintro C rfl
    exact ⟨φ, hφ, fun D => by ring, fun r h => absurd rfl h⟩
  | succ n ih =>
    intro C hC
    by_cases h0 : Reach src dst φ z B n C
    · obtain ⟨φ', a, b, c⟩ := ih C h0
      exact ⟨φ', a, b, fun r h => ⟨Or.inl (c r h).1, Or.inl (c r h).2⟩⟩
    have upd : ∀ (φ' : ρ → ℤ) (r : ρ) (v : ℤ) (D : Fin k), net src dst (update φ' r v) D =
        net src dst φ' D + ((if src r = D then v - φ' r else 0) - (if dst r = D then v - φ' r else 0)) := fun φ' r v D => by
      unfold net
      rw [← add_sum_erase _ _ (mem_univ r), ← add_sum_erase univ (fun r => (if src r = D then φ' r else 0) - if dst r = D then φ' r else 0) (mem_univ r),
        update_self, sum_congr rfl fun x hx => by rw [update_of_ne (ne_of_mem_erase hx)]]
      split_ifs <;> ring
    rcases hC with hC | ⟨r, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact absurd hC h0
    · obtain ⟨φ', a, b, c⟩ := ih _ h1
      have same : φ' r = φ r := by by_contra h; exact h0 (h2 ▸ (c r h).2)
      refine ⟨update φ' r (φ' r + 1), fun r' => ?_, fun D => ?_, fun r' h => ?_⟩
      · by_cases hr : r' = r
        · subst hr; rw [update_self, same, abs_le]; have := abs_le.1 (hφ r'); constructor <;> omega
        · rw [update_of_ne hr]; exact a r'
      · rw [upd, b, h2]
        have e1 : (if src r = D then φ' r + 1 - φ' r else 0) = if D = src r then (1:ℤ) else 0 := by
          by_cases h : D = src r
          · rw [if_pos h.symm, if_pos h]; ring
          · rw [if_neg (Ne.symm h), if_neg h]
        have e2 : (if C = D then φ' r + 1 - φ' r else 0) = if D = C then (1:ℤ) else 0 := by
          by_cases h : D = C
          · rw [if_pos h.symm, if_pos h]; ring
          · rw [if_neg (Ne.symm h), if_neg h]
        rw [e1, e2]; split_ifs <;> ring
      · by_cases hr : r' = r
        · subst hr; exact ⟨Or.inl h1, Or.inr ⟨r', Or.inl ⟨h1, rfl, h3⟩⟩⟩
        · rw [update_of_ne hr] at h; exact ⟨Or.inl (c r' h).1, Or.inl (c r' h).2⟩
    · obtain ⟨φ', a, b, c⟩ := ih _ h1
      have same : φ' r = φ r := by by_contra h; exact h0 (h2 ▸ (c r h).1)
      refine ⟨update φ' r (φ' r - 1), fun r' => ?_, fun D => ?_, fun r' h => ?_⟩
      · by_cases hr : r' = r
        · subst hr; rw [update_self, same, abs_le]; have := abs_le.1 (hφ r'); constructor <;> omega
        · rw [update_of_ne hr]; exact a r'
      · rw [upd, b, h2]
        have e1 : (if dst r = D then φ' r - 1 - φ' r else 0) = if D = dst r then (-1:ℤ) else 0 := by
          by_cases h : D = dst r
          · rw [if_pos h.symm, if_pos h]; ring
          · rw [if_neg (Ne.symm h), if_neg h]
        have e2 : (if C = D then φ' r - 1 - φ' r else 0) = if D = C then (-1:ℤ) else 0 := by
          by_cases h : D = C
          · rw [if_pos h.symm, if_pos h]; ring
          · rw [if_neg (Ne.symm h), if_neg h]
        rw [e1, e2]; split_ifs <;> ring
      · by_cases hr : r' = r
        · subst hr; exact ⟨Or.inr ⟨r', Or.inr ⟨h1, rfl, h3⟩⟩, Or.inl h1⟩
        · rw [update_of_ne hr] at h; exact ⟨Or.inl (c r' h).1, Or.inl (c r' h).2⟩

/-- **Integral flows** on a multigraph with edge expansion one. -/
theorem integral_flow {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {k : ℕ} (src dst : ρ → Fin k)
    (hexp : ∀ W : Finset (Fin k), 2 * W.card ≤ k → W.card ≤ (univ.filter fun r => src r ∈ W ∧ dst r ∉ W).card)
    (hexp' : ∀ W : Finset (Fin k), 2 * W.card ≤ k → W.card ≤ (univ.filter fun r => src r ∉ W ∧ dst r ∈ W).card)
    (β : Fin k → ℤ) (z : ℕ) (hβ : ∀ B, |β B| ≤ z) (h0 : ∑ B, β B = 0) :
    ∃ φ : ρ → ℤ, (∀ r, |φ r| ≤ z) ∧ ∀ B, net src dst φ B = β B := by
  classical
  -- minimize the defect
  let G : Set (ρ → ℤ) := {φ | ∀ r, |φ r| ≤ z}
  let defect : (ρ → ℤ) → ℕ := fun φ => ∑ B, (β B - net src dst φ B).natAbs
  obtain ⟨φ, hφ, hmin⟩ : ∃ φ ∈ G, ∀ φ' ∈ G, defect φ ≤ defect φ' := by
    have hne : (defect '' G).Nonempty := ⟨_, 0, by simp [G], rfl⟩
    obtain ⟨φ, h1, h2⟩ := Nat.sInf_mem hne
    exact ⟨φ, h1, fun φ' h => by rw [h2]; exact Nat.sInf_le ⟨φ', h, rfl⟩⟩
  have tot : ∀ φ : ρ → ℤ, ∑ B, net src dst φ B = 0 := fun φ => by
    unfold net; rw [sum_comm]
    refine sum_eq_zero fun r _ => ?_
    rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]; simp
  refine ⟨φ, hφ, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨B₀, hB₀⟩ := hne
  have s0 : ∑ B, (β B - net src dst φ B) = 0 := by rw [sum_sub_distrib, h0, tot, sub_zero]
  obtain ⟨B, hB⟩ : ∃ B, 0 < β B - net src dst φ B := by
    by_contra hc
    push Not at hc
    have := (sum_eq_zero_iff_of_nonpos fun B _ => hc B).1 s0 B₀ (mem_univ _)
    exact hB₀ (by omega)
  -- the reachable set
  let W : Finset (Fin k) := univ.filter fun C => ∃ n, Reach src dst φ z B n C
  have BW : B ∈ W := mem_filter.2 ⟨mem_univ _, 0, rfl⟩
  have hW : ∀ C ∈ W, 0 ≤ β C - net src dst φ C := fun C hC => by
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ := (mem_filter.1 hC).2
    obtain ⟨φ', a, b, -⟩ := augment src dst φ hφ B n C hn
    have hCB : C ≠ B := fun e => by rw [e] at hneg; omega
    refine absurd (hmin φ' a) (not_le.2 (sum_lt_sum (fun D _ => ?_) ⟨B, mem_univ _, ?_⟩))
    · rw [b D]
      by_cases h1 : D = B
      · rw [if_pos h1, if_neg fun e : D = C => hCB (e.symm.trans h1)]; rw [h1]; omega
      · rw [if_neg h1]
        by_cases h2 : D = C
        · rw [if_pos h2, h2]; omega
        · rw [if_neg h2]; simp
    · rw [b B, if_pos rfl, if_neg hCB.symm]; omega
  have out : ∀ r, src r ∈ W → dst r ∉ W → φ r = z := fun r h1 h2 => by
    by_contra h
    obtain ⟨n, hn⟩ := (mem_filter.1 h1).2
    have := (abs_le.1 (hφ r)).2
    exact h2 (mem_filter.2 ⟨mem_univ _, n + 1, Or.inr ⟨r, Or.inl ⟨hn, rfl, by omega⟩⟩⟩)
  have inn : ∀ r, src r ∉ W → dst r ∈ W → φ r = -z := fun r h1 h2 => by
    by_contra h
    obtain ⟨n, hn⟩ := (mem_filter.1 h2).2
    have := (abs_le.1 (hφ r)).1
    exact h1 (mem_filter.2 ⟨mem_univ _, n + 1, Or.inr ⟨r, Or.inr ⟨hn, rfl, by omega⟩⟩⟩)
  have netW : ∑ C ∈ W, net src dst φ C = z * (univ.filter fun r => src r ∈ W ∧ dst r ∉ W).card + z * (univ.filter fun r => src r ∉ W ∧ dst r ∈ W).card := by
    unfold net
    rw [sum_comm, card_filter, card_filter]
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]
    by_cases h1 : src r ∈ W <;> by_cases h2 : dst r ∈ W
    · simp [h1, h2]
    · simp [h1, h2, out r h1 h2]
    · simp [h1, h2, inn r h1 h2]
    · simp [h1, h2]
  have pos : 0 < ∑ C ∈ W, (β C - net src dst φ C) := lt_of_lt_of_le hB (single_le_sum (f := fun C => β C - net src dst φ C) hW BW)
  rw [sum_sub_distrib, netW] at pos
  have z0 : (0:ℤ) ≤ z := Int.natCast_nonneg _
  by_cases hs : 2 * W.card ≤ k
  · have h1 := hexp W hs
    have h2 : ∑ C ∈ W, β C ≤ z * W.card := by
      refine (sum_le_card_nsmul W β z fun C _ => (abs_le.1 (hβ C)).2).trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm]))
    have h3 : (z:ℤ) * W.card ≤ z * (univ.filter fun r => src r ∈ W ∧ dst r ∉ W).card := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) z0
    have h4 : (0:ℤ) ≤ z * (univ.filter fun r => src r ∉ W ∧ dst r ∈ W).card := by positivity
    omega
  · have hc := card_add_card_compl W
    rw [Fintype.card_fin] at hc
    have h1 := hexp' Wᶜ (by omega)
    simp only [mem_compl, not_not] at h1
    have h5 : ∑ C ∈ W, β C = -∑ C ∈ Wᶜ, β C := by have := sum_add_sum_compl W β; omega
    have h2 : -∑ C ∈ Wᶜ, β C ≤ z * (Wᶜ).card := by
      rw [← sum_neg_distrib]
      refine (sum_le_card_nsmul Wᶜ (fun C => -β C) z fun C _ => by have := (abs_le.1 (hβ C)).1; omega).trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm]))
    have h3 : (z:ℤ) * (Wᶜ).card ≤ z * (univ.filter fun r => src r ∈ W ∧ dst r ∉ W).card := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) z0
    have h4 : (0:ℤ) ≤ z * (univ.filter fun r => src r ∉ W ∧ dst r ∈ W).card := by positivity
    omega

end Jackson
