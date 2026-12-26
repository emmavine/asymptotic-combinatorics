module

public import Discrepancy.Matching
public import Intercalates.Process

/-!
# Lemma 2: the row by row construction is spread

A set of prescribed entries, at most `n / 2` in each of the first `n / 1000` rows, has probability at most
`(3 / n) ^ h`.
-/

@[expose] public section


namespace Discrepancy

open Finset Equiv Intercalates

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {d : ℕ}

/-- The indicator of the matchings which contain the edges `S`. -/
def has (S : Finset (Fin n × Fin n)) (σ : Perm (Fin n)) : ℝ := if ∀ p ∈ S, σ p.1 = p.2 then 1 else 0

theorem has_nonneg (S : Finset (Fin n × Fin n)) (σ : Perm (Fin n)) : 0 ≤ has S σ := by
  unfold has; split_ifs <;> norm_num

theorem av_has_le (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) :
    ∀ (k : ℕ) (S : Finset (Fin n × Fin n)) (A B : Finset (Fin n)), S.card = k → A.card = B.card →
      n + 2 * k ≤ 2 * A.card → (∀ p ∈ S, p.1 ∈ A) → av G A B (has S) ≤ (3 / (n : ℝ)) ^ k := by
  intro k
  induction k with
  | zero =>
    intro S A B hS _ _ _
    rw [pow_zero]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun σ _ => ?_
    unfold has; split_ifs <;> norm_num
  | succ k ih =>
    intro S A B hS card size inA
    have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    by_cases ex : ∃ σ ∈ pms G A B, ∀ p ∈ S, σ p.1 = p.2
    swap
    · have : ∑ σ ∈ pms G A B, has S σ = 0 := sum_eq_zero fun σ hσ => if_neg fun all => ex ⟨σ, hσ, all⟩
      unfold av
      rw [this, zero_div]; positivity
    obtain ⟨σ₀, hσ₀, all⟩ := ex
    obtain ⟨⟨a, b⟩, hp⟩ := card_pos.1 (show 0 < S.card by omega)
    have ha : a ∈ A := inA _ hp
    have e0 : σ₀ a = b := all _ hp
    have hb : b ∈ B := e0 ▸ apply_mem hσ₀ ha
    have g : G a b := e0 ▸ (mem_pms.1 hσ₀).2 a ha
    set S' := S.erase (a, b) with hS'
    have cS : S'.card = k := by rw [hS', card_erase_of_mem hp]; omega
    have col : ∀ p ∈ S', p.1 ≠ a := by
      intro p hp' e
      obtain ⟨ne, m⟩ := mem_erase.1 hp'
      refine ne (Prod.ext e ?_)
      rw [← all p m, e, e0]
    have hf : ∀ σ τ : Perm (Fin n), (∀ c ∈ A.erase a, σ c = τ c) → has S' σ = has S' τ := by
      intro σ τ h
      unfold has
      refine if_congr (forall₂_congr fun p hp' => ?_) rfl rfl
      rw [h p.1 (mem_erase.2 ⟨col p hp', inA p (mem_erase.1 hp').2⟩)]
    have split : ∑ σ ∈ pms G A B, has S σ = ∑ σ ∈ fib G A B a b, has S' σ := by
      unfold fib
      rw [sum_filter]
      refine sum_congr rfl fun σ _ => ?_
      have iff : (∀ p ∈ S, σ p.1 = p.2) ↔ σ a = b ∧ ∀ p ∈ S', σ p.1 = p.2 := by
        constructor
        · intro h
          exact ⟨h _ hp, fun p hp' => h p (mem_erase.1 hp').2⟩
        · rintro ⟨h1, h2⟩ p hp'
          by_cases e : p = (a, b)
          · rw [e]; exact h1
          · exact h2 p (mem_erase.2 ⟨e, hp'⟩)
      unfold has
      by_cases h : σ a = b
      · rw [if_pos h]
        exact if_congr (iff.trans (and_iff_right h)) rfl rfl
      · rw [if_neg h, if_neg fun q => h (iff.1 q).1]
    have F0 := factor_pos (B := B) (b := b) hb
    have er := sum_erase ha hb card g (has S') hf
    have ce := card_erase_pms (G := G) ha hb card g
    have inA' : ∀ p ∈ S', p.1 ∈ A.erase a := fun p hp' =>
      mem_erase.2 ⟨col p hp', inA p (mem_erase.1 hp').2⟩
    have IH := ih S' (A.erase a) (B.erase b) cS (by rw [card_erase_of_mem ha, card_erase_of_mem hb, card])
      (by rw [card_erase_of_mem ha]; have := card_pos.2 ⟨a, ha⟩; omega) inA'
    have T0 : (0 : ℝ) < (pms G A B).card := by exact_mod_cast card_pos.2 ⟨σ₀, hσ₀⟩
    have le : ((fib G A B a b).card : ℝ) ≤ 3 / n * (pms G A B).card := by
      have c := card_fib_mul (A := A) (B := B) D ha hb g
      have q : n ≤ 3 * (A.card - 1 - 2 * d) := by omega
      have h : (fib G A B a b).card * n ≤ 3 * (pms G A B).card :=
        calc (fib G A B a b).card * n ≤ (fib G A B a b).card * (3 * (A.card - 1 - 2 * d)) :=
              Nat.mul_le_mul_left _ q
          _ = 3 * ((fib G A B a b).card * (A.card - 1 - 2 * d)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ c
      have h' : ((fib G A B a b).card : ℝ) * n ≤ 3 * (pms G A B).card := by exact_mod_cast h
      rw [div_mul_eq_mul_div, le_div_iff₀ n0]
      exact h'
    have fbound : ∑ σ ∈ fib G A B a b, has S' σ ≤ (3 / (n : ℝ)) ^ k * (fib G A B a b).card := by
      rcases Nat.eq_zero_or_pos (fib G A B a b).card with z | z
      · rw [card_eq_zero.1 z]; simp
      have z' : (0 : ℝ) < (fib G A B a b).card := by exact_mod_cast z
      unfold av at IH
      rw [er, ce, mul_div_mul_left _ _ F0.ne', div_le_iff₀ z'] at IH
      exact IH
    unfold av
    rw [split, div_le_iff₀ T0, pow_succ, mul_assoc]
    exact fbound.trans (mul_le_mul_of_nonneg_left le (by positivity))

/-- In a whole row. -/
theorem ex_has_le {t : ℕ} (host : IsHost G n t) (hn : 1000 ≤ n) (ht : 1000 * t ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : 2 * S.card ≤ n) : ex G (has S) ≤ (3 / (n : ℝ)) ^ S.card := by
  have D : Deg G t := by
    refine ⟨fun c => le_of_eq ?_, fun s => le_of_eq ?_⟩
    · exact host.col c
    · exact host.sym s
  have h := av_has_le D hn ht S.card S univ univ rfl rfl (by rw [card_univ, Fintype.card_fin]; omega)
    fun p _ => mem_univ _
  have e : ex G (has S) = av G univ univ (has S) := by
    have p : pms G univ univ = matchings G := by
      ext σ
      simp [mem_pms, matchings]
    unfold av Intercalates.ex
    rw [p]
  rw [e]; exact h

/-- **Lemma 2.** -/
theorem spread (hn : 1000 ≤ n) (S : ℕ → Finset (Fin n × Fin n)) (hS : ∀ i, 2 * (S i).card ≤ n) :
    ∀ k, 1000 * k ≤ n → (qKern n).E k (fun h => if ∀ i < k, ∀ p ∈ S i, row h i p.1 = p.2 then (1 : ℝ) else 0) [] ≤
      (3 / (n : ℝ)) ^ ∑ i ∈ range k, (S i).card := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Schedules.Kern.E_zero]
    simp
  | succ k ih =>
    intro hk
    have IH := ih (by omega)
    set q : ℝ := (3 / (n : ℝ)) ^ (S k).card with hq
    have q0 : 0 ≤ q := by positivity
    have step : (qKern n).E (k + 1) (fun h => if ∀ i < k + 1, ∀ p ∈ S i, row h i p.1 = p.2 then (1 : ℝ) else 0) [] ≤
        (qKern n).E k (fun h => q * if ∀ i < k, ∀ p ∈ S i, row h i p.1 = p.2 then (1 : ℝ) else 0) [] := by
      rw [Schedules.Kern.E_succ']
      refine E_mono_rect (T := k) (by omega) fun h len rect => ?_
      have host := isHost_of_rect rect
      rw [len] at host
      have ne : (nextSet h).Nonempty := matchings_nonempty (isHost_of_rect rect) (by omega)
      have m : ∑ a, (qKern n).p h a • (if ∀ i < k + 1, ∀ p ∈ S i, row (h ++ [a]) i p.1 = p.2 then (1 : ℝ) else 0) =
          (qKern n).mean (fun a => if ∀ i < k + 1, ∀ p ∈ S i, row (h ++ [a]) i p.1 = p.2 then (1 : ℝ) else 0) h := rfl
      rw [m, mean_ex ne]
      have e : (fun a => if ∀ i < k + 1, ∀ p ∈ S i, row (h ++ [a]) i p.1 = p.2 then (1 : ℝ) else 0) =
          fun a => (if ∀ i < k, ∀ p ∈ S i, row h i p.1 = p.2 then (1 : ℝ) else 0) * has (S k) a := by
        funext a
        have old : ∀ i < k, row (h ++ [a]) i = row h i := fun i hi => row_append [a] (len.symm ▸ hi)
        have new : row (h ++ [a]) k = a := by
          unfold row
          rw [List.getD_eq_getElem _ _ (by simp [len]), List.getElem_append_right (by omega)]
          simp [len]
        unfold has
        rw [ite_zero_mul_ite_zero, mul_one]
        refine if_congr ?_ rfl rfl
        constructor
        · intro H
          refine ⟨fun i hi p hp => ?_, fun p hp => ?_⟩
          · rw [← old i hi]; exact H i (by omega) p hp
          · have := H k (by omega) p hp
            rwa [new] at this
        · rintro ⟨H1, H2⟩ i hi p hp
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · rw [old i hi]; exact H1 i hi p hp
          · rw [new]; exact H2 p hp
      rw [e, ex_const_mul, mul_comm q]
      refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
      exact ex_has_le host hn (by omega) (hS k)
    refine step.trans ?_
    rw [Schedules.Kern.E_mul]
    refine (mul_le_mul_of_nonneg_left IH q0).trans (le_of_eq ?_)
    rw [hq, sum_range_succ, pow_add, mul_comm]

end Discrepancy
