module

public import HamBip.Cross.Given

/-!
# The probability of avoiding a set of edges

`avoid_le`: among the bijections which close `r₁` and `r₂`, a proportion at most `exp (-|E|/κ) + (small)` avoids the set `E`. Bonferroni's
inequality with `2 J + 1` terms; the numbers of the pairs (bijection, `i` edges of `E`) satisfy a recursion by `sum_given`.
-/

@[expose] public section

namespace HamBip.Cross

open Finset Equiv
open HamBip.Dec
open scoped Classical

noncomputable section

/-- Bonferroni, an even number of terms after the first one. -/
theorem bonf (N J : ℕ) : (if N = 0 then (1 : ℝ) else 0) ≤ ∑ i ∈ range (2 * J + 1), (-1) ^ i * (N.choose i : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [if_pos rfl, sum_range_succ']
    simp [Nat.choose_zero_succ]
  · rw [if_neg hN.ne']
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have e : ∀ m : ℕ, ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((M + 1).choose i : ℝ) = (-1) ^ m * (M.choose m : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring
    rw [e, pow_mul]; norm_num

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The number of the edges of `E` in `σ`. -/
def hitN (E : Finset (X × Y)) (σ : X ≃ Y) : ℕ := (E.filter fun e => σ e.1 = e.2).card

/-- The bijections which close `r₁` and `r₂`, with `i` of their edges in `E`. -/
def Mi (r₁ r₂ : Y ≃ X) (E : Finset (X × Y)) (i : ℕ) : ℝ := ∑ S ∈ E.powersetCard i, ((pre r₁ r₂ S).card : ℝ)

theorem Mi_eq (r₁ r₂ : Y ≃ X) (E : Finset (X × Y)) (i : ℕ) : Mi r₁ r₂ E i = ∑ σ ∈ Clo r₁ r₂, ((hitN E σ).choose i : ℝ) := by
  have e : ∀ σ, ((hitN E σ).choose i : ℝ) = ∑ S ∈ E.powersetCard i, if ∀ e ∈ S, σ e.1 = e.2 then (1 : ℝ) else 0 := by
    intro σ
    unfold hitN
    rw [← card_powersetCard, sum_boole]
    congr 2
    ext S
    rw [mem_powersetCard, mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, fun e he => (mem_filter.1 (h.1 he)).2⟩,
      fun h => ⟨fun e he => mem_filter.2 ⟨h.1.1 he, h.2 e he⟩, h.1.2⟩⟩
  rw [sum_congr rfl fun σ _ => e σ, sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_boole]; rfl

theorem Mi_zero (r₁ r₂ : Y ≃ X) (E : Finset (X × Y)) : Mi r₁ r₂ E 0 = (Clo r₁ r₂).card := by rw [Mi_eq]; simp

theorem Mi_nonneg (r₁ r₂ : Y ≃ X) (E : Finset (X × Y)) (i : ℕ) : 0 ≤ Mi r₁ r₂ E i := sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- One more edge. -/
theorem Mi_succ (r₁ r₂ : Y ≃ X) (E : Finset (X × Y)) (i : ℕ) :
    ((i : ℝ) + 1) * Mi r₁ r₂ E (i + 1) = ∑ S ∈ E.powersetCard i, ∑ e ∈ E \ S, ((pre r₁ r₂ (insert e S)).card : ℝ) := by
  have h : ∑ S ∈ E.powersetCard i, ∑ e ∈ E \ S, ((pre r₁ r₂ (insert e S)).card : ℝ) =
      ∑ T ∈ E.powersetCard (i + 1), ∑ _e ∈ T, ((pre r₁ r₂ T).card : ℝ) := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
      (fun p hp => ?_) fun p _ => rfl
    · obtain ⟨a, b⟩ := mem_sigma.1 hp
      obtain ⟨a1, a2⟩ := mem_powersetCard.1 a
      obtain ⟨b1, b2⟩ := mem_sdiff.1 b
      exact mem_sigma.2 ⟨mem_powersetCard.2 ⟨insert_subset b1 a1, by rw [card_insert_of_notMem b2, a2]⟩, mem_insert_self _ _⟩
    · obtain ⟨a, b⟩ := mem_sigma.1 hp
      obtain ⟨a1, a2⟩ := mem_powersetCard.1 a
      exact mem_sigma.2 ⟨mem_powersetCard.2 ⟨(erase_subset _ _).trans a1, by rw [card_erase_of_mem b, a2]; rfl⟩,
        mem_sdiff.2 ⟨a1 b, notMem_erase _ _⟩⟩
    · obtain ⟨-, b⟩ := mem_sigma.1 hp
      simp only [erase_insert (mem_sdiff.1 b).2]
    · obtain ⟨-, b⟩ := mem_sigma.1 hp
      simp only [insert_erase b]
  rw [h]
  unfold Mi
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [sum_const, (mem_powersetCard.1 hT).2, nsmul_eq_mul]; push_cast; ring

end

/-- `Σ i 2^i / i! ≤ ` a constant: `i 2^i / i! ≤ 4^i / i!`. -/
theorem sum_four (m : ℕ) : ∑ i ∈ range m, (4 : ℝ) ^ i / i.factorial ≤ Real.exp 4 := Real.sum_le_exp_of_nonneg (by norm_num) m

/-- **Avoiding a set of edges.** -/
theorem avoid_le (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (r₁ r₂ : Y ≃ X) (E : Finset (X × Y)) (D q J : ℕ), 1 ≤ J → 1 ≤ D → 8 * J + 8 ≤ Fintype.card X → E.card ≤ Fintype.card X →
      (∀ x, (E.filter fun e => e.1 = x).card ≤ D) → (∀ y, (E.filter fun e => e.2 = y).card ≤ D) → (exc r₁ r₂ E).card ≤ q →
      C * ((q : ℝ) + J * D) ≤ Fintype.card X →
      (((Clo r₁ r₂).filter fun σ => ∀ e ∈ E, σ e.1 ≠ e.2).card : ℝ) ≤
        (Real.exp (-((E.card : ℝ) / Fintype.card X)) + C * (((q : ℝ) + J * D) / Fintype.card X) + 2 / (2 * J + 1).factorial) * (Clo r₁ r₂).card := by
  obtain ⟨C₀, C0, H⟩ := sum_given hE
  have e4 := Real.exp_pos 4
  refine ⟨2 * (C₀ + 11) * Real.exp 4, by positivity, fun X Y _ _ _ _ r₁ r₂ E D q J hJ hD hκ hE1 dX dY hq hs => ?_⟩
  obtain ⟨κ, hκ'⟩ : ∃ κ : ℝ, κ = Fintype.card X := ⟨_, rfl⟩
  have κ1 : 8 * (J : ℝ) + 8 ≤ κ := by rw [hκ']; exact_mod_cast hκ
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have κ0 : 0 < κ := by linarith
  obtain ⟨lam, hl⟩ : ∃ lam : ℝ, lam = E.card / κ := ⟨_, rfl⟩
  have lam0 : 0 ≤ lam := by rw [hl]; positivity
  have lam1 : lam ≤ 1 := by rw [hl, div_le_one κ0, hκ']; exact_mod_cast hE1
  have lE : (E.card : ℝ) = lam * κ := by rw [hl]; field_simp
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((Clo r₁ r₂).card : ℝ) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact Nat.cast_nonneg _
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 2 * (C₀ + 11) * (((q : ℝ) + J * D) / κ) := ⟨_, rfl⟩
  have JD : (J : ℝ) ≤ J * D := le_mul_of_one_le_right (by linarith) D1
  have DJ : (D : ℝ) ≤ J * D := le_mul_of_one_le_left (by linarith) J1
  have η0 : 0 ≤ η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by
    have h1 : 2 * (C₀ + 11) * Real.exp 4 * ((q : ℝ) + J * D) ≤ κ := by rw [hκ']; exact hs
    have h2 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have h3 : 0 ≤ 2 * (C₀ + 11) * ((q : ℝ) + J * D) := by positivity
    rw [hη, ← mul_div_assoc, div_le_one κ0]
    nlinarith
  -- one step
  have st : ∀ i, i < 2 * J → |((i : ℝ) + 1) * Mi r₁ r₂ E (i + 1) - lam * Mi r₁ r₂ E i| ≤ η * Mi r₁ r₂ E i := by
    intro i hi
    have iJ : (i : ℝ) + 1 ≤ 2 * J := by exact_mod_cast hi
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have den : κ / 2 ≤ κ - i - 1 := by linarith
    rw [Mi_succ]
    unfold Mi
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => ?_)
    obtain ⟨-, cS⟩ := mem_powersetCard.1 hS
    have h := H i X Y r₁ r₂ S E D q cS (by omega) dX dY hq
    rw [← hκ', lE] at h
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑ e ∈ E \ S, ((pre r₁ r₂ (insert e S)).card : ℝ) := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((pre r₁ r₂ S).card : ℝ) := ⟨_, rfl⟩
    have P0 : 0 ≤ P := by rw [hP]; exact Nat.cast_nonneg _
    rw [← hZ, ← hP] at h ⊢
    -- `(κ - i - 1) (Z - λ P) = ((κ - i - 1) Z - λ κ P) + λ (i + 1) P`
    have id : (κ - i - 1) * (Z - lam * P) = ((κ - i - 1) * Z - lam * κ * P) + lam * ((i : ℝ) + 1) * P := by ring
    have b1 : |(κ - i - 1) * (Z - lam * P)| ≤ (C₀ * D + q + 2 * i * (D + 1) + (i + 1)) * P := by
      rw [id]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ lam * ((i : ℝ) + 1) * P)]
      have : lam * ((i : ℝ) + 1) * P ≤ 1 * ((i : ℝ) + 1) * P := by gcongr
      linarith
    have b2 : (C₀ * D + q + 2 * i * (D + 1) + (i + 1)) ≤ (C₀ + 11) * (q + J * D) := by
      have t1 : C₀ * D ≤ C₀ * (J * D) := mul_le_mul_of_nonneg_left DJ C0
      have t2 : (i : ℝ) * D ≤ 2 * J * D := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have t3 : 0 ≤ C₀ * q := by positivity
      nlinarith
    rw [abs_mul, abs_of_pos (by linarith : 0 < κ - i - 1)] at b1
    have b3 : κ / 2 * |Z - lam * P| ≤ (C₀ + 11) * (q + J * D) * P :=
      (mul_le_mul_of_nonneg_right den (abs_nonneg _)).trans (b1.trans (mul_le_mul_of_nonneg_right b2 P0))
    have e : η * P = (C₀ + 11) * (q + J * D) * P / (κ / 2) := by rw [hη]; field_simp
    rw [e, le_div_iff₀ (by linarith)]; linarith
  -- all the numbers
  have up : ∀ i, i ≤ 2 * J → Mi r₁ r₂ E i ≤ 2 ^ i / i.factorial * M := by
    intro i
    induction i with
    | zero => intro _; rw [Mi_zero, hM]; simp
    | succ i ih =>
      intro hi
      have h1 := (abs_le.1 (st i (by omega))).2
      have h2 := ih (by omega)
      have h3 : (lam + η) * Mi r₁ r₂ E i ≤ 2 * Mi r₁ r₂ E i := mul_le_mul_of_nonneg_right (by linarith) (Mi_nonneg _ _ _ _)
      have i0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ i0
      have e : ((i : ℝ) + 1) * (2 ^ (i + 1) / (i + 1).factorial * M) = 2 * (2 ^ i / i.factorial * M) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring
      rw [e]; linarith
  have dev : ∀ i, i ≤ 2 * J → |Mi r₁ r₂ E i - lam ^ i / i.factorial * M| ≤ η * (i * 2 ^ i / i.factorial) * M := by
    intro i
    induction i with
    | zero => intro _; rw [Mi_zero, hM]; simp
    | succ i ih =>
      intro hi
      have h1 := st i (by omega)
      have h2 := ih (by omega)
      have h3 := up i (by omega)
      have i0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have fi : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
      refine le_of_mul_le_mul_left ?_ i0
      have e : ((i : ℝ) + 1) * |Mi r₁ r₂ E (i + 1) - lam ^ (i + 1) / (i + 1).factorial * M| =
          |(((i : ℝ) + 1) * Mi r₁ r₂ E (i + 1) - lam * Mi r₁ r₂ E i) + lam * (Mi r₁ r₂ E i - lam ^ i / i.factorial * M)| := by
        rw [← abs_of_pos i0, ← abs_mul, abs_of_pos i0]
        congr 1
        rw [Nat.factorial_succ]; push_cast; field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg lam0]
      have a1 : η * Mi r₁ r₂ E i ≤ η * (2 ^ i / i.factorial * M) := mul_le_mul_of_nonneg_left h3 η0
      have a2 : lam * |Mi r₁ r₂ E i - lam ^ i / i.factorial * M| ≤ 1 * (η * (i * 2 ^ i / i.factorial) * M) :=
        mul_le_mul lam1 h2 (abs_nonneg _) zero_le_one
      have e2 : ((i : ℝ) + 1) * (η * (((i + 1 : ℕ) : ℝ) * 2 ^ (i + 1) / (i + 1).factorial) * M) =
          2 * (η * (2 ^ i / i.factorial * M) + η * (i * 2 ^ i / i.factorial) * M) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring
      rw [e2]
      have a3 : 0 ≤ η * (2 ^ i / i.factorial * M) + η * (i * 2 ^ i / i.factorial) * M := by positivity
      linarith
  -- Bonferroni
  have bn : (((Clo r₁ r₂).filter fun σ => ∀ e ∈ E, σ e.1 ≠ e.2).card : ℝ) ≤ ∑ i ∈ range (2 * J + 1), (-1) ^ i * Mi r₁ r₂ E i := by
    have e1 : (((Clo r₁ r₂).filter fun σ => ∀ e ∈ E, σ e.1 ≠ e.2).card : ℝ) = ∑ σ ∈ Clo r₁ r₂, if hitN E σ = 0 then (1 : ℝ) else 0 := by
      rw [sum_boole]
      congr 2
      refine filter_congr fun σ _ => ?_
      unfold hitN
      rw [card_eq_zero, filter_eq_empty_iff]
    rw [e1]
    refine (sum_le_sum fun σ _ => bonf (hitN E σ) J).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Mi_eq, mul_sum]
  refine bn.trans ?_
  have split : ∑ i ∈ range (2 * J + 1), (-1) ^ i * Mi r₁ r₂ E i ≤
      (∑ i ∈ range (2 * J + 1), (-lam) ^ i / i.factorial) * M + η * Real.exp 4 * M := by
    have h1 : ∀ i ∈ range (2 * J + 1), (-1) ^ i * Mi r₁ r₂ E i ≤ (-lam) ^ i / i.factorial * M + η * (4 ^ i / i.factorial) * M := by
      intro i hi
      have h := dev i (by have := mem_range.1 hi; omega)
      have fi : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
      have h2 : (-1) ^ i * (Mi r₁ r₂ E i - lam ^ i / i.factorial * M) ≤ η * (i * 2 ^ i / i.factorial) * M := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h
      have h3 : (i : ℝ) * 2 ^ i ≤ 4 ^ i := by
        have : (i : ℝ) ≤ 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
        calc (i : ℝ) * 2 ^ i ≤ 2 ^ i * 2 ^ i := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by rw [← mul_pow]; norm_num
      have h4 : η * (i * 2 ^ i / i.factorial) * M ≤ η * (4 ^ i / i.factorial) * M := by gcongr
      have e : (-lam) ^ i = (-1) ^ i * lam ^ i := by rw [← mul_pow]; ring
      rw [e]
      have e' : (-1 : ℝ) ^ i * (Mi r₁ r₂ E i - lam ^ i / i.factorial * M) = (-1) ^ i * Mi r₁ r₂ E i - (-1) ^ i * lam ^ i / i.factorial * M := by ring
      rw [e'] at h2
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_four (2 * J + 1)) η0) M0
    linarith
  refine split.trans ?_
  have ex : ∑ i ∈ range (2 * J + 1), (-lam) ^ i / i.factorial ≤ Real.exp (-lam) + 2 / (2 * J + 1).factorial := by
    have h := Real.exp_bound (x := -lam) (by rw [abs_neg, abs_of_nonneg lam0]; exact lam1) (n := 2 * J + 1) (by omega)
    have h1 := (abs_le.1 h).1
    have h2 : |(-lam)| ^ (2 * J + 1) * (((2 * J + 1).succ : ℝ) / ((2 * J + 1).factorial * ((2 * J + 1 : ℕ) : ℝ))) ≤ 2 / (2 * J + 1).factorial := by
      have a : |(-lam)| ^ (2 * J + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) (by rw [abs_neg, abs_of_nonneg lam0]; exact lam1)
      have f0 : (0 : ℝ) < (2 * J + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have b : (((2 * J + 1).succ : ℝ) / ((2 * J + 1).factorial * ((2 * J + 1 : ℕ) : ℝ))) ≤ 2 / (2 * J + 1).factorial := by
        rw [div_le_div_iff₀ (by positivity) f0]
        push_cast
        nlinarith
      calc _ ≤ 1 * (((2 * J + 1).succ : ℝ) / ((2 * J + 1).factorial * ((2 * J + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right a (by positivity)
        _ ≤ _ := by rw [one_mul]; exact b
    linarith
  have fin := mul_le_mul_of_nonneg_right ex M0
  rw [← hM, ← hκ', ← hl]
  have e : 2 * (C₀ + 11) * Real.exp 4 * (((q : ℝ) + J * D) / κ) = η * Real.exp 4 := by rw [hη]; ring
  rw [e]
  linarith

end

end HamBip.Cross
