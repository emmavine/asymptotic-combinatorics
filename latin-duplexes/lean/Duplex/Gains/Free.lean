module

public import Duplex.Gains.Rows
public import PerfectCovers.Full.TwinMass

@[expose] public section

/-!
# Words of triples without an isolated pair

The law `p` of a row has lines at most `d / n ^ 2`. A letter which occurs once pays `D v + ρ`.
-/

namespace Duplex.Gains
open Finset NearTransversals NearTransversals.Reveal PerfectCovers PerfectCovers.Full
open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : Box n → ℝ} {D : Coord n → ℝ} {d ρ R : ℝ}

/-- The law of one row: pair densities at most `d`. -/
structure RowLaw (d : ℝ) (p : Box n → ℝ) : Prop where
  pos : 0 < n
  one : 1 ≤ d
  nonneg : ∀ v, 0 ≤ p v
  line : ∀ i y z, ∑ x, p (put i x y z) ≤ d / (n : ℝ) ^ 2

/-- The product over the letters which occur once. -/
def charge (c : Coord n → ℝ) (f : I → Box n) : ℝ := ∏ i, ∏ x ∈ lone (tri f) i, c x

/-- No row belongs to an isolated pair of equal rows. -/
def Free (f : I → Box n) : Prop := ∀ i, ¬Twin (tri f) i

theorem charge_nonneg {c : Coord n → ℝ} (hc : ∀ v, 0 ≤ c v) (f : I → Box n) : 0 ≤ charge c f :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => hc _

theorem wide_tri (f : I → Box n) : Wide (tri f) := fun i => Or.inr (by rw [tri, tagged_card]; simp)

theorem charge_le {β M : ℝ} (hβ : 0 < β) (hρ : β ≤ ρ) (hM : 0 ≤ M) (hD : ∀ v, 0 ≤ D v) (f : I → Box n) :
    charge (fun v => D v + ρ) f ≤
      (ρ / β * (1 + M)) ^ (3 * Fintype.card I) * soloProduct β (fun v => D v / (1 + M)) (tri f) := by
  set c := ρ / β * (1 + M) with hc
  have h1 : 1 ≤ ρ / β := (one_le_div hβ).mpr hρ
  have c1 : 1 ≤ c := by rw [hc]; nlinarith
  have hx : ∀ v, D v + ρ ≤ c * (β + D v / (1 + M)) := by
    intro v
    have e : c * (β + D v / (1 + M)) = ρ * (1 + M) + ρ / β * D v := by rw [hc]; field_simp
    rw [e]
    nlinarith [hD v, mul_le_mul_of_nonneg_right h1 (hD v)]
  have hi : ∀ i, ∏ x ∈ lone (tri f) i, (D x + ρ) ≤ c ^ 3 * isolatedWeight β (fun v => D v / (1 + M)) (lone (tri f) i) := by
    intro i
    have h3 : #(lone (tri f) i) ≤ 3 := (card_le_card (lone_subset _ _)).trans (by rw [tri, tagged_card]; simp)
    have h0 : 0 ≤ isolatedWeight β (fun v => D v / (1 + M)) (lone (tri f) i) :=
      prod_nonneg fun v _ => add_nonneg hβ.le (div_nonneg (hD v) (by linarith))
    calc _ ≤ ∏ x ∈ lone (tri f) i, c * (β + D x / (1 + M)) :=
          prod_le_prod₀ (fun v _ => by have := hD v; linarith) fun v _ => hx v
      _ = c ^ #(lone (tri f) i) * isolatedWeight β (fun v => D v / (1 + M)) (lone (tri f) i) := by
          rw [prod_mul_distrib, prod_const]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 h3) h0
  calc _ ≤ ∏ i, c ^ 3 * isolatedWeight β (fun v => D v / (1 + M)) (lone (tri f) i) :=
        prod_le_prod₀ (fun i _ => prod_nonneg fun v _ => by have := hD v; linarith) fun i _ => hi i
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, ← pow_mul]; rfl

theorem RowLaw.law (h : RowLaw d p) (hR : 0 < R) : Law n R 3 (push (fun v => p v / d) (tagged univ)) := by
  have hd : 0 < d := zero_lt_one.trans_le h.one
  have hl : LineLaw (fun v => p v / d) := by
    refine ⟨h.pos, fun v => div_nonneg (h.nonneg v) hd.le, fun i y z => ?_⟩
    rw [← sum_div, div_le_iff₀ hd]
    refine (h.line i y z).trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  have := hl.tagged_law (S := univ) ⟨0, mem_univ _⟩ hR (by simp)
  simpa using this

/-- **The gain of every row outside the isolated pairs.** -/
theorem free_bound (h : RowLaw d p) (hD : ∀ v, 0 ≤ D v) (hD3 : ∀ v, D v ≤ 3) {β : ℝ}
    (hs : SmallScale n (Fintype.card I) β) (hR : 1 ≤ R) (hRβ : R * β ≤ 1) (hρ : β ≤ ρ) :
    ∑ f : I → Box n, (if Free f then (∏ i, p (f i)) * charge (fun v => D v + ρ) f else 0) ≤
      (2 ^ 20 * d * (ρ / β) ^ 3 * β ^ 2 / Real.exp (Real.log R / 6)) ^ Fintype.card I *
        Real.exp (R * (∑ v, D v) * β / 8) := by
  have hβ := hs.pos
  have hd : 0 < d := zero_lt_one.trans_le h.one
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos
  have R0 : 0 < R := zero_lt_one.trans_le hR
  have S0 : 0 ≤ ∑ v, D v := sum_nonneg fun v _ => hD v
  set M := R * (∑ v, D v) / (24 * n * β) with hM
  have M0 : 0 ≤ M := by positivity
  have b : SmallBudget n (Fintype.card I) β R (fun v => D v / (1 + M)) := by
    refine ⟨⟨hβ, hR, hRβ, fun v => div_nonneg (hD v) (by linarith), fun v => ?_⟩, hs, ?_, ?_⟩
    · exact (div_le_self (hD v) (by linarith)).trans (hD3 v)
    · simp [Fintype.card_prod]
    · rw [← sum_div, ← mul_div_assoc, div_le_iff₀ (by linarith)]
      have : R * ∑ v, D v = 24 * n * β * M := by rw [hM]; field_simp
      rw [this]
      have : 0 ≤ 24 * n * β := by positivity
      nlinarith
  have key := free_sum (fun _ : I => h.law R0) b
  rw [prod_push (fun _ v => p v / d) (fun _ => tagged univ)] at key
  set c := ρ / β * (1 + M) with hc
  have c0 : 0 ≤ c := mul_nonneg (div_nonneg (hβ.le.trans hρ) hβ.le) (by linarith)
  have hf : ∀ f : I → Box n, (if Free f then (∏ i, p (f i)) * charge (fun v => D v + ρ) f else 0) ≤
      d ^ Fintype.card I * c ^ (3 * Fintype.card I) *
        ((∏ i, p (f i) / d) * free β (fun v => D v / (1 + M)) (tri f)) := by
    intro f
    have hp : ∏ i, p (f i) = d ^ Fintype.card I * ∏ i, p (f i) / d := by
      rw [prod_div_distrib, prod_const, card_univ]; field_simp
    have h0 : 0 ≤ ∏ i, p (f i) := prod_nonneg fun _ _ => h.nonneg _
    by_cases ht : Free f
    · rw [if_pos ht, free, if_pos ⟨wide_tri f, ht⟩]
      refine (mul_le_mul_of_nonneg_left (charge_le hβ hρ M0 hD f) h0).trans_eq ?_
      rw [hp]; ring
    · rw [if_neg ht, free, if_neg fun hh => ht hh.2]; simp
  refine (sum_le_sum fun f _ => hf f).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans ?_
  have hE : (1 + M) ^ (3 * Fintype.card I) ≤ Real.exp (R * (∑ v, D v) * β / 8) := by
    have h1 := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp M) (3 * Fintype.card I)
    rw [add_comm, ← Real.exp_nat_mul] at h1
    refine h1.trans_eq (congrArg _ ?_)
    push_cast
    rw [← hs.square, hM]
    field_simp; ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hE
    (show 0 ≤ (2 ^ 20 * d * (ρ / β) ^ 3 * β ^ 2 / Real.exp (Real.log R / 6)) ^ Fintype.card I by
      have := hβ.le.trans hρ
      positivity))
  have e : (2 ^ 20 * d * (ρ / β) ^ 3 * β ^ 2 / Real.exp (Real.log R / 6)) ^ Fintype.card I =
      (2 ^ 20) ^ Fintype.card I * d ^ Fintype.card I * (ρ / β) ^ (3 * Fintype.card I) * β ^ (2 * Fintype.card I) /
        Real.exp (Real.log R / 6) ^ Fintype.card I := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul (ρ / β), ← pow_mul β]
  rw [hc, mul_pow (ρ / β), e]
  generalize ρ / β = z
  ring

end

end Duplex.Gains
