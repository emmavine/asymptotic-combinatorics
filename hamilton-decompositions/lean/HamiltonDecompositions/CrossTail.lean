module

public import HamiltonDecompositions.CrossCell

/-!
# Upper tails for the number of the edges of a uniform matching in a given set
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff swap_mul_mem swap_mul_mem' card_mOn card_mOn_edge)
open scoped Classical

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {G : Perm α} {E : Finset (α × α)} {e : α × α}

/-- The sum of the factorial moments, over all the matchings. -/
def Ur (E : Finset (α × α)) (r : ℕ) (S : Finset α) : ℕ := ∑ G ∈ mOn S, (Xe E S G).descFactorial r

theorem Ur_succ (hE : Orient E) (r : ℕ) : Ur E (r + 1) S = ∑ e ∈ Ein E S, Ur E r (S \ {e.1, e.2}) := by
  unfold Ur
  rw [desc_sum (mOn S) Subset.rfl r]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨heE, he1, he2⟩ := mem_filter.1 he
  have hne := (hE e heE).1
  refine sum_bij' (fun σ _ => swap e.1 e.2 * σ) (fun τ _ => swap e.1 e.2 * τ) (fun σ hσ => ?_) (fun τ hτ => ?_)
    (fun σ _ => swap_mul_self_mul _ _ σ) (fun τ _ => swap_mul_self_mul _ _ τ) (fun σ hσ => ?_)
  · obtain ⟨hσ, hσv⟩ := mem_filter.1 hσ
    exact swap_mul_mem hσ hne he1 hσv
  · exact mem_filter.2 (swap_mul_mem' hne he1 he2 hτ)
  · obtain ⟨hσ, hσv⟩ := mem_filter.1 hσ
    rw [Xe_del hE hσ heE he1 hσv]

theorem Ur_le (hE : Orient E) {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℕ} :
    ∀ (r : ℕ) (S : Finset α) (lam : ℕ), (Ein E S).card ≤ f → r ≤ lam →
      (∀ s < r, (f : ℝ) ≤ ρ * ((lam : ℝ) - s) * ((S.card : ℝ) - 2 * s - 1)) →
      (Ur E r S : ℝ) ≤ ρ ^ r * (lam.descFactorial r : ℝ) * (mOn S).card := by
  intro r
  induction r with
  | zero => intro S lam _ _ _; unfold Ur; simp
  | succ r ih =>
    intro S lam hf hr hs
    obtain ⟨lam, rfl⟩ : ∃ l, lam = l + 1 := ⟨lam - 1, by omega⟩
    rw [Ur_succ hE, Nat.cast_sum]
    rcases (Ein E S).eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · rw [h0, sum_empty]; positivity
    have hcard : ∀ e ∈ Ein E S, (S \ {e.1, e.2}).card + 2 = S.card := by
      intro e he
      obtain ⟨heE, he1, he2⟩ := mem_filter.1 he
      have hsub : ({e.1, e.2} : Finset α) ⊆ S := by
        intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have := card_le_card hsub
      rw [card_pair (hE e heE).1] at this
      rw [card_sdiff_of_subset hsub, card_pair (hE e heE).1]; omega
    have hS2 : 2 ≤ S.card := by have := hcard e0 he0; omega
    set m : ℝ := ((mOn (S \ {e0.1, e0.2})).card : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    -- the number of matchings of `S`
    have hmS : ((mOn S).card : ℝ) = ((S.card : ℝ) - 1) * m := by
      have hc := hcard e0 he0
      rw [hm, card_mOn, card_mOn]
      by_cases hev : Even S.card
      · have hev' : Even (S \ {e0.1, e0.2}).card := by
          rw [← hc] at hev; exact (Nat.even_add.1 hev).2 even_two
        rw [if_pos hev, if_pos hev']
        obtain ⟨a, ha⟩ := hev
        rcases Nat.lt_or_ge a 2 with h | h
        · have h1 : S.card = 2 := by omega
          have h2 : (S \ {e0.1, e0.2}).card = 0 := by omega
          rw [h1, h2]; norm_num
        · obtain ⟨b, hb⟩ : ∃ b, S.card = b + 3 + 1 := ⟨S.card - 4, by omega⟩
          have h2 : (S \ {e0.1, e0.2}).card = b + 2 := by omega
          rw [hb, h2, show b + 3 + 1 - 1 = b + 1 + 2 by omega, Nat.doubleFactorial_add_two, show b + 2 - 1 = b + 1 by omega]
          push_cast; ring
      · have hev' : ¬Even (S \ {e0.1, e0.2}).card := fun h => hev (by rw [← hc]; exact h.add even_two)
        rw [if_neg hev, if_neg hev']; simp
    have hterm : ∀ e ∈ Ein E S, (Ur E r (S \ {e.1, e.2}) : ℝ) ≤ ρ ^ r * (lam.descFactorial r : ℝ) * m := by
      intro e he
      have hc := hcard e he
      have hc0 := hcard e0 he0
      have hsame : ((mOn (S \ {e.1, e.2})).card : ℝ) = m := by
        rw [hm, card_mOn, card_mOn, show (S \ {e.1, e.2}).card = (S \ {e0.1, e0.2}).card by omega]
      rw [← hsame]
      refine ih _ lam ((card_le_card fun g hg => ?_).trans hf) (by omega) fun s hs' => ?_
      · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hg
        exact mem_filter.2 ⟨h1, (mem_sdiff.1 h2).1, (mem_sdiff.1 h3).1⟩
      · have h1 := hs (s + 1) (by omega)
        have h2 : (S.card : ℝ) = (S \ {e.1, e.2}).card + 2 := by exact_mod_cast hc.symm
        rw [h2] at h1
        push_cast at h1
        refine h1.trans_eq (by ring)
    refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    have h1 := hs 0 (by omega)
    have h2 : ((Ein E S).card : ℝ) ≤ f := by exact_mod_cast hf
    have h3 : 0 ≤ ρ ^ r * (lam.descFactorial r : ℝ) * m := by positivity
    calc ((Ein E S).card : ℝ) * (ρ ^ r * (lam.descFactorial r : ℝ) * m)
        ≤ (ρ * (((lam + 1 : ℕ) : ℝ) - (0 : ℕ)) * ((S.card : ℝ) - 2 * (0 : ℕ) - 1)) * (ρ ^ r * (lam.descFactorial r : ℝ) * m) :=
          mul_le_mul_of_nonneg_right (h2.trans h1) h3
      _ = ρ ^ (r + 1) * ((lam + 1).descFactorial (r + 1) : ℝ) * (mOn S).card := by
          rw [hmS, Nat.succ_descFactorial_succ]; push_cast; ring

/-- **Markov's inequality** for a factorial moment. -/
theorem tail (hE : Orient E) {ρ : ℝ} (hρ : 0 ≤ ρ) {f r lam : ℕ} (hf : (Ein E S).card ≤ f) (hr : r ≤ lam)
    (hs : ∀ s < r, (f : ℝ) ≤ ρ * ((lam : ℝ) - s) * ((S.card : ℝ) - 2 * s - 1)) :
    (((mOn S).filter fun G => lam ≤ Xe E S G).card : ℝ) ≤ ρ ^ r * (mOn S).card := by
  have h := Ur_le hE hρ r S lam hf hr hs
  have hd : (0 : ℝ) < lam.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.2 hr
  have h1 : ((mOn S).filter fun G => lam ≤ Xe E S G).card * lam.descFactorial r ≤ Ur E r S := by
    unfold Ur
    rw [← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun G hG => Nat.descFactorial_le r (mem_filter.1 hG).2).trans ?_
    exact sum_le_sum_of_subset (filter_subset _ _)
  have h2 : (((mOn S).filter fun G => lam ≤ Xe E S G).card : ℝ) * lam.descFactorial r ≤ Ur E r S := by exact_mod_cast h1
  have h3 := h2.trans h
  have e : ρ ^ r * (lam.descFactorial r : ℝ) * ((mOn S).card : ℝ) = (ρ ^ r * (mOn S).card) * lam.descFactorial r := by ring
  rw [e] at h3
  exact le_of_mul_le_mul_right h3 hd

/-- A set of few edges: at most `2r` of them, except with probability `2^(-r)`. -/
theorem tail_few (hE : Orient E) {B r : ℕ} (hf : (Ein E S).card ≤ B * S.card) (hr : 4 * B ≤ r) (hS : 4 * r + 2 ≤ S.card) :
    (((mOn S).filter fun G => 2 * r ≤ Xe E S G).card : ℝ) ≤ (1 / 2) ^ r * (mOn S).card := by
  refine tail hE (by norm_num) hf (by omega) fun s hs => ?_
  have h1 : (s : ℝ) + 1 ≤ r := by exact_mod_cast hs
  have h2 : (4 * r + 2 : ℝ) ≤ S.card := by exact_mod_cast hS
  have h3 : (4 * B : ℝ) ≤ r := by exact_mod_cast hr
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  push_cast
  have h4 : (r : ℝ) ≤ 2 * r - s := by linarith
  have h5 : (S.card : ℝ) / 2 ≤ S.card - 2 * s - 1 := by linarith
  have h6 : (r : ℝ) * (S.card / 2) ≤ (2 * r - s) * (S.card - 2 * s - 1) :=
    mul_le_mul h4 h5 (by linarith) (by linarith)
  have h7 : (4 * B : ℝ) * (S.card / 2) ≤ r * (S.card / 2) := mul_le_mul_of_nonneg_right h3 (by linarith)
  linarith

/-- **The upper tail of the number of the edges in a dense set.** -/
theorem tail_dense (hE : Orient E) {d : ℝ} {lam : ℕ} (hf : 2 * ((Ein E S).card : ℝ) ≤ (S.card : ℝ) ^ 2) (hd : 8 ≤ d)
    (hdS : 2 * d ≤ S.card) (hlam : ((Ein E S).card : ℝ) / S.card + d ≤ lam) :
    (((mOn S).filter fun G => lam ≤ Xe E S G).card : ℝ) ≤ Real.exp (-(d ^ 2 / (40 * S.card))) * (mOn S).card := by
  set K : ℝ := (S.card : ℝ) with hK
  have hK0 : 0 < K := by linarith
  set f : ℝ := ((Ein E S).card : ℝ) with hfd
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  set r := ⌊d / 4⌋₊ with hr
  have hr1 : (r : ℝ) ≤ d / 4 := Nat.floor_le (by linarith)
  have hr2 : d / 4 < r + 1 := Nat.lt_floor_add_one _
  set x : ℝ := d / (5 * K) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 10 := by rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfK : f / K ≤ K / 2 := by rw [div_le_div_iff₀ hK0 two_pos]; nlinarith
  have hf1 : f = f / K * K := by field_simp
  have hrlam : r ≤ lam := by
    have : (r : ℝ) ≤ lam := by have := div_nonneg hf0 hK0.le
                               linarith
    exact_mod_cast this
  have h := tail (S := S) (lam := lam) (r := r) hE (ρ := 1 - x) (by linarith) le_rfl hrlam fun s hs => by
    have h1 : (s : ℝ) ≤ d / 4 := le_trans (by exact_mod_cast hs.le) hr1
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    set u : ℝ := f / K with hu
    have hu0 : 0 ≤ u := div_nonneg hf0 hK0.le
    have h2 : u + 3 / 4 * d ≤ lam - s := by linarith
    have h3 : K - 5 / 8 * d ≤ K - 2 * s - 1 := by linarith
    have h4 : (u + 3 / 4 * d) * (K - 5 / 8 * d) ≤ (lam - s) * (K - 2 * s - 1) :=
      mul_le_mul h2 h3 (by linarith) (by linarith)
    have h5 : u * K + d * K / 5 ≤ (u + 3 / 4 * d) * (K - 5 / 8 * d) := by nlinarith
    have h6 : u * K ≤ (1 - x) * (u * K + d * K / 5) := by
      have e : x * K = d / 5 := by rw [hx]; field_simp
      have h7 : x * (u * K) ≤ d * K / 10 := by
        have : x * (u * K) = u * (x * K) := by ring
        rw [this, e]; nlinarith
      have h8 : x * (d * K / 5) ≤ 1 / 10 * (d * K / 5) := mul_le_mul_of_nonneg_right hx1
        (div_nonneg (mul_nonneg (by linarith) hK0.le) (by norm_num))
      nlinarith [mul_pos (by linarith : 0 < d) hK0]
    calc ((Ein E S).card : ℝ) = u * K := hf1
      _ ≤ (1 - x) * (u * K + d * K / 5) := h6
      _ ≤ (1 - x) * ((lam - s) * (K - 2 * s - 1)) := mul_le_mul_of_nonneg_left (h5.trans h4) (by linarith)
      _ = _ := by ring
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h1 : (1 - x) ^ r ≤ Real.exp (-x) ^ r :=
    pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-x); linarith) r
  refine h1.trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h2 : d / 8 ≤ r := by linarith
  have h3 : d / 8 * x ≤ r * x := mul_le_mul_of_nonneg_right h2 hx0.le
  have h4 : d / 8 * x = d ^ 2 / (40 * K) := by rw [hx]; field_simp; ring
  linarith

end

end HamiltonDecompositions.LH
