module

public import GrayFine.Count.Analysis
public import GrayFine.Completion.Flow

/-!
# Proposition 7.1 from Lemmas 3.4, 5.1, 5.2 and Proposition 6.1
-/

@[expose] public section

open Finset SimpleGraph Filter Real
open RuskeySavage (V)
open RuskeySavage renaming flip → fl
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}

/-- The colour of a vertex of the cube. -/
def stepColour (v : V d) : Bool := decide (Even (univ.filter fun i => v i = true).card)

lemma stepColour_flip (v : V d) (i : Fin d) : stepColour (fl i v) ≠ stepColour v := by
  unfold stepColour
  have key : ∀ w : V d, w i = false → (univ.filter fun k => fl i w k = true).card =
      (univ.filter fun k => w k = true).card + 1 := by
    intro w hw
    have e : (univ.filter fun k => fl i w k = true) = insert i (univ.filter fun k => w k = true) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases h : k = i
      · subst h
        rw [RuskeySavage.flip_apply_self, hw]
        simp
      · rw [RuskeySavage.flip_apply_ne h]
        simp [h]
    rw [e, card_insert_of_notMem]
    simp [hw]
  have main : ∀ w : V d, w i = false → decide (Even (univ.filter fun k => fl i w k = true).card) ≠
      decide (Even (univ.filter fun k => w k = true).card) := by
    intro w hw h
    rw [key w hw, decide_eq_decide, Nat.even_add_one] at h
    exact iff_not_self (Iff.symm h)
  cases hv : v i
  · exact main v hv
  · have h : fl i v i = false := by rw [RuskeySavage.flip_apply_self, hv]; rfl
    have := main (fl i v) h
    rw [flip2] at this
    exact this.symm

/-- **Capacity on the cube**: the lower bound for the number of subgraphs of `G ≤ Q d` from weights given by a field. -/
lemma cube_capacity (hcap : Capacity) {G : SimpleGraph (V d)} (hG : G ≤ Q d) (f : Field d) (hf : Symm f)
    (h01 : ∀ v i, G.Adj v (fl i v) → 0 ≤ f v i ∧ f v i ≤ 1) (b : V d → ℕ)
    (hb : ∀ v, ∑ i, (if G.Adj v (fl i v) then f v i else 0) = b v) :
    (univ.filter fun X : SimpleGraph (V d) => X ≤ G ∧ ∀ v, deg X v = b v).Nonempty ∧
    (∑ v, ∑ i, (if G.Adj v (fl i v) then hh (f v i) else 0)) / 2 + ∑ v, vertexTerm (deg G v) (b v) ≤
      log (univ.filter fun X : SimpleGraph (V d) => X ≤ G ∧ ∀ v, deg X v = b v).card := by
  set y : V d → V d → ℝ := fun u v => ∑ i, if fl i u = v ∧ G.Adj u v then f u i else 0 with hy
  have hflip : ∀ u i, y u (fl i u) = if G.Adj u (fl i u) then f u i else 0 := by
    intro u i
    simp only [hy]
    rw [sum_eq_single i (fun j _ hj => if_neg fun h => hj (RuskeySavage.flip_inj_left h.1))
      (fun h => absurd (mem_univ i) h)]
    simp
  have hzero : ∀ u v, (∀ i, fl i u ≠ v) → y u v = 0 := fun u v h =>
    sum_eq_zero fun i _ => if_neg fun hh => h i hh.1
  have hsum : ∀ (u : V d) (g : ℝ → ℝ), g 0 = 0 → ∑ v, g (y u v) = ∑ i, (if G.Adj u (fl i u) then g (f u i) else 0) := by
    intro u g hg
    rw [← sum_subset (subset_univ (univ.image fun i => fl i u)) fun v _ hv => by
      rw [hzero u v fun i h => hv (mem_image.mpr ⟨i, mem_univ _, h⟩), hg]]
    rw [sum_image fun i _ j _ h => RuskeySavage.flip_inj_left h]
    refine sum_congr rfl fun i _ => ?_
    rw [hflip]
    split_ifs <;> simp [hg]
  have hcases : ∀ u v, y u v = 0 ∨ ∃ i, v = fl i u ∧ G.Adj u v ∧ y u v = f u i := by
    intro u v
    by_cases h : ∃ i, fl i u = v
    · obtain ⟨i, rfl⟩ := h
      rw [hflip]
      split_ifs with hG'
      · exact Or.inr ⟨i, rfl, hG', rfl⟩
      · exact Or.inl rfl
    · exact Or.inl (hzero u v (not_exists.mp h))
  have hys : ∀ u v, y u v = y v u := by
    have key : ∀ u v, y u v ≠ 0 → y u v = y v u := by
      intro u v h
      rcases hcases u v with h' | ⟨i, rfl, hG', e⟩
      · exact absurd h' h
      have e2 := hflip (fl i u) i
      rw [flip2, if_pos hG'.symm, hf] at e2
      rw [e, e2]
    intro u v
    by_cases h : y u v = 0
    · by_cases h' : y v u = 0
      · rw [h, h']
      · exact (key v u h').symm
    · exact key u v h
  have hy01 : ∀ u v, 0 ≤ y u v ∧ y u v ≤ 1 := by
    intro u v
    rcases hcases u v with h | ⟨i, rfl, hG', e⟩
    · rw [h]; norm_num
    · rw [e]; exact h01 u i hG'
  have hy0 : ∀ u v, ¬ G.Adj u v → y u v = 0 := by
    intro u v h
    rcases hcases u v with h' | ⟨i, -, hG', -⟩
    · exact h'
    · exact absurd hG' h
  have hbip : ∀ u v, G.Adj u v → stepColour u ≠ stepColour v := by
    intro u v h
    obtain ⟨i, rfl⟩ := RuskeySavage.adj_iff_flip.mp (hG h)
    exact (stepColour_flip u i).symm
  have hyb : ∀ u, ∑ v, y u v = b u := fun u => (hsum u id rfl).trans (hb u)
  have h := hcap (V d) G stepColour hbip y hys hy01 hy0 b hyb
  have e : ∑ u, ∑ v, hh (y u v) = ∑ v, ∑ i, (if G.Adj v (fl i v) then hh (f v i) else 0) :=
    sum_congr rfl fun u _ => hsum u hh (by simp [hh])
  rw [e] at h
  convert h

/-! ## The relative entropy, step 1 -/

set_option maxHeartbeats 1000000 in
/-- The weights `y⁰ + z + w` of one edge. -/
lemma kl_edge {d a a' s s' n z w q α : ℝ} (hd : 16 ≤ d) (hq : q = 2 / d)
    (ha : a = 0 ∨ a = 1) (ha' : a' = 0 ∨ a' = 1) (hs : s = 0 ∨ s = 1) (hs' : s' = 0 ∨ s' = 1)
    (has : a + s ≤ 1) (has' : a' + s' ≤ 1) (hn : 0 ≤ n) (hz0 : 0 ≤ z) (hz : z ≤ (n + s + s') / d)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (ht0 : 0 ≤ (2 - (a + s) - (a' + s')) / d + w) (hf1 : (2 - (a + s) - (a' + s')) / d + z + w ≤ 1 - α / 2)
    (hhalf : w < 0 → 1 / (2 * d) ≤ (2 - (a + s) - (a' + s')) / d + w) (hw : |w| ≤ 1 / 4) :
    kl ((2 - (a + s) - (a' + s')) / d + z + w) q ≤
      2 * d * w ^ 2 + 8 / d * (s + s') + 8 / d * (a * a') + (a * (1 - a') + a' * (1 - a)) * ((1 - log 2) / d + 2 / d ^ 2)
        + (a + a') * (2 * log d * |w|) + z * log (1 + n) + (-log (α / 2) + 1 / 2) * z + d * w ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hd0]
    linarith
  have hq4 : q ≤ 1 / 4 := by
    rw [hq, div_le_iff₀ hd0]
    linarith
  set t : ℝ := (2 - (a + s) - (a' + s')) / d + w with ht
  have hfeq : (2 - (a + s) - (a' + s')) / d + z + w = t + z := by
    rw [ht]; ring
  rw [hfeq] at hf1 ⊢
  have ht1 : t ≤ 1 := by linarith
  have ha0 : 0 ≤ a := by rcases ha with h | h <;> rw [h] <;> norm_num
  have ha0' : 0 ≤ a' := by rcases ha' with h | h <;> rw [h] <;> norm_num
  have hs0 : 0 ≤ s := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hs0' : 0 ≤ s' := by rcases hs' with h | h <;> rw [h] <;> norm_num
  have hlogd : 0 ≤ log d := log_nonneg (by linarith)
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  -- the quadratic bound
  have hsq : kl t q ≤ d * (t - q) ^ 2 := by
    refine (kl_le_sq ht0 ht1 hq0 hq1).trans ?_
    have h1 : 1 / d ≤ q * (1 - q) := by
      have h2 : q * (1 / 2) ≤ q * (1 - q) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
      refine le_trans (le_of_eq ?_) h2
      rw [hq]
      field_simp
    have h3 := div_le_div_of_nonneg_left (sq_nonneg (t - q)) (by positivity : (0 : ℝ) < 1 / d) h1
    refine h3.trans_eq ?_
    field_simp
  have hT1 : 0 ≤ (a * (1 - a') + a' * (1 - a)) * ((1 - log 2) / d + 2 / d ^ 2) := by
    have h1 : a ≤ 1 := by linarith
    have h2 : a' ≤ 1 := by linarith
    have h3 : 0 ≤ (1 - log 2) / d + 2 / d ^ 2 := by
      have : 0 ≤ (1 - log 2) / d := div_nonneg (by linarith) hd0.le
      positivity
    exact mul_nonneg (add_nonneg (mul_nonneg ha0 (by linarith)) (mul_nonneg ha0' (by linarith))) h3
  have hT2 : 0 ≤ (a + a') * (2 * log d * |w|) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (abs_nonneg _))
  have hdw : 0 ≤ d * w ^ 2 := by positivity
  have h8 : 0 ≤ 8 / d := by positivity
  -- the four cases of § 7, step 1
  have hbase : kl t q ≤ 2 * d * w ^ 2 + 8 / d * (s + s') + 8 / d * (a * a')
      + (a * (1 - a') + a' * (1 - a)) * ((1 - log 2) / d + 2 / d ^ 2) + (a + a') * (2 * log d * |w|) := by
    have big : ∀ c : ℝ, -2 / d ≤ c → c ≤ 2 / d → t - q = c + w → kl t q ≤ 2 * d * w ^ 2 + 8 / d := by
      intro c h1 h2 e
      have h3 : c ^ 2 ≤ (2 / d) ^ 2 := sq_le_sq' (by rw [neg_div] at h1; exact h1) h2
      have h4 : (c + w) ^ 2 ≤ 2 * c ^ 2 + 2 * w ^ 2 := by nlinarith [sq_nonneg (c - w)]
      refine hsq.trans ?_
      rw [e]
      have h5 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add (mul_le_mul_of_nonneg_left h3 zero_le_two) le_rfl))
        hd0.le
      have e2 : d * (2 * (2 / d) ^ 2 + 2 * w ^ 2) = 2 * d * w ^ 2 + 8 / d := by
        field_simp
        ring
      linarith
    by_cases hS : s = 1 ∨ s' = 1
    · have h1 : 1 ≤ s + s' := by rcases hS with h | h <;> linarith
      have h2 : kl t q ≤ 2 * d * w ^ 2 + 8 / d := by
        refine big (-((a + s) + (a' + s')) / d) ?_ ?_ (by rw [ht, hq]; ring)
        · exact div_le_div_of_nonneg_right (by linarith) hd0.le
        · exact div_le_div_of_nonneg_right (by linarith) hd0.le
      have h3 := mul_le_mul_of_nonneg_left h1 h8
      have h4 : 0 ≤ 8 / d * (a * a') := mul_nonneg h8 (mul_nonneg ha0 ha0')
      linarith
    rw [not_or] at hS
    have e0 : s = 0 := hs.resolve_right hS.1
    have e0' : s' = 0 := hs'.resolve_right hS.2
    have one : (2 - (a + s) - (a' + s')) / d = 1 / d → a * (1 - a') + a' * (1 - a) = 1 → a + a' = 1 →
        a * a' = 0 → kl t q ≤ 2 * d * w ^ 2 + 8 / d * (s + s') + 8 / d * (a * a')
          + (a * (1 - a') + a' * (1 - a)) * ((1 - log 2) / d + 2 / d ^ 2) + (a + a') * (2 * log d * |w|) := by
      intro h1 h2 h3 h4
      simp only [h2, h3, h4, e0, e0', one_mul, mul_zero, add_zero]
      have htd : t = 1 / d + w := by rw [ht, h1]
      have hd1 : 1 / d ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hd
      have htlo : 1 / (2 * d) ≤ t := by
        rcases lt_or_ge w 0 with h | h
        · exact hhalf h
        · have : 1 / (2 * d) ≤ 1 / d := one_div_le_one_div_of_le hd0 (by linarith)
          rw [htd]; linarith
      have ht00 : 0 < t := lt_of_lt_of_le (by positivity) htlo
      have hthi : t ≤ 1 / 2 := by
        have := le_abs_self w
        rw [htd]; linarith
      have hc := kl_sub (a := 1 / d) (u := t) (by positivity) (by linarith) ht00 (by linarith) hq0 hq1
      have hinv : kl (1 / d) q ≤ (1 - log 2) / d + 2 / d ^ 2 := by
        rw [hq]
        exact kl_inv (by linarith)
      have hlog : |log (t / q) - log ((1 - t) / (1 - q))| ≤ 2 * log d := by
        have h5 : |log (t / q)| ≤ log d := by
          have h6 : 1 / d ≤ t / q := by
            rw [le_div_iff₀ hq0, hq]
            have e : 1 / d * (2 / d) = 2 / d ^ 2 := by ring
            have : 2 / d ^ 2 ≤ 1 / (2 * d) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            rw [e]; linarith
          have h7 : t / q ≤ d := by
            rw [div_le_iff₀ hq0, hq]
            have e : d * (2 / d) = 2 := by field_simp
            rw [e]; linarith
          rw [abs_le]
          constructor
          · have := log_le_log (by positivity) h6
            rwa [one_div, log_inv] at this
          · exact log_le_log (div_pos ht00 hq0) h7
        have h8' : |log ((1 - t) / (1 - q))| ≤ log d := by
          have hq' : 0 < 1 - q := by linarith
          have h9 : 1 / 2 ≤ (1 - t) / (1 - q) := by
            rw [le_div_iff₀ hq']
            linarith
          have h10 : (1 - t) / (1 - q) ≤ 2 := by
            rw [div_le_iff₀ hq']
            linarith
          have h11 : log 2 ≤ log d := log_le_log two_pos (by linarith)
          rw [abs_le]
          constructor
          · have := log_le_log (by positivity) h9
            rw [one_div, log_inv] at this
            linarith
          · exact (log_le_log (lt_of_lt_of_le (by positivity) h9) h10).trans h11
        exact (abs_sub _ _).trans (by linarith)
      have h12 : (t - 1 / d) * (log (t / q) - log ((1 - t) / (1 - q))) ≤ 2 * log d * |w| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, htd, add_sub_cancel_left, mul_comm, ← htd]
        exact mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
      have : 0 ≤ 2 * d * w ^ 2 := by positivity
      linarith
    rcases ha with h | h <;> rcases ha' with h' | h'
    · -- no end in `A ∪ S`
      have e : t - q = w := by rw [ht, hq, h, h', e0, e0']; ring
      rw [h, h', e0, e0']
      rw [e] at hsq
      simp only [add_zero, mul_zero, zero_mul, zero_add, sub_zero]
      linarith
    · exact one (by rw [h, h', e0, e0']; ring) (by rw [h, h']; ring) (by rw [h, h']; ring) (by rw [h]; ring)
    · exact one (by rw [h, h', e0, e0']; ring) (by rw [h, h']; ring) (by rw [h, h']; ring) (by rw [h']; ring)
    · have h2 : kl t q ≤ 2 * d * w ^ 2 + 8 / d := by
        refine big (-(2 / d)) (by rw [neg_div]) (by have : 0 ≤ 2 / d := by positivity
                                                    linarith) (by rw [ht, hq, h, h', e0, e0']; ring)
      have h3 : 8 / d * (a * a') = 8 / d := by rw [h, h']; ring
      have h4 := mul_nonneg h8 (add_nonneg hs0 hs0')
      linarith
  -- adding `z`
  have hstep : kl (t + z) q ≤ kl t q + z * log (1 + n) + (-log (α / 2) + 1 / 2) * z + d * w ^ 2 := by
    have hL : 0 ≤ -log (α / 2) := by
      have := log_nonpos (show 0 ≤ α / 2 by positivity) (by linarith)
      linarith
    have hln : 0 ≤ log (1 + n) := log_nonneg (by linarith)
    rcases hz0.eq_or_lt with h | hzp
    · rw [← h, add_zero, zero_mul, mul_zero, add_zero, add_zero]
      linarith
    have hu0 : 0 < t + z := by linarith
    have hu1 : t + z < 1 := by linarith
    have hc := kl_sub (a := t) (u := t + z) ht0 ht1 hu0 hu1 hq0 hq1
    rw [add_sub_cancel_left] at hc
    have h1 : -log ((1 - (t + z)) / (1 - q)) ≤ -log (α / 2) := by
      refine neg_le_neg (log_le_log (by positivity) ?_)
      rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (show 1 - q ≤ 1 by linarith) (show 0 ≤ α / 2 by positivity)
      linarith
    have hn1 : (0 : ℝ) < 1 + n := by linarith
    have h2 : log ((t + z) / q) ≤ log (1 + n) + d * |w| / (1 + n) := by
      have h3 : (t + z) / q ≤ (1 + n) * (1 + d * |w| / (1 + n)) := by
        have e : (1 + n) * (1 + d * |w| / (1 + n)) = 1 + n + d * |w| := by
          field_simp
        rw [e, div_le_iff₀ hq0, hq]
        have h4 : t + z ≤ (2 + n) / d + |w| := by
          have h5 : (2 - (a + s) - (a' + s')) / d + (n + s + s') / d = (2 + n - a - a') / d := by ring
          have h6 : (2 + n - a - a') / d ≤ (2 + n) / d :=
            div_le_div_of_nonneg_right (by linarith) hd0.le
          have := le_abs_self w
          rw [ht]; linarith
        refine h4.trans ?_
        have e2 : (1 + n + d * |w|) * (2 / d) = (2 + n) / d + n / d + 2 * |w| := by
          field_simp
          ring
        have : 0 ≤ n / d := by positivity
        have := abs_nonneg w
        linarith
      have hpos : 0 < 1 + d * |w| / (1 + n) := by positivity
      refine (log_le_log (div_pos hu0 hq0) h3).trans ?_
      rw [log_mul hn1.ne' hpos.ne']
      have := log_le_sub_one_of_pos hpos
      linarith
    have h7 : z * (d * |w| / (1 + n)) ≤ z / 2 + d * w ^ 2 := by
      set x : ℝ := d * |w| / (1 + n) with hx
      have hx2 : x ≤ 1 / 2 + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
      have h8' := mul_le_mul_of_nonneg_left hx2 hz0
      have hz2 : z ≤ 2 * (1 + n) / d := by
        refine hz.trans (div_le_div_of_nonneg_right ?_ hd0.le)
        have : s ≤ 1 := by linarith
        have : s' ≤ 1 := by linarith
        linarith
      have h9 : z * x ^ 2 ≤ 2 * (1 + n) / d * x ^ 2 := mul_le_mul_of_nonneg_right hz2 (sq_nonneg _)
      have e : 2 * (1 + n) / d * x ^ 2 = 2 * (d * w ^ 2) / (1 + n) := by
        rw [hx, div_pow, mul_pow, sq_abs]
        field_simp
      have h10 : 2 * (d * w ^ 2) / (1 + n) ≤ 2 * (d * w ^ 2) := by
        rw [div_le_iff₀ hn1]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      nlinarith
    have h11 : log ((t + z) / q) - log ((1 - (t + z)) / (1 - q)) ≤
        log (1 + n) + d * |w| / (1 + n) + -log (α / 2) := by linarith
    have h12 := mul_le_mul_of_nonneg_left h11 hz0
    have e : z * (log (1 + n) + d * |w| / (1 + n) + -log (α / 2)) =
        z * log (1 + n) + z * (d * |w| / (1 + n)) + -log (α / 2) * z := by ring
    have e2 : (-log (α / 2) + 1 / 2) * z = -log (α / 2) * z + z / 2 := by ring
    linarith
  linarith

/-! ## The sums over the edges -/

lemma sum_ind_all (S : Finset (V d)) : ∑ v, ind S v = S.card := by
  simp only [ind, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

lemma sum_cube_const (c : ℝ) : ∑ _v : V d, c = 2 ^ d * c := by
  rw [sum_const, card_univ, show Fintype.card (V d) = 2 ^ d by simp [V], nsmul_eq_mul]
  push_cast
  ring

/-- Sums over the edges of a function of the first end, and of the second end. -/
lemma sum_end (g : V d → ℝ) : ∑ v, ∑ _i : Fin d, g v = d * ∑ v, g v := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]

lemma sum_other_end (g : V d → ℝ) : ∑ v, ∑ i : Fin d, g (fl i v) = d * ∑ v, g v := by
  rw [sum_comm]
  simp only [sum_flip]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma sum_nu {R : SimpleGraph (V d)} (hR : R ≤ Q d) (v : V d) :
    ∑ i, (nu R v i : ℝ) = ∑ j, (deg R (fl j v) : ℝ) := by
  have h1 : ∀ i, (nu R v i : ℝ) = ∑ j, if R.Adj (fl j v) (fl i (fl j v)) then (1 : ℝ) else 0 := by
    intro i
    rw [nu, sum_boole]
    congr 1
    refine congrArg card (filter_congr fun j _ => ?_)
    rw [flip_comm j i]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_boole, deg_eq_card hR]

/-! ## One choice of the edges at `B` -/

/-- The constant in front of `|S|` in the relative entropy. -/
def CS : ℝ := 9 + 3 / 2 * (-log (alpha / 2) + 1 / 2)

set_option maxHeartbeats 2000000 in
lemma count_ordinary (hcap : Capacity) (h16 : 16 ≤ d)
    (hsmall : 2 * ((d : ℝ) ^ (101 / 1000 : ℝ) + 3 * (d : ℝ) ^ (203 / 1000 : ℝ) + 1) ≤ d)
    (h4 : (d : ℝ) ^ (-(78 / 100) : ℝ) ≤ 1 / 4)
    {B H : Finset (V d)} (hB : GoodB B) (hH : GoodHoles B H) {R : SimpleGraph (V d)} (hRQ : R ≤ Q d)
    (hR1 : ∀ v, deg R v ≤ 1) (hRB : Disjoint (ends R) B) {ρ : SimpleGraph (V d)} (hρ : Pairing H ρ)
    {P : SimpleGraph (V d)} (hP : Saturates B H (ends R) P) (hGP : GoodP B P) {z w : Field d}
    (hF : Flow B P R (ordinary B P ρ R) z w) :
    (univ.filter fun X : SimpleGraph (V d) => X ≤ ordinary B P ρ R ∧ ∀ v, deg X v = ordDeg B P R v).Nonempty ∧
    2 ^ d * (log d - 1) - B.card * log d - ((other B P).card + (ends R).card) / 2 * log (d / 2) - Phi R * log d
      - (3 / 2 * (d * sq w) + 4 * (other B P).card * (d : ℝ) ^ (203 / 1000 : ℝ) / d
          + 2 * log d * (other B P).card * (d : ℝ) ^ (-(78 / 100) : ℝ) + CS * (ends R).card
          + 44 * 2 ^ d / (d : ℝ) ^ 2 + 3 * B.card / d + 11 * (other B P).card / d + 3 * (ends R).card / d)
      ≤ log (univ.filter fun X : SimpleGraph (V d) =>
          X ≤ ordinary B P ρ R ∧ ∀ v, deg X v = ordDeg B P R v).card := by
  have hα : (0 : ℝ) < alpha := by unfold alpha; norm_num
  have hα1 : alpha ≤ 1 := by unfold alpha; norm_num
  have hd16 : (16 : ℝ) ≤ d := by exact_mod_cast h16
  have hD : (0 : ℝ) < d := by linarith
  set A := other B P with hA
  set S := ends R with hS
  set G := ordinary B P ρ R with hG
  set Δ : ℝ := (d : ℝ) ^ (203 / 1000 : ℝ) with hΔ
  set β : ℝ := (d : ℝ) ^ (101 / 1000 : ℝ) with hβ
  set η : ℝ := (d : ℝ) ^ (-(78 / 100) : ℝ) with hη
  have hGQ : G ≤ Q d := fun u v h => h.1
  have hAB : ∀ v ∈ A, v ∉ B := fun v hv => (mem_sdiff.mp hv).2
  have hAS : ∀ v ∈ S, v ∉ A := by
    intro v hv hvA
    obtain ⟨w, hw⟩ := (mem_filter.mp (mem_sdiff.mp hvA).1).2
    have h0 := hP.degS v hv
    unfold deg at h0
    rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
    exact (Set.eq_empty_iff_forall_notMem.mp h0 w) hw
  have hSB : ∀ v ∈ S, v ∉ B := fun v hv => disjoint_left.mp hRB hv
  have hRS : ∀ u v, R.Adj u v → u ∈ S := fun u v h => mem_filter.mpr ⟨mem_univ _, v, h⟩
  set a : V d → ℝ := ind A with ha
  set s : V d → ℝ := ind S with hs
  have hind01 : ∀ (T : Finset (V d)) v, ind T v = 0 ∨ ind T v = 1 := by
    intro T v
    unfold ind
    split_ifs <;> simp
  have hasum : ∀ v, a v + s v = gg B P R v := by
    intro v
    unfold gg
    rw [← hA, ← hS, ha, hs]
    unfold ind
    by_cases h1 : v ∈ A
    · have h2 : v ∉ S := fun h => hAS v h h1
      simp [h1, h2]
    · by_cases h2 : v ∈ S <;> simp [h1, h2]
  have has1 : ∀ v, a v + s v ≤ 1 := fun v => by
    rw [hasum]
    exact ind_le_one _ _
  set f : Field d := fun v i => (2 - gg B P R v - gg B P R (fl i v)) / d + z v i + w v i with hf
  have hfs : Symm f := fun v i => by
    simp only [hf, flip2, hF.symz v i, hF.symw v i]
    ring
  have hf01 : ∀ v i, G.Adj v (fl i v) → 0 ≤ f v i ∧ f v i ≤ 1 := by
    intro v i h
    have h1 := hF.nonneg v i h
    have h2 := hF.z_nonneg v i
    have h3 := hF.le_one v i h
    simp only [hf]
    constructor <;> linarith
  have hfsum : ∀ v, ∑ i, (if G.Adj v (fl i v) then f v i else 0) = (ordDeg B P R v : ℝ) := by
    intro v
    by_cases hv : v ∈ B
    · have h0 : ordDeg B P R v = 0 := if_pos hv
      rw [h0, Nat.cast_zero]
      exact sum_eq_zero fun i _ => if_neg fun h => h.2.1 hv
    have h1 := hF.sum v hv
    rw [show ∑ i, (if G.Adj v (fl i v) then f v i else 0) = 2 - gg B P R v from h1]
    unfold ordDeg gg ind
    rw [if_neg hv]
    split_ifs <;> norm_num
  obtain ⟨hne, hcount⟩ := cube_capacity hcap hGQ f hfs hf01 (ordDeg B P R) hfsum
  refine ⟨hne, le_trans ?_ hcount⟩
  set q : ℝ := 2 / d with hq
  have hq0 : 0 < q := by positivity
  have hq8 : q ≤ 1 / 8 := by
    rw [hq, div_le_iff₀ hD]
    linarith
  have hq1 : q < 1 := by linarith
  set K : ℝ := ∑ v, ∑ i, (if G.Adj v (fl i v) then kl (f v i) q else 0) with hK
  set M : ℝ := ∑ v, (ordDeg B P R v : ℝ) with hMdef
  set N : ℝ := ∑ v, (deg G v : ℝ) with hNdef
  have hdegG : ∀ v, (deg G v : ℝ) = ∑ i, (if G.Adj v (fl i v) then (1 : ℝ) else 0) := fun v => by
    rw [deg_eq_card hGQ, sum_boole]
  -- the entropy of the edges
  have hhh : ∑ v, ∑ i, (if G.Adj v (fl i v) then hh (f v i) else 0) =
      -K - M * log q - (N - M) * log (1 - q) := by
    have h1 : ∀ v i, (if G.Adj v (fl i v) then hh (f v i) else 0) =
        -(if G.Adj v (fl i v) then kl (f v i) q else 0) - (if G.Adj v (fl i v) then f v i else 0) * log q
          - ((if G.Adj v (fl i v) then (1 : ℝ) else 0) - (if G.Adj v (fl i v) then f v i else 0)) * log (1 - q) := by
      intro v i
      split_ifs
      · exact hh_eq _ hq0 hq1
      · ring
    have hM' : M = ∑ v, ∑ i, (if G.Adj v (fl i v) then f v i else 0) := sum_congr rfl fun v _ => (hfsum v).symm
    have hN' : N = ∑ v, ∑ i, (if G.Adj v (fl i v) then (1 : ℝ) else 0) := sum_congr rfl fun v _ => hdegG v
    rw [hK, hM', hN']
    simp only [h1, sum_sub_distrib, sum_neg_distrib, sub_mul, sum_mul]
  have hMval : M = 2 * 2 ^ d - 2 * B.card - A.card - S.card := by
    have h1 : ∀ v, (ordDeg B P R v : ℝ) = 2 - 2 * ind B v - a v - s v := by
      intro v
      unfold ordDeg
      rw [← hA, ← hS, ha, hs]
      unfold ind
      by_cases hv : v ∈ B
      · have h2 : v ∉ A := fun h => hAB v h hv
        have h3 : v ∉ S := fun h => hSB v h hv
        simp [hv, h2, h3]
      · by_cases h2 : v ∈ A
        · have h3 : v ∉ S := fun h => hAS v h h2
          simp [hv, h2, h3]
          norm_num
        · by_cases h3 : v ∈ S
          · simp [hv, h2, h3]
            norm_num
          · simp [hv, h2, h3]
    simp only [hMdef, h1, sum_sub_distrib, ← mul_sum, ha, hs, sum_ind_all, sum_cube_const]
    ring
  have hM0 : 0 ≤ M := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  -- degrees in `G`
  have hmiss : ∀ v ∉ B, (d : ℝ) - (nbrs B v).card - s v - (univ.filter fun i => Forb B P ρ v (fl i v)).card
      ≤ (deg G v : ℝ) := by
    intro v hv
    have h1 : (univ : Finset (Fin d)) ⊆ (univ.filter fun i => G.Adj v (fl i v)) ∪ nbrs B v ∪
        (univ.filter fun i => R.Adj v (fl i v)) ∪ (univ.filter fun i => Forb B P ρ v (fl i v)) := by
      intro i _
      simp only [mem_union, mem_filter, mem_univ, true_and, nbrs]
      by_cases h : G.Adj v (fl i v)
      · exact Or.inl (Or.inl (Or.inl h))
      by_cases h2 : fl i v ∈ B
      · exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : R.Adj v (fl i v)
      · exact Or.inl (Or.inr h3)
      refine Or.inr (by_contra fun h4 => h ?_)
      exact ⟨RuskeySavage.adj_flip i v, hv, h2, h3, fun h => h4 (Or.inl h), fun h => h4 (Or.inr h)⟩
    have h2 := card_le_card h1
    rw [card_univ, Fintype.card_fin] at h2
    have h3 := h2.trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    have h4 : ((univ.filter fun i => R.Adj v (fl i v)).card : ℝ) ≤ s v := by
      rw [← deg_eq_card hRQ, hs]
      unfold ind
      split_ifs with h
      · exact_mod_cast hR1 v
      · have : deg R v = 0 := by
          unfold deg
          rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
          exact fun w hw => h (hRS _ _ hw)
        simp [this]
    have h5 : (d : ℝ) ≤ (univ.filter fun i => G.Adj v (fl i v)).card + (nbrs B v).card +
        (univ.filter fun i => R.Adj v (fl i v)).card + (univ.filter fun i => Forb B P ρ v (fl i v)).card := by
      exact_mod_cast h3
    rw [deg_eq_card hGQ]
    linarith
  have hnA : ∀ v, ((nbrs A v).card : ℝ) ≤ Δ := hGP.nbr
  have hnB : ∀ v, ((nbrs B v).card : ℝ) ≤ β := hB.nbr
  have hHB : H ⊆ B := hH.sub
  have hΔ1 : 1 ≤ Δ := Real.one_le_rpow (by linarith) (by norm_num)
  have hFd : ∀ v, ((univ.filter fun i => Forb B P ρ v (fl i v)).card : ℝ) ≤ 3 * Δ := by
    intro v
    have h1 := forb_dirs hP hρ hHB v
    have h2 : ((univ.filter fun i => Forb B P ρ v (fl i v)).card : ℝ) ≤ (nbrs A v).card + 2 := by exact_mod_cast h1
    linarith [hnA v]
  have hdegD : ∀ v ∉ B, (d : ℝ) / 2 ≤ deg G v ∧ (deg G v : ℝ) ≤ d := by
    intro v hv
    refine ⟨?_, ?_⟩
    · have h1 := hmiss v hv
      have h2 : s v ≤ 1 := ind_le_one _ _
      linarith [hnB v, hFd v]
    · rw [deg_eq_card hGQ]
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin d)
  have hNlow : (d : ℝ) * 2 ^ d - 2 * d * B.card - 4 * A.card - S.card ≤ N := by
    have h1 : ∀ v, (d : ℝ) - d * ind B v - (nbrs B v).card - s v -
        ∑ i, (if Forb B P ρ v (fl i v) then (1 : ℝ) else 0) ≤ deg G v := by
      intro v
      rw [sum_boole]
      by_cases hv : v ∈ B
      · have h2 : ind B v = 1 := if_pos hv
        rw [h2, mul_one]
        have h3 : (0 : ℝ) ≤ (nbrs B v).card := Nat.cast_nonneg _
        have h4 : 0 ≤ s v := ind_nonneg _ _
        have h5 : (0 : ℝ) ≤ (univ.filter fun i => Forb B P ρ v (fl i v)).card := Nat.cast_nonneg _
        have h6 : (0 : ℝ) ≤ deg G v := Nat.cast_nonneg _
        linarith
      · have h2 : ind B v = 0 := if_neg hv
        rw [h2, mul_zero, sub_zero]
        exact hmiss v hv
    have h2 := sum_le_sum fun v (_ : v ∈ univ) => h1 v
    have h3 : ∑ v : V d, ((nbrs B v).card : ℝ) = d * B.card := by
      have : ∀ v : V d, ((nbrs B v).card : ℝ) = ∑ i, ind B (fl i v) := fun v => (sum_ind B v).symm
      simp only [this]
      rw [sum_other_end, sum_ind_all]
    have h4 := forb_total hP hρ hHB
    rw [← hA] at h4
    simp only [sum_sub_distrib, ← mul_sum (f := fun v => ind B v), sum_ind_all, sum_cube_const, h3, hs] at h2
    rw [hNdef]
    linarith
  -- the vertex terms
  have hvert : ((A.card : ℝ) + S.card) * (-1) + (2 ^ d - B.card - A.card - S.card) * (log 2 - 2 + 1 / d - 32 / (d : ℝ) ^ 2)
      ≤ ∑ v, vertexTerm (deg G v) (ordDeg B P R v) := by
    have h1 : ∀ v, (a v + s v) * (-1) + (1 - ind B v - a v - s v) * (log 2 - 2 + 1 / d - 32 / (d : ℝ) ^ 2)
        ≤ vertexTerm (deg G v) (ordDeg B P R v) := by
      intro v
      by_cases hv : v ∈ B
      · have h2 : a v = 0 := if_neg fun h => hAB v h hv
        have h3 : s v = 0 := if_neg fun h => hSB v h hv
        have h4 : ind B v = 1 := if_pos hv
        have h5 : ordDeg B P R v = 0 := if_pos hv
        have h6 : deg G v = 0 := by
          unfold deg
          rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
          exact fun u hu => hu.2.1 hv
        rw [h2, h3, h4, h5, h6, vertexTerm_zero]
        simp
      have h4 : ind B v = 0 := if_neg hv
      have hdg := hdegD v hv
      have h8 : 8 ≤ deg G v := by
        have : (8 : ℝ) ≤ deg G v := by linarith [hdg.1]
        exact_mod_cast this
      by_cases hAv : v ∈ A ∨ v ∈ S
      · have h5 : ordDeg B P R v = 1 := by
          unfold ordDeg
          rw [if_neg hv, if_pos (mem_union.mpr hAv)]
        have h6 : a v + s v = 1 := by
          rw [ha, hs]
          unfold ind
          rcases hAv with h | h
          · rw [if_pos h, if_neg fun h' => hAS v h' h, add_zero]
          · rw [if_pos h, if_neg (hAS v h), zero_add]
        have h7 : 1 - ind B v - a v - s v = 0 := by rw [h4]; linarith
        rw [h5, h6, h7, one_mul, zero_mul, add_zero]
        exact vertexTerm_one (by omega)
      · rw [not_or] at hAv
        have h2 : a v = 0 := if_neg hAv.1
        have h3 : s v = 0 := if_neg hAv.2
        have h5 : ordDeg B P R v = 2 := by
          unfold ordDeg
          rw [if_neg hv, if_neg (by rw [mem_union, not_or]; exact hAv)]
        rw [h2, h3, h4, h5]
        simp only [add_zero, zero_mul, sub_zero, one_mul, zero_add]
        refine le_trans ?_ (vertexTerm_two h8)
        have hD0 : (0 : ℝ) < deg G v := by linarith [hdg.1]
        have h9 : 1 / (d : ℝ) ≤ 1 / deg G v := one_div_le_one_div_of_le hD0 hdg.2
        have h10 : 8 / (deg G v : ℝ) ^ 2 ≤ 32 / (d : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := pow_le_pow_left₀ (show (0 : ℝ) ≤ d / 2 by positivity) hdg.1 2
          nlinarith
        linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => h1 v)
    simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, ha, hs, sum_ind_all, sum_cube_const]
    ring
  -- the relative entropy
  have hKle : K ≤ 3 * (d * sq w) + 2 * A.card * (1 - log 2) + 8 * A.card * Δ / d + 4 * A.card / d
      + 4 * log d * A.card * η + 2 * (Phi R * log d) + 2 * CS * S.card := by
    set C1 : ℝ := -log (alpha / 2) + 1 / 2 with hC1
    have hC10 : 0 ≤ C1 := by
      have := log_nonpos (show 0 ≤ alpha / 2 by positivity) (by linarith)
      rw [hC1]
      linarith
    set c : ℝ := (1 - log 2) / d + 2 / (d : ℝ) ^ 2 with hc
    have hlog2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hc0 : 0 ≤ c := by
      have : 0 ≤ (1 - log 2) / d := div_nonneg (by linarith) hD.le
      rw [hc]
      positivity
    have hlogd : 0 ≤ log d := log_nonneg (by linarith)
    set n : Field d := fun v i => (nu R v i : ℝ) with hn
    have hn0 : ∀ v i, 0 ≤ n v i := fun v i => Nat.cast_nonneg _
    have hns : ∀ v i, n (fl i v) i = n v i := by
      intro v i
      simp only [hn, nu, flip2]
      congr 2
      exact filter_congr fun j _ => R.adj_comm _ _
    have hs0 : ∀ v, 0 ≤ s v := fun v => ind_nonneg _ _
    have ha0 : ∀ v, 0 ≤ a v := fun v => ind_nonneg _ _
    have hpt : ∀ v i, (if G.Adj v (fl i v) then kl (f v i) q else 0) ≤
        2 * d * w v i ^ 2 + 8 / d * (s v + s (fl i v)) + 8 / d * (a v * a (fl i v)) + (a v + a (fl i v)) * c
          + 2 * log d * (a v * |w v i| + a (fl i v) * |w v i|) + n v i * log (1 + n v i) / d
          + (s v * n v i + s (fl i v) * n v i) / d + C1 / d * (n v i + s v + s (fl i v)) + d * w v i ^ 2 := by
      intro v i
      have hln : 0 ≤ log (1 + n v i) := log_nonneg (by linarith [hn0 v i])
      have p1 : 0 ≤ 2 * (d : ℝ) * w v i ^ 2 := by positivity
      have p2 : 0 ≤ 8 / (d : ℝ) * (s v + s (fl i v)) := mul_nonneg (by positivity) (add_nonneg (hs0 _) (hs0 _))
      have p3 : 0 ≤ 8 / (d : ℝ) * (a v * a (fl i v)) := mul_nonneg (by positivity) (mul_nonneg (ha0 _) (ha0 _))
      have p4 : 0 ≤ (a v + a (fl i v)) * c := mul_nonneg (add_nonneg (ha0 _) (ha0 _)) hc0
      have p5 : 0 ≤ 2 * log d * (a v * |w v i| + a (fl i v) * |w v i|) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg (ha0 _) (abs_nonneg _)) (mul_nonneg (ha0 _) (abs_nonneg _)))
      have p6 : 0 ≤ n v i * log (1 + n v i) / d := div_nonneg (mul_nonneg (hn0 _ _) hln) hD.le
      have p7 : 0 ≤ (s v * n v i + s (fl i v) * n v i) / d :=
        div_nonneg (add_nonneg (mul_nonneg (hs0 _) (hn0 _ _)) (mul_nonneg (hs0 _) (hn0 _ _))) hD.le
      have p8 : 0 ≤ C1 / d * (n v i + s v + s (fl i v)) :=
        mul_nonneg (div_nonneg hC10 hD.le) (add_nonneg (add_nonneg (hn0 _ _) (hs0 _)) (hs0 _))
      have p9 : 0 ≤ (d : ℝ) * w v i ^ 2 := by positivity
      split_ifs with hGa
      swap
      · linarith
      have hz := hF.z_le v i
      rw [← hS] at hz
      change z v i ≤ (n v i + s v + s (fl i v)) / d at hz
      have hfv : f v i = (2 - (a v + s v) - (a (fl i v) + s (fl i v))) / d + z v i + w v i := by
        simp only [hf, hasum]
      have hwab : |w v i| ≤ 1 / 4 := (hF.inc.entry v i).trans h4
      have key := kl_edge (d := (d : ℝ)) (a := a v) (a' := a (fl i v)) (s := s v) (s' := s (fl i v)) (n := n v i)
        (z := z v i) (w := w v i) (q := q) (α := alpha) hd16 hq (hind01 A v) (hind01 A _) (hind01 S v)
        (hind01 S _) (has1 v) (has1 _) (hn0 v i) (hF.z_nonneg v i) hz hα hα1
        (by rw [hasum, hasum]; exact hF.nonneg v i hGa)
        (by rw [hasum, hasum]; exact hF.le_one v i hGa)
        (by rw [hasum, hasum]; exact hF.half v i hGa) hwab
      rw [← hfv, ← hc, ← hC1] at key
      have k1 : (a v * (1 - a (fl i v)) + a (fl i v) * (1 - a v)) * c ≤ (a v + a (fl i v)) * c := by
        refine mul_le_mul_of_nonneg_right ?_ hc0
        nlinarith [mul_nonneg (ha0 v) (ha0 (fl i v))]
      have k2 : (a v + a (fl i v)) * (2 * log d * |w v i|) = 2 * log d * (a v * |w v i| + a (fl i v) * |w v i|) := by
        ring
      have k3 : z v i * log (1 + n v i) ≤ n v i * log (1 + n v i) / d + (s v * n v i + s (fl i v) * n v i) / d := by
        have h1 := mul_le_mul_of_nonneg_right hz hln
        have h2 : log (1 + n v i) ≤ n v i := by
          have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + n v i by linarith [hn0 v i])
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (add_nonneg (hs0 v) (hs0 (fl i v)))
        have e : (n v i + s v + s (fl i v)) / d * log (1 + n v i) =
            n v i * log (1 + n v i) / d + (s v + s (fl i v)) * log (1 + n v i) / d := by ring
        have h4' : (s v + s (fl i v)) * log (1 + n v i) / d ≤ (s v * n v i + s (fl i v) * n v i) / d :=
          div_le_div_of_nonneg_right (by linarith) hD.le
        linarith
      have k4 : C1 * z v i ≤ C1 / d * (n v i + s v + s (fl i v)) := by
        refine (mul_le_mul_of_nonneg_left hz hC10).trans_eq ?_
        ring
      linarith
    refine (sum_le_sum fun v _ => sum_le_sum fun i _ => hpt v i).trans ?_
    simp only [sum_add_distrib]
    have t1 : ∑ v, ∑ i, 2 * (d : ℝ) * w v i ^ 2 = 2 * (d * sq w) := by
      simp only [sq, ← mul_sum]
      ring
    have t9 : ∑ v, ∑ i, (d : ℝ) * w v i ^ 2 = d * sq w := by
      simp only [sq, ← mul_sum]
    have hss : ∑ v, ∑ i, (s v + s (fl i v)) = 2 * (d * S.card) := by
      simp only [sum_add_distrib]
      rw [sum_end, sum_other_end, hs, sum_ind_all]
      ring
    have t2 : ∑ v, ∑ i, 8 / (d : ℝ) * (s v + s (fl i v)) = 16 * S.card := by
      simp only [← mul_sum]
      rw [hss]
      field_simp
      ring
    have t3 : ∑ v, ∑ i, 8 / (d : ℝ) * (a v * a (fl i v)) ≤ 8 * A.card * Δ / d := by
      have h1 : ∑ v, ∑ i, a v * a (fl i v) ≤ A.card * Δ := by
        have h2 : ∀ v, ∑ i, a v * a (fl i v) ≤ a v * Δ := by
          intro v
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (ha0 v)
          rw [ha, sum_ind]
          exact hnA v
        refine (sum_le_sum fun v _ => h2 v).trans_eq ?_
        rw [← sum_mul, ha, sum_ind_all]
      simp only [← mul_sum]
      simp only [← mul_sum] at h1
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      ring
    have t4 : ∑ v, ∑ i, (a v + a (fl i v)) * c = 2 * A.card * (1 - log 2) + 4 * A.card / d := by
      have h1 : ∑ v, ∑ i, (a v + a (fl i v)) = 2 * (d * A.card) := by
        simp only [sum_add_distrib]
        rw [sum_end, sum_other_end, ha, sum_ind_all]
        ring
      simp only [← sum_mul]
      rw [h1, hc]
      field_simp
      ring
    have t5 : ∑ v, ∑ i, 2 * log d * (a v * |w v i| + a (fl i v) * |w v i|) ≤ 4 * log d * A.card * η := by
      have h1 : ∑ v, ∑ i, a v * |w v i| ≤ A.card * η := by
        have h2 : ∀ v, ∑ i, a v * |w v i| ≤ a v * η := by
          intro v
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hF.inc v) (ha0 v)
        refine (sum_le_sum fun v _ => h2 v).trans_eq ?_
        rw [← sum_mul, ha, sum_ind_all]
      have h3 : ∑ v, ∑ i, a (fl i v) * |w v i| = ∑ v, ∑ i, a v * |w v i| := by
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_flip i fun v => a v * |w v i|]
        exact sum_congr rfl fun v _ => by rw [hF.symw v i]
      have e : ∑ v, ∑ i, 2 * log d * (a v * |w v i| + a (fl i v) * |w v i|) =
          4 * log d * ∑ v, ∑ i, a v * |w v i| := by
        simp only [mul_add, sum_add_distrib, ← mul_sum]
        rw [h3]
        simp only [← mul_sum]
        ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq ?_
      ring
    have t6 : ∑ v, ∑ i, n v i * log (1 + n v i) / d = 2 * (Phi R * log d) := by
      have hl : log d ≠ 0 := (log_pos (by linarith)).ne'
      have e : Phi R = (∑ v, ∑ i, n v i * log (1 + n v i)) / (2 * d * log d) := rfl
      rw [e]
      simp only [← sum_div]
      field_simp
    have hsn : ∑ v, ∑ i, n v i ≤ d * S.card := by
      have h1 : ∀ v, ∑ i, n v i = ∑ j, (deg R (fl j v) : ℝ) := fun v => sum_nu hRQ v
      have h2 : ∀ u : V d, (deg R u : ℝ) ≤ s u := by
        intro u
        rw [hs]
        unfold ind
        split_ifs with h
        · exact_mod_cast hR1 u
        · have : deg R u = 0 := by
            unfold deg
            rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
            exact fun w hw => h (hRS _ _ hw)
          simp [this]
      simp only [h1]
      refine (sum_le_sum fun v _ => sum_le_sum fun j _ => h2 (fl j v)).trans_eq ?_
      rw [sum_other_end, hs, sum_ind_all]
    have hsnd : ∀ v, ∑ i, n v i ≤ d := by
      intro v
      have e : ∑ i, n v i = ∑ j, (deg R (fl j v) : ℝ) := sum_nu hRQ v
      rw [e]
      refine (sum_le_sum fun j _ => (show (deg R (fl j v) : ℝ) ≤ 1 by exact_mod_cast hR1 (fl j v))).trans_eq ?_
      simp
    have t7 : ∑ v, ∑ i, (s v * n v i + s (fl i v) * n v i) / d ≤ 2 * S.card := by
      have h1 : ∑ v, ∑ i, s v * n v i ≤ d * S.card := by
        have h2 : ∀ v, ∑ i, s v * n v i ≤ s v * d := by
          intro v
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hsnd v) (hs0 v)
        refine (sum_le_sum fun v _ => h2 v).trans_eq ?_
        rw [← sum_mul, hs, sum_ind_all, mul_comm]
      have h3 : ∑ v, ∑ i, s (fl i v) * n v i = ∑ v, ∑ i, s v * n v i := by
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_flip i fun v => s v * n v i]
        exact sum_congr rfl fun v _ => by rw [hns]
      simp only [← sum_div, sum_add_distrib]
      rw [h3, div_le_iff₀ hD]
      linarith
    have t8 : ∑ v, ∑ i, C1 / d * (n v i + s v + s (fl i v)) ≤ 3 * C1 * S.card := by
      have h1 : ∑ v, ∑ i, (n v i + s v + s (fl i v)) = (∑ v, ∑ i, n v i) + ∑ v, ∑ i, (s v + s (fl i v)) := by
        simp only [add_assoc, sum_add_distrib]
      have h2 : ∑ v, ∑ i, (n v i + s v + s (fl i v)) ≤ 3 * (d * S.card) := by
        rw [h1, hss]
        linarith
      simp only [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h2 (div_nonneg hC10 hD.le)).trans_eq ?_
      field_simp
    have hCS : 2 * CS * S.card = 16 * S.card + 2 * S.card + 3 * C1 * S.card := by
      unfold CS
      rw [hC1]
      ring
    rw [t1, t2, t4, t6, t9, hCS]
    linarith
  -- the sum
  rw [hhh]
  have hl := log_one_sub_bounds hq0.le hq1
  set L : ℝ := -log (1 - q) with hL
  have hlog1 : log (1 - q) = -L := by rw [hL, neg_neg]
  have hlogq : log q = -log (d / 2) := by
    rw [← log_inv, inv_div]
  rw [hlog1, hlogq]
  have hq3 : q ^ 3 / (1 - q) ≤ 2 * q ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ q ^ 3 := by positivity
    nlinarith
  have hq32 : 2 * q ^ 3 ≤ q ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hq8 (sq_nonneg q)]
  have habs := abs_le.mp hl
  have hLlow : q + q ^ 2 / 2 - 2 * q ^ 3 ≤ L := by linarith [habs.2]
  have hLup : L ≤ q + q ^ 2 := by linarith [habs.1]
  have hℓ0 : 0 ≤ q + q ^ 2 / 2 - 2 * q ^ 3 := by linarith [sq_nonneg q]
  have hL0 : 0 ≤ L := hℓ0.trans hLlow
  clear_value q L
  set X : ℝ := d * 2 ^ d / 2 - d * B.card - 2 * A.card - S.card / 2 with hX
  have hNX : X ≤ N / 2 := by rw [hX]; linarith
  have hMV : M / 2 ≤ 2 ^ d := by
    have h1 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have p1 : -(2 ^ d * (q + q ^ 2)) ≤ -(M / 2 * L) := by
    have := mul_le_mul hMV hLup hL0 (by positivity : (0 : ℝ) ≤ 2 ^ d)
    linarith
  have p2 : X * (q + q ^ 2 / 2 - 2 * q ^ 3) ≤ N / 2 * L :=
    (mul_le_mul_of_nonneg_right hNX hℓ0).trans (mul_le_mul_of_nonneg_left hLlow (by positivity))
  have p3 : 2 ^ d + 2 ^ d / (d : ℝ) - 8 * 2 ^ d / (d : ℝ) ^ 2 - 2 * B.card - 2 * B.card / d
      - 8 * A.card / d - 2 * S.card / d ≤ X * (q + q ^ 2 / 2 - 2 * q ^ 3) := by
    have e : X * (q + q ^ 2 / 2 - 2 * q ^ 3) = (d * 2 ^ d / 2) * (q + q ^ 2 / 2 - 2 * q ^ 3)
        - (d * B.card + 2 * A.card + S.card / 2) * (q + q ^ 2 / 2 - 2 * q ^ 3) := by rw [hX]; ring
    have e1 : (d * 2 ^ d / 2) * (q + q ^ 2 / 2 - 2 * q ^ 3) = 2 ^ d + 2 ^ d / (d : ℝ) - 8 * 2 ^ d / (d : ℝ) ^ 2 := by
      rw [hq]
      field_simp
      ring
    have h1 : q + q ^ 2 / 2 - 2 * q ^ 3 ≤ q + q ^ 2 / 2 := by
      have : 0 ≤ q ^ 3 := by positivity
      linarith
    have h2 : q + q ^ 2 / 2 ≤ 2 * q := by
      have := mul_le_mul_of_nonneg_left hq8 hq0.le
      nlinarith
    have h3 : d * (B.card : ℝ) * (q + q ^ 2 / 2 - 2 * q ^ 3) ≤ 2 * B.card + 2 * B.card / d := by
      refine (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d * (B.card : ℝ) from
        mul_nonneg hD.le (Nat.cast_nonneg _))).trans_eq ?_
      rw [hq]
      have h0 : (d : ℝ) ≠ 0 := hD.ne'
      generalize (B.card : ℝ) = b
      field_simp
    have h4 : (2 * (A.card : ℝ) + S.card / 2) * (q + q ^ 2 / 2 - 2 * q ^ 3) ≤ 8 * A.card / d + 2 * S.card / d := by
      refine (mul_le_mul_of_nonneg_left (h1.trans h2) (show (0 : ℝ) ≤ 2 * (A.card : ℝ) + S.card / 2 from
        add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) zero_le_two))).trans_eq ?_
      rw [hq]
      field_simp
      ring
    rw [e, e1]
    linarith
  have p4 : 2 ^ d * (q + q ^ 2) = 2 * 2 ^ d / (d : ℝ) + 4 * 2 ^ d / (d : ℝ) ^ 2 := by
    rw [hq]
    field_simp
    ring
  have ehalf : (-K - M * -log (d / 2) - (N - M) * -L) / 2 = -(K / 2) + M / 2 * log (d / 2) - M / 2 * L + N / 2 * L := by
    ring
  rw [ehalf]
  have em : M / 2 = 2 ^ d - B.card - (A.card + S.card) / 2 := by rw [hMval]; ring
  have elog : log ((d : ℝ) / 2) = log d - log 2 := log_div hD.ne' two_ne_zero
  have evert : ((A.card : ℝ) + S.card) * (-1) + (2 ^ d - B.card - A.card - S.card) * (log 2 - 2 + 1 / d - 32 / (d : ℝ) ^ 2)
      = (2 ^ d - B.card) * (log 2 - 2) + (A.card + S.card) * (1 - log 2) + 2 ^ d / (d : ℝ) - B.card / d - A.card / d
        - S.card / d - 32 * 2 ^ d / (d : ℝ) ^ 2 + (B.card + A.card + S.card) * (32 / (d : ℝ) ^ 2) := by ring
  have hrest : 0 ≤ ((B.card : ℝ) + A.card + S.card) * (32 / (d : ℝ) ^ 2) :=
    mul_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (div_nonneg (by norm_num) (sq_nonneg _))
  have hSl : 0 ≤ (S.card : ℝ) * (1 - log 2) := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have emain : M / 2 * log (d / 2) + 2 ^ d - 2 * B.card + (2 ^ d - B.card) * (log 2 - 2)
      + (A.card + S.card) * (1 - log 2) - A.card * (1 - log 2)
      = 2 ^ d * (log d - 1) - B.card * log d - (A.card + S.card) / 2 * log (d / 2) + S.card * (1 - log 2) := by
    rw [em, elog]
    ring
  have e44 : (44 : ℝ) * 2 ^ d / (d : ℝ) ^ 2 = 8 * 2 ^ d / (d : ℝ) ^ 2 + 4 * 2 ^ d / (d : ℝ) ^ 2 + 32 * 2 ^ d / (d : ℝ) ^ 2 := by
    ring
  have e3 : (3 : ℝ) * B.card / d = 2 * B.card / d + B.card / d := by ring
  have e11 : (11 : ℝ) * A.card / d = 8 * A.card / d + A.card / d + 2 * A.card / d := by ring
  have e33 : (3 : ℝ) * S.card / d = 2 * S.card / d + S.card / d := by ring
  have eK : (3 * (d * sq w) + 2 * A.card * (1 - log 2) + 8 * A.card * Δ / d + 4 * A.card / d
      + 4 * log d * A.card * η + 2 * (Phi R * log d) + 2 * CS * S.card) / 2
      = 3 / 2 * (d * sq w) + A.card * (1 - log 2) + 4 * A.card * Δ / d + 2 * A.card / d
        + 2 * log d * A.card * η + Phi R * log d + CS * S.card := by ring
  have hK2 := div_le_div_of_nonneg_right hKle (show (0 : ℝ) ≤ 2 by norm_num)
  rw [eK] at hK2
  linear_combination hK2 + p1 + p2 + p3 + hvert + hSl + hrest + p4 - evert - emain + e44 + e3 + e11 + e33

/-! ## Proposition 7.1 -/

set_option maxHeartbeats 2000000 in
/-- **Proposition 7.1** follows from Lemmas 3.4, 5.1, 5.2 and Proposition 6.1. -/
theorem countStep : CountStep := by
  intro hcap hsat hroomL hcompl
  obtain ⟨d₁, h1⟩ := hsat
  obtain ⟨d₂, h2⟩ := hroomL
  obtain ⟨d₃, h3⟩ := hcompl
  have hev : ∀ᶠ d : ℕ in atTop, 16 ≤ d ∧
      10 * (d : ℝ) ^ (203 / 1000 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) ∧
      4 * (d : ℝ) ^ (-(78 / 100) : ℝ) ≤ (d : ℝ) ^ (0 : ℝ) ∧
      480 * (d : ℝ) ^ (-(117 / 100) : ℝ) ≤ (d : ℝ) ^ (-(23 / 20) : ℝ) :=
    (eventually_ge_atTop 16).and <| (dom _ (by norm_num)).and <| (dom _ (by norm_num)).and (dom _ (by norm_num))
  obtain ⟨d₄, h4⟩ := eventually_atTop.mp hev
  refine ⟨CS + 3, max (max d₁ d₂) (max d₃ d₄), fun d hd B H hB hH R hRQ hR1 hroom hRB ρ hρ => ?_⟩
  have hd1 : d₁ ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hd2 : d₂ ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hd3 : d₃ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd4 : d₄ ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  obtain ⟨h16, e1, e2, e3⟩ := h4 d hd4
  have hd16 : (16 : ℝ) ≤ d := by exact_mod_cast h16
  have hD : (0 : ℝ) < d := by linarith
  have hD1 : (1 : ℝ) ≤ d := by linarith
  rw [Real.rpow_one] at e1
  rw [Real.rpow_zero] at e2
  set S := ends R with hS
  set Δ : ℝ := (d : ℝ) ^ (203 / 1000 : ℝ) with hΔ
  set β : ℝ := (d : ℝ) ^ (101 / 1000 : ℝ) with hβ
  set η : ℝ := (d : ℝ) ^ (-(78 / 100) : ℝ) with hη
  have hβΔ : β ≤ Δ := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hβ1 : 1 ≤ β := Real.one_le_rpow hD1 (by norm_num)
  have hsmall : 2 * (β + 3 * Δ + 1) ≤ d := by linarith
  have hη4 : η ≤ 1 / 4 := by linarith
  obtain ⟨𝒜, h𝒜ne, h𝒜, h𝒜card⟩ := h1 d hd1 B H S hB hH hroom hRB
  set 𝒴 : SimpleGraph (V d) → Finset (SimpleGraph (V d)) := fun P =>
    univ.filter fun X => X ≤ ordinary B P ρ R ∧ ∀ v, deg X v = ordDeg B P R v with h𝒴
  have hHB : H ⊆ B := hH.sub
  set V0 : ℝ := 2 ^ d with hV0
  have hV00 : 0 ≤ V0 := by positivity
  set Ac : ℝ := 2 * B.card - H.card with hAc
  set Ev : ℝ := 479 * (V0 * (d : ℝ) ^ (-(117 / 100) : ℝ)) with hEv
  set Es : ℝ := (CS + 2) * S.card with hEs
  set L : ℝ := V0 * (log d - 1) - B.card * log d - (Ac + S.card) / 2 * log (d / 2) - Phi R * log d - Ev - Es with hL
  -- what is known for one choice of the edges at `B`
  have key : ∀ P ∈ 𝒜, ((other B P).card : ℝ) = Ac ∧ (𝒴 P).Nonempty ∧ L ≤ log (𝒴 P).card := by
    intro P hPm
    obtain ⟨hP, hGP⟩ := h𝒜 P hPm
    have hA : ((other B P).card : ℝ) = Ac := by
      have hAB : ∀ u ∈ other B P, u ∉ B := fun u hu => (mem_sdiff.mp hu).2
      have e : other B P = B.biUnion fun b => univ.filter fun u => P.Adj b u := by
        ext u
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · intro hu
          obtain ⟨w, hw⟩ := (mem_filter.mp (mem_sdiff.mp hu).1).2
          have huB := hAB u hu
          refine ⟨w, by_contra fun hwB => huB ((hP.one _ _ hw).mpr hwB), hw.symm⟩
        · rintro ⟨b, hb, h⟩
          have huB : u ∉ B := (hP.one _ _ h).mp hb
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, b, h.symm⟩, huB⟩
      have hdisj : (B : Set (V d)).PairwiseDisjoint fun b => univ.filter fun u => P.Adj b u := by
        intro b hb b' hb' hne
        refine disjoint_left.mpr fun u hu hu' => hne ?_
        have h1 := (mem_filter.mp hu).2
        have h2 := (mem_filter.mp hu').2
        have huB : u ∉ B := (hP.one _ _ h1).mp hb
        exact eq_of_deg_one (hP.deg_le u huB) h1.symm h2.symm
      have hdeg : ∀ b ∈ B, ((univ.filter fun u => P.Adj b u).card : ℝ) = 2 - ind H b := by
        intro b hb
        have h5 : (univ.filter fun u => P.Adj b u).card = deg P b := by
          unfold deg
          rw [← Set.ncard_coe_finset]
          congr 1
          ext u
          simp
        rw [h5, hP.degB b hb]
        unfold ind
        split_ifs <;> norm_num
      rw [e, card_biUnion hdisj, Nat.cast_sum, sum_congr rfl hdeg, sum_sub_distrib, sum_const, nsmul_eq_mul]
      have h6 : ∑ b ∈ B, ind H b = H.card := by
        unfold ind
        rw [sum_ite_mem, inter_eq_right.mpr hHB, sum_const, nsmul_eq_mul, mul_one]
      rw [h6, hAc]
      ring
    obtain ⟨z, w, hF⟩ := h3 d hd3 B H hB hH R hRQ hR1 hroom hRB ρ hρ P hP hGP
    obtain ⟨hne, hc⟩ := count_ordinary hcap h16 hsmall hη4 hB hH hRQ hR1 hRB hρ hP hGP hF
    refine ⟨hA, hne, le_trans ?_ hc⟩
    rw [hA, ← hS, ← hV0, ← hΔ, ← hη]
    have hBc : (B.card : ℝ) ≤ V0 * (d : ℝ) ^ (-(899 / 1000) : ℝ) := hB.card
    have hAle : Ac ≤ 2 * (V0 * (d : ℝ) ^ (-(899 / 1000) : ℝ)) := by
      have : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
      rw [hAc]
      linarith
    have hA0 : 0 ≤ Ac := hA ▸ Nat.cast_nonneg _
    set m : ℝ := V0 * (d : ℝ) ^ (-(117 / 100) : ℝ) with hm
    have hm0 : 0 ≤ m := mul_nonneg hV00 (Real.rpow_nonneg hD.le _)
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    -- powers of `d`
    have pow_le : ∀ a : ℝ, a ≤ -(117 / 100) → V0 * (d : ℝ) ^ a ≤ m := fun a ha =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD1 ha) hV00
    have t1 : 3 / 2 * (d * sq w) ≤ 3 / 2 * m + S.card := by
      have h := mul_le_mul_of_nonneg_left hF.sq_le hD.le
      rw [← hS, ← hV0] at h
      have e1 : (d : ℝ) * (d : ℝ) ^ (-(217 / 100) : ℝ) = (d : ℝ) ^ (-(117 / 100) : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one hD.ne']
        norm_num
      have e2 : (d : ℝ) * (d : ℝ) ^ (-(3 / 2) : ℝ) = (d : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one hD.ne']
        norm_num
      have e : (d : ℝ) * (V0 * (d : ℝ) ^ (-(217 / 100) : ℝ) + S.card * (d : ℝ) ^ (-(3 / 2) : ℝ)) =
          m + S.card * (d : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [hm, ← e1, ← e2]
        ring
      have h4' : (d : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 / 4 := by
        have h5 : (d : ℝ) ^ (-(1 / 2) : ℝ) = (Real.sqrt d)⁻¹ := by
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hD.le]
        have h6 : (4 : ℝ) ≤ Real.sqrt d := by
          refine Real.le_sqrt_of_sq_le ?_
          linarith
        rw [h5, one_div]
        exact inv_anti₀ (by norm_num) h6
      have h7 := mul_le_mul_of_nonneg_left h4' hS0
      linarith
    have t2 : 4 * Ac * Δ / d ≤ 8 * m := by
      have h1 : 4 * Ac * Δ / d ≤ 8 * (V0 * (d : ℝ) ^ (-(899 / 1000) : ℝ)) * Δ / d := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ?_) hD.le
        exact Real.rpow_nonneg hD.le _
      have e : 8 * (V0 * (d : ℝ) ^ (-(899 / 1000) : ℝ)) * Δ / d = 8 * (V0 * (d : ℝ) ^ (-(212 / 125) : ℝ)) := by
        have : (d : ℝ) ^ (-(899 / 1000) : ℝ) * Δ / d = (d : ℝ) ^ (-(212 / 125) : ℝ) := by
          rw [hΔ, ← Real.rpow_add hD, ← Real.rpow_sub_one hD.ne']
          norm_num
        rw [← this]
        ring
      have := pow_le (-(212 / 125)) (by norm_num)
      linarith
    have t3 : 2 * log d * Ac * η ≤ 400 * m := by
      have hlog : log d ≤ 100 * (d : ℝ) ^ (1 / 100 : ℝ) := by
        have := Real.log_le_rpow_div hD.le (show (0 : ℝ) < 1 / 100 by norm_num)
        linarith
      have h1 : 2 * log d * Ac ≤ 2 * (100 * (d : ℝ) ^ (1 / 100 : ℝ)) * (2 * (V0 * (d : ℝ) ^ (-(899 / 1000) : ℝ))) :=
        mul_le_mul (by linarith) hAle hA0 (mul_nonneg zero_le_two (mul_nonneg (by norm_num)
          (Real.rpow_nonneg hD.le _)))
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ η from Real.rpow_nonneg hD.le _)
      have e : 2 * (100 * (d : ℝ) ^ (1 / 100 : ℝ)) * (2 * (V0 * (d : ℝ) ^ (-(899 / 1000) : ℝ))) * η =
          400 * (V0 * (d : ℝ) ^ (-(1669 / 1000) : ℝ)) := by
        have : (d : ℝ) ^ (1 / 100 : ℝ) * (d : ℝ) ^ (-(899 / 1000) : ℝ) * η = (d : ℝ) ^ (-(1669 / 1000) : ℝ) := by
          rw [hη, ← Real.rpow_add hD, ← Real.rpow_add hD]
          norm_num
        rw [← this]
        ring
      have := pow_le (-(1669 / 1000)) (by norm_num)
      linarith
    have t4 : 44 * V0 / (d : ℝ) ^ 2 ≤ 44 * m := by
      have e : 44 * V0 / (d : ℝ) ^ 2 = 44 * (V0 * (d : ℝ) ^ (-2 : ℝ)) := by
        rw [Real.rpow_neg hD.le, Real.rpow_two]
        ring
      have := pow_le (-2) (by norm_num)
      linarith
    have hdiv : ∀ x : ℝ, x ≤ V0 * (d : ℝ) ^ (-(899 / 1000) : ℝ) → x / d ≤ m := by
      intro x hx
      have h1 := div_le_div_of_nonneg_right hx hD.le
      have e : V0 * (d : ℝ) ^ (-(899 / 1000) : ℝ) / d = V0 * (d : ℝ) ^ (-(1899 / 1000) : ℝ) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hD.ne']
        norm_num
      have := pow_le (-(1899 / 1000)) (by norm_num)
      linarith
    have t5 : 3 * (B.card : ℝ) / d ≤ 3 * m := by
      rw [mul_div_assoc]
      linarith [hdiv _ hBc]
    have t6 : 11 * Ac / d ≤ 22 * m := by
      have h1 := hdiv (Ac / 2) (by linarith)
      have e : 11 * Ac / d = 22 * (Ac / 2 / d) := by ring
      linarith
    have t7 : 3 * (S.card : ℝ) / d ≤ S.card := by
      rw [div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ d by linarith) hS0
      linarith
    have eEs : Es = CS * S.card + 2 * S.card := by rw [hEs]; ring
    have eEv : Ev = 479 * m := hEv
    rw [hL]
    linarith only [t1, t2, t3, t4, t5, t6, t7, eEs, eEv, hm0]
  -- the family
  have hrec : ∀ P ∈ 𝒜, ∀ X ∈ 𝒴 P, ∀ u v, (P.Adj u v ↔ (P ⊔ X).Adj u v ∧ (u ∈ B ∨ v ∈ B)) ∧
      (X.Adj u v ↔ (P ⊔ X).Adj u v ∧ u ∉ B ∧ v ∉ B) := by
    intro P hPm X hX u v
    have hP := (h𝒜 P hPm).1
    have hXG := (mem_filter.mp hX).2.1
    have hPB : P.Adj u v → (u ∈ B ∨ v ∈ B) ∧ ¬ (u ∉ B ∧ v ∉ B) := by
      intro h
      have h1 := hP.one _ _ h
      by_cases hu : u ∈ B
      · exact ⟨Or.inl hu, fun h' => h'.1 hu⟩
      · have hv : v ∈ B := by_contra fun hv => hu (h1.mpr hv)
        exact ⟨Or.inr hv, fun h' => h'.2 hv⟩
    have hXB : X.Adj u v → u ∉ B ∧ v ∉ B := fun h => ⟨(hXG h).2.1, (hXG h).2.2.1⟩
    simp only [sup_adj]
    constructor
    · constructor
      · exact fun h => ⟨Or.inl h, (hPB h).1⟩
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h' (not_or.mpr (hXB h))
    · constructor
      · exact fun h => ⟨Or.inr h, hXB h⟩
      · rintro ⟨h | h, h'⟩
        · exact absurd h' (hPB h).2
        · exact h
  set 𝒳 := 𝒜.biUnion fun P => (𝒴 P).image fun X => P ⊔ X with h𝒳
  have hcard : 𝒳.card = ∑ P ∈ 𝒜, (𝒴 P).card := by
    rw [h𝒳, card_biUnion]
    · refine sum_congr rfl fun P hPm => card_image_of_injOn fun X hX X' hX' e => ?_
      ext u v
      have e' : P ⊔ X = P ⊔ X' := e
      rw [(hrec P hPm X hX u v).2, (hrec P hPm X' hX' u v).2, e']
    · intro P hPm P' hPm' hne
      refine disjoint_left.mpr fun Z hZ hZ' => hne ?_
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hZ
      obtain ⟨X', hX', e⟩ := mem_image.mp hZ'
      ext u v
      rw [(hrec P hPm X hX u v).1, (hrec P' hPm' X' hX' u v).1, e]
  have h𝒳ne : 𝒳.Nonempty := by
    obtain ⟨P, hPm⟩ := h𝒜ne
    obtain ⟨X, hX⟩ := (key P hPm).2.1
    exact ⟨P ⊔ X, mem_biUnion.mpr ⟨P, hPm, mem_image_of_mem _ hX⟩⟩
  have hmem : ∀ Z ∈ 𝒳, ∃ P ∈ 𝒜, ∃ X ∈ 𝒴 P, P ⊔ X = Z := by
    intro Z hZ
    obtain ⟨P, hPm, h⟩ := mem_biUnion.mp hZ
    obtain ⟨X, hX, e⟩ := mem_image.mp h
    exact ⟨P, hPm, X, hX, e⟩
  refine ⟨𝒳, h𝒳ne, ?_, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨P, hPm, X, hX, rfl⟩ := hmem Z hZ
    have hP := (h𝒜 P hPm).1
    obtain ⟨-, hXG, hXdeg⟩ := mem_filter.mp hX
    have hRS : ∀ u v, R.Adj u v → u ∈ S := fun u v h => mem_filter.mpr ⟨mem_univ _, v, h⟩
    have hSB : ∀ v ∈ S, v ∉ B := fun v hv => disjoint_left.mp hRB hv
    constructor
    · exact sup_le hP.le fun u v h => (hXG h).1
    · intro v
      have hdisj : Disjoint (P.neighborSet v) (X.neighborSet v) := by
        refine Set.disjoint_left.mpr fun u hu hu' => ?_
        have h1 := hXG hu'
        have h2 := hP.one _ _ hu
        exact h1.2.1 (h2.mpr h1.2.2.1)
      have hdeg : deg (P ⊔ X) v = deg P v + deg X v := by
        unfold deg
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        rfl
      rw [hdeg, hXdeg]
      unfold ordDeg
      by_cases hv : v ∈ B
      · have hvS : v ∉ S := fun h => hSB v h hv
        rw [if_pos hv, hP.degB v hv, add_zero]
        by_cases hvH : v ∈ H
        · rw [if_pos hvH, if_pos (mem_union_left _ hvH)]
        · rw [if_neg hvH, if_neg (by rw [mem_union, not_or]; exact ⟨hvH, hvS⟩)]
      · have hvH : v ∉ H := fun h => hv (hHB h)
        have hHS : v ∈ H ∪ S ↔ v ∈ S := by rw [mem_union, or_iff_right hvH]
        rw [if_neg hv]
        have hPd : deg P v = if v ∈ other B P then 1 else 0 := by
          split_ifs with hvA
          · have h1 := hP.deg_le v hv
            have h2 : 0 < deg P v := by
              obtain ⟨w, hw⟩ := (mem_filter.mp (mem_sdiff.mp hvA).1).2
              exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩
            omega
          · unfold deg
            rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
            exact fun w hw => hvA (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, w, hw⟩, hv⟩)
        rw [hPd]
        try rw [← hS]
        simp only [hHS, mem_union (s := other B P)]
        by_cases hvA : v ∈ other B P
        · have hvS : v ∉ S := fun h => by
            have := hP.degS v h
            rw [hPd, if_pos hvA] at this
            omega
          simp [hvA, hvS]
        · by_cases hvS : v ∈ S <;> simp [hvA, hvS]
    · intro u v h hR
      rcases h with h | h
      · have h1 := hP.one _ _ h
        have hu := hSB _ (hRS _ _ hR)
        have hv := hSB _ (hRS _ _ hR.symm)
        exact hu (h1.mpr hv)
      · exact (hXG h).2.2.2.1 hR
    · intro u v h hBB
      rcases h with h | h
      · exact (hP.one _ _ h).mp hBB.1 hBB.2
      · exact (hXG h).2.1 hBB.1
  · have h𝒜0 : (0 : ℝ) < 𝒜.card := by exact_mod_cast card_pos.mpr h𝒜ne
    have hsum : (𝒜.card : ℝ) * exp L ≤ 𝒳.card := by
      rw [hcard, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun P hPm => ?_
      have h0 : (0 : ℝ) < (𝒴 P).card := by exact_mod_cast card_pos.mpr (key P hPm).2.1
      exact (le_log_iff_exp_le h0).mp (key P hPm).2.2
    have hlog := log_le_log (mul_pos h𝒜0 (exp_pos L)) hsum
    rw [log_mul h𝒜0.ne' (exp_pos L).ne', log_exp] at hlog
    refine le_trans ?_ hlog
    have elog : log ((d : ℝ) / 2) = log d - log 2 := log_div hD.ne' two_ne_zero
    have eid : (Ac * log d - (B.card - H.card) * log 2) + (V0 * (log d - 1) - B.card * log d
        - (Ac + S.card) / 2 * log (d / 2) - Phi R * log d) =
        V0 * (log d - 1) - (H.card + S.card) / 2 * log (d / 2) - Phi R * log d := by
      rw [elog, hAc]
      ring
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hS89 : (S.card : ℝ) * (d : ℝ) ^ (-(89 / 100) : ℝ) ≤ S.card :=
      mul_le_of_le_one_right hS0 (Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num))
    have hsat : V0 * (d : ℝ) ^ (-(179 / 100) : ℝ) ≤ V0 * (d : ℝ) ^ (-(117 / 100) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)) hV00
    have htot : 480 * (V0 * (d : ℝ) ^ (-(117 / 100) : ℝ)) ≤ V0 * (d : ℝ) ^ (-(23 / 20) : ℝ) := by
      have := mul_le_mul_of_nonneg_left e3 hV00
      linarith
    have eC : (CS + 3) * (S.card : ℝ) = Es + S.card := by rw [hEs]; ring
    rw [eC]
    linarith only [h𝒜card, eid, hS89, hsat, htot, hL, hEv]
  · intro Z hZ
    obtain ⟨P, hPm, X, hX, rfl⟩ := hmem Z hZ
    obtain ⟨hP, hGP⟩ := h𝒜 P hPm
    obtain ⟨-, hXG, hXdeg⟩ := mem_filter.mp hX
    obtain ⟨R', hO, hRm⟩ := h2 d hd2 B H hB hH R hRQ hR1 hRB ρ hρ P hP hGP X ⟨hXG, hXdeg⟩
    refine ⟨R', ⟨hO.le.trans le_sup_right, hO.closed, hO.one⟩, hRm, disjoint_left.mpr fun v hv hvB => ?_⟩
    obtain ⟨w, hw⟩ := (mem_filter.mp hv).2
    exact (hXG (hO.le hw)).2.1 hvB

end GrayFine
