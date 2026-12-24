module

public import Gray.WalkContacts

/-!
# Proposition 3.1: a potential for the walk

`pot x K ψ h v t` is the sum, over the earlier vertices `u` of the path, of `ψ(lag) x^(min (dist u v) K)`. After one step of
the walk it is multiplied by a constant smaller than one, up to a tiny additive term. This replaces the estimates (3.10)
and (3.11) of the paper on the returns of the walk.
-/

@[expose] public section

open Finset
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}

lemma dist_flip (u v : V d) (i : Fin d) :
    hammingDist u (bitFlip i v) = if u i = v i then hammingDist u v + 1 else hammingDist u v - 1 := by
  have key : ∀ j, j ≠ i → (u j ≠ bitFlip i v j ↔ u j ≠ v j) := fun j hj => by
    rw [RuskeySavage.flip_apply_ne hj]
  have hs : ∀ w : V d, hammingDist u w = ((univ.erase i).filter fun j => u j ≠ w j).card + if u i ≠ w i then 1 else 0 := by
    intro w
    unfold hammingDist
    rw [← insert_erase (mem_univ i), filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), erase_insert_eq_erase, erase_idem]
    · rw [erase_insert_eq_erase, erase_idem, add_zero]
  have he : (univ.erase i).filter (fun j => u j ≠ bitFlip i v j) = (univ.erase i).filter fun j => u j ≠ v j :=
    filter_congr fun j hj => key j (ne_of_mem_erase hj)
  rw [hs (bitFlip i v), hs v, he, RuskeySavage.flip_apply_self]
  by_cases h : u i = v i
  · simp [h]
  · have h' : u i = !v i := by revert h; cases u i <;> cases v i <;> simp
    simp [h']

lemma dist_card (u v : V d) : (univ.filter fun i => u i ≠ v i).card = hammingDist u v := rfl

/-- One earlier vertex `u`, seen from the neighbours of `v`. -/
theorem step_dist {N x : ℝ} {K : ℕ} (hN : (d : ℝ) ≤ 3 / 2 * N) (hx : 0 < x) (hx1 : x ≤ 1 / 40) (hNx : N * x = 100)
    (hK : K ≤ 20) (hK1 : 1 ≤ K) {u v : V d} (huv : u ≠ v) (I : Finset (Fin d)) (hI : ∀ i ∈ I, bitFlip i v ≠ u) :
    ∑ i ∈ I, x ^ min (hammingDist u (bitFlip i v)) K ≤ N * (1 / 4 * x ^ min (hammingDist u v) K + 3 * x ^ K) := by
  set k := hammingDist u v with hk
  have hk1 : 1 ≤ k := hammingDist_pos.mpr huv
  have hN0 : 0 < N := by
    by_contra h
    have : N * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hx.le
    linarith
  have hx1' : x ≤ 1 := by linarith
  have hd : (d : ℝ) * x ≤ N / 20 := by nlinarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- the two kinds of directions
  have hsplit : ∑ i ∈ I, x ^ min (hammingDist u (bitFlip i v)) K ≤
      (if k = 1 then 0 else k * x ^ min (k - 1) K) + d * x ^ min (k + 1) K := by
    rw [← sum_filter_add_sum_filter_not I (fun i => u i ≠ v i)]
    refine add_le_add ?_ ?_
    · split_ifs with h1
      · refine le_of_eq (sum_eq_zero fun i hi => ?_)
        obtain ⟨hiI, hi⟩ := mem_filter.mp hi
        exfalso
        apply hI i hiI
        have := dist_flip u v i
        rw [if_neg hi, ← hk, h1] at this
        exact (hammingDist_eq_zero.mp this).symm
      · have : ∀ i ∈ I.filter (fun i => u i ≠ v i),
            x ^ min (hammingDist u (bitFlip i v)) K = x ^ min (k - 1) K := by
          intro i hi
          rw [dist_flip, if_neg (mem_filter.mp hi).2, ← hk]
        rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
        gcongr
        rw [hk, ← dist_card]
        exact card_le_card (filter_subset_filter _ (subset_univ _))
    · have : ∀ i ∈ I.filter (fun i => ¬ u i ≠ v i),
          x ^ min (hammingDist u (bitFlip i v)) K = x ^ min (k + 1) K := by
        intro i hi
        rw [dist_flip, if_pos (not_not.mp (mem_filter.mp hi).2), ← hk]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin d)
  refine hsplit.trans ?_
  have hxK : 0 < x ^ K := pow_pos hx K
  rcases lt_or_ge k K with hlt | hge
  · rw [min_eq_left hlt.le, min_eq_left (by omega : k + 1 ≤ K), min_eq_left (by omega : k - 1 ≤ K)]
    have hxk : 0 < x ^ k := pow_pos hx k
    have h1 : (if k = 1 then 0 else (k : ℝ) * x ^ (k - 1)) ≤ N * (1 / 5 * x ^ k) := by
      split_ifs with h
      · positivity
      · have hp : x ^ k = x ^ (k - 1) * x := by rw [← pow_succ]; congr 1; omega
        have hk20 : (k : ℝ) ≤ 20 := by exact_mod_cast (hlt.le.trans hK)
        have : N * (1 / 5 * x ^ k) = 20 * x ^ (k - 1) := by rw [hp]; linear_combination (1 / 5 * x ^ (k - 1)) * hNx
        rw [this]
        gcongr
    have h2 : (d : ℝ) * x ^ (k + 1) ≤ N * (1 / 20 * x ^ k) := by
      rw [pow_succ]
      nlinarith
    nlinarith
  · rw [min_eq_right hge, min_eq_right (by omega : K ≤ k + 1)]
    have h1 : (if k = 1 then 0 else (k : ℝ) * x ^ min (k - 1) K) ≤ N * (1 / 5 * x ^ K) + d * x ^ K := by
      split_ifs with h
      · positivity
      · rcases hge.eq_or_lt with heq | hgt
        · rw [min_eq_left (by omega : k - 1 ≤ K)]
          have hp : x ^ K = x ^ (k - 1) * x := by rw [← pow_succ]; congr 1; omega
          have hk20 : (k : ℝ) ≤ 20 := by exact_mod_cast (heq ▸ hK)
          have : N * (1 / 5 * x ^ K) = 20 * x ^ (k - 1) := by rw [hp]; linear_combination (1 / 5 * x ^ (k - 1)) * hNx
          rw [this]
          have : (k : ℝ) * x ^ (k - 1) ≤ 20 * x ^ (k - 1) := by gcongr
          have : 0 ≤ (d : ℝ) * x ^ K := by positivity
          linarith
        · rw [min_eq_right (by omega : K ≤ k - 1)]
          have hkd : (k : ℝ) ≤ d := by
            exact_mod_cast (hk ▸ (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin d)))
          have : (k : ℝ) * x ^ K ≤ d * x ^ K := by gcongr
          have : 0 ≤ N * (1 / 5 * x ^ K) := by positivity
          linarith
    have h3 : (d : ℝ) * x ^ K ≤ 3 / 2 * N * x ^ K := by gcongr
    -- when `k > K` the first kind of directions is included in the total number `d`
    have h4 : (if k = 1 then 0 else (k : ℝ) * x ^ min (k - 1) K) + d * x ^ K ≤ N * (1 / 5 * x ^ K) + 2 * (d * x ^ K) := by
      linarith
    nlinarith [mul_pos hN0 hxK]

/-- The potential. The lag of the first vertex of the list is `h`. -/
def pot (x : ℝ) (K : ℕ) (ψ : ℕ → ℝ) : ℕ → V d → List (V d) → ℝ
  | _, _, [] => 0
  | h, v, u :: t => ψ h * x ^ min (hammingDist u v) K + pot x K ψ (h + 1) v t

lemma pot_nonneg {x : ℝ} (hx : 0 ≤ x) {ψ : ℕ → ℝ} (hψ : ∀ h, 0 ≤ ψ h) (K h : ℕ) (v : V d) (t : List (V d)) :
    0 ≤ pot x K ψ h v t := by
  induction t generalizing h with
  | nil => exact le_rfl
  | cons u t ih => exact add_nonneg (mul_nonneg (hψ h) (by positivity)) (ih _)

theorem pot_step {N x : ℝ} {K : ℕ} (hN : (d : ℝ) ≤ 3 / 2 * N) (hx : 0 < x) (hx1 : x ≤ 1 / 40) (hNx : N * x = 100)
    (hK : K ≤ 20) (hK1 : 1 ≤ K) {ψ : ℕ → ℝ} {θ : ℝ} (hψ : ∀ h, 0 ≤ ψ h) (hψ1 : ∀ h, ψ h ≤ 1)
    (hθ : ∀ h, ψ (h + 1) ≤ 4 * θ * ψ h) {v : V d} (I : Finset (Fin d)) (t : List (V d)) (h : ℕ)
    (hv : v ∉ t) (hI : ∀ i ∈ I, bitFlip i v ∉ t) :
    ∑ i ∈ I, pot x K ψ (h + 1) (bitFlip i v) t ≤ N * (θ * pot x K ψ h v t + 3 * x ^ K * t.length) := by
  induction t generalizing h with
  | nil => simp [pot]
  | cons u t ih =>
    rw [List.mem_cons, not_or] at hv
    have hI1 : ∀ i ∈ I, bitFlip i v ≠ u := fun i hi e => hI i hi (e ▸ List.mem_cons_self)
    have hI2 : ∀ i ∈ I, bitFlip i v ∉ t := fun i hi e => hI i hi (List.mem_cons_of_mem _ e)
    have h1 := step_dist hN hx hx1 hNx hK hK1 (Ne.symm hv.1) I hI1
    have h2 := ih (h + 1) hv.2 hI2
    simp only [pot]
    rw [sum_add_distrib, ← mul_sum]
    have hN0 : 0 < N := by
      by_contra hn
      have : N * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hx.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (hψ (h + 1))
    set p := x ^ min (hammingDist u v) K with hp
    have hp0 : 0 ≤ p := by positivity
    have hxK : 0 ≤ x ^ K := by positivity
    have h4 : ψ (h + 1) * (N * (1 / 4 * p + 3 * x ^ K)) ≤ N * (θ * (ψ h * p) + 3 * x ^ K) := by
      have e1 : ψ (h + 1) * (N * (1 / 4 * p)) ≤ N * (θ * (ψ h * p)) := by
        have := mul_le_mul_of_nonneg_right (hθ h) (by positivity : 0 ≤ N * (1 / 4 * p))
        linarith
      have e2 : ψ (h + 1) * (N * (3 * x ^ K)) ≤ 1 * (N * (3 * x ^ K)) :=
        mul_le_mul_of_nonneg_right (hψ1 _) (by positivity)
      linarith
    rw [List.length_cons]
    push_cast
    linarith

/-- Number of vertices of a list that are adjacent to `v`. -/
def touch (v : V d) (t : List (V d)) : ℕ := (t.filter fun u => hammingDist u v = 1).length

lemma touch_le_pot {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 1 ≤ K) (h : ℕ) (v : V d) (t : List (V d)) :
    (touch v t : ℝ) * x ≤ pot x K (fun _ => 1) h v t := by
  induction t generalizing h with
  | nil => simp [touch, pot]
  | cons u t ih =>
    have := ih (h + 1)
    by_cases hu : hammingDist u v = 1
    · rw [touch, List.filter_cons_of_pos (by simpa using hu), List.length_cons, pot, hu, min_eq_left hK]
      rw [touch] at this
      push_cast
      linarith [pow_one x]
    · rw [touch, List.filter_cons_of_neg (by simpa using hu), pot]
      rw [touch] at this
      have : 0 ≤ (1 : ℝ) * x ^ min (hammingDist u v) K := by positivity
      linarith

/-- If the potential without lags is large, then an old vertex is close. -/
lemma pot_large {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {K K' h₀ : ℕ} (hKK : K ≤ K') {ψ : ℕ → ℝ} (hψ : ∀ h, 0 ≤ ψ h)
    (hψ1 : ∀ h, h₀ ≤ h → ψ h = 1) (v : V d) (t : List (V d)) (h : ℕ) (hsmall : pot x K' ψ h v t < x ^ K)
    (hdist : ∀ u ∈ t, 1 ≤ hammingDist u v) :
    pot x (K + 1) (fun _ => 1) h v t ≤ (h₀ - h : ℕ) * x + t.length * x ^ (K + 1) := by
  induction t generalizing h with
  | nil => simp only [pot]; positivity
  | cons u t ih =>
    simp only [pot] at hsmall ⊢
    have hp := pot_nonneg hx.le hψ K' (h + 1) v t
    have hq : 0 ≤ ψ h * x ^ min (hammingDist u v) K' := mul_nonneg (hψ h) (by positivity)
    have := ih (h + 1) (by linarith) fun w hw => hdist w (List.mem_cons_of_mem _ hw)
    have h1 := hdist u List.mem_cons_self
    rw [List.length_cons]
    push_cast
    rcases lt_or_ge h h₀ with hlt | hge
    · have e : ((h₀ - h : ℕ) : ℝ) = ((h₀ - (h + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : h₀ - h = h₀ - (h + 1) + 1)
      have : x ^ min (hammingDist u v) (K + 1) ≤ x ^ 1 := pow_le_pow_of_le_one hx.le hx1 (le_min h1 (by omega))
      rw [e]
      have : 0 ≤ x ^ (K + 1) := by positivity
      linarith [pow_one x]
    · have hfar : K + 1 ≤ hammingDist u v := by
        by_contra hc
        rw [hψ1 h hge, one_mul] at hsmall
        have : x ^ K ≤ x ^ min (hammingDist u v) K' :=
          pow_le_pow_of_le_one hx.le hx1 ((min_le_left _ _).trans (by omega))
        linarith
      rw [min_eq_right hfar, show h₀ - h = 0 by omega]
      rw [show h₀ - (h + 1) = 0 by omega] at this
      push_cast at this ⊢
      linarith

end GrayFine
