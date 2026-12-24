module

public import OneFactorizations.Inclusion.Norm

@[expose] public section

/-!
# Hoeffding, a crude net, and the norm tail for a uniform regular graph
-/

namespace OneFactorizations.Inclusion

open Finset
open scoped Classical

noncomputable section

variable {N j : ℕ}

/-- The mode of the binomial law with integral mean. -/
lemma binom_mode (n m : ℕ) (hm : m ≤ n) (p : ℝ) (hp : p = m / n) (hn : 0 < n) :
    1 ≤ ((n : ℝ) + 1) * (n.choose m * p ^ m * (1 - p) ^ (n - m)) := by
  set b : ℕ → ℝ := fun k => p ^ k * (1 - p) ^ (n - k) * n.choose k with hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hn']; exact hmn
  have hpn : p * n = m := by rw [hp, div_mul_cancel₀ _ hn'.ne']
  have hq0 : 0 ≤ 1 - p := by linarith
  have total : ∑ k ∈ range (n + 1), b k = 1 := by
    have := add_pow p (1 - p) n
    rw [show p + (1 - p) = 1 by ring, one_pow] at this
    exact this.symm
  have b0 : ∀ k, 0 ≤ b k := fun k => by simp only [hb]; positivity
  -- consecutive terms
  have ratio : ∀ k < n, b (k + 1) * ((k + 1) * (1 - p)) = b k * ((n - k) * p) := by
    intro k hk
    have c : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * ((n : ℝ) - k) := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast Nat.choose_succ_right_eq n k
    have e : (1 - p) ^ (n - k) = (1 - p) ^ (n - (k + 1)) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    simp only [hb, pow_succ p k, e]
    linear_combination p ^ k * p * (1 - p) ^ (n - (k + 1)) * (1 - p) * c
  have up : ∀ k < m, b k ≤ b (k + 1) := by
    intro k hk
    have hkn : k < n := lt_of_lt_of_le hk hm
    have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    rcases hp1.eq_or_lt with h1 | h1
    · have : b k = 0 := by
        simp only [hb, h1, sub_self]
        rw [zero_pow (by omega : n - k ≠ 0), mul_zero, zero_mul]
      rw [this]; exact b0 _
    have hq : 0 < 1 - p := by linarith
    have hc : (0 : ℝ) < (k + 1) * (1 - p) := mul_pos (by positivity) hq
    refine le_of_mul_le_mul_right ?_ hc
    rw [ratio k hkn]
    refine mul_le_mul_of_nonneg_left ?_ (b0 k)
    nlinarith
  have down : ∀ k, m ≤ k → k < n → b (k + 1) ≤ b k := by
    intro k hk hkn
    have hkm : (m : ℝ) ≤ k := by exact_mod_cast hk
    have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    rcases hp0.eq_or_lt with h0 | h0
    · simp only [hb, ← h0]
      rw [zero_pow (Nat.succ_ne_zero k), zero_mul, zero_mul]
      positivity
    have hc : (0 : ℝ) < (n - k) * p := mul_pos (by linarith) h0
    refine le_of_mul_le_mul_right ?_ hc
    rw [← ratio k hkn]
    refine mul_le_mul_of_nonneg_left ?_ (b0 _)
    nlinarith
  have maxi : ∀ k ∈ range (n + 1), b k ≤ b m := by
    intro k hk
    rw [mem_range] at hk
    rcases le_total k m with h | h
    · have : ∀ t, k ≤ t → t ≤ m → b k ≤ b t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ t _ ih => exact fun h' => (ih (by omega)).trans (up t (by omega))
      exact this m h le_rfl
    · have : ∀ t, m ≤ t → t ≤ n → b t ≤ b m := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ t ht ih => exact fun h' => (down t ht (by omega)).trans (ih (by omega))
      exact this k h (by omega)
  have := sum_le_sum maxi
  rw [total, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
  refine this.trans_eq ?_
  simp only [hb]; ring

/-- Product Bernoulli weight of an edge set. -/
def wt (N : ℕ) (p : ℝ) (S : Finset (Sym2 (Fin N))) : ℝ := p ^ S.card * (1 - p) ^ ((D N).card - S.card)

lemma exp_le_cosh {h z : ℝ} (hz : |z| ≤ 1) :
    Real.exp (h * z) ≤ Real.cosh h + z * Real.sinh h := by
  have hz' := abs_le.1 hz
  have := convexOn_exp.2 (Set.mem_univ h) (Set.mem_univ (-h))
    (show 0 ≤ (1 + z) / 2 by linarith [hz'.1]) (show 0 ≤ (1 - z) / 2 by linarith [hz'.2])
    (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1 + z) / 2 * h + (1 - z) / 2 * -h = h * z by ring] at this
  refine this.trans_eq ?_
  rw [Real.cosh_eq, Real.sinh_eq]; ring

/-- Hoeffding's inequality for the centred edge indicators. -/
lemma hoeffding {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Sym2 (Fin N) → ℝ) :
    ∑ S ∈ (D N).powerset, wt N p S * Real.exp ((∑ e ∈ S, c e) - p * ∑ e ∈ D N, c e)
      ≤ Real.exp ((∑ e ∈ D N, c e ^ 2) / 2) := by
  have e1 : ∀ S ∈ (D N).powerset,
      wt N p S * Real.exp ((∑ e ∈ S, c e) - p * ∑ e ∈ D N, c e) =
        (∏ e ∈ S, p * Real.exp (c e * (1 - p))) *
          ∏ e ∈ D N \ S, (1 - p) * Real.exp (c e * (-p)) := by
    intro S hS
    rw [mem_powerset] at hS
    have split : (∑ e ∈ S, c e) - p * ∑ e ∈ D N, c e =
        (∑ e ∈ S, c e * (1 - p)) + ∑ e ∈ D N \ S, c e * (-p) := by
      rw [← sum_sdiff hS, ← sum_mul, ← sum_mul]; ring
    rw [split, Real.exp_add, Real.exp_sum, Real.exp_sum, prod_mul_distrib, prod_mul_distrib,
      prod_const, prod_const, card_sdiff_of_subset hS, wt]
    ring
  rw [sum_congr rfl e1, ← prod_add, sum_div, Real.exp_sum]
  refine prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_
  · have : 0 ≤ 1 - p := by linarith
    positivity
  have a := exp_le_cosh (h := c e) (z := 1 - p) (by rw [abs_le]; constructor <;> linarith)
  have b := exp_le_cosh (h := c e) (z := -p) (by rw [abs_le]; constructor <;> linarith)
  have := add_le_add (mul_le_mul_of_nonneg_left a hp0)
    (mul_le_mul_of_nonneg_left b (show 0 ≤ 1 - p by linarith))
  refine this.trans (le_of_eq_of_le ?_ (Real.cosh_le_exp_half_sq (c e)))
  ring

/-! ## The bilinear form and the net -/

def bform (p : ℝ) (x y : Fin N → ℝ) (S : Finset (Sym2 (Fin N))) : ℝ :=
  ∑ a, ∑ b, x a * y b * ((if s(a, b) ∈ S then 1 else 0) - p)

def coef (x y : Fin N → ℝ) (e : Sym2 (Fin N)) : ℝ :=
  ∑ q ∈ (univ.offDiag : Finset (Fin N × Fin N)).filter (fun q => s(q.1, q.2) = e), x q.1 * y q.2

lemma bform_eq (p : ℝ) (x y : Fin N → ℝ) {S : Finset (Sym2 (Fin N))} (hS : S ⊆ D N) :
    bform p x y S = -p * (∑ a, x a * y a)
      + ((∑ e ∈ S, coef x y e) - p * ∑ e ∈ D N, coef x y e) := by
  have h1 : bform p x y S = ∑ q ∈ (univ.diag : Finset (Fin N × Fin N)),
      x q.1 * y q.2 * ((if s(q.1, q.2) ∈ S then 1 else 0) - p)
      + ∑ q ∈ (univ.offDiag : Finset (Fin N × Fin N)),
        x q.1 * y q.2 * ((if s(q.1, q.2) ∈ S then 1 else 0) - p) := by
    rw [bform, ← sum_union (disjoint_diag_offDiag _), diag_union_offDiag, sum_product]
  have h2 : ∑ q ∈ (univ.diag : Finset (Fin N × Fin N)),
      x q.1 * y q.2 * ((if s(q.1, q.2) ∈ S then 1 else 0) - p) = -p * ∑ a, x a * y a := by
    rw [sum_diag, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have : s(a, a) ∉ S := fun h => (mem_filter.1 (hS h)).2 rfl
    rw [if_neg this]; ring
  have h3 : ∑ q ∈ (univ.offDiag : Finset (Fin N × Fin N)),
      x q.1 * y q.2 * ((if s(q.1, q.2) ∈ S then 1 else 0) - p)
      = ∑ e ∈ D N, coef x y e * ((if e ∈ S then 1 else 0) - p) := by
    rw [← sum_fiberwise_of_maps_to (g := fun q : Fin N × Fin N => s(q.1, q.2)) (t := D N)]
    · refine sum_congr rfl fun e _ => ?_
      rw [coef, sum_mul]
      exact sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2]
    · intro q hq
      simpa [D] using (mem_offDiag.1 hq).2.2
  have h4 : ∑ e ∈ D N, coef x y e * ((if e ∈ S then 1 else 0) - p)
      = (∑ e ∈ S, coef x y e) - p * ∑ e ∈ D N, coef x y e := by
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
    rw [sum_ite_mem, inter_eq_right.2 hS, mul_sum]
    simp only [mul_comm p]
  rw [h1, h2, h3, h4]

lemma sum_coef_sq (x y : Fin N → ℝ) :
    ∑ e ∈ D N, coef x y e ^ 2 ≤ 2 * ((∑ a, x a ^ 2) * ∑ b, y b ^ 2) := by
  set F := fun e => (univ.offDiag : Finset (Fin N × Fin N)).filter (fun q => s(q.1, q.2) = e)
    with hF
  have two : ∀ e ∈ D N, (F e).card ≤ 2 := by
    intro e _
    induction e using Sym2.inductionOn with
    | hf a b =>
      have : F s(a, b) ⊆ {(a, b), (b, a)} := by
        intro q hq
        rw [hF, mem_filter] at hq
        rw [mem_insert, mem_singleton]
        rcases Sym2.eq_iff.1 hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
      exact (card_le_card this).trans card_le_two
  have each : ∀ e ∈ D N, coef x y e ^ 2 ≤ 2 * ∑ q ∈ F e, (x q.1 * y q.2) ^ 2 := by
    intro e he
    refine (sq_sum_le_card_mul_sum_sq (s := F e) (f := fun q => x q.1 * y q.2)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast two e he)
      (sum_nonneg fun _ _ => sq_nonneg _)
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have maps : ∀ q ∈ (univ.offDiag : Finset (Fin N × Fin N)), s(q.1, q.2) ∈ D N := by
    intro q hq
    simpa [D] using (mem_offDiag.1 hq).2.2
  rw [hF, sum_fiberwise_of_maps_to maps (fun q => (x q.1 * y q.2) ^ 2), sum_mul_sum,
    ← sum_product']
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans_eq ?_
  rw [univ_product_univ]
  exact sum_congr rfl fun q _ => mul_pow _ _ _

/-- The net: vectors with coordinates in `N^{-2} ℤ ∩ [-1,1]` and square norm at most `4`. -/
def net (N : ℕ) : Finset (Fin N → ℝ) :=
  (Fintype.piFinset fun _ : Fin N =>
    (Icc (-((N ^ 2 : ℕ) : ℤ)) ((N ^ 2 : ℕ) : ℤ)).image fun z : ℤ => (z : ℝ) / (N ^ 2 : ℕ)).filter
      fun x => ∑ a, x a ^ 2 ≤ 4

lemma card_net (hN : 1 ≤ N) : ((net N).card : ℝ) ≤ (3 * (N : ℝ) ^ 2) ^ N := by
  have h : (net N).card ≤ (3 * N ^ 2) ^ N := by
    refine (card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset_const]
    refine Nat.pow_le_pow_left (card_image_le.trans ?_) _
    rw [Int.card_Icc]
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
    omega
  exact_mod_cast h

lemma round_net (hN : 2 ≤ N) (g : Fin N → ℝ) (hg : ∑ a, g a ^ 2 ≤ 1) :
    ∃ x ∈ net N, ∀ a, |x a - g a| ≤ 1 / (N : ℝ) ^ 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hK : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  set x : Fin N → ℝ := fun a => (⌊(N : ℝ) ^ 2 * g a⌋ : ℝ) / (N : ℝ) ^ 2 with hx
  have g1 : ∀ a, -1 ≤ g a ∧ g a ≤ 1 := by
    intro a
    have : g a ^ 2 ≤ 1 :=
      (single_le_sum (f := fun a => g a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans hg
    exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 this)
  have close : ∀ a, |x a - g a| ≤ 1 / (N : ℝ) ^ 2 := by
    intro a
    have e : x a - g a = ((⌊(N : ℝ) ^ 2 * g a⌋ : ℝ) - (N : ℝ) ^ 2 * g a) / (N : ℝ) ^ 2 := by
      simp only [hx]; field_simp
    rw [e, abs_div, abs_of_pos hK]
    refine div_le_div_of_nonneg_right ?_ hK.le
    have h1 := Int.floor_le ((N : ℝ) ^ 2 * g a)
    have h2 := Int.lt_floor_add_one ((N : ℝ) ^ 2 * g a)
    rw [abs_le]; constructor <;> linarith
  refine ⟨x, ?_, close⟩
  rw [net, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun a => mem_image.2 ⟨⌊(N : ℝ) ^ 2 * g a⌋, mem_Icc.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine Int.le_floor.2 ?_
    push_cast
    have := mul_le_mul_of_nonneg_left (g1 a).1 hK.le
    linarith
  · refine Int.floor_le_iff.2 ?_
    push_cast
    have := mul_le_mul_of_nonneg_left (g1 a).2 hK.le
    linarith
  · simp only [hx]; push_cast; rfl
  · have h1 : ∀ a ∈ univ, x a ^ 2 ≤ 2 * g a ^ 2 + 2 * (1 / (N : ℝ) ^ 2) ^ 2 := by
      intro a _
      have h := close a
      have : (x a - g a) ^ 2 ≤ (1 / (N : ℝ) ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith [sq_nonneg (x a - 2 * g a)]
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (N : ℝ) * (2 * (1 / (N : ℝ) ^ 2) ^ 2) ≤ 1 := by
      have e : (N : ℝ) * (2 * (1 / (N : ℝ) ^ 2) ^ 2) = 2 / (N : ℝ) ^ 3 := by field_simp
      rw [e, div_le_one (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) hN' 3
      linarith
    linarith

/-- `‖(A - pJ) g‖ ≤ t ‖g‖` for every `g`. -/
def Nice (p t : ℝ) (S : Finset (Sym2 (Fin N))) : Prop :=
  ∀ g : Fin N → ℝ, ∑ x, (∑ y, ((if s(x, y) ∈ S then 1 else 0) - p) * g y) ^ 2
    ≤ t ^ 2 * ∑ y, g y ^ 2

lemma abs_entry_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Prop) [Decidable P] :
    |(if P then (1 : ℝ) else 0) - p| ≤ 1 := by
  rw [abs_le]; split <;> constructor <;> linarith

lemma nice_of_net (hN : 2 ≤ N) {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 6 ≤ t)
    {S : Finset (Sym2 (Fin N))} (h : ∀ x ∈ net N, ∀ y ∈ net N, bform p x y S ≤ t / 2) :
    Nice p t S := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have unit : ∀ g h' : Fin N → ℝ, ∑ a, g a ^ 2 ≤ 1 → ∑ a, h' a ^ 2 ≤ 1 → bform p g h' S ≤ t := by
    intro g h' hg hh
    obtain ⟨x, hx, cx⟩ := round_net hN g hg
    obtain ⟨y, hy, cy⟩ := round_net hN h' hh
    have key := h x hx y hy
    have hx4 := (mem_filter.1 hx).2
    have hxa : ∀ a, |x a| ≤ 2 := by
      intro a
      have : x a ^ 2 ≤ 4 :=
        (single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans hx4
      exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
    have hha : ∀ a, |h' a| ≤ 1 := by
      intro a
      have : h' a ^ 2 ≤ 1 :=
        (single_le_sum (f := fun a => h' a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans hh
      exact (sq_le_one_iff_abs_le_one _).1 this
    have diff : bform p g h' S - bform p x y S ≤ 3 := by
      have term : ∀ a b : Fin N, g a * h' b * ((if s(a, b) ∈ S then 1 else 0) - p)
          - x a * y b * ((if s(a, b) ∈ S then 1 else 0) - p) ≤ 3 / (N : ℝ) ^ 2 := by
        intro a b
        rw [← sub_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (abs_entry_le hp0 hp1 _)).trans ?_
        have e : g a * h' b - x a * y b = -((x a - g a) * h' b + x a * (y b - h' b)) := by ring
        rw [e, abs_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (cx a) (hha b) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul (hxa a) (cy b) (abs_nonneg _) (by norm_num)
        have e3 : (3 : ℝ) / (N : ℝ) ^ 2 = 1 / (N : ℝ) ^ 2 * 1 + 2 * (1 / (N : ℝ) ^ 2) := by ring
        rw [e3]; exact add_le_add h1 h2
      have := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => term a b
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      unfold bform
      refine this.trans_eq ?_
      have : (N : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  intro g
  set w : Fin N → ℝ := fun x => ∑ y, ((if s(x, y) ∈ S then 1 else 0) - p) * g y with hw
  change ∑ x, w x ^ 2 ≤ t ^ 2 * ∑ y, g y ^ 2
  set A := ∑ x, w x ^ 2 with hA
  set B := ∑ y, g y ^ 2 with hB
  have A0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have B0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  rcases A0.eq_or_lt with hA0 | hA0
  · rw [← hA0]; positivity
  have Bpos : 0 < B := by
    refine B0.lt_of_ne fun hB0 => ?_
    have gz : ∀ y, g y = 0 := by
      intro y
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hB0.symm y (mem_univ y)
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have : A = 0 := by simp [hA, hw, gz]
    linarith
  set a := Real.sqrt A with ha
  set b := Real.sqrt B with hb
  have a0 : 0 < a := Real.sqrt_pos.2 hA0
  have b0 : 0 < b := Real.sqrt_pos.2 Bpos
  have a2 : a ^ 2 = A := Real.sq_sqrt A0
  have b2 : b ^ 2 = B := Real.sq_sqrt B0
  have norm1 : ∀ (f : Fin N → ℝ) (c : ℝ), 0 < c → c ^ 2 = ∑ x, f x ^ 2 →
      ∑ x, (f x / c) ^ 2 ≤ 1 := by
    intro f c c0 e
    simp only [div_pow]
    rw [← sum_div, ← e, div_self (pow_ne_zero 2 c0.ne')]
  have key := unit (fun x => w x / a) (fun y => g y / b) (norm1 w a a0 a2) (norm1 g b b0 b2)
  have val : bform p (fun x => w x / a) (fun y => g y / b) S = A / (a * b) := by
    rw [hA, sum_div]
    unfold bform
    refine sum_congr rfl fun x _ => ?_
    have : w x ^ 2 = w x * ∑ y, ((if s(x, y) ∈ S then 1 else 0) - p) * g y := by rw [sq]
    rw [this, mul_sum, sum_div]
    refine sum_congr rfl fun y _ => ?_
    field_simp
  rw [val, div_le_iff₀ (mul_pos a0 b0), ← a2] at key
  have : a ≤ t * b := by nlinarith
  calc A = a ^ 2 := a2.symm
    _ ≤ (t * b) ^ 2 := pow_le_pow_left₀ a0.le this 2
    _ = t ^ 2 * B := by rw [mul_pow, b2]

/-! ## Conclusion -/

lemma tail_pair {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 16 ≤ t) {x y : Fin N → ℝ}
    (hx : x ∈ net N) (hy : y ∈ net N) :
    ∑ S ∈ (D N).powerset.filter (fun S => t / 2 < bform p x y S), wt N p S
      ≤ Real.exp (-(t ^ 2 / 1024)) := by
  have hx4 := (mem_filter.1 hx).2
  have hy4 := (mem_filter.1 hy).2
  have wt0 : ∀ S, 0 ≤ wt N p S := fun S => by
    have : 0 ≤ 1 - p := by linarith
    unfold wt; positivity
  set l := t / 128 with hl
  have l0 : 0 ≤ l := by rw [hl]; linarith
  have diag : |p * ∑ a, x a * y a| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg hp0]
    have h1 : |∑ a, x a * y a| ≤ 4 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ a ∈ univ, |x a * y a| ≤ (x a ^ 2 + y a ^ 2) / 2 := by
        intro a _
        rw [abs_mul]
        nlinarith [sq_nonneg (|x a| - |y a|), sq_abs (x a), sq_abs (y a)]
      refine (sum_le_sum this).trans ?_
      rw [← sum_div, sum_add_distrib]
      linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans h1
  have hc : ∑ e ∈ D N, (l * coef x y e) ^ 2 ≤ l ^ 2 * 32 := by
    simp only [mul_pow]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_coef_sq x y).trans ?_) (sq_nonneg _)
    have := mul_le_mul hx4 hy4 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have mk : ∀ S ∈ (D N).powerset.filter (fun S => t / 2 < bform p x y S),
      wt N p S ≤ (wt N p S * Real.exp ((∑ e ∈ S, l * coef x y e)
        - p * ∑ e ∈ D N, l * coef x y e)) * Real.exp (-(l * (t / 4))) := by
    intro S hS
    rw [mem_filter, mem_powerset] at hS
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (wt0 S) (Real.one_le_exp ?_)
    rw [← mul_sum, ← mul_sum]
    have h2 := hS.2
    rw [bform_eq p x y hS.1] at h2
    have := abs_le.1 diag
    have h3 : t / 4 ≤ (∑ e ∈ S, coef x y e) - p * ∑ e ∈ D N, coef x y e := by
      linarith [this.1, this.2]
    have := mul_le_mul_of_nonneg_left h3 l0
    linarith
  refine (sum_le_sum mk).trans ?_
  rw [← sum_mul]
  have h4 := sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun S => t / 2 < bform p x y S) (D N).powerset)
    (f := fun S => wt N p S * Real.exp ((∑ e ∈ S, l * coef x y e)
      - p * ∑ e ∈ D N, l * coef x y e))
    (fun S _ _ => mul_nonneg (wt0 S) (Real.exp_pos _).le)
  have h5 := h4.trans (hoeffding hp0 hp1 (fun e => l * coef x y e))
  refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have e : l ^ 2 * 16 + -(l * (t / 4)) = -(t ^ 2 / 1024) := by rw [hl]; ring
  linarith

lemma card_D_two : 2 * (D N).card = N * (N - 1) := by
  have h : ∀ x : Fin N, dg' (D N) x = N - 1 := by
    intro x
    rw [dg'_eq_nbr le_rfl]
    have : nbr (D N) x = univ.erase x := by
      ext y; simp [mem_nbr, D, eq_comm]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [← sum_dg' le_rfl, sum_congr rfl fun x _ => h x, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- The `j`-regular edge sets. -/
lemma card_regs_withDeg : (regs N j).card = (withDeg fun _ : Fin N => j).card := by
  have e : ∀ G : SimpleGraph (Fin N), ∀ x, (univ.filter (G.Adj x)).card = dg' G.edgeFinset x := by
    intro G x
    rw [dg'_eq_nbr]
    · congr 1; ext y; simp [mem_nbr]
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      exact mem_filter.2 ⟨mem_univ _, G.not_isDiag_of_mem_edgeSet he⟩
  have back : ∀ S : Finset (Sym2 (Fin N)), S ⊆ D N →
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))).edgeFinset = S := by
    intro S hS
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨fun h => h.1, fun h => ⟨h, (mem_filter.1 (hS h)).2⟩⟩
  refine card_bij' (fun G _ => G.edgeFinset) (fun S _ => SimpleGraph.fromEdgeSet (S : Set _))
    (fun G hG => ?_) (fun S hS => ?_) (fun G _ => by simp) fun S hS => ?_
  · refine mem_filter.2 ⟨mem_powerset.2 fun e he => ?_, fun x => ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at he
      exact mem_filter.2 ⟨mem_univ _, G.not_isDiag_of_mem_edgeSet he⟩
    · rw [← e]; exact mem_regs.1 hG x
  · rw [withDeg, mem_filter, mem_powerset] at hS
    refine mem_regs.2 fun x => ?_
    rw [e]
    refine Eq.trans ?_ (hS.2 x)
    congr 1
    convert back S hS.1
  · rw [withDeg, mem_filter, mem_powerset] at hS
    convert back S hS.1

/-- There are many regular graphs. -/
lemma choose_le_regs (hj : j < N) {m : ℕ} (hm : 2 * m = N * j) :
    (D N).card.choose m ≤ N ^ N * (regs N j).card := by
  have hN : 0 < N := by omega
  set DS : Finset (Fin N → ℕ) :=
    (Fintype.piFinset fun _ : Fin N => range N).filter fun d => ∑ x, d x = N * j with hDS
  have cover : (D N).powersetCard m ⊆ DS.biUnion withDeg := by
    intro S hS
    rw [mem_powersetCard] at hS
    have hsum : ∑ x, dg' S x = N * j := by rw [sum_dg' hS.1, hS.2, hm]
    refine mem_biUnion.2 ⟨dg' S, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, hsum⟩, ?_⟩
    · rw [mem_range, dg'_eq_nbr hS.1]
      have : nbr S x ⊆ univ.erase x := by
        intro y hy
        refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
        subst h
        exact (mem_filter.1 (hS.1 (mem_nbr.1 hy))).2 rfl
      have := card_le_card this
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      omega
    · exact mem_filter.2 ⟨mem_powerset.2 hS.1, fun _ => rfl⟩
  have h1 := card_le_card cover
  rw [card_powersetCard] at h1
  refine h1.trans (card_biUnion_le.trans ?_)
  have h2 : ∀ d ∈ DS, (withDeg d).card ≤ (regs N j).card := by
    intro d hd
    rw [card_regs_withDeg]
    exact regular_max hN hj d (mem_filter.1 hd).2
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq ?_)
  rw [Fintype.card_piFinset_const, card_range]

/-- **Norm tail for a uniform `j`-regular graph.** -/
theorem norm_tail (hN : 3 ≤ N) (hj1 : 1 ≤ j) (hj : j < N) (hpar : Even (N * j)) {t : ℝ}
    (ht : 16 ≤ t) :
    (((regs N j).filter fun G => ¬Nice ((j : ℝ) / ((N : ℝ) - 1)) t G.edgeFinset).card : ℝ)
      ≤ (N : ℝ) ^ (9 * N) * Real.exp (-(t ^ 2 / 1024)) * (regs N j).card := by
  set p : ℝ := (j : ℝ) / ((N : ℝ) - 1) with hp
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hp0 : 0 < p := div_pos (by linarith) (by linarith)
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (by linarith)]; linarith
  obtain ⟨m, hm⟩ := hpar
  have hm2 : 2 * m = N * j := by omega
  set n := (D N).card with hn
  have hn2 : 2 * n = N * (N - 1) := card_D_two
  have hmn : m ≤ n := by
    have : N * j ≤ N * (N - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hn0 : 0 < n := by
    have : 3 * 2 ≤ N * (N - 1) := Nat.mul_le_mul hN (by omega)
    omega
  have hpm : p = m / n := by
    have e1 : (2 : ℝ) * m = N * j := by exact_mod_cast hm2
    have e2 : (2 : ℝ) * n = N * ((N : ℝ) - 1) := by
      have : ((2 * n : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by rw [hn2]
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one,
        Nat.cast_ofNat] at this
    have n0 : (n : ℝ) ≠ 0 := by positivity
    have d0 : (N : ℝ) - 1 ≠ 0 := by intro h; linarith
    rw [hp, div_eq_div_iff d0 n0]
    have : (2 : ℝ) * (j * n) = 2 * (m * ((N : ℝ) - 1)) := by
      linear_combination (j : ℝ) * e2 - ((N : ℝ) - 1) * e1
    linarith
  set w0 := p ^ m * (1 - p) ^ (n - m) with hw0
  have w00 : 0 ≤ w0 := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  set bad := (regs N j).filter fun G => ¬Nice p t G.edgeFinset with hbad
  set U := (net N ×ˢ net N).biUnion fun q =>
    (D N).powerset.filter (fun S => t / 2 < bform p q.1 q.2 S) with hU
  have wt0 : ∀ S, 0 ≤ wt N p S := fun S => by
    have : 0 ≤ 1 - p := by linarith
    unfold wt; positivity
  have PU : ∑ S ∈ U, wt N p S ≤ (net N).card * (net N).card * Real.exp (-(t ^ 2 / 1024)) := by
    have sub : ∀ (I : Finset ((Fin N → ℝ) × (Fin N → ℝ)))
        (F : (Fin N → ℝ) × (Fin N → ℝ) → Finset (Finset (Sym2 (Fin N)))),
        ∑ S ∈ I.biUnion F, wt N p S ≤ ∑ q ∈ I, ∑ S ∈ F q, wt N p S := by
      intro I F
      induction I using Finset.induction with
      | empty => simp
      | insert a s h ih =>
        rw [biUnion_insert, sum_insert h]
        have := sum_union_inter (s₁ := F a) (s₂ := s.biUnion F) (f := wt N p)
        have : 0 ≤ ∑ S ∈ F a ∩ s.biUnion F, wt N p S := sum_nonneg fun _ _ => wt0 _
        linarith
    refine (sub _ _).trans ?_
    refine (sum_le_sum fun q hq => tail_pair hp0.le hp1 ht (mem_product.1 hq).1
      (mem_product.1 hq).2).trans_eq ?_
    rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
  have badU : (bad.card : ℝ) * w0 ≤ ∑ S ∈ U, wt N p S := by
    have inj : Set.InjOn (fun G : SimpleGraph (Fin N) => G.edgeFinset) bad := by
      intro a _ b _ h
      exact SimpleGraph.edgeFinset_inj.1 h
    have img : bad.image (fun G => G.edgeFinset) ⊆ U := by
      intro S hS
      obtain ⟨G, hG, rfl⟩ := mem_image.1 hS
      rw [hbad, mem_filter] at hG
      have hsub : G.edgeFinset ⊆ D N := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        exact mem_filter.2 ⟨mem_univ _, G.not_isDiag_of_mem_edgeSet he⟩
      by_contra hc
      refine hG.2 (nice_of_net (by omega) hp0.le hp1 (by linarith) fun x hx y hy => ?_)
      by_contra hxy
      push Not at hxy
      exact hc (mem_biUnion.2 ⟨(x, y), mem_product.2 ⟨hx, hy⟩,
        mem_filter.2 ⟨mem_powerset.2 hsub, hxy⟩⟩)
    have weight : ∀ G ∈ bad, wt N p G.edgeFinset = w0 := by
      intro G hG
      have hG' := (mem_filter.1 hG).1
      have hsub : G.edgeFinset ⊆ D N := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        exact mem_filter.2 ⟨mem_univ _, G.not_isDiag_of_mem_edgeSet he⟩
      have hc : G.edgeFinset.card = m := by
        have h1 := sum_dg' hsub
        have h2 : ∀ x, dg' G.edgeFinset x = j := by
          intro x
          rw [dg'_eq_nbr hsub, ← mem_regs.1 hG' x]
          congr 1; ext y; simp [mem_nbr]
        rw [sum_congr rfl fun x _ => h2 x, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul] at h1
        omega
      rw [wt, hc]
    have := sum_le_sum_of_subset_of_nonneg img (f := wt N p) fun S _ _ => wt0 S
    rwa [sum_image inj, sum_congr rfl weight, sum_const, nsmul_eq_mul] at this
  have many : 1 ≤ ((n : ℝ) + 1) * ((N : ℝ) ^ N * (regs N j).card) * w0 := by
    have h1 := binom_mode n m hmn p hpm hn0
    have h2 : (n.choose m : ℝ) ≤ (N : ℝ) ^ N * (regs N j).card := by
      exact_mod_cast choose_le_regs (N := N) hj hm2
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_right h2 w00
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    rw [hw0] at this ⊢
    refine le_of_eq_of_le (by ring) (this.trans_eq (by ring))
  have hnN : (n : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by
    have : n + 1 ≤ N ^ 2 := by
      have h1 : N * (N - 1) + N = N ^ 2 := by
        rw [sq, ← Nat.mul_succ]; congr 1; omega
      omega
    exact_mod_cast this
  have hnet : ((net N).card : ℝ) ≤ ((N : ℝ) ^ 3) ^ N := by
    refine (card_net (by omega)).trans (pow_le_pow_left₀ (by positivity) ?_ N)
    have := mul_le_mul_of_nonneg_right hN' (sq_nonneg (N : ℝ))
    nlinarith
  set E := Real.exp (-(t ^ 2 / 1024)) with hE
  have E0 : 0 ≤ E := (Real.exp_pos _).le
  have R0 : (0 : ℝ) ≤ (regs N j).card := Nat.cast_nonneg _
  have step1 : (bad.card : ℝ) ≤ ((net N).card * (net N).card * E) *
      (((n : ℝ) + 1) * ((N : ℝ) ^ N * (regs N j).card)) := by
    have h1 := mul_le_mul_of_nonneg_left many (Nat.cast_nonneg bad.card : (0 : ℝ) ≤ bad.card)
    have h2 := mul_le_mul_of_nonneg_right (badU.trans PU)
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((N : ℝ) ^ N * (regs N j).card))
    rw [mul_one] at h1
    refine h1.trans (le_of_eq_of_le (by ring) h2)
  have step2 : ((net N).card * (net N).card * E) * (((n : ℝ) + 1) * ((N : ℝ) ^ N * (regs N j).card))
      ≤ (((N : ℝ) ^ 3) ^ N * ((N : ℝ) ^ 3) ^ N * E) *
        ((N : ℝ) ^ 2 * ((N : ℝ) ^ N * (regs N j).card)) := by
    gcongr
  refine step1.trans (step2.trans ?_)
  have e : (((N : ℝ) ^ 3) ^ N * ((N : ℝ) ^ 3) ^ N * E) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ N *
      (regs N j).card)) = (N : ℝ) ^ (7 * N + 2) * E * (regs N j).card := by
    rw [← pow_mul, pow_succ, pow_succ, show 7 * N = 3 * N + 3 * N + N by ring, pow_add, pow_add]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ E0) R0
  exact pow_le_pow_right₀ (by linarith) (by omega)

end

end OneFactorizations.Inclusion
