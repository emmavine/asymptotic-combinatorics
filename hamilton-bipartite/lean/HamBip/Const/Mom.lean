module

public import HamBip.Ratio
public import LatinSeq.Theorem

/-!
# Means of products of entries of `Y` are polynomials in `n / j`, up to `O(n⁻²)`

`Ap r d C n g`: there is a polynomial `q` of degree at most `d` with coefficients at most `C` such that `|g j - q (n / j)| ≤ C / n²` for all
`j ≤ n ≤ r j`. The polynomial is never computed.

`mom`: for every `k`, uniformly over `k` edges (repetitions allowed), the mean of the product of the entries of `Y` has this property.
Repeated edges are removed with `Y² = (x - 2) Y + (x - 1)`, `x = n / j`; the moments of order at most two of different entries are known
exactly, the others are `O(n⁻²)`.
-/

@[expose] public section

namespace HamBip.Const

open Finset Polynomial Filter
open LatinSeq (Bip regs Emu pdens Ymat CentredMoments)
open LatinSeq.Moments
open scoped Classical Topology

noncomputable section

/-! ## Approximation by a polynomial -/

def Ap (r d : ℕ) (C : ℝ) (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∃ q : ℝ[X], q.natDegree ≤ d ∧ (∀ k, |q.coeff k| ≤ C) ∧ ∀ j, n ≤ r * j → j ≤ n → |g j - q.eval ((n : ℝ) / j)| ≤ C / (n : ℝ) ^ 2

variable {r d n : ℕ} {C : ℝ} {g : ℕ → ℝ}

theorem Ap.nonneg (h : Ap r d C n g) : 0 ≤ C := by
  obtain ⟨q, _, h, _⟩ := h; exact (abs_nonneg _).trans (h 0)

theorem Ap.mono {d' : ℕ} {C' : ℝ} (h : Ap r d C n g) (hd : d ≤ d') (hC : C ≤ C') : Ap r d' C' n g := by
  obtain ⟨q, h1, h2, h3⟩ := h
  exact ⟨q, h1.trans hd, fun k => (h2 k).trans hC, fun j a b => (h3 j a b).trans (div_le_div_of_nonneg_right hC (by positivity))⟩

theorem Ap.congr {g' : ℕ → ℝ} (h : Ap r d C n g) (e : ∀ j, n ≤ r * j → j ≤ n → g' j = g j) : Ap r d C n g' := by
  obtain ⟨q, h1, h2, h3⟩ := h
  exact ⟨q, h1, h2, fun j a b => by rw [e j a b]; exact h3 j a b⟩

theorem Ap.poly {q : ℝ[X]} (h1 : q.natDegree ≤ d) (h2 : ∀ k, |q.coeff k| ≤ C) : Ap r d C n fun j => q.eval ((n : ℝ) / j) :=
  ⟨q, h1, h2, fun j _ _ => by rw [sub_self, abs_zero]; exact div_nonneg ((abs_nonneg _).trans (h2 0)) (by positivity)⟩

/-- Weighted sums. -/
theorem Ap.sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℕ → ℝ) (hC : 0 ≤ C) (h : ∀ a ∈ s, Ap r d C n (f a)) :
    Ap r d (C * ∑ a ∈ s, |w a|) n fun j => ∑ a ∈ s, w a * f a j := by
  choose! q h1 h2 h3 using h
  refine ⟨∑ a ∈ s, Polynomial.C (w a) * q a, natDegree_sum_le_of_forall_le _ _ fun a ha => (natDegree_C_mul_le _ _).trans (h1 a ha), fun k => ?_, fun j a b => ?_⟩
  · rw [finsetSum_coeff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [coeff_C_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h2 a ha k) (abs_nonneg _)
  · rw [eval_finsetSum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum, sum_div]
    refine sum_le_sum fun c hc => ?_
    rw [eval_mul, eval_C, ← mul_sub, abs_mul]
    calc |w c| * |f c j - (q c).eval ((n : ℝ) / j)| ≤ |w c| * (C / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (h3 c hc j a b) (abs_nonneg _)
      _ = _ := by ring

theorem Ap.add {d' : ℕ} {C' : ℝ} {g' : ℕ → ℝ} (h : Ap r d C n g) (h' : Ap r d' C' n g') : Ap r (max d d') (C + C') n fun j => g j + g' j := by
  have c0 := h.nonneg
  have c0' := h'.nonneg
  obtain ⟨q, h1, h2, h3⟩ := h
  obtain ⟨q', h1', h2', h3'⟩ := h'
  refine ⟨q + q', (natDegree_add_le _ _).trans (max_le_max h1 h1'), fun k => ?_, fun j a b => ?_⟩
  · rw [coeff_add]; exact (abs_add_le _ _).trans (add_le_add (h2 k) (h2' k))
  · rw [eval_add, add_div]
    have : g j + g' j - (q.eval ((n : ℝ) / j) + q'.eval ((n : ℝ) / j)) = (g j - q.eval ((n : ℝ) / j)) + (g' j - q'.eval ((n : ℝ) / j)) := by ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add (h3 j a b) (h3' j a b))

theorem Ap.smul (c : ℝ) (h : Ap r d C n g) : Ap r d (|c| * C) n fun j => c * g j := by
  obtain ⟨q, h1, h2, h3⟩ := h
  refine ⟨Polynomial.C c * q, (natDegree_C_mul_le _ _).trans h1, fun k => ?_, fun j a b => ?_⟩
  · rw [coeff_C_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (h2 k) (abs_nonneg _)
  · rw [eval_mul, eval_C, ← mul_sub, abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (h3 j a b) (abs_nonneg _)

/-- The range of `n / j`. -/
theorem range_x (hn : 0 < n) {j : ℕ} (h1 : n ≤ r * j) (h2 : j ≤ n) : 0 < j ∧ 1 ≤ (n : ℝ) / j ∧ (n : ℝ) / j ≤ r := by
  have hj : 0 < j := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at h1; omega
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  refine ⟨hj, ?_, ?_⟩
  · rw [le_div_iff₀ j0, one_mul]; exact_mod_cast h2
  · rw [div_le_iff₀ j0]; exact_mod_cast h1

/-- Multiplication by `x + c`. -/
theorem Ap.lin (hn : 0 < n) {c : ℝ} (hc : |c| ≤ 2) (h : Ap r d C n g) : Ap r (d + 1) ((r + 3) * C) n fun j => ((n : ℝ) / j + c) * g j := by
  have c0 := h.nonneg
  obtain ⟨q, h1, h2, h3⟩ := h
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine ⟨(X + Polynomial.C c) * q, natDegree_mul_le.trans ?_, fun k => ?_, fun j a b => ?_⟩
  · rw [natDegree_X_add_C]; omega
  · rw [add_mul, coeff_add, coeff_C_mul]
    have e1 : |(X * q).coeff k| ≤ C := by
      cases k with
      | zero => rw [coeff_X_mul_zero, abs_zero]; exact c0
      | succ k => rw [coeff_X_mul]; exact h2 k
    have e2 : |c * q.coeff k| ≤ 2 * C := by rw [abs_mul]; exact mul_le_mul hc (h2 k) (abs_nonneg _) zero_le_two
    calc _ ≤ C + 2 * C := (abs_add_le _ _).trans (add_le_add e1 e2)
      _ ≤ (r + 3) * C := by nlinarith
  · obtain ⟨_, x1, x2⟩ := range_x hn a b
    rw [eval_mul, eval_add, eval_X, eval_C, ← mul_sub, abs_mul, mul_div_assoc]
    refine mul_le_mul ?_ (h3 j a b) (abs_nonneg _) (by linarith)
    have := abs_le.1 hc
    rw [abs_le]; constructor <;> linarith

/-! ## Products of entries -/

/-- `Y = x (1_e - p)`. -/
theorem Y_cen {j : ℕ} (hj : 0 < j) (hn : 0 < n) (G : Bip n) (e : Fin n × Fin n) :
    Ymat G (pdens n j) e.1 e.2 = (n : ℝ) / j * cen j G e := by
  have j0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Ymat cen pdens
  split_ifs
  · field_simp
  · field_simp; ring

theorem Y_sq {j : ℕ} (hj : 0 < j) (hn : 0 < n) (G : Bip n) (u v : Fin n) :
    Ymat G (pdens n j) u v * Ymat G (pdens n j) u v = ((n : ℝ) / j + -2) * Ymat G (pdens n j) u v + ((n : ℝ) / j + -1) := by
  have j0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Ymat pdens
  rw [inv_div]
  split_ifs <;> ring

/-- The product of the entries. -/
def PY (n j : ℕ) (s : Multiset (Fin n × Fin n)) (G : Bip n) : ℝ := (s.map fun e => Ymat G (pdens n j) e.1 e.2).prod

theorem PY_cons (j : ℕ) (e : Fin n × Fin n) (s : Multiset (Fin n × Fin n)) (G : Bip n) :
    PY n j (e ::ₘ s) G = Ymat G (pdens n j) e.1 e.2 * PY n j s G := by unfold PY; rw [Multiset.map_cons, Multiset.prod_cons]

theorem PY_finset {j : ℕ} (hj : 0 < j) (hn : 0 < n) (H : Finset (Fin n × Fin n)) (G : Bip n) :
    PY n j H.val G = ((n : ℝ) / j) ^ H.card * aH j H G := by
  have : PY n j H.val G = ∏ e ∈ H, Ymat G (pdens n j) e.1 e.2 := rfl
  rw [this, prod_congr rfl fun e _ => Y_cen hj hn G e, prod_mul_distrib, prod_const]; rfl

theorem xp {j : ℕ} (hj : 0 < j) (hn : 0 < n) : (n : ℝ) / j * pdens n j = 1 := by
  have j0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold pdens; field_simp

/-- Two different entries. -/
theorem two_entries (hn : 2 ≤ n) {e f : Fin n × Fin n} (hef : e ≠ f) : Ap 4 1 1 n fun j => Emu n j fun G => PY n j ({e, f} : Finset (Fin n × Fin n)).val G := by
  have n0 : 0 < n := by omega
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  -- the exact value
  obtain ⟨c, hc, val⟩ : ∃ c : ℝ, |c| ≤ 1 ∧ ∀ j, 0 < j → j ≤ n → Emu n j (fun G => aH j {e, f} G) = c * (pdens n j * (1 - pdens n j)) := by
    obtain ⟨u, v⟩ := e
    obtain ⟨u', v'⟩ := f
    have pr : ∀ j, (fun G : Bip n => aH j {(u, v), (u', v')} G) = fun G => cen j G (u, v) * cen j G (u', v') := fun j => by
      funext G; unfold aH; rw [prod_pair hef]
    have one : ∀ j, j ≤ n → EL n j (fun _ => 1) = 1 := fun j hj => EL_const hj 1
    by_cases h1 : u = u'
    · subst h1
      have h2 : v' ≠ v := fun h => hef (by rw [h])
      refine ⟨-(1 / (n - 1)), ?_, fun j _ hj => ?_⟩
      · rw [abs_neg, abs_of_pos (by positivity)]; exact (div_le_one (by linarith)).2 n1
      · rw [pr, ← EL_apply, exch_EL.row (one j hj) hn u h2]; ring
    · by_cases h2 : v = v'
      · subst h2
        refine ⟨-(1 / (n - 1)), ?_, fun j _ hj => ?_⟩
        · rw [abs_neg, abs_of_pos (by positivity)]; exact (div_le_one (by linarith)).2 n1
        · rw [pr, ← EL_apply, exch_EL.col (one j hj) hn v (Ne.symm h1)]; ring
      · refine ⟨1 / (n - 1) ^ 2, ?_, fun j _ hj => ?_⟩
        · rw [abs_of_pos (by positivity)]; exact (div_le_one (by positivity)).2 (one_le_pow₀ n1)
        · rw [pr, ← EL_apply, exch_EL.disj (one j hj) hn (Ne.symm h1) (Ne.symm h2)]; ring
  refine Ap.congr (Ap.poly (q := C c * (X - 1)) ?_ fun k => ?_) fun j a b => ?_
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [← C_1, natDegree_X_sub_C]
  · rw [coeff_C_mul, abs_mul]
    have : |(X - 1 : ℝ[X]).coeff k| ≤ 1 := by
      rw [coeff_sub, coeff_X, coeff_one]
      by_cases k0 : k = 0
      · subst k0; norm_num
      · by_cases k1 : 1 = k
        · subst k1; norm_num
        · rw [if_neg k1, if_neg k0]; norm_num
    calc |c| * |(X - 1 : ℝ[X]).coeff k| ≤ 1 * 1 := mul_le_mul hc this (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · obtain ⟨j0, _, _⟩ := range_x n0 a b
    have e1 : (fun G : Bip n => PY n j ({e, f} : Finset (Fin n × Fin n)).val G) = fun G => ((n : ℝ) / j) ^ 2 * aH j {e, f} G := by
      funext G; rw [PY_finset j0 n0, card_pair hef]
    have h := xp (n := n) j0 n0
    rw [e1, ← EL_apply, P_mul (EL n j) _ fun G => aH j {e, f} G, EL_apply, val j j0 b]
    simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]
    set x := (n : ℝ) / j
    set p := pdens n j
    linear_combination (c * x - c * (x * p + 1)) * h

/-- **The mean of a product of `k` entries.** -/
theorem mom (cm : CentredMoments) : ∀ k : ℕ, ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : Multiset (Fin n × Fin n), Multiset.card s = k →
    Ap 4 d C n fun j => Emu n j fun G => PY n j s G := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨Cm, A, hCm, hm⟩ := mom_all cm k
    -- the products with a repeated edge
    obtain ⟨d₀, C₀, hC₀, h₀⟩ : ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : Multiset (Fin n × Fin n), Multiset.card s = k → ¬s.Nodup →
        Ap 4 d C n fun j => Emu n j fun G => PY n j s G := by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · refine ⟨0, 0, le_rfl, Eventually.of_forall fun n s hs hd => absurd ?_ hd⟩
        rcases Nat.lt_or_ge k 1 with h0 | h1
        · rw [Multiset.card_eq_zero.1 (by omega : Multiset.card s = 0)]; exact Multiset.nodup_zero
        · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 (by omega : Multiset.card s = 1); exact Multiset.nodup_singleton a
      · obtain ⟨d₁, C₁, hC₁, h1⟩ := ih (k - 1) (by omega)
        obtain ⟨d₂, C₂, hC₂, h2⟩ := ih (k - 2) (by omega)
        refine ⟨max (d₁ + 1) (d₂ + 1), ((4 : ℕ) + 3) * C₁ + ((4 : ℕ) + 3) * C₂, by positivity, ?_⟩
        filter_upwards [h1, h2, eventually_gt_atTop 0] with n h1 h2 hn s hs hd
        obtain ⟨a, ha⟩ : ∃ a, 2 ≤ s.count a := by
          rw [Multiset.nodup_iff_count_le_one] at hd; push Not at hd
          obtain ⟨a, ha⟩ := hd; exact ⟨a, ha⟩
        obtain ⟨t, rfl⟩ : ∃ t, s = a ::ₘ a ::ₘ t := by
          have m1 : a ∈ s := Multiset.count_pos.1 (by omega)
          obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem m1
          rw [Multiset.count_cons_self] at ha
          have m2 : a ∈ s' := Multiset.count_pos.1 (by omega)
          obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem m2
          exact ⟨t, rfl⟩
        rw [Multiset.card_cons, Multiset.card_cons] at hs
        have a1 := (h1 (a ::ₘ t) (by rw [Multiset.card_cons]; omega)).lin hn (c := -2) (by norm_num)
        have a2 := (h2 t (by omega)).lin hn (c := -1) (by norm_num)
        refine (a1.add a2).congr fun j x y => ?_
        obtain ⟨j0, _, _⟩ := range_x hn x y
        have e : (fun G : Bip n => PY n j (a ::ₘ a ::ₘ t) G) = fun G => ((n : ℝ) / j + -2) * PY n j (a ::ₘ t) G + ((n : ℝ) / j + -1) * PY n j t G := by
          funext G
          rw [PY_cons, PY_cons, ← mul_assoc, Y_sq j0 hn]; ring
        rw [e, ← EL_apply, P_add (EL n j) (fun G => ((n : ℝ) / j + -2) * PY n j (a ::ₘ t) G) fun G => ((n : ℝ) / j + -1) * PY n j t G,
          P_mul (EL n j) _ fun G => PY n j (a ::ₘ t) G, P_mul (EL n j) _ fun G => PY n j t G]
        rfl
    -- the products of different entries
    refine ⟨max d₀ 1, max C₀ (max 1 (16 * Cm)), le_max_of_le_left hC₀, ?_⟩
    filter_upwards [h₀, eventually_ge_atTop (max A 2)] with n h₀ hnA s hs
    have hn : 2 ≤ n := (le_max_right _ _).trans hnA
    have hA : A ≤ n := (le_max_left _ _).trans hnA
    have n0 : 0 < n := by omega
    by_cases hd : s.Nodup
    swap
    · exact (h₀ s hs hd).mono (le_max_left _ _) (le_max_left _ _)
    set H : Finset (Fin n × Fin n) := ⟨s, hd⟩ with hH
    have hHc : H.card = k := hs
    change Ap 4 _ _ n fun j => Emu n j fun G => PY n j H.val G
    rcases Nat.lt_or_ge k 3 with hk | hk
    · refine Ap.mono (d := 1) (C := 1) ?_ (le_max_right _ _) ((le_max_left _ _).trans (le_max_right _ _))
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · refine Ap.congr (Ap.poly (q := 1) (by rw [natDegree_one]; omega) fun k => ?_) fun j a b => ?_
        · rw [coeff_one]; split_ifs <;> norm_num
        · have : (fun G : Bip n => PY n j H.val G) = fun _ => 1 := by
            funext G; rw [card_eq_zero.1 hHc]; simp [PY]
          rw [this, eval_one, ← EL_apply, EL_const b]
      · obtain ⟨e, he⟩ := card_eq_one.1 hHc
        refine Ap.congr (Ap.poly (q := 0) (by rw [natDegree_zero]; omega) fun k => ?_) fun j a b => ?_
        · rw [coeff_zero, abs_zero]; exact zero_le_one
        · obtain ⟨j0, _, _⟩ := range_x n0 a b
          have : (fun G : Bip n => PY n j H.val G) = fun G => (n : ℝ) / j * cen j G e := by
            funext G; rw [PY_finset j0 n0, he, card_singleton, pow_one]; unfold aH; rw [prod_singleton]
          rw [this, eval_zero, ← EL_apply, P_mul (EL n j) _ fun G => cen j G e, exch_EL.one, mul_zero]
      · obtain ⟨e, f, hef, he⟩ := card_eq_two.1 hHc
        rw [he]; exact two_entries hn hef
    · refine Ap.mono (d := 0) (C := 16 * Cm) ?_ (Nat.zero_le _) ((le_max_right _ _).trans (le_max_right _ _))
      refine ⟨0, by rw [natDegree_zero], fun k => by rw [coeff_zero, abs_zero]; positivity, fun j a b => ?_⟩
      obtain ⟨j0, x1, x4⟩ := range_x n0 a b
      have j0' : (0 : ℝ) < j := by exact_mod_cast j0
      have n0' : (0 : ℝ) < n := by exact_mod_cast n0
      have e : (fun G : Bip n => PY n j H.val G) = fun G => ((n : ℝ) / j) ^ H.card * aH j H G := by funext G; exact PY_finset j0 n0 H G
      dsimp only
      rw [eval_zero, sub_zero, e, ← EL_apply, P_mul (EL n j) _ fun G => aH j H G, abs_mul, abs_of_nonneg (by positivity)]
      have h1 := hm n j hA j0 b H hHc.le
      have h2 : ((n : ℝ) / j) ^ H.card * |EL n j (aH j H)| ≤ Cm * ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((n : ℝ) / j) ^ H.card)
        refine this.trans (le_of_eq ?_)
        have q : ((n : ℝ) / j) ^ H.card * pdens n j ^ H.card = 1 := by rw [← mul_pow, xp j0 n0, one_pow]
        linear_combination (Cm * ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2)) * q
      have i1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast j0)
      have h3 : ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2) ≤ ((j : ℝ)⁻¹) ^ 2 := pow_le_pow_of_le_one (by positivity) i1 (by omega)
      have h4 : ((j : ℝ)⁻¹) ^ 2 ≤ 16 / (n : ℝ) ^ 2 := by
        rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (n : ℝ) ≤ 4 * j := by exact_mod_cast a
        nlinarith
      calc ((n : ℝ) / j) ^ H.card * |EL n j fun G => aH j H G| ≤ Cm * ((j : ℝ)⁻¹) ^ ((H.card + 1) / 2) := h2
        _ ≤ Cm * (16 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (h3.trans h4) (by linarith)
        _ = _ := by ring

end

end HamBip.Const
