module

public import HamRows.Reveal.Joint

/-!
# Corollary 4.2

With `X = n^δ` and `L = log n` the bounds are elementary (`Big`): `(C m / n)^(1 - δ) ≤ C m X / n`.
-/

@[expose] public section

namespace HamRows.Reveal

open Finset Equiv Intercalates Filter
open scoped Classical Topology

noncomputable section

variable {n : ℕ} {h : List (Perm (Fin n))}

/-- What "`n` is large" means here. -/
structure Big (c D X L : ℝ) (n : ℕ) : Prop where
  n4 : 4 ≤ n
  x1 : 12 * D ≤ X
  x2 : 4 ≤ X
  x3 : 2 / c ≤ X
  x4 : X ^ 2 ≤ n
  l1 : 1 ≤ L
  l2 : 4 / c ≤ L
  l3 : 2 * L ^ 2 ≤ X

theorem big_eventually {δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, Big c D ((n : ℝ) ^ δ) (Real.log n) n := by
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a : ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, B ≤ (n : ℝ) ^ δ := fun B => ((tendsto_rpow_atTop hδ).comp cast).eventually_ge_atTop B
  have b : ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, B ≤ Real.log n := fun B => (Real.tendsto_log_atTop.comp cast).eventually_ge_atTop B
  have d : ∀ᶠ n : ℕ in atTop, Real.log n ≤ 1 / 2 * (n : ℝ) ^ (δ / 2) := by
    have := (isLittleO_log_rpow_atTop (half_pos hδ)).def (show (0 : ℝ) < 1 / 2 by norm_num)
    refine (cast.eventually (this.and (eventually_ge_atTop 1))).mono fun N h => ?_
    obtain ⟨h1, h2⟩ := h
    rwa [Real.norm_of_nonneg (Real.log_nonneg h2), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  filter_upwards [eventually_ge_atTop 4, a (12 * D), a 4, a (2 / c), b 1, b (4 / c), d] with n h1 h2 h3 h4 h5 h6 h7
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  refine ⟨h1, h2, h3, h4, ?_, h5, h6, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]
    refine (Real.rpow_le_rpow_of_exponent_le n1 (y := δ * ((2 : ℕ) : ℝ)) (z := 1) (by push_cast; linarith)).trans (Real.rpow_one _).le
  · have e : (n : ℝ) ^ δ = ((n : ℝ) ^ (δ / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; push_cast; ring
    rw [e]
    have : 0 ≤ Real.log n := by linarith
    nlinarith [Real.rpow_nonneg n0.le (δ / 2)]

/-- `(C m / n)^((1 - δ) k) ≤ (D m X / n)^k`. -/
theorem pow_bd {δ C D : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hC : 0 < C) (hD : C ≤ D) (hD1 : 1 ≤ D) (hn : 0 < n) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (C * m / n) ^ ((1 - δ) * k) ≤ (D * m * (n : ℝ) ^ δ / n) ^ k := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have d0 : 0 ≤ 1 - δ := by linarith
  rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have y1 : 1 ≤ D * m := by nlinarith
  calc (C * m / n) ^ (1 - δ) ≤ (D * m / n) ^ (1 - δ) := Real.rpow_le_rpow (by positivity) (by gcongr) d0
    _ = (D * m) ^ (1 - δ) / (n : ℝ) ^ (1 - δ) := Real.div_rpow (by positivity) n0.le _
    _ ≤ D * m / (n : ℝ) ^ (1 - δ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le y1 (by linarith : 1 - δ ≤ 1)).trans (Real.rpow_one _).le
    _ = D * m * (n : ℝ) ^ δ / n := by
        rw [Real.rpow_sub n0, Real.rpow_one]; field_simp

theorem hamI_mul (σ τ ρ : Perm (Fin n)) : hamI σ ρ * hamI τ ρ = if IsHam σ ρ ∧ IsHam τ ρ then 1 else 0 := by
  unfold hamI; split_ifs <;> simp_all

/-! ## (a) -/

theorem tail_two {δ κ c C D : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hc : 0 < c) (hC : 0 < C) (hD : C ≤ D) (hD1 : 1 ≤ D)
    (J : ∀ m : ℕ, (n : ℝ) ^ δ ≤ m → (m : ℝ) ≤ c * n → ∀ R ⊆ range h.length, R.Nonempty → (R.card : ℝ) * Real.log n ^ 2 ≤ m →
      ex (hostG h) (fun σ => if ∀ r ∈ R, IsHam (row h r) σ then 1 else 0) ≤ Real.exp (-(c * m)) + (C * m / n) ^ ((1 - δ) * R.card))
    (B : Big c D ((n : ℝ) ^ δ) (Real.log n) n) (_ : (h.length : ℝ) ≤ κ * n) {r r' : ℕ} (hr : r < h.length) (hr' : r' < h.length) (ne : r ≠ r') :
    ex (hostG h) (fun σ => hamI (row h r) σ * hamI (row h r') σ) ≤ (n : ℝ) ^ (-2 + 6 * δ) := by
  have n0 : 0 < n := by have := B.n4; omega
  have n0r : (0 : ℝ) < n := by exact_mod_cast n0
  set X := (n : ℝ) ^ δ with hX
  set L := Real.log n with hL
  have X4 := B.x2
  set m := ⌈X⌉₊ with hm
  have m1 : X ≤ m := Nat.le_ceil _
  have m2 : (m : ℝ) ≤ 2 * X := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have cX : 2 ≤ c * X := by have := B.x3; rwa [div_le_iff₀ hc, mul_comm] at this
  have cL : 4 ≤ c * L := by have := B.l2; rwa [div_le_iff₀ hc, mul_comm] at this
  have card2 : ({r, r'} : Finset ℕ).card = 2 := card_pair ne
  have j := J m m1 (by nlinarith [B.x4]) {r, r'} (by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_range.2 hr
    · rw [mem_singleton.1 hx]; exact mem_range.2 hr') ⟨r, mem_insert_self _ _⟩ (by rw [card2]; push_cast; linarith [B.l3])
  rw [card2] at j
  have target : (n : ℝ) ^ (-2 + 6 * δ) = X ^ 6 / n ^ 2 := by
    rw [Real.rpow_add n0r, Real.rpow_neg n0r.le, hX, ← Real.rpow_natCast ((n : ℝ) ^ δ), ← Real.rpow_mul n0r.le, ← Real.rpow_natCast (n : ℝ) 2]
    rw [show δ * ((6 : ℕ) : ℝ) = 6 * δ by push_cast; ring]
    push_cast
    field_simp
  have e : ex (hostG h) (fun σ => hamI (row h r) σ * hamI (row h r') σ) =
      ex (hostG h) (fun σ => if ∀ x ∈ ({r, r'} : Finset ℕ), IsHam (row h x) σ then 1 else 0) := by
    refine ex_congr fun σ _ => ?_
    rw [hamI_mul]
    exact if_congr (by simp) rfl rfl
  rw [e, target]
  refine j.trans ?_
  have p := pow_bd (n := n) hδ hδ1 hC hD hD1 n0 (m := m) (by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)) 2
  have a : Real.exp (-(c * m)) ≤ 1 / n ^ 2 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (n : ℝ) ^ 2 = Real.exp (2 * L) := by
      rw [show (2 : ℝ) * L = ((2 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log n0r]
    rw [this]
    refine Real.exp_le_exp.2 ?_
    have a1 : 2 * L ≤ c * L * L := by nlinarith [B.l1]
    have a2 : c * (2 * L ^ 2) ≤ c * m := mul_le_mul_of_nonneg_left (B.l3.trans m1) hc.le
    nlinarith [B.l1]
  have b : (D * m * X / n) ^ 2 ≤ (D * (2 * X) * X) ^ 2 / n ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by gcongr) 2) (by positivity)
  refine (add_le_add a (p.trans b)).trans ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have g : (D * (2 * X) * X) ^ 2 ≤ X ^ 6 / 2 := by
    have : 12 * D * (12 * D) ≤ X * X := mul_self_le_mul_self (by linarith) B.x1
    have e : (D * (2 * X) * X) ^ 2 = 4 * (D * D) * X ^ 4 := by ring
    rw [e, show X ^ 6 = X * X * X ^ 4 by ring]
    nlinarith [pow_pos (by linarith : 0 < X) 4]
  have f : 2 ≤ X ^ 6 := by
    calc (2 : ℝ) ≤ 4 ^ 6 := by norm_num
      _ ≤ X ^ 6 := pow_le_pow_left₀ (by norm_num) X4 6
  linarith

/-! ## (b) -/

/-- The rows of `h` which form a Hamiltonian pair with `σ`. -/
def Hs (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : Finset ℕ := (range h.length).filter fun r => IsHam (row h r) σ

theorem Wh_eq (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : Wh h σ = (Hs h σ).card := by
  unfold Wh Hs hamI; rw [sum_boole]

theorem Wh_le (h : List (Perm (Fin n))) (σ : Perm (Fin n)) : Wh h σ ≤ h.length := by
  rw [Wh_eq]
  have := card_filter_le (range h.length) fun r => IsHam (row h r) σ
  rw [card_range] at this
  exact Nat.cast_le.2 this

/-- Counting the sets of `k` rows. -/
theorem choose_ind (h : List (Perm (Fin n))) (σ : Perm (Fin n)) {w k : ℕ} (hw : w ≤ (Hs h σ).card) :
    (w.choose k : ℝ) ≤ ∑ R ∈ (range h.length).powersetCard k, if ∀ r ∈ R, IsHam (row h r) σ then 1 else 0 := by
  rw [sum_boole]
  refine Nat.cast_le.2 ?_
  calc w.choose k ≤ (Hs h σ).card.choose k := Nat.choose_le_choose k hw
    _ = ((Hs h σ).powersetCard k).card := (card_powersetCard _ _).symm
    _ ≤ _ := card_le_card fun R hR => by
        obtain ⟨a, b⟩ := mem_powersetCard.1 hR
        exact mem_filter.2 ⟨mem_powersetCard.2 ⟨a.trans (filter_subset _ _), b⟩, fun r hr => (mem_filter.1 (a hr)).2⟩

theorem choose_ratio {t w k : ℕ} {q : ℝ} (hq : 0 ≤ q) (h : (t : ℝ) ≤ q * ((w + 1 - k : ℕ) : ℝ)) : (t.choose k : ℝ) ≤ q ^ k * w.choose k := by
  have a := Nat.choose_le_pow_div (α := ℝ) k t
  have b := Nat.pow_le_choose (α := ℝ) k w
  calc (t.choose k : ℝ) ≤ (t : ℝ) ^ k / k.factorial := a
    _ ≤ (q * ((w + 1 - k : ℕ) : ℝ)) ^ k / k.factorial := by gcongr
    _ = q ^ k * (((w + 1 - k : ℕ) : ℝ) ^ k / k.factorial) := by rw [mul_pow, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast b) (by positivity)

/-- Markov's inequality for the number of sets of `k` rows. -/
theorem markov_sets {w : ℝ} {k : ℕ} {q P : ℝ} (hq : 0 ≤ q) (hP : 0 ≤ P) (hk : k ≤ ⌈w⌉₊) (hr : (h.length : ℝ) ≤ q * ((⌈w⌉₊ + 1 - k : ℕ) : ℝ))
    (H : ∀ R ∈ (range h.length).powersetCard k, ex (hostG h) (fun σ => if ∀ r ∈ R, IsHam (row h r) σ then 1 else 0) ≤ P) :
    ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ q ^ k * P := by
  have c0 : (0 : ℝ) < (⌈w⌉₊).choose k := by exact_mod_cast Nat.choose_pos hk
  have point : ∀ σ ∈ matchings (hostG h), (if w ≤ Wh h σ then (1 : ℝ) else 0) ≤
      ((⌈w⌉₊).choose k : ℝ)⁻¹ * ∑ R ∈ (range h.length).powersetCard k, if ∀ r ∈ R, IsHam (row h r) σ then 1 else 0 := by
    intro σ _
    split_ifs with q
    · rw [Wh_eq] at q
      have := choose_ind h σ (k := k) (Nat.ceil_le.2 q)
      rw [← div_eq_inv_mul, le_div_iff₀ c0, one_mul]; exact this
    · exact mul_nonneg (inv_nonneg.2 c0.le) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  refine (ex_mono point).trans ?_
  rw [ex_const_mul, ex_sum]
  have s : ∑ R ∈ (range h.length).powersetCard k, ex (hostG h) (fun σ => if ∀ r ∈ R, IsHam (row h r) σ then (1 : ℝ) else 0) ≤
      (h.length.choose k : ℝ) * P := by
    refine (sum_le_sum H).trans (le_of_eq ?_)
    rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]
  rw [← div_eq_inv_mul, div_le_iff₀ c0]
  refine s.trans ?_
  have := mul_le_mul_of_nonneg_right (choose_ratio (k := k) hq hr) hP
  linarith

theorem first_term {N X L c w m : ℝ} {k : ℕ} (n0 : 0 < N) (hc : 0 < c) (X0 : 0 < X) (cX : 2 ≤ c * X) (cL : 4 ≤ c * L) (L1 : 1 ≤ L)
    (hL : L = Real.log N) (w0 : 0 < w) (w2 : 2 ≤ w) (m1 : w / X ^ 2 ≤ m) (k1 : (k : ℝ) * L ^ 2 ≤ m) :
    (2 * N / w) ^ k * Real.exp (-(c * m)) ≤ Real.exp (-(w / X ^ 3)) := by
  have m0 : 0 ≤ m := le_trans (by positivity) m1
  have a : (2 * N / w) ^ k ≤ Real.exp (c * m / 2) := by
    have a1 : 2 * N / w ≤ N := by rw [div_le_iff₀ w0]; nlinarith
    refine (pow_le_pow_left₀ (by positivity) a1 k).trans ?_
    rw [show N ^ k = Real.exp (k * L) by rw [Real.exp_nat_mul, hL, Real.exp_log n0]]
    refine Real.exp_le_exp.2 ?_
    have a2 : k * L * 4 ≤ k * L * (c * L) := mul_le_mul_of_nonneg_left cL (by positivity)
    have a3 : c * (k * L ^ 2) ≤ c * m := mul_le_mul_of_nonneg_left k1 hc.le
    have a4 : k * L * (c * L) = c * (k * L ^ 2) := by ring
    have a5 : 0 ≤ c * m := by positivity
    linarith
  refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have b : w / X ^ 3 ≤ c * m / 2 := by
    have e : w / X ^ 3 = w / X ^ 2 / X := by field_simp
    rw [e, div_le_iff₀ X0]
    have b1 : 2 * m ≤ c * X * m := mul_le_mul_of_nonneg_right cX m0
    linarith
  linarith

theorem second_term {N X L D w m : ℝ} {k : ℕ} (n0 : 0 < N) (X0 : 0 < X) (hD1 : 1 ≤ D) (hX : 12 * D ≤ X) (w0 : 0 < w) (L2 : 0 < L ^ 2)
    (hL : 2 * L ^ 2 ≤ X) (m1 : w / X ^ 2 ≤ m) (m2 : m ≤ 2 * (w / X ^ 2)) (k2 : m / (2 * L ^ 2) ≤ k) :
    (2 * N / w) ^ k * (D * m * X / N) ^ k ≤ Real.exp (-(w / X ^ 3)) := by
  have m0 : 0 ≤ m := le_trans (by positivity) m1
  rw [← mul_pow]
  have q : 2 * N / w * (D * m * X / N) ≤ Real.exp (-1) := by
    have e : 2 * N / w * (D * m * X / N) = 2 * D * X * m / w := by field_simp
    have f : 2 * D * X * m / w ≤ 1 / 3 := by
      rw [div_le_iff₀ w0]
      have f1 : 2 * D * X * m ≤ 2 * D * X * (2 * (w / X ^ 2)) := mul_le_mul_of_nonneg_left m2 (by positivity)
      have f2 : 12 * D * (X * (w / X ^ 2)) ≤ X * (X * (w / X ^ 2)) := mul_le_mul_of_nonneg_right hX (by positivity)
      have f3 : X * (X * (w / X ^ 2)) = w := by field_simp
      linarith
    rw [e]
    refine f.trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  refine (pow_le_pow_left₀ (by positivity) q k).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have b : w / X ^ 3 ≤ k := by
    refine le_trans ?_ k2
    have e : w / X ^ 3 = w / X ^ 2 / X := by field_simp
    rw [e]
    exact div_le_div₀ m0 m1 (by positivity) hL
  linarith

theorem tail_many {δ κ c C D : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (h1 : κ ≤ 1 / 1000) (hc : 0 < c) (hC : 0 < C) (hD : C ≤ D) (hD1 : 1 ≤ D)
    (J : ∀ m : ℕ, (n : ℝ) ^ δ ≤ m → (m : ℝ) ≤ c * n → ∀ R ⊆ range h.length, R.Nonempty → (R.card : ℝ) * Real.log n ^ 2 ≤ m →
      ex (hostG h) (fun σ => if ∀ r ∈ R, IsHam (row h r) σ then 1 else 0) ≤ Real.exp (-(c * m)) + (C * m / n) ^ ((1 - δ) * R.card))
    (B : Big c D ((n : ℝ) ^ δ) (Real.log n) n) (ht : (h.length : ℝ) ≤ κ * n) {w : ℝ} (hw : ((n : ℝ) ^ δ) ^ 4 ≤ w) :
    ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ 2 * Real.exp (-(w / ((n : ℝ) ^ δ) ^ 3)) := by
  have n0 : 0 < n := by have := B.n4; omega
  have n0r : (0 : ℝ) < n := by exact_mod_cast n0
  have tn : (h.length : ℝ) ≤ n := ht.trans (by nlinarith)
  set X := (n : ℝ) ^ δ with hX
  set L := Real.log n with hL
  have X4 := B.x2
  have X0 : 0 < X := by linarith
  have L1 := B.l1
  have cX : 2 ≤ c * X := by have := B.x3; rwa [div_le_iff₀ hc, mul_comm] at this
  have cL : 4 ≤ c * L := by have := B.l2; rwa [div_le_iff₀ hc, mul_comm] at this
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  by_cases big : w ≤ h.length
  swap
  · have : ex (hostG h) (fun σ => if w ≤ Wh h σ then (1 : ℝ) else 0) = 0 := by
      unfold ex
      rw [sum_eq_zero fun σ _ => if_neg fun q => big (q.trans (Wh_le h σ)), zero_div]
    rw [this]; positivity
  have wn : w ≤ n := big.trans tn
  -- the choice of `m` and `k`
  set y := w / X ^ 2 with hy
  have yw : y * X ^ 2 = w := by rw [hy]; field_simp
  have y1 : X ^ 2 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]
    calc X ^ 2 * X ^ 2 = X ^ 4 := by ring
      _ ≤ w := hw
  have X2 : 16 ≤ X ^ 2 := by nlinarith
  have XX : X ≤ X ^ 2 := by nlinarith
  set m := ⌈y⌉₊ with hm
  have m1 : y ≤ m := Nat.le_ceil _
  have m2 : (m : ℝ) ≤ 2 * y := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have L2 : 0 < L ^ 2 := by positivity
  set k := ⌊(m : ℝ) / L ^ 2⌋₊ with hk
  have k1 : (k : ℝ) * L ^ 2 ≤ m := by
    have := Nat.floor_le (by positivity : 0 ≤ (m : ℝ) / L ^ 2)
    rwa [le_div_iff₀ L2] at this
  have mL : 2 * L ^ 2 ≤ m := B.l3.trans (by linarith)
  have k2 : (m : ℝ) / (2 * L ^ 2) ≤ k := by
    have a : (m : ℝ) / L ^ 2 < k + 1 := Nat.lt_floor_add_one _
    have b : 1 ≤ (m : ℝ) / (2 * L ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : (m : ℝ) / L ^ 2 = 2 * (m / (2 * L ^ 2)) := by field_simp
    linarith
  have kpos : 1 ≤ k := by
    have b : 1 ≤ (m : ℝ) / (2 * L ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast b.trans k2
  have km : (k : ℝ) ≤ m := (le_mul_of_one_le_right (Nat.cast_nonneg k) (one_le_pow₀ L1)).trans k1
  have kw : (k : ℝ) ≤ w / 2 := by
    have : 16 * y ≤ w := by rw [← yw]; nlinarith
    linarith
  have cw : w ≤ ⌈w⌉₊ := Nat.le_ceil _
  have kw' : k ≤ ⌈w⌉₊ := by exact_mod_cast (by linarith : (k : ℝ) ≤ ⌈w⌉₊)
  set P := Real.exp (-(c * m)) + (C * m / n) ^ ((1 - δ) * k) with hP
  have P0 : 0 ≤ P := by positivity
  have main := markov_sets (h := h) (w := w) (k := k) (q := 2 * n / w) (P := P) (by positivity) P0 kw' ?_ fun R hR => ?_
  · refine main.trans ?_
    rw [hP, mul_add, two_mul (Real.exp _)]
    refine add_le_add ?_ ?_
    · exact first_term n0r hc X0 cX cL L1 hL w0 (le_trans (by nlinarith [sq_nonneg (X ^ 2)]) hw) (by rw [← hy]; exact m1) k1
    · refine (mul_le_mul_of_nonneg_left (pow_bd (n := n) hδ hδ1 hC hD hD1 n0 (m := m) (by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)) k)
        (by positivity)).trans ?_
      exact second_term n0r X0 hD1 B.x1 w0 L2 B.l3 (by rw [← hy]; exact m1) (by rw [← hy]; exact m2) k2
  · have e : ((⌈w⌉₊ + 1 - k : ℕ) : ℝ) = ⌈w⌉₊ + 1 - k := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    refine tn.trans ?_
    calc (n : ℝ) = 2 * n / w * (w / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · obtain ⟨a, b⟩ := mem_powersetCard.1 hR
    have j := J m (by linarith) ?_ R a (card_pos.1 (by omega)) (by rw [b]; exact k1)
    · rwa [b] at j
    · have g1 : 16 * y ≤ X ^ 2 * y := mul_le_mul_of_nonneg_right X2 (by linarith)
      have g2 : 2 * y * X ^ 2 ≤ 2 * n := by linarith
      have g3 : 2 ≤ c * X ^ 2 := by nlinarith
      have g4 : 2 * y * 2 ≤ 2 * y * (c * X ^ 2) := mul_le_mul_of_nonneg_left g3 (by linarith)
      have g5 : c * (2 * y * X ^ 2) ≤ c * (2 * n) := mul_le_mul_of_nonneg_left g2 hc.le
      linarith

/-! ## (c) -/

theorem exp_layers {A : ℝ} (hA : 1 ≤ A) {W : ℝ} (h0 : 0 ≤ W) {N : ℕ} (hN : W ≤ N) :
    Real.exp (2 * A⁻¹ * W) ≤ ∑ j ∈ range (N + 1), Real.exp 2 * Real.exp 2 ^ j * if (j : ℝ) * A ≤ W then 1 else 0 := by
  have A0 : 0 < A := by linarith
  set j := ⌊W / A⌋₊ with hj
  have a : (j : ℝ) * A ≤ W := by
    have := Nat.floor_le (by positivity : 0 ≤ W / A); rwa [le_div_iff₀ A0] at this
  have b : W / A < j + 1 := Nat.lt_floor_add_one _
  have jN : j ∈ range (N + 1) := by
    refine mem_range.2 (Nat.lt_succ_of_le ?_)
    have : (j : ℝ) ≤ N := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact_mod_cast this
  refine le_trans ?_ (single_le_sum (f := fun j : ℕ => Real.exp 2 * Real.exp 2 ^ j * if (j : ℝ) * A ≤ W then 1 else 0)
    (fun i _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)) jN)
  rw [if_pos a, mul_one, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : 2 * A⁻¹ * W = 2 * (W / A) := by ring
  rw [this]; linarith

theorem geom_bound (N : ℕ) {X : ℝ} (hX : 4 ≤ X) :
    ∑ j ∈ range (N + 1), Real.exp 2 * Real.exp 2 ^ j * (2 * Real.exp (-(j * X))) ≤ 4 * Real.exp 2 := by
  have one : ∀ j ∈ range (N + 1), Real.exp 2 * Real.exp 2 ^ j * (2 * Real.exp (-(j * X))) ≤ 2 * Real.exp 2 * (1 / 2) ^ j := by
    intro j _
    have a : Real.exp 2 ^ j * Real.exp (-(j * X)) ≤ (1 / 2) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have : (1 / 2 : ℝ) ^ j = Real.exp (j * Real.log (1 / 2)) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [this]
      refine Real.exp_le_exp.2 ?_
      have l : -1 ≤ Real.log (1 / 2) := by rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
      have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      nlinarith
    calc _ = 2 * Real.exp 2 * (Real.exp 2 ^ j * Real.exp (-(j * X))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum]
  have g : ∑ j ∈ range (N + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) < (1 / 2) ^ (N + 1) := by positivity
    linarith
  nlinarith [Real.exp_pos 2]

/-- **Corollary 4.2.** -/
theorem stepTails : StepTails := by
  intro J δ hδ hδ1 κ hκ h1 hκδ
  obtain ⟨c, hc, C, hC, n₁, J⟩ := J δ hδ hδ1 κ hκ h1 hκδ
  set D := max C 1 with hD
  obtain ⟨n₂, B⟩ := eventually_atTop.1 (big_eventually (c := c) hδ hδ1 D)
  refine ⟨4 * Real.exp 2, max n₁ n₂, fun n hn h hh ht => ?_⟩
  have B := B n ((le_max_right _ _).trans hn)
  have J := J n ((le_max_left _ _).trans hn) h hh ht
  have n0 : 0 < n := by have := B.n4; omega
  have n0r : (0 : ℝ) < n := by exact_mod_cast n0
  have X4 := B.x2
  have e4 : (n : ℝ) ^ (4 * δ) = ((n : ℝ) ^ δ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0r.le]; congr 1; push_cast; ring
  have e3 : (n : ℝ) ^ (-(3 * δ)) = (((n : ℝ) ^ δ) ^ 3)⁻¹ := by
    rw [Real.rpow_neg n0r.le, ← Real.rpow_natCast, ← Real.rpow_mul n0r.le]; congr 2; push_cast; ring
  have partb : ∀ w : ℝ, (n : ℝ) ^ (4 * δ) ≤ w →
      ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ 2 * Real.exp (-(w * (n : ℝ) ^ (-(3 * δ)))) := fun w hw => by
    rw [e3, ← div_eq_mul_inv]
    exact tail_many hδ hδ1 h1 hc hC (le_max_left _ _) (le_max_right _ _) J B ht (by rwa [← e4])
  refine ⟨fun r hr r' hr' ne => tail_two hδ hδ1 hc hC (le_max_left _ _) (le_max_right _ _) J B ht hr hr' ne, partb, ?_⟩
  rw [Real.rpow_neg n0r.le, e4]
  set X := (n : ℝ) ^ δ with hX
  have A1 : 1 ≤ X ^ 4 := one_le_pow₀ (by linarith)
  have ne := rect_matching hh (two_len h1 n0 ht)
  have ne' : (matchings (hostG h)).Nonempty := by obtain ⟨σ, hσ⟩ := ne; exact ⟨σ, mem_matchings'.2 hσ⟩
  have layers : ∀ σ ∈ matchings (hostG h), Real.exp (2 * (X ^ 4)⁻¹ * Wh h σ) ≤
      ∑ j ∈ range (h.length + 1), Real.exp 2 * Real.exp 2 ^ j * if (j : ℝ) * X ^ 4 ≤ Wh h σ then 1 else 0 := fun σ _ =>
    exp_layers A1 (by rw [Wh_eq]; exact Nat.cast_nonneg _) (Wh_le h σ)
  refine (ex_mono layers).trans ?_
  rw [ex_sum]
  refine le_trans (sum_le_sum fun j _ => ?_) (geom_bound h.length X4)
  rw [ex_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine (ex_le_of_le ne' (c := 1) fun σ _ => by split_ifs <;> norm_num).trans ?_
    simp
  · have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    refine (partb (j * X ^ 4) (by rw [e4]; nlinarith)).trans (le_of_eq ?_)
    rw [e3]
    congr 3
    have : X ≠ 0 := by linarith
    field_simp

end

end HamRows.Reveal
