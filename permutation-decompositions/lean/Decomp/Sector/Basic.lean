module

public import ArcMarginals.Realization.SlicingEstimates.Energy

@[expose] public section

/-!
# Sectors

A sector is a doubly stochastic matrix `Y : α → β → ℝ` with a polynomial gap, at most `exp (n ^ D)` places, and small norms on
the submatrices of polynomial size. The places are the elements of `α ⊕ β`. The exponent `D` of the size and the exponent `F` of
the lower bound for the positive entries are separated.

The scale is a natural number `n`; the sizes are powers `n ^ e` with real exponents. The dispersion on the sets of size `n ^ C` holds as soon
as `nn C ≤ n`. A threshold `n₀` comes after the exponents and the function `nn`, and before the types and the matrices, so that it is uniform.
-/

namespace Decomp.Sector

open Finset Matrix Realization Realization.Slicing

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ}

/-- The energy of a function on the places. -/
def En (Y : α → β → ℝ) (f : α ⊕ β → ℝ) : ℝ := ∑ x, ∑ y, Y x y * (f (.inl x) - f (.inr y)) ^ 2

/-- The divergence of a flow: `+` on the rows, `-` on the columns. -/
def dv (F : α → β → ℝ) : α ⊕ β → ℝ := Sum.elim (fun x => ∑ y, F x y) (fun y => -∑ x, F x y)

/-- `1` on the rows, `-1` on the columns. -/
def sg : α ⊕ β → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The indicator of a set of places. -/
def ind (S : Finset (α ⊕ β)) (x : α ⊕ β) : ℝ := if x ∈ S then 1 else 0

/-- The restriction of a matrix to a set of places. -/
def cut (Y : α → β → ℝ) (S : Finset (α ⊕ β)) (x : α) (y : β) : ℝ := if .inl x ∈ S ∧ .inr y ∈ S then Y x y else 0

/-- **Weak sectors** with exponents `(a, B, D)` at the scale `n`; `nn` says from where on the dispersion holds. -/
structure IsWeakSector (a B D : ℝ) (nn : ℕ → ℕ) (n : ℕ) (Y : α → β → ℝ) : Prop where
  bisto : Bistochastic₂ Y
  gap : ∀ f : α ⊕ β → ℝ, ∃ m : ℝ, (n : ℝ) ^ (-B) * ∑ x, (f x - m) ^ 2 ≤ En Y f
  size : (Fintype.card (α ⊕ β) : ℝ) ≤ Real.exp ((n : ℝ) ^ D)
  dispersion : ∀ C : ℕ, nn C ≤ n → ∀ (S : Finset α) (T : Finset β), (#S : ℝ) ≤ (n : ℝ) ^ C → (#T : ℝ) ≤ (n : ℝ) ^ C →
    LocalNormLE Y S T ((n : ℝ) ^ (-a))

/-- **Sectors**: moreover the positive entries are at least `n ^ (-F)`. -/
structure IsSector (a B D F : ℝ) (nn : ℕ → ℕ) (n : ℕ) (Y : α → β → ℝ) : Prop extends IsWeakSector a B D nn n Y where
  floor : ∀ x y, Y x y ≠ 0 → (n : ℝ) ^ (-F) ≤ Y x y

/-! ## Energies -/

lemma Q1_eq_En (Y : α → β → ℝ) (f : α ⊕ β → ℝ) : Q1 Y f = En Y f := by
  unfold Q1 En
  rw [Qf_placeWalk]
  simp

lemma Qf_eq_En (Y : α → β → ℝ) (S : Finset (α ⊕ β)) (f : α ⊕ β → ℝ) : Qf (placeWalk Y) (ind S) f = En (cut Y S) f := by
  rw [Qf_placeWalk]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : (.inl x : α ⊕ β) ∈ S <;> by_cases h' : (.inr y : α ⊕ β) ∈ S <;> simp [ind, cut, h, h']

lemma En_nonneg {M : α → β → ℝ} (h : ∀ x y, 0 ≤ M x y) (f : α ⊕ β → ℝ) : 0 ≤ En M f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (h _ _) (sq_nonneg _)

lemma En_mono {M M' : α → β → ℝ} (h : ∀ x y, M x y ≤ M' x y) (f : α ⊕ β → ℝ) : En M f ≤ En M' f :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (h _ _) (sq_nonneg _)

lemma En_smul (c : ℝ) (M : α → β → ℝ) (f : α ⊕ β → ℝ) : En (fun x y => c * M x y) f = c * En M f := by
  simp only [En, mul_sum, mul_assoc]

lemma En_shift (M : α → β → ℝ) (f : α ⊕ β → ℝ) (m : ℝ) : En M (fun x => f x - m) = En M f := by
  simp only [En, sub_sub_sub_cancel_right]

lemma En_congr {M : α → β → ℝ} {f g : α ⊕ β → ℝ} (h : ∀ x y, f x - f y = g x - g y) : En M f = En M g := by
  simp only [En, h]

/-- The energy is at most twice the norm, for degrees at most `C`. -/
lemma En_le_norm {M : α → β → ℝ} (h : ∀ x y, 0 ≤ M x y) {C : ℝ} (hr : ∀ x, ∑ y, M x y ≤ C) (hc : ∀ y, ∑ x, M x y ≤ C)
    (f : α ⊕ β → ℝ) : En M f ≤ 2 * C * ∑ x, f x ^ 2 := by
  have h1 : En M f ≤ ∑ x, ∑ y, (2 * (M x y * f (.inl x) ^ 2) + 2 * (M x y * f (.inr y) ^ 2)) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => by
      nlinarith [mul_nonneg (h x y) (sq_nonneg (f (.inl x) + f (.inr y)))]
  have e1 : ∑ x, ∑ y, M x y * f (.inl x) ^ 2 ≤ C * ∑ x, f (.inl x) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
  have e2 : ∑ x, ∑ y, M x y * f (.inr y) ^ 2 ≤ C * ∑ y, f (.inr y) ^ 2 := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun x _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)
  simp only [sum_add_distrib, ← mul_sum] at h1
  rw [Fintype.sum_sum_type]
  linarith

lemma En_add_le {M : α → β → ℝ} (h : ∀ x y, 0 ≤ M x y) (f g : α ⊕ β → ℝ) : En M (fun x => f x + g x) ≤ 2 * En M f + 2 * En M g := by
  simp only [En, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  nlinarith [mul_nonneg (h x y) (sq_nonneg ((f (.inl x) - f (.inr y)) - (g (.inl x) - g (.inr y))))]

lemma cut_nonneg (h : ∀ x y, 0 ≤ Y x y) (S : Finset (α ⊕ β)) (x : α) (y : β) : 0 ≤ cut Y S x y := by
  unfold cut; split_ifs; exacts [h _ _, le_rfl]

lemma cut_le (h : ∀ x y, 0 ≤ Y x y) (S : Finset (α ⊕ β)) (x : α) (y : β) : cut Y S x y ≤ Y x y := by
  unfold cut; split_ifs; exacts [le_rfl, h _ _]

lemma ind01 (S : Finset (α ⊕ β)) (x : α ⊕ β) : ind S x = 0 ∨ ind S x = 1 := by unfold ind; split_ifs <;> simp

lemma ind_nonneg (S : Finset (α ⊕ β)) (x : α ⊕ β) : 0 ≤ ind S x := by rcases ind01 S x with h | h <;> rw [h]; norm_num

lemma ind_le_one (S : Finset (α ⊕ β)) (x : α ⊕ β) : ind S x ≤ 1 := by rcases ind01 S x with h | h <;> rw [h]; norm_num

lemma sg_sq (x : α ⊕ β) : sg x * sg x = 1 := by rcases x with x | x <;> simp [sg]

lemma abs_sg (x : α ⊕ β) : |sg x| = 1 := by rcases x with x | x <;> simp [sg]

/-- The degrees in the restriction. -/
lemma cut_row (Y : α → β → ℝ) (S : Finset (α ⊕ β)) (x : α) : ∑ y, cut Y S x y = ind S (.inl x) * ∑ v, placeWalk Y (.inl x) v * ind S v := by
  rw [Fintype.sum_sum_type]
  simp only [placeWalk, symW_ll, symW_lr, zero_mul, sum_const_zero, zero_add, mul_sum]
  exact sum_congr rfl fun y _ => by by_cases h : (.inl x : α ⊕ β) ∈ S <;> by_cases h' : (.inr y : α ⊕ β) ∈ S <;> simp [ind, cut, h, h']

lemma cut_col (Y : α → β → ℝ) (S : Finset (α ⊕ β)) (y : β) : ∑ x, cut Y S x y = ind S (.inr y) * ∑ v, placeWalk Y (.inr y) v * ind S v := by
  rw [Fintype.sum_sum_type]
  simp only [placeWalk, symW_rr, symW_rl, zero_mul, sum_const_zero, add_zero, mul_sum]
  exact sum_congr rfl fun x _ => by by_cases h : (.inr y : α ⊕ β) ∈ S <;> by_cases h' : (.inl x : α ⊕ β) ∈ S <;> simp [ind, cut, h, h']

/-! ## Consequences of the definition -/

/-- The integer `⌊n ^ F⌋ + 1` bounds the number of neighbours of a place, the place included. -/
noncomputable def degN (F : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ F⌋₊ + 1

lemma one_le_degN (F : ℝ) (n : ℕ) : 1 ≤ degN F n := Nat.le_add_left _ _

lemma degN_le {F : ℝ} (hF : 0 ≤ F) {n : ℕ} (hn : 2 ≤ n) : (degN F n : ℝ) ≤ (n : ℝ) ^ (F + 1) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ F := Real.one_le_rpow (by linarith) hF
  have h3 := Nat.floor_le (Real.rpow_nonneg h0.le F)
  rw [Real.rpow_add h0, Real.rpow_one]
  unfold degN
  push_cast
  nlinarith

lemma degN_pow_le {F : ℝ} (hF : 0 ≤ F) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) : ((degN F n ^ j : ℕ) : ℝ) ≤ (n : ℝ) ^ ((F + 1) * j) := by
  rw [Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (degN_le hF hn) j

section

variable {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ}

lemma IsSector.near_card (h : IsSector a B D F nn n Y) (hn : 1 ≤ n) (u : α ⊕ β) : (near Y u).card ≤ degN F n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have q0 : (0 : ℝ) < (n : ℝ) ^ (-F) := Real.rpow_pos_of_pos hn0 _
  have low : ∀ v, placeWalk Y u v ≠ 0 → (n : ℝ) ^ (-F) ≤ placeWalk Y u v := by
    intro v hv
    rcases u with x | y <;> rcases v with x' | y'
    · exact absurd rfl hv
    · exact h.floor _ _ hv
    · exact h.floor _ _ hv
    · exact absurd rfl hv
  have sub : near Y u ⊆ insert u (univ.filter fun v => placeWalk Y u v ≠ 0) := by
    intro v hv
    by_cases e : v = u
    · exact mem_insert.2 (Or.inl e)
    · refine mem_insert.2 (Or.inr (mem_filter.2 ⟨mem_univ _, ?_⟩))
      have := (mem_filter.1 hv).2
      rwa [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm e), zero_add] at this
  refine (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (Nat.le_floor ?_) 1))
  have h1 : (#(univ.filter fun v => placeWalk Y u v ≠ 0) : ℝ) * (n : ℝ) ^ (-F) ≤ 1 := by
    rw [← nsmul_eq_mul, ← pw_sum h.bisto u]
    refine (card_nsmul_le_sum _ _ _ fun v hv => low v (mem_filter.1 hv).2).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => pw_nonneg h.bisto u v
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hn0 _)] at h1
  exact h1

lemma IsSector.ball_le (h : IsSector a B D F nn n Y) (hn : 1 ≤ n) (j : ℕ) (u : α ⊕ β) : (ball Y j u).card ≤ degN F n ^ j :=
  ball_card j (fun v => h.near_card hn v) u

/-- The entries of the powers of the walk. -/
lemma IsSector.Mpow_le (h : IsSector a B D F nn n Y) (hn : 2 ≤ n) (hF : 0 ≤ F) (j : ℕ) (hnn : nn ⌈(F + 1) * j⌉₊ ≤ n)
    (u v : α ⊕ β) : (Mw Y ^ j) u v ≤ ((n : ℝ) ^ (-a)) ^ j := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have big : ((degN F n ^ j : ℕ) : ℝ) ≤ (n : ℝ) ^ (⌈(F + 1) * j⌉₊ : ℕ) := by
    refine (degN_pow_le hF hn j).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
  refine Mpow_entry h.bisto (fun w => h.near_card (by omega) w) (one_le_degN F n) (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_ u v
  intro S T hS hT
  exact h.dispersion _ hnn S T (le_trans (by exact_mod_cast hS) big) (le_trans (by exact_mod_cast hT) big)

/-- The entries of a sector are small. -/
lemma IsWeakSector.entry_le (h : IsWeakSector a B D nn n Y) (hn : 1 ≤ n) (hnn : nn 0 ≤ n) (x : α) (y : β) : Y x y ≤ (n : ℝ) ^ (-a) := by
  have hb : 0 ≤ (n : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have := h.dispersion 0 hnn {x} {y} (by simp) (by simp) (fun _ => 1) (fun _ => 1)
  simp only [sum_singleton, mul_one, one_pow] at this
  exact (sq_le_sq₀ (h.bisto.nonneg _ _) hb).1 this

lemma IsWeakSector.pw_le (h : IsWeakSector a B D nn n Y) (hn : 1 ≤ n) (hnn : nn 0 ≤ n) (u v : α ⊕ β) : placeWalk Y u v ≤ (n : ℝ) ^ (-a) := by
  have hb : 0 ≤ (n : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases u with x | y <;> rcases v with x' | y'
  exacts [hb, h.entry_le hn hnn _ _, h.entry_le hn hnn _ _, hb]

/-- A sector has more than `n ^ C` rows. -/
lemma IsWeakSector.large (h : IsWeakSector a B D nn n Y) (ha : 0 < a) (hn : 2 ≤ n) (C : ℕ) (hnn : nn C ≤ n) [Nonempty α] :
    (n : ℝ) ^ C < Fintype.card α := by
  by_contra c
  rw [not_lt] at c
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have e := card_eq_of_bistochastic h.bisto
  have := h.dispersion C hnn univ univ (by rwa [card_univ]) (by rwa [card_univ, e]) (fun _ => 1) (fun _ => 1)
  simp only [mul_one, h.bisto.row, sum_const, card_univ, one_pow, nsmul_eq_mul, e] at this
  have p : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have b1 : (n : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn1 (by linarith)
  have b0 : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by linarith) _
  have : ((n : ℝ) ^ (-a)) ^ 2 < 1 := by nlinarith
  nlinarith [mul_pos p p]

/-- Gap of the centred functions. -/
lemma IsWeakSector.centred (h : IsWeakSector a B D nn n Y) (hn : 1 ≤ n) {g : α ⊕ β → ℝ} (hg : ∑ x, g x = 0) :
    ∑ x, g x ^ 2 ≤ (n : ℝ) ^ B * En Y g := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨m, hm⟩ := h.gap g
  have e : ∑ x, g x ^ 2 ≤ ∑ x, (g x - m) ^ 2 := by
    have : ∑ x, (g x - m) ^ 2 = ∑ x, g x ^ 2 - 2 * m * ∑ x, g x + Fintype.card (α ⊕ β) * m ^ 2 := by
      rw [← card_univ, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [this, hg]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (α ⊕ β))) (sq_nonneg m)
    linarith
  rw [Real.rpow_neg hn0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn0 _)] at hm
  exact e.trans hm

lemma gap_of_block {c : ℝ} (h : HasBlockGap Y univ univ c) (f : α ⊕ β → ℝ) :
    ∃ m : ℝ, c * ∑ x, (f x - m) ^ 2 ≤ En Y f := by
  obtain ⟨m, hm⟩ := h (fun x => f (.inl x)) fun y => f (.inr y)
  exact ⟨m, by rw [Fintype.sum_sum_type]; exact hm⟩

lemma block_of_gap {c : ℝ} (h : ∀ f : α ⊕ β → ℝ, ∃ m : ℝ, c * ∑ x, (f x - m) ^ 2 ≤ En Y f) : HasBlockGap Y univ univ c := by
  intro f g
  obtain ⟨m, hm⟩ := h (Sum.elim f g)
  exact ⟨m, by rw [Fintype.sum_sum_type] at hm; exact hm⟩

lemma IsWeakSector.gapQ (h : IsWeakSector a B D nn n Y) (f : α ⊕ β → ℝ) : ∃ m : ℝ, (n : ℝ) ^ (-B) * ∑ x, (f x - m) ^ 2 ≤ Q1 Y f := by
  rw [Q1_eq_En]; exact h.gap f

/-- All exponents may be made worse. -/
lemma IsSector.mono (h : IsSector a B D F nn n Y) (hn : 1 ≤ n) {a' B' D' F' : ℝ} (ha : a' ≤ a) (hB : B ≤ B') (hD : D ≤ D') (hF : F ≤ F') :
    IsSector a' B' D' F' nn n Y := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨⟨h.bisto, fun f => ?_, ?_, fun C hC S T hS hT f g => ?_⟩, fun x y hxy => ?_⟩
  · obtain ⟨m, hm⟩ := h.gap f
    exact ⟨m, (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (sum_nonneg fun _ _ => sq_nonneg _)).trans hm⟩
  · exact h.size.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le h1 hD))
  · refine (h.dispersion C hC S T hS hT f g).trans ?_
    gcongr
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans (h.floor x y hxy)

end

end Decomp.Sector
