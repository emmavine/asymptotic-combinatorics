module

public import HamBip.Cmp.Rows
public import LatinSeq.NormColours.Main

/-!
# The norm for the union of `m` random colours

The centred matrix is the sum of the matrices of the even rows and of the odd rows, each with the same random set of `m` indices among `L`:
the trace bound proved for `K_N` applies to both. The single matching and the difference between `m / L` and `2 m / n` have norm at most `1`.
-/

@[expose] public section

namespace HamBip.Cmp

open Finset Filter Equiv Matrix
open OneFactorizations (colourMatrix centred sum_trace_le sq_norm_mulVec_le colourMatrix_transpose IsMatching)
open LatinSeq (Bip Ymat pdens bsize NormBound IsPartial tendsto_bsize)
open LatinSeq.NormColours (dil dilFun dil_apply dil_matching le_pow_of_bsize_le)
open scoped Classical

noncomputable section

variable {n t L m : ℕ}

/-- The norm of the colour matrix is bounded by the trace of its dilation. -/
theorem norm_of_trace (F : Fin L → Perm (Fin n)) (a : Fin L → ℝ) {k : ℕ} (hk : 1 ≤ k) {τ : ℝ}
    (h : ∑ u, ∑ v, (colourMatrix (fun c => dil (F c)) a ^ k) u v ^ 2 ≤ (τ ^ 2) ^ k) (x : Fin n → ℝ) :
    ∑ u, (∑ v, (∑ c, if F c u = v then a c else 0) * x v) ^ 2 ≤ τ ^ 2 * ∑ v, x v ^ 2 := by
  set M := colourMatrix (fun c => dil (F c)) a with hM
  set y : Fin (n + n) → ℝ := fun i => Sum.elim (fun _ => 0) x (finSumFinEquiv.symm i) with hy
  have k := sq_norm_mulVec_le M (colourMatrix_transpose _ (fun c => dil_matching (F c)) a) k hk τ h y
  have yl : ∀ u : Fin n, y (finSumFinEquiv (Sum.inl u)) = 0 := fun u => by
    rw [hy]; dsimp only; rw [Equiv.symm_apply_apply]; rfl
  have yr : ∀ v : Fin n, y (finSumFinEquiv (Sum.inr v)) = x v := fun v => by
    rw [hy]; dsimp only; rw [Equiv.symm_apply_apply]; rfl
  have ys : ∑ i, y i ^ 2 = ∑ v, x v ^ 2 := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [yl, yr]
    simp
  have Me : ∀ u v : Fin n, M (finSumFinEquiv (Sum.inl u)) (finSumFinEquiv (Sum.inr v)) =
      ∑ c, if F c u = v then a c else 0 := by
    intro u v
    rw [hM]
    unfold colourMatrix
    rw [Matrix.of_apply]
    refine sum_congr rfl fun c _ => if_congr ?_ rfl rfl
    rw [dil_apply, finSumFinEquiv.injective.eq_iff]
    simp [dilFun]
  have Mv : ∀ u : Fin n, (M *ᵥ y) (finSumFinEquiv (Sum.inl u)) =
      ∑ v, (∑ c, if F c u = v then a c else 0) * x v := by
    intro u
    unfold Matrix.mulVec dotProduct
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [yl, yr, Me, mul_zero, sum_const_zero, zero_add]
  rw [ys] at k
  refine le_trans ?_ k
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [Mv]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

variable (Λ : Lst n t L)

/-- The two rows of a pair. -/
def Lst.row (ε : Fin 2) (i : Fin L) : Perm (Fin n) :=
  Λ.Φ.T ⟨2 * i.val + ε.val, by have := Λ.h; have := i.isLt; have := ε.isLt; omega⟩

/-- The matrix of the even or of the odd rows. -/
def Bmat (ε : Fin 2) (a : Fin L → ℝ) (u v : Fin n) : ℝ := ∑ i, if Λ.row ε i u = v then a i else 0

theorem Bmat_add (a : Fin L → ℝ) (u v : Fin n) : Bmat Λ 0 a u v + Bmat Λ 1 a u v = if h : Λ.k u v < L then a ⟨Λ.k u v, h⟩ else 0 := by
  have hh := Λ.h
  have key : ∀ (ε : Fin 2) (i : Fin L), Λ.row ε i u = v ↔ (Λ.Φ.col u v).val = 2 * i.val + ε.val := fun ε i => by
    unfold Lst.row
    rw [← Λ.Φ.col_iff, Fin.ext_iff]
  have c := (Λ.Φ.col u v).isLt
  unfold Bmat Lst.k
  simp only [key]
  split_ifs with h
  · set i₀ : Fin L := ⟨(Λ.Φ.col u v).val / 2, h⟩ with hi₀
    have off : ∀ (ε : Fin 2) (i : Fin L), i ≠ i₀ → ¬(Λ.Φ.col u v).val = 2 * i.val + ε.val := fun ε i hi e => hi (Fin.ext (by
      have := ε.isLt; simp only [hi₀]; omega))
    rw [sum_eq_single i₀ (fun i _ hi => if_neg (off 0 i hi)) fun h => absurd (mem_univ _) h,
      sum_eq_single i₀ (fun i _ hi => if_neg (off 1 i hi)) fun h => absurd (mem_univ _) h]
    rcases Nat.mod_two_eq_zero_or_one (Λ.Φ.col u v).val with e | e
    · rw [if_pos (by simp only [hi₀, Fin.val_zero]; omega), if_neg (by simp only [hi₀, Fin.val_one]; omega), add_zero]
    · rw [if_neg (by simp only [hi₀, Fin.val_zero]; omega), if_pos (by simp only [hi₀, Fin.val_one]; omega), zero_add]
  · have off : ∀ (ε : Fin 2) (i : Fin L), ¬(Λ.Φ.col u v).val = 2 * i.val + ε.val := fun ε i e => h (by
      have := ε.isLt; have := i.isLt; omega)
    rw [sum_eq_zero fun i _ => if_neg (off 0 i), sum_eq_zero fun i _ => if_neg (off 1 i), add_zero]

theorem sq4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- `1_G - p`, with `q = m / L`. -/
theorem entry (hm : 0 < m) (S : Finset (Fin L)) (u v : Fin n) : Ymat (uni Λ.P S) (pdens n (2 * m)) u v / n =
    (Bmat Λ 0 (centred ((m : ℝ) / L) S) u v + Bmat Λ 1 (centred ((m : ℝ) / L) S) u v + -(m / L) * eqk (Λ.k u v) L + (m / L - 2 * m / n)) / (2 * m) := by
  have n0 : 0 < n := by have := u.isLt; omega
  have n0' : (n : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have g : uni Λ.P S u v ↔ ∃ h : Λ.k u v < L, (⟨Λ.k u v, h⟩ : Fin L) ∈ S := by
    constructor
    · rintro ⟨i, hi, he⟩
      have e : Λ.k u v = i.val := (Λ.ed i u v).1 he
      have hl : Λ.k u v < L := by rw [e]; exact i.isLt
      have hi' : (⟨Λ.k u v, hl⟩ : Fin L) = i := Fin.ext e
      exact ⟨hl, by rw [hi']; exact hi⟩
    · rintro ⟨h, hS⟩
      exact ⟨_, hS, (Λ.ed _ u v).2 rfl⟩
  rw [Bmat_add]
  unfold Ymat pdens eqk centred
  by_cases h : Λ.k u v < L
  · rw [dif_pos h, if_neg h.ne]
    by_cases hS : (⟨Λ.k u v, h⟩ : Fin L) ∈ S
    · rw [if_pos (g.2 ⟨h, hS⟩), if_pos hS]; push_cast; field_simp; ring
    · rw [if_neg fun q => hS (g.1 q).2, if_neg hS]; push_cast; field_simp; ring
  · have e : Λ.k u v = L := le_antisymm (Λ.k_le u v) (not_lt.1 h)
    rw [dif_neg h, if_pos e, if_neg fun q => h (g.1 q).1]; push_cast; field_simp; ring

/-- The single matching has norm at most `1`. -/
theorem single_norm (x : Fin n → ℝ) : ∑ u, (∑ v, eqk (Λ.k u v) L * x v) ^ 2 ≤ ∑ v, x v ^ 2 := by
  have hh := Λ.h
  rcases (by have := Λ.ht; omega : t = 0 ∨ t = 1) with rfl | rfl
  · have : ∀ u, ∑ v, eqk (Λ.k u v) L * x v = 0 := fun u => sum_eq_zero fun v _ => by
      unfold eqk
      rw [if_neg, zero_mul]
      have := (Λ.Φ.col u v).isLt
      unfold Lst.k; omega
    simp only [this]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · set r : Fin n := ⟨2 * L, by omega⟩ with hr
    have : ∀ u, ∑ v, eqk (Λ.k u v) L * x v = x (Λ.Φ.T r u) := fun u => by
      rw [sum_eq_single (Λ.Φ.T r u)]
      · unfold eqk
        rw [if_pos, one_mul]
        unfold Lst.k
        rw [Λ.Φ.col_iff.2 rfl]; simp only [hr]; omega
      · intro v _ hv
        unfold eqk
        rw [if_neg, zero_mul]
        intro e
        refine hv ?_
        have c := (Λ.Φ.col u v).isLt
        have : Λ.Φ.col u v = r := Fin.ext (by unfold Lst.k at e; simp only [hr]; omega)
        exact (Λ.Φ.col_iff.1 this).symm
      · exact fun h => absurd (mem_univ _) h
    simp only [this]
    exact (Equiv.sum_comp (Λ.Φ.T r) fun v => x v ^ 2).le

/-- The norm bound from the two traces. -/
theorem normBound_of (hm : 4 ≤ m) (hmL : m ≤ L) (S : Finset (Fin L)) {τ : ℝ} (hτ : τ = 1 / 2 * (m : ℝ) ^ ((2 : ℝ) / 3))
    (h : ∀ (ε : Fin 2) (x : Fin n → ℝ), ∑ u, (∑ v, Bmat Λ ε (centred ((m : ℝ) / L) S) u v * x v) ^ 2 ≤ τ ^ 2 * ∑ v, x v ^ 2) :
    NormBound 2 n (2 * m) (uni Λ.P S) := by
  intro x
  have hh := Λ.h
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : (t : ℝ) + 2 * L = n := by exact_mod_cast hh
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have t1 : (t : ℝ) ≤ 1 := by exact_mod_cast Λ.ht
  have mL : (m : ℝ) ≤ L := by exact_mod_cast hmL
  set X : ℝ := ∑ v, x v ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  set q : ℝ := m / L with hq
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1 := (div_le_one L0).2 mL
  set d : ℝ := q - 2 * m / n with hd
  set B := fun ε u => ∑ v, Bmat Λ ε (centred q S) u v * x v with hB
  set M := fun u => ∑ v, eqk (Λ.k u v) L * x v with hM
  have e : ∀ u, ∑ v, Ymat (uni Λ.P S) (pdens n (2 * m)) u v / n * x v = (B 0 u + B 1 u + -q * M u + d * ∑ v, x v) / (2 * m) := by
    intro u
    simp only [hB, hM]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [entry Λ (by omega) S u v]; ring
  have c1 : ∑ u : Fin n, (-q * M u) ^ 2 ≤ X := by
    have : ∀ u, (-q * M u) ^ 2 = q ^ 2 * M u ^ 2 := fun u => by ring
    simp only [this]
    rw [← mul_sum]
    have q2 : q ^ 2 ≤ 1 := pow_le_one₀ q0 q1
    calc q ^ 2 * ∑ u, M u ^ 2 ≤ 1 * ∑ u, M u ^ 2 := mul_le_mul_of_nonneg_right q2 (sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ X := by rw [one_mul]; exact single_norm Λ x
  have c2 : ∑ _u : Fin n, (d * ∑ v, x v) ^ 2 ≤ X := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    have cs : (∑ v, x v) ^ 2 ≤ n * X := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := x)
      rwa [card_univ, Fintype.card_fin] at this
    have dn : n * d = m * t / L := by rw [hd, hq, ← hr]; field_simp; ring
    have dn0 : 0 ≤ n * d := by rw [dn]; positivity
    have dn1 : n * d ≤ 1 := by
      rw [dn, div_le_one L0]
      calc (m : ℝ) * t ≤ m * 1 := mul_le_mul_of_nonneg_left t1 m0.le
        _ ≤ L := by linarith
    calc (n : ℝ) * (d ^ 2 * (∑ v, x v) ^ 2) ≤ n * (d ^ 2 * (n * X)) := by gcongr
      _ = (n * d) ^ 2 * X := by ring
      _ ≤ 1 * X := mul_le_mul_of_nonneg_right (pow_le_one₀ dn0 dn1) X0
      _ = X := one_mul X
  simp only [e, div_pow]
  rw [← sum_div, div_le_iff₀ (by positivity)]
  have big : ∑ u, (B 0 u + B 1 u + -q * M u + d * ∑ v, x v) ^ 2 ≤ 4 * (τ ^ 2 * X + τ ^ 2 * X + X + X) := by
    refine (sum_le_sum fun u _ => sq4 _ _ _ _).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (h 0 x) (h 1 x)) c1) c2) (by norm_num)
  refine big.trans ?_
  -- the threshold
  set y : ℝ := (m : ℝ) ^ ((2 : ℝ) / 3) with hy
  have y0 : 0 ≤ y := Real.rpow_nonneg m0.le _
  have y2 : 4 ≤ y ^ 2 := by
    have : (m : ℝ) ≤ y ^ 2 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul m0.le]
      calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have m2 : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have z : y ≤ ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * m) := by
    have e1 : ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * m) = ((2 * m : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
      have : (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; push_cast; ring
      rw [this, ← Real.rpow_add m2]; norm_num
    rw [e1]
    exact Real.rpow_le_rpow m0.le (by push_cast; linarith) (by norm_num)
  have z2 := pow_le_pow_left₀ y0 z 2
  calc 4 * (τ ^ 2 * X + τ ^ 2 * X + X + X) = (2 * y ^ 2 + 8) * X := by rw [hτ]; ring
    _ ≤ (4 * (((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * m)) ^ 2) * X := mul_le_mul_of_nonneg_right (by linarith) X0
    _ = _ := by ring

/-- **The norm tail for `m` random colours.** -/
theorem normTailPairs (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (t L : ℕ) (Λ : Lst n t L) (m : ℕ), bsize n ≤ 2 * m → m ≤ L →
    avgSubH m Λ.P (fun G => if NormBound 2 n (2 * m) G then 0 else 1) ≤ C * ((n : ℝ) ^ K)⁻¹ := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 200 * (K + 2) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 3 * q := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  set A : ℝ := (k + 1) * (k : ℝ) ^ (2 * k) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨8 * A * 4 ^ k * 4 ^ q, by positivity, ?_⟩
  filter_upwards [tendsto_bsize.eventually_ge_atTop 8, eventually_gt_atTop 0] with n hb hn t L Λ m hbm hmL
  have hh := Λ.h
  have hm4 : 4 ≤ m := by omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set τ : ℝ := 1 / 2 * (m : ℝ) ^ ((2 : ℝ) / 3) with hτ
  have hτ0 : 0 < τ := mul_pos (by norm_num) (Real.rpow_pos_of_pos m0 _)
  have hτm : (τ ^ 2) ^ k = (1 / 4) ^ k * (m : ℝ) ^ (4 * q) := by
    rw [hτ, mul_pow, mul_pow, ← pow_mul ((m : ℝ) ^ ((2 : ℝ) / 3)), ← Real.rpow_natCast ((m : ℝ) ^ ((2 : ℝ) / 3)),
      ← Real.rpow_mul m0.le, ← Real.rpow_natCast (m : ℝ) (4 * q)]
    congr 1
    · norm_num
    · congr 1; rw [hk]; push_cast; ring
  have hτm0 : 0 < (τ ^ 2) ^ k := by positivity
  set Tr : Fin 2 → Finset (Fin L) → ℝ := fun ε S =>
    ∑ u, ∑ v, (colourMatrix (fun i => dil (Λ.row ε i)) (centred ((m : ℝ) / L) S) ^ k) u v ^ 2 with hTr
  have hT0 : ∀ ε S, 0 ≤ Tr ε S := fun ε S => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ind : ∀ S : Finset (Fin L), (if NormBound 2 n (2 * m) (uni Λ.P S) then (0 : ℝ) else 1) ≤ (Tr 0 S + Tr 1 S) / (τ ^ 2) ^ k := by
    intro S
    split_ifs with h
    · exact div_nonneg (add_nonneg (hT0 0 S) (hT0 1 S)) hτm0.le
    · rw [one_le_div hτm0]
      by_contra hc
      have hc := not_le.1 hc
      refine h (normBound_of Λ hm4 hmL S hτ fun ε x => ?_)
      have : Tr ε S ≤ (τ ^ 2) ^ k := by
        have a := hT0 0 S; have b := hT0 1 S
        rcases (by decide : ∀ ε : Fin 2, ε = 0 ∨ ε = 1) ε with rfl | rfl <;> linarith
      exact norm_of_trace (Λ.row ε) (centred ((m : ℝ) / L) S) hk1 this x
  have tr : ∀ ε, ∑ S ∈ powersetCard m (univ : Finset (Fin L)), Tr ε S ≤ (L + 1) * L.choose m * ((n + n : ℕ) * (A * (m : ℝ) ^ k)) := by
    intro ε
    exact sum_trace_le (fun i => dil (Λ.row ε i)) m k (by omega) hmL
  have hC : (0 : ℝ) < L.choose m := by exact_mod_cast Nat.choose_pos hmL
  unfold avgSubH
  rw [card_powersetCard, card_univ, Fintype.card_fin, div_le_iff₀ hC]
  refine (sum_le_sum fun S _ => ind S).trans ?_
  rw [← sum_div, div_le_iff₀ hτm0, sum_add_distrib]
  refine (add_le_add (tr 0) (tr 1)).trans ?_
  have hNj : (n : ℝ) ^ (K + 2) ≤ 4 ^ q * (m : ℝ) ^ q := by
    have x : (n : ℝ) ≤ (4 * m) ^ 200 := by
      have := le_pow_of_bsize_le (n := n) (j := 2 * m) (by omega) hbm
      refine this.trans (le_of_eq ?_)
      push_cast; ring
    have := pow_le_pow_left₀ n0.le x (K + 2)
    rwa [← pow_mul, ← hq, mul_pow] at this
  rw [hτm]
  have hjm : (m : ℝ) ^ (4 * q) = (m : ℝ) ^ k * (m : ℝ) ^ q := by
    rw [← pow_add]; congr 1; omega
  rw [hjm]
  have hJ : 0 ≤ (m : ℝ) ^ k := by positivity
  have quarter : (4 : ℝ) ^ k * (1 / 4) ^ k = 1 := by rw [← mul_pow]; norm_num
  generalize (m : ℝ) ^ k = J at *
  have e : 8 * A * 4 ^ k * 4 ^ q * ((n : ℝ) ^ K)⁻¹ * (L.choose m : ℝ) * ((1 / 4) ^ k * (J * (m : ℝ) ^ q)) =
      8 * A * (L.choose m : ℝ) * J * (n * n) * ((4 ^ q * (m : ℝ) ^ q) / (n : ℝ) ^ (K + 2)) * (4 ^ k * (1 / 4) ^ k) := by
    rw [pow_add]
    field_simp
  rw [e, quarter, mul_one]
  have one : 1 ≤ (4 ^ q * (m : ℝ) ^ q) / (n : ℝ) ^ (K + 2) := by rwa [one_le_div (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) one)
  have hL : (L : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (by omega : L + 1 ≤ 2 * n)
  push_cast
  have P0 : 0 ≤ (L.choose m : ℝ) * (n * (A * J)) := by positivity
  calc ((L : ℝ) + 1) * (L.choose m : ℝ) * ((n + n) * (A * J)) + (L + 1) * (L.choose m : ℝ) * ((n + n) * (A * J)) =
        4 * (L + 1) * ((L.choose m : ℝ) * (n * (A * J))) := by ring
    _ ≤ 4 * (2 * n) * ((L.choose m : ℝ) * (n * (A * J))) := mul_le_mul_of_nonneg_right (by linarith) P0
    _ = _ := by ring

end

end HamBip.Cmp
