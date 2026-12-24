module

public import HamiltonDecompositions.SmallBlockTwin
public import HamiltonDecompositions.SmallDegrees
public import HamiltonDecompositions.HamCount
public import TwoFactorizations.SmallBlock

/-!
# The small block: `StepSmallBlock`

Assembly of the four factors of (5.2): the cells without cycle (`acyclicCells`), the rows (`RowHam`), the independence of
the rows and the columns (`Decoupling`), the common edges (`CrossCollisions`). The four exponents add up to
`k²·0 + O(1/k)` (`exponents_le`), which is the cancellation of section 5.5 of the first written proof.
-/

@[expose] public section

namespace HamiltonDecompositions.SmallBlk

open Finset Filter Equiv
open OneFactorizations (regs Emu)
open OneFactorizations.Common (mOn Om mem_Om card_mOn)
open TwoFactorizations (bsize profiles Atypical cellM gaussW Ik)
open TwoFactorizations.Cell (halfs Two Fl mem_Fl cellsH GoodM facA gaussW_eq gaussW_nonneg lam card_cellsH card_Two_cellsH)
open TwoFactorizations.SmallBlk (As As_nonneg As_pow tendsto_As bsize_le_As ev_const_div pow_div_le Bm Bm_pos Pf base_pos
  limit_le target target_pos mkMain mkMain_pos main_le lam_le small_lin)
open scoped Classical Topology

noncomputable section

variable {N k n : ℕ} {A : Fin N → Fin k → Fin k → Fin 3}

/-- `(2k-2)/(2k-1)`. -/
def bas (k : ℕ) : ℝ := (2 * (k : ℝ) - 2) / (2 * k - 1)

/-! ## The cells without cycle -/

theorem prod_le_sqrt {h : ℕ} (hh : 0 < h) (m : ℕ) :
    ∏ t ∈ range m, ((2 * h + 2 * t : ℝ) / (2 * h + 2 * t + 1)) ≤ √((2 * h : ℝ) / (2 * h + 2 * m)) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  induction m with
  | zero => rw [range_zero, prod_empty]; simp [hh'.ne']
  | succ m ih =>
    rw [prod_range_succ]
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hx : (0 : ℝ) < 2 * h + 2 * m := by linarith
    have h1 : (2 * h + 2 * m : ℝ) / (2 * h + 2 * m + 1) ≤ √((2 * h + 2 * m) / (2 * h + 2 * m + 2)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine (mul_le_mul ih h1 (by positivity) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring

/-- The probability that no cell has a cycle, for the typical profiles. -/
theorem acyc_le (hk : 3 ≤ k) (hN : 0 < N) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h1 : ∀ i j, |(cellM A i j : ℝ) - 2 * N / k| ≤ δ * (2 * N / k))
    (h2 : ∀ i j, |((univ.filter fun v => A v i j = 2).card : ℝ) - N / (k * (2 * k - 1))| ≤ δ * (N / (k * (2 * k - 1)))) :
    cellPr A (Acyc A) ≤ √(bas k) ^ (k ^ 2) * Real.exp (k ^ 2 * δ / 2) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hb : 0 < bas k := base_pos hk
  have hprod : cellPr A (Acyc A) = ∏ c, (((mOn (cellsH A c)).filter (CellAcyc (cellsH A c))).card : ℝ) /
      (mOn (cellsH A c)).card := by
    have e : Fl (Om (cellsH A)) (Acyc A) = Fintype.piFinset fun c => (mOn (cellsH A c)).filter (CellAcyc (cellsH A c)) := by
      ext τ
      rw [mem_Fl, mem_Om, Fintype.mem_piFinset]
      simp only [mem_filter]
      exact ⟨fun h c => ⟨h.1 c, h.2 c⟩, fun h => ⟨fun c => (h c).1, fun c => (h c).2⟩⟩
    unfold cellPr
    rw [e]
    unfold Om
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
  have hcell : ∀ c : Fin k ×ₗ Fin k, (((mOn (cellsH A c)).filter (CellAcyc (cellsH A c))).card : ℝ) /
      (mOn (cellsH A c)).card ≤ √(bas k) * Real.exp (δ / 2) := by
    intro c
    set a : Fin N → ℕ := fun v => (A v (ofLex c).1 (ofLex c).2).val with ha
    have ha2 : ∀ v, a v ≤ 2 := fun v => by have := (A v (ofLex c).1 (ofLex c).2).isLt; simp only [ha]; omega
    have hS : cellsH A c = halfs a := rfl
    have hbpos : 0 ≤ √(bas k) * Real.exp (δ / 2) := by positivity
    by_cases hev : Even (cellsH A c).card
    swap
    · rw [card_mOn, if_neg hev]; simpa using hbpos
    set n₂ := (univ.filter fun v => a v = 2).card with hn₂
    set n₁ := (univ.filter fun v => a v = 1).card with hn₁
    have hsum : (cellsH A c).card = n₁ + 2 * n₂ := by
      rw [hS, TwoFactorizations.Cell.card_halfs ha2, hn₁, hn₂, card_filter, card_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := ha2 v
      interval_cases a v <;> simp
    obtain ⟨h, hh⟩ : ∃ h, n₁ = 2 * h := by
      obtain ⟨r, hr⟩ := hev
      exact ⟨r - n₂, by omega⟩
    have key := acyclicCells N h n₂ a ha2 (by rw [← hh]) rfl
    -- the sizes
    have b1 := abs_le.1 (h1 (ofLex c).1 (ofLex c).2)
    have b2 := abs_le.1 (h2 (ofLex c).1 (ofLex c).2)
    have e2 : (univ.filter fun v => A v (ofLex c).1 (ofLex c).2 = 2) = univ.filter fun v => a v = 2 := by
      ext v; simp only [mem_filter, mem_univ, true_and, ha]
      exact ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
    rw [e2, ← hn₂] at b2
    have hM : (cellM A (ofLex c).1 (ofLex c).2 : ℝ) = 2 * h + 2 * n₂ := by
      rw [← card_cellsH, hsum, hh]; push_cast; ring
    rw [hM] at b1
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = N / (k * (2 * k - 1)) := ⟨_, rfl⟩
    have hu0 : 0 < u := by rw [hu]; positivity
    have hMu : 2 * (N : ℝ) / k = 2 * (2 * k - 1) * u := by rw [hu]; field_simp
    rw [hMu] at b1
    rw [← hu] at b2
    set M : ℝ := 2 * h + 2 * n₂ with hMdef
    have hMpos : 0 < M := by nlinarith [mul_pos hm hu0]
    have hhpos : 0 < h := by
      have : (0 : ℝ) < 2 * h := by nlinarith [mul_pos hm hu0]
      exact_mod_cast (by linarith : (0 : ℝ) < h)
    rw [hS, key]
    rcases Nat.eq_zero_or_pos (mOn (halfs a)).card with h0 | h0
    · rw [h0]; simpa using hbpos
    rw [mul_div_assoc, div_self (by exact_mod_cast h0.ne'), mul_one]
    refine (prod_le_sqrt hhpos n₂).trans ?_
    have hratio : (2 * h : ℝ) / (2 * h + 2 * n₂) ≤ bas k * Real.exp δ := by
      have h3 : (2 * h : ℝ) / (2 * h + 2 * n₂) ≤ bas k * (1 + δ) := by
        rw [div_le_iff₀ hMpos]
        unfold bas
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
        have e3 : (2 * h : ℝ) = M - 2 * n₂ := by rw [hMdef]; ring
        rw [e3]
        -- `(M - 2 n₂) m ≤ (m - 1) (1 + δ) M`
        have h5 : (2 * (k : ℝ) - 1) * (2 * n₂) ≥ (2 * k - 1) * (2 * (u * (1 - δ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hm.le; linarith
        have h6 : M ≤ 2 * (2 * k - 1) * u * (1 + δ) := by linarith
        have h7 : M * (1 - δ * (2 * k - 2)) ≤ (2 * k - 1) * (2 * (u * (1 - δ))) := by
          rcases le_or_gt 0 (1 - δ * (2 * (k : ℝ) - 2)) with hs | hs
          · refine (mul_le_mul_of_nonneg_right h6 hs).trans ?_
            have : (1 + δ) * (1 - δ * (2 * k - 2)) ≤ 1 - δ := by nlinarith
            have h8 : 0 ≤ 2 * (2 * (k : ℝ) - 1) * u := by positivity
            nlinarith
          · have : M * (1 - δ * (2 * k - 2)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMpos.le hs.le
            have h8 : 0 ≤ (2 * (k : ℝ) - 1) * (2 * (u * (1 - δ))) := by
              have : 0 ≤ 1 - δ := by linarith
              positivity
            linarith
        nlinarith
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hb.le)
      linarith [Real.add_one_le_exp δ]
    refine (Real.sqrt_le_sqrt hratio).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hb.le, Real.exp_half]
  rw [hprod]
  refine (prod_le_prod₀ (fun c _ => by positivity) fun c _ => hcell c).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, ← sq, mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast; ring

/-! ## The rows and the columns -/

theorem projG_congr {T : Finset (Fin k ×ₗ Fin k)} {σ τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)}
    (h : ∀ c ∈ T, σ c = τ c) : projG T σ = projG T τ := by
  unfold projG
  congr 1
  funext u v
  refine propext (exists_congr fun c => and_congr_right fun hc => ?_)
  rw [h c hc]

/-- The product over the rows. -/
theorem erow_le {x : ℝ} (hx : 0 ≤ x) (h : ∀ i, cellPr A (RowHC i) ≤ x * cellPr A (RowAcyc A i)) :
    cellPr A ERow ≤ x ^ k * cellPr A (Acyc A) := by
  rcases (Om (cellsH A)).eq_empty_or_nonempty with h0 | h0
  · have : ∀ P, cellPr A P = 0 := by
      intro P; unfold cellPr; rw [h0]; simp
    rw [this, this, mul_zero]
  have hT : ∀ i j : Fin k, i ≠ j → Disjoint (univ.filter fun c : Fin k ×ₗ Fin k => (ofLex c).1 = i)
      (univ.filter fun c => (ofLex c).1 = j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have e1 : cellPr A ERow = ∏ i, cellPr A (RowHC i) :=
    cellPr_forall h0 _ hT _ fun i σ τ h => by unfold RowHC; rw [projG_congr h]
  have e2 : cellPr A (Acyc A) = ∏ i, cellPr A (RowAcyc A i) := by
    rw [← cellPr_forall h0 _ hT (RowAcyc A) fun i σ τ h => ?_]
    · congr 1
      funext τ
      exact propext ⟨fun h i j => h _, fun h c => h (ofLex c).1 (ofLex c).2⟩
    · unfold RowAcyc
      refine forall_congr' fun j => ?_
      rw [h _ (mem_filter.2 ⟨mem_univ _, rfl⟩)]
  rw [e1, e2]
  refine (prod_le_prod₀ (fun i _ => cellPr_nonneg _ _) fun i _ => h i).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem acyc_tr : cellPr (trA A) (Acyc (trA A)) = cellPr A (Acyc A) := by
  rw [← cellPr_tr (A := A)]
  congr 1
  funext τ
  exact propext ⟨fun h c => h (swC c), fun h c => h (swC c)⟩

/-- The columns are the rows of the transposed profile. -/
theorem ecol_eq : cellPr A ECol = cellPr (trA A) ERow := by
  rw [← cellPr_tr (A := A)]
  congr 1
  funext τ
  refine propext (forall_congr' fun j => ?_)
  unfold ColHC RowHC
  rw [projG_tr]
  have : (univ.filter fun c : Fin k ×ₗ Fin k => swC c ∈ univ.filter fun c => (ofLex c).2 = j) =
      univ.filter fun c => (ofLex c).1 = j := by
    ext c; simp [swC]
  rw [this]

/-- **The four factors of (5.2).** -/
theorem goodH_le {x σ y : ℝ} (hx : 0 ≤ x) (hσ : 0 ≤ σ) (hy : 0 ≤ y)
    (hrow : ∀ i, cellPr A (RowHC i) ≤ x * cellPr A (RowAcyc A i))
    (hcol : ∀ i, cellPr (trA A) (RowHC i) ≤ x * cellPr (trA A) (RowAcyc (trA A) i))
    (hdec : |cellPr A (fun τ => ERow τ ∧ ECol τ) * cellPr A (Acyc A) - cellPr A ERow * cellPr A ECol| ≤
      σ * (cellPr A ERow * cellPr A ECol))
    (hcross : |cellPr A (fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ) - y * cellPr A (fun τ => ERow τ ∧ ECol τ)| ≤
      σ * (y * cellPr A (fun τ => ERow τ ∧ ECol τ))) :
    cellPr A (fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ) ≤ (1 + σ) ^ 2 * y * x ^ (2 * k) * cellPr A (Acyc A) := by
  have r1 := erow_le hx hrow
  have r2 := erow_le hx hcol
  rw [← ecol_eq, acyc_tr] at r2
  set P := cellPr A (Acyc A) with hP
  set R := cellPr A ERow with hR
  set C := cellPr A ECol with hC
  set E := cellPr A (fun τ => ERow τ ∧ ECol τ) with hE
  have hP0 : 0 ≤ P := cellPr_nonneg _ _
  have hR0 : 0 ≤ R := cellPr_nonneg _ _
  have hC0 : 0 ≤ C := cellPr_nonneg _ _
  have hE0 : 0 ≤ E := cellPr_nonneg _ _
  have hxk : 0 ≤ x ^ k := by positivity
  have hEb : E ≤ (1 + σ) * x ^ (2 * k) * P := by
    rcases hP0.lt_or_eq with h0 | h0
    · have h1 := (abs_le.1 hdec).2
      have h2 : R * C ≤ (x ^ k * P) * (x ^ k * P) := mul_le_mul r1 r2 hC0 (by positivity)
      have h3 : E * P ≤ (1 + σ) * ((x ^ k * P) * (x ^ k * P)) := by nlinarith
      have h4 : (1 + σ) * ((x ^ k * P) * (x ^ k * P)) = ((1 + σ) * x ^ (2 * k) * P) * P := by
        rw [two_mul, pow_add]; ring
      rw [h4] at h3
      exact le_of_mul_le_mul_right h3 h0
    · have h1 : E ≤ R := cellPr_mono fun τ _ h => h.1
      rw [← h0, mul_zero] at r1
      rw [← h0, mul_zero]; linarith
  have h5 := (abs_le.1 hcross).2
  have h6 : y * E ≤ y * ((1 + σ) * x ^ (2 * k) * P) := mul_le_mul_of_nonneg_left hEb hy
  have h7 : (1 + σ) * (y * E) ≤ (1 + σ) * (y * ((1 + σ) * x ^ (2 * k) * P)) := mul_le_mul_of_nonneg_left h6 (by linarith)
  calc _ ≤ (1 + σ) * (y * E) := by linarith
    _ ≤ _ := h7
    _ = _ := by ring

/-! ## The exponents -/

/-- The sum of the exponents of section 5.5. -/
theorem exponents_le {x : ℝ} (hx : 3 ≤ x) :
    -x ^ 2 + x + 1 / 4 - 3 * x / 2 + (x ^ 2 / 2 - x) * Real.log ((2 * x - 2) / (2 * x - 1)) +
      x * (x - 1) * Real.log (x / (x - 1)) +
      (x ^ 2 - x ^ 2 / (2 * (2 * x - 1)) + x ^ 2 / (4 * (2 * x - 1) ^ 2)) ≤ 2 / x := by
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * x - 1 := ⟨_, rfl⟩
  have hm5 : 5 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have l1 : Real.log ((2 * x - 2) / (2 * x - 1)) ≤ -(1 / m) - 1 / (2 * m ^ 2) + 1 / (m ^ 2 * (m - 1)) := by
    have e : (2 * x - 2) / (2 * x - 1) = 1 - 1 / m := by
      rw [show 2 * x - 2 = m - 1 by linarith, ← hm, sub_div, div_self hm0.ne']
    rw [e]
    have hu0 : 0 ≤ 1 / m := by positivity
    have hu1 : 1 / m < 1 := by rw [div_lt_one hm0]; linarith
    have h := Real.abs_log_sub_add_sum_range_le (x := 1 / m) (by rwa [abs_of_nonneg hu0]) 2
    rw [abs_of_nonneg hu0, sum_range_succ, sum_range_one] at h
    have h1 := (abs_le.1 h).2
    have hm1 : m - 1 ≠ 0 := by linarith
    have e3 : (1 / m) ^ (2 + 1) / (1 - 1 / m) = 1 / (m ^ 2 * (m - 1)) := by
      rw [show 1 - 1 / m = (m - 1) / m by field_simp, one_div_pow]; field_simp
    have e2 : 1 / (2 * m ^ 2) = (1 / m) ^ 2 / 2 := by field_simp
    rw [e3] at h1
    rw [e2]
    norm_num at h1 ⊢
    linarith
  have l2 : Real.log (x / (x - 1)) ≤ 1 / x + 1 / (2 * x ^ 2) + 1 / (3 * x ^ 3) + 1 / (x ^ 3 * (x - 1)) := by
    have e : x / (x - 1) = (1 - 1 / x)⁻¹ := by
      rw [show 1 - 1 / x = (x - 1) / x by field_simp, inv_div]
    rw [e, Real.log_inv]
    have hu0 : 0 ≤ 1 / x := by positivity
    have hu1 : 1 / x < 1 := by rw [div_lt_one hx0]; linarith
    have h := Real.abs_log_sub_add_sum_range_le (x := 1 / x) (by rwa [abs_of_nonneg hu0]) 3
    rw [abs_of_nonneg hu0, sum_range_succ, sum_range_succ, sum_range_one] at h
    have h1 := (abs_le.1 h).1
    have e3 : (1 / x) ^ (3 + 1) / (1 - 1 / x) = 1 / (x ^ 3 * (x - 1)) := by
      rw [show 1 - 1 / x = (x - 1) / x by field_simp, one_div_pow]; field_simp
    have e2 : 1 / (2 * x ^ 2) = (1 / x) ^ 2 / 2 := by field_simp
    have e4 : 1 / (3 * x ^ 3) = (1 / x) ^ 3 / 3 := by field_simp
    rw [e3] at h1
    rw [e2, e4]
    norm_num at h1 ⊢
    linarith
  have c1 : 0 ≤ x ^ 2 / 2 - x := by nlinarith
  have c2 : 0 ≤ x * (x - 1) := by positivity
  have t1 := mul_le_mul_of_nonneg_left l1 c1
  have t2 := mul_le_mul_of_nonneg_left l2 c2
  have ex : x = (m + 1) / 2 := by rw [hm]; ring
  have e2 : x * (x - 1) * (1 / x + 1 / (2 * x ^ 2) + 1 / (3 * x ^ 3) + 1 / (x ^ 3 * (x - 1))) =
      x - 1 / 2 - 1 / (2 * x) + (x - 1) / (3 * x ^ 2) + 1 / x ^ 2 := by
    have : x - 1 ≠ 0 := hx1.ne'
    field_simp; ring
  rw [e2] at t2
  have e3 : -x ^ 2 + x + 1 / 4 - 3 * x / 2 + (x ^ 2 / 2 - x) * (-(1 / m) - 1 / (2 * m ^ 2) + 1 / (m ^ 2 * (m - 1))) +
      (x - 1 / 2) + (x ^ 2 - x ^ 2 / (2 * m) + x ^ 2 / (4 * m ^ 2)) =
      1 / (4 * m) + x / (2 * m ^ 2) + (x ^ 2 / 2 - x) / (m ^ 2 * (m - 1)) := by
    have hm1 : m - 1 ≠ 0 := by linarith
    rw [ex]; field_simp; ring
  have b1 : 1 / (4 * m) ≤ 1 / (4 * x) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have b2 : (x - 1) / (3 * x ^ 2) ≤ 1 / (3 * x) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have b3 : 1 / x ^ 2 ≤ 1 / (3 * x) := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have b4 : x / (2 * m ^ 2) ≤ 1 / (2 * x) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have : x ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have b6 : (x ^ 2 / 2 - x) / (m ^ 2 * (m - 1)) ≤ 1 / (2 * x) := by
    have hm1 : x ≤ m - 1 := by linarith
    have hxm : x ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h1 : x ^ 2 * x ≤ m ^ 2 * (m - 1) := mul_le_mul hxm hm1 hx0.le (by positivity)
    rw [div_le_div_iff₀ (by have : 0 < m - 1 := by linarith
                            positivity) (by linarith)]
    nlinarith
  have b5 : 1 / (4 * x) + 1 / (2 * x) + 1 / (2 * x) - 1 / (2 * x) + 1 / (3 * x) + 1 / (3 * x) ≤ 2 / x := by
    have : 1 / (4 * x) + 1 / (2 * x) + 1 / (2 * x) - 1 / (2 * x) + 1 / (3 * x) + 1 / (3 * x) = (17 / 12) / x := by
      field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  rw [← hm] at t1 ⊢
  linarith

/-! ## The number of Hamilton cycles and the product of the four factors -/

/-- `4 N e^(-3/2) / π`. -/
def qn (N : ℕ) : ℝ := 4 * (N : ℝ) / Real.pi * Real.exp (-(3 / 2))

theorem qn_pos (hN : 0 < N) : 0 < qn N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.pi_pos
  unfold qn; positivity

theorem qn_le (hN : 0 < N) : qn N ≤ N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold qn
  have h1 : Real.exp (-(3 / 2)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (3 / 2 : ℝ)])
  have h2 : 4 * (N : ℝ) / Real.pi ≤ 2 * N := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_three]
  calc _ ≤ 2 * (N : ℝ) * (1 / 2) := mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _ = N := by ring

/-- Stirling: `Bm^2 ≤ q #(hams N)²`. -/
theorem Bm_sq_le (hN : 3 ≤ N) : Bm N ^ 2 ≤ qn N * ((hams N).card : ℝ) ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 := TwoFactorizations.SmallBlk.stirling_lower (N := N) (by omega)
  have h2 : ((N - 1).factorial : ℝ) = 2 * (hams N).card := by exact_mod_cast (hamCount N hN).symm
  rw [h2] at h1
  have hpi := Real.pi_pos
  have h3 : Bm N ≤ 2 * (hams N).card * √((N : ℝ) / Real.pi) * Real.exp (-(3 / 4)) := by
    unfold TwoFactorizations.SmallBlk.Bm
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (Bm_pos (by omega)).le h3 2).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  unfold qn
  rw [show ((2 : ℕ) : ℝ) * (-(3 / 4)) = -(3 / 2) by norm_num]
  ring

/-- **The product of the four factors.** -/
theorem factors_le (hk : 3 ≤ k) (hN : 0 < N) :
    Real.exp (-(k : ℝ) ^ 2 + k + 1 / 4) * rowP N k ^ (2 * k) * √(bas k) ^ (k ^ 2) * qn N ^ k * Real.exp (lam k) ≤
      Real.exp (2 / k) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hb : 0 < bas k := base_pos hk
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hr : (0 : ℝ) < k / (k - 1) := by positivity
  obtain ⟨lb, hlb⟩ : ∃ lb, lb = Real.log (bas k) := ⟨_, rfl⟩
  obtain ⟨lr, hlr⟩ : ∃ lr, lr = Real.log ((k : ℝ) / (k - 1)) := ⟨_, rfl⟩
  have e1 : √(bas k) = Real.exp (lb / 2) := by
    rw [Real.exp_half, hlb, Real.exp_log hb]
  have e2 : rowP N k ^ 2 * qn N = Real.exp (-(3 / 2) - lb + (k - 1) * lr) := by
    unfold rowP qn
    have h1 : (2 * (k : ℝ) - 1) / (2 * k - 2) = Real.exp (-lb) := by
      rw [Real.exp_neg, hlb, Real.exp_log hb, bas, inv_div]
    have h2 : ((k : ℝ) / (k - 1)) ^ (((k : ℝ) - 1) / 2) = Real.exp ((k - 1) * lr / 2) := by
      rw [Real.rpow_def_of_pos hr, ← hlr]; congr 1; ring
    rw [h1, h2, mul_pow, mul_pow, div_pow, Real.sq_sqrt hpi.le, mul_pow, Real.sq_sqrt hN'.le,
      Real.sq_sqrt (Real.exp_pos _).le, ← Real.exp_nat_mul,
      show -(3 / 2) - lb + ((k : ℝ) - 1) * lr = -(3 / 2) + -lb + ((2 : ℕ) : ℝ) * ((k - 1) * lr / 2) by push_cast; ring,
      Real.exp_add, Real.exp_add]
    field_simp
    ring
  have e3 : rowP N k ^ (2 * k) * qn N ^ k = Real.exp (k * (-(3 / 2) - lb + (k - 1) * lr)) := by
    rw [pow_mul, ← mul_pow, e2, ← Real.exp_nat_mul]
  have e4 : √(bas k) ^ (k ^ 2) = Real.exp ((k : ℝ) ^ 2 * (lb / 2)) := by
    rw [e1, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e5 : Real.exp (-(k : ℝ) ^ 2 + k + 1 / 4) * rowP N k ^ (2 * k) * √(bas k) ^ (k ^ 2) * qn N ^ k * Real.exp (lam k) =
      Real.exp (-(k : ℝ) ^ 2 + k + 1 / 4) * (rowP N k ^ (2 * k) * qn N ^ k) * √(bas k) ^ (k ^ 2) * Real.exp (lam k) := by
    ring
  rw [e5, e3, e4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h := exponents_le hk'
  change _ + (_ - _) * Real.log (bas k) + _ + _ ≤ _ at h
  rw [← hlb, ← hlr] at h
  unfold TwoFactorizations.Cell.lam
  refine le_trans (le_of_eq ?_) h
  ring

/-! ## Assembly -/

def Xk (n k : ℕ) : ℝ := ((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k

theorem emu_eq (hk : k ≤ n) :
    Emu (2 * n + 1) (2 * k) (fun G => (ff (2 * n + 1) k G - 1) ^ 2)
      = ((twinH (2 * n + 1) k).card : ℝ) * (regs (2 * n + 1) (2 * k)).card / Xk n k ^ 2
        - 2 * (((facts (2 * n + 1) k).card : ℝ) / Xk n k) + 1 := by
  have hM : ((regs (2 * n + 1) (2 * k)).card : ℝ) ≠ 0 := (card_regs_pos hk).ne'
  have hP : Pz (2 * n + 1) k ≠ 0 := (Pz_pos hk).ne'
  have h1 : ∑ G ∈ regs (2 * n + 1) (2 * k), (Col k G : ℝ) = (facts (2 * n + 1) k).card := by
    exact_mod_cast sum_col (N := 2 * n + 1) (k := k)
  have h2 : ∑ G ∈ regs (2 * n + 1) (2 * k), (Col k G : ℝ) ^ 2 = (twinH (2 * n + 1) k).card := by
    exact_mod_cast sum_col_sq (N := 2 * n + 1) (k := k)
  have h3 : ∑ G ∈ regs (2 * n + 1) (2 * k), (ff (2 * n + 1) k G - 1) ^ 2
      = ((twinH (2 * n + 1) k).card : ℝ) / Pz (2 * n + 1) k ^ 2
        - 2 * ((facts (2 * n + 1) k).card : ℝ) / Pz (2 * n + 1) k + (regs (2 * n + 1) (2 * k)).card := by
    rw [← h1, ← h2, sum_div, mul_sum, sum_div, card_eq_sum_ones, Nat.cast_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    unfold ff
    rw [Nat.cast_one]
    ring
  unfold Emu Xk
  rw [h3]
  field_simp

/-- The second moment, from a bound for the typical profiles. -/
theorem twinH_le {C B T : ℝ} (hB : 0 ≤ B)
    (htyp : ∀ A ∈ profiles N k, ¬Atypical C A → cellPr A (fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ) ≤ B)
    (hat : ∑ A ∈ (profiles N k).filter (Atypical C), gaussW A ≤ T * Ik N k) :
    ((twinH N k).card : ℝ) ≤ (B + T) * Ik N k := by
  have h1 := card_twinH_le N k
  rw [← sum_filter_add_sum_filter_not (profiles N k) (Atypical C)] at h1
  have hall : ∀ A : Fin N → Fin k → Fin k → Fin 3, ((facA A : ℕ) : ℝ)⁻¹ * (GoodH A).card =
      cellPr A (fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ) * gaussW A := by
    intro A
    have e : Fl (Om (cellsH A)) (fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ) = GoodH A := by
      ext τ
      rw [mem_Fl, GoodH, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_Fl.1 h.1).1, h⟩⟩
    rw [gaussW_eq]
    unfold cellPr
    rw [e]
    rcases Nat.eq_zero_or_pos (Om (cellsH A)).card with h0 | h0
    · have : GoodH A = ∅ := by
        rw [← e, card_eq_zero.1 h0]; ext τ; rw [mem_Fl]; simp
      rw [this, h0]; simp
    · have : ((Om (cellsH A)).card : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  have a1 : ∑ A ∈ (profiles N k).filter (Atypical C), ((facA A : ℕ) : ℝ)⁻¹ * (GoodH A).card ≤ T * Ik N k := by
    refine (sum_le_sum fun A _ => ?_).trans hat
    rw [hall]
    refine mul_le_of_le_one_left (gaussW_nonneg A) ?_
    unfold cellPr
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card fun τ hτ => (mem_Fl.1 hτ).1) (Nat.cast_nonneg _)
  have a2 : ∑ A ∈ (profiles N k).filter (fun A => ¬Atypical C A), ((facA A : ℕ) : ℝ)⁻¹ * (GoodH A).card ≤
      B * Ik N k := by
    refine (sum_le_sum (g := fun A => B * gaussW A) fun A hA => ?_).trans ?_
    · rw [hall]
      exact mul_le_mul_of_nonneg_right (htyp A (mem_filter.1 hA).1 (mem_filter.1 hA).2) (gaussW_nonneg A)
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => gaussW_nonneg A) hB
  rw [add_mul]
  linarith

/-- The ratio of the second moment to the square of the mean. -/
theorem ratio_le {σ B T I M W : ℝ} (hk : 3 ≤ k) (hn : 0 < n) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hK : 100 * (2 * k + 1) ≤ 2 * n + 1) (her : 2 * k * TwoFactorizations.SmallDeg.er (2 * n + 1) k ≤ σ)
    (hlim : 1 / (8 * (2 * (k : ℝ) - 1)) ≤ σ)
    (hmain : (B + T) * (qn (2 * n + 1) ^ k * Real.exp (lam k)) ≤ (1 + σ) ^ 2 * Real.exp (3 * σ) + σ)
    (hI0 : 0 ≤ I) (hI : I ≤ (1 + σ) * target (2 * n + 1) k) (hM0 : 0 ≤ M) (hM : M ≤ (1 + σ) * mkMain (2 * n + 1) k)
    (hW : W ≤ (B + T) * I) :
    W * M / Xk n k ^ 2 ≤ (1 + σ) ^ 2 * ((1 + σ) ^ 2 * Real.exp (3 * σ) + σ) * Real.exp (2 * σ) := by
  set N := 2 * n + 1 with hN
  have hNpos : 0 < N := by omega
  have hA0 : (0 : ℝ) < (hams N).card := by exact_mod_cast card_pos.2 (hams_nonempty hn)
  set A : ℝ := ((hams N).card : ℝ) with hA
  set e := TwoFactorizations.SmallDeg.er N k with he
  set low : ℝ := A ^ k * Real.exp (-((k : ℝ) * (k - 1)) - k * e) with hlow
  have hlow0 : 0 < low := by positivity
  have hX : low ≤ Xk n k := (SmallDeg.mean_bounds hK (le_refl k)).1
  have hX0 : 0 < Xk n k := lt_of_lt_of_le hlow0 hX
  have hBT : 0 ≤ B + T := by linarith
  have ht := target_pos hNpos hk
  have hmk := mkMain_pos N k
  have hP : 0 < Pf k := Real.rpow_pos_of_pos (base_pos hk) _
  have hnum : W * M ≤ (1 + σ) ^ 2 * ((B + T) * (target N k * mkMain N k)) := by
    have h1 := hW.trans (mul_le_mul_of_nonneg_left hI hBT)
    have h2 := mul_le_mul h1 hM hM0 (mul_nonneg hBT (mul_nonneg (by linarith) ht.le))
    exact h2.trans_eq (by ring)
  have hq := qn_pos hNpos
  have hBm : Bm N ^ (2 * k) ≤ qn N ^ k * A ^ (2 * k) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) (Bm_sq_le (by omega)) k
  have a2 : Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2) ≤
      Real.exp (-(2 * (k : ℝ) * (k - 1))) * (Real.exp (lam k) * Real.exp σ) := by
    have l := limit_le hk
    have e2 : Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2 + 2 * k * (k - 1)) =
        Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2) * Real.exp (2 * k * (k - 1)) := by
      rw [Real.exp_add _ (2 * (k : ℝ) * (k - 1))]; ring
    rw [e2] at l
    have l2 : Real.exp (lam k + 1 / (8 * (2 * (k : ℝ) - 1))) ≤ Real.exp (lam k) * Real.exp σ := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have l3 := mul_le_mul_of_nonneg_left (l.trans l2) (Real.exp_pos (-(2 * (k : ℝ) * (k - 1)))).le
    refine le_trans (le_of_eq ?_) l3
    have e3 : Real.exp (-(2 * (k : ℝ) * (k - 1))) * Real.exp (2 * k * (k - 1)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -(Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2)) * e3
  have h5 : (B + T) * (target N k * mkMain N k) ≤
      ((1 + σ) ^ 2 * Real.exp (3 * σ) + σ) * (A ^ (2 * k) * Real.exp (-(2 * (k : ℝ) * (k - 1))) * Real.exp σ) := by
    refine (mul_le_mul_of_nonneg_left (main_le hNpos hk) hBT).trans ?_
    calc (B + T) * (Bm N ^ (2 * k) * (Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2)))
        ≤ (B + T) * (qn N ^ k * A ^ (2 * k) * (Real.exp (-(2 * (k : ℝ) * (k - 1))) * (Real.exp (lam k) * Real.exp σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hBm a2 (by positivity) (by positivity)) hBT
      _ = ((B + T) * (qn N ^ k * Real.exp (lam k))) * (A ^ (2 * k) * Real.exp (-(2 * (k : ℝ) * (k - 1))) * Real.exp σ) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmain (by positivity)
  have hden : low ^ 2 ≤ Xk n k ^ 2 := pow_le_pow_left₀ hlow0.le hX 2
  have e1 : A ^ (2 * k) * Real.exp (-(2 * (k : ℝ) * (k - 1))) ≤ low ^ 2 * Real.exp σ := by
    have e2 : low ^ 2 * Real.exp (2 * k * e) = A ^ (2 * k) * Real.exp (-(2 * (k : ℝ) * (k - 1))) := by
      rw [hlow, mul_pow, ← pow_mul, mul_comm k 2, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [← e2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 her) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine hnum.trans ?_
  set G : ℝ := (1 + σ) ^ 2 * Real.exp (3 * σ) + σ with hG
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have h7 : (B + T) * (target N k * mkMain N k) ≤ G * (Xk n k ^ 2 * Real.exp (2 * σ)) := by
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ hG0)
    calc A ^ (2 * k) * Real.exp (-(2 * (k : ℝ) * (k - 1))) * Real.exp σ ≤ low ^ 2 * Real.exp σ * Real.exp σ :=
          mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
      _ = low ^ 2 * Real.exp (2 * σ) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right hden (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h7 (sq_nonneg _)).trans_eq ?_
  ring

end

end HamiltonDecompositions.SmallBlk
