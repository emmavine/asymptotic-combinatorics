module

public import HamBip.Taylor.Form

/-!
# `TaylorFormH`
-/

@[expose] public section

namespace HamBip.Tay

open Finset Equiv Filter Real OneFactorizations.Cumulants OneFactorizations.Cumulants.SF
open HamBip.Count HamBip.Split HamBip.Diff
open LatinSeq (Bip regs Ymat pdens bsize)
open scoped Classical Topology

noncomputable section

variable {n i : ℕ}

/-! ## The weights of the linear forests -/

def G1 (n k : ℕ) : ℝ := Lg (1 / 2) (1 / 2) n k
def G2 (n h : ℕ) : ℝ := Lg 0 1 n h - Lg (1 / 2) 1 n h

theorem exp_G1 (n0 : 0 < n) : ∀ k ≤ 2 * n - 1,
    exp (G1 n k) = (2 * n : ℝ) ^ k * (2 * n - 1 - k).factorial / (2 * n - 1).factorial := by
  intro k
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  induction k with
  | zero =>
    intro _
    have f : ((2 * n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    simp [G1, Lg, f]
  | succ k ih =>
    intro hk
    have e : G1 n (k + 1) = G1 n k + lg (1 / 2) (1 / 2) n k := by
      unfold G1 Lg; rw [sum_range_succ]
    have c : ((k : ℝ) + 1) ≤ 2 * n - 1 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
    have t : 1 - (1 / 2 + 1 / 2 * (k : ℝ)) / n = (2 * n - 1 - k) / (2 * n) := by
      field_simp; ring
    have pos : (0 : ℝ) < 2 * n - 1 - k := by linarith
    have v : exp (lg (1 / 2) (1 / 2) n k) = 2 * n / (2 * n - 1 - k) := by
      unfold lg
      rw [t, exp_neg, exp_log (div_pos pos (by linarith)), inv_div]
    have f : ((2 * n - 1 - k).factorial : ℝ) = (2 * n - 1 - k) * (2 * n - 1 - (k + 1)).factorial := by
      have h : 2 * n - 1 - k = (2 * n - 1 - (k + 1)) + 1 := by omega
      rw [h, Nat.factorial_succ, ← h, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have pos' := pos.ne'
    have d : ((2 * n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [e, exp_add, ih (by omega), v, f, pow_succ]
    field_simp

theorem exp_G2 (n0 : 0 < n) : ∀ h ≤ n - 1,
    exp (G2 n h) = (2 * n - 1).factorial * (n - h).factorial * (n - 1 - h).factorial /
      (4 ^ h * (2 * n - 1 - 2 * h).factorial * n.factorial * (n - 1).factorial) := by
  intro h
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  have fz : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by exact_mod_cast (Nat.factorial_pos m).ne'
  induction h with
  | zero =>
    intro _
    have a := fz (2 * n - 1)
    have b := fz n
    have c := fz (n - 1)
    have e : G2 n 0 = 0 := by simp [G2, Lg]
    rw [e, exp_zero]
    simp only [mul_zero, Nat.sub_zero, pow_zero, one_mul]
    rw [eq_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero a b) c)]
  | succ h ih =>
    intro hh
    have e : G2 n (h + 1) = G2 n h + (lg 0 1 n h - lg (1 / 2) 1 n h) := by
      unfold G2 Lg; rw [sum_range_succ, sum_range_succ]; ring
    have c : (h : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : h + 2 ≤ n)
    have t1 : 1 - (0 + 1 * (h : ℝ)) / n = (n - h) / n := by field_simp; ring
    have t2 : 1 - (1 / 2 + 1 * (h : ℝ)) / n = (2 * n - 1 - 2 * h) / (2 * n) := by field_simp; ring
    have p1 : (0 : ℝ) < n - h := by linarith
    have p2 : (0 : ℝ) < 2 * n - 1 - 2 * h := by linarith
    have v : exp (lg 0 1 n h - lg (1 / 2) 1 n h) = (2 * n - 1 - 2 * h) / (2 * (n - h)) := by
      unfold lg
      rw [t1, t2, exp_sub, exp_neg, exp_neg, exp_log (div_pos p1 nR), exp_log (div_pos p2 (by linarith))]
      field_simp
    have f1 : ((n - h).factorial : ℝ) = (n - h) * (n - (h + 1)).factorial := by
      have q : n - h = (n - (h + 1)) + 1 := by omega
      rw [q, Nat.factorial_succ, ← q, Nat.cast_mul, Nat.cast_sub (by omega)]
    have f2 : ((n - 1 - h).factorial : ℝ) = (n - 1 - h) * (n - 1 - (h + 1)).factorial := by
      have q : n - 1 - h = (n - 1 - (h + 1)) + 1 := by omega
      rw [q, Nat.factorial_succ, ← q, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have f3 : ((2 * n - 1 - 2 * h).factorial : ℝ) =
        (2 * n - 1 - 2 * h) * (2 * n - 2 - 2 * h) * (2 * n - 1 - 2 * (h + 1)).factorial := by
      have q : 2 * n - 1 - 2 * h = (2 * n - 1 - 2 * (h + 1)) + 1 + 1 := by omega
      rw [q, Nat.factorial_succ, Nat.factorial_succ]
      have a : ((2 * n - 1 - 2 * (h + 1) : ℕ) : ℝ) = 2 * n - 3 - 2 * h := by
        have : 2 * n - 1 - 2 * (h + 1) + (2 * h + 3) = 2 * n := by omega
        have : ((2 * n - 1 - 2 * (h + 1) : ℕ) : ℝ) + (2 * h + 3) = 2 * n := by exact_mod_cast this
        linarith
      push_cast [a]
      ring
    have p3 : (0 : ℝ) < n - 1 - h := by linarith
    have p4 : (2 * n - 2 - 2 * h : ℝ) = 2 * (n - 1 - h) := by ring
    rw [e, exp_add, ih (by omega), v, f1, f2, f3, p4, pow_succ]
    have a := fz (2 * n - 1)
    have b := fz n
    have c' := fz (n - 1)
    have d := fz (2 * n - 1 - 2 * (h + 1))
    have p1' := p1.ne'
    have p2' := p2.ne'
    have p3' := p3.ne'
    have p5 : (-1 + (n : ℝ) * 2 - h * 2) ≠ 0 := by
      intro q; apply p2'; linarith
    field_simp
    ring_nf
    have q : ∀ x y : ℝ, x * (-1 + x * 2 - y * 2)⁻¹ * 8 - y * (-1 + x * 2 - y * 2)⁻¹ * 8 - (-1 + x * 2 - y * 2)⁻¹ * 4 =
        ((-1 + x * 2 - y * 2) * (-1 + x * 2 - y * 2)⁻¹) * 4 := fun x y => by ring
    rw [q (n : ℝ) (h : ℝ), mul_inv_cancel₀ p5, one_mul]

/-- The probability of a linear forest, scaled. -/
theorem weight (n0 : 0 < n) {k h e o : ℕ} (kn : k < n) (hk : h ≤ k) (par : k + o = 2 * h) :
    (n : ℝ) ^ k * (2 ^ e * (n - h).factorial * (n - h - 1).factorial * (2 * n - k - 1).factorial /
      (2 * (n - h) - 1).factorial / (n.factorial * (n - 1).factorial)) = 2 ^ (e + o) * exp (G1 n k + G2 n h) := by
  have fz : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by exact_mod_cast (Nat.factorial_pos m).ne'
  rw [exp_add, exp_G1 n0 k (by omega), exp_G2 n0 h (by omega)]
  have e1 : 2 * n - k - 1 = 2 * n - 1 - k := by omega
  have e2 : 2 * (n - h) - 1 = 2 * n - 1 - 2 * h := by omega
  have e3 : n - h - 1 = n - 1 - h := by omega
  have four : (4 : ℝ) ^ h = 2 ^ k * 2 ^ o := by
    rw [← pow_add, par, pow_mul]; norm_num
  rw [e1, e2, e3, four, pow_add, mul_pow]
  have a := fz (2 * n - 1)
  have b := fz n
  have c := fz (n - 1)
  have d := fz (2 * n - 1 - 2 * h)
  have t : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have t' : (2 : ℝ) ^ o ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-! ## The bound of a coefficient -/

theorem cl_le_card (R : Setoid (Fin i)) : cl R ≤ i := by
  have := Fintype.card_le_of_surjective _ (Quotient.mk_surjective (s := R))
  rwa [Fintype.card_fin] at this

/-- The cells of the representative of a pair of kernels. -/
def x0 (R R' : Setoid (Fin i)) (n : ℕ) (h : i ≤ n) : Fin i → Fin n × Fin n := fun e =>
  (Fin.castLE ((cl_le_card R).trans h) (qm R e), Fin.castLE ((cl_le_card R').trans h) (qm R' e))

theorem cum_bound (hi : 1 ≤ i) (R R' : Setoid (Fin i)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : i ≤ n,
    |cum (Mx (x0 R R' n h)) univ| * (n : ℝ) ^ (i + cl (R ⊔ R')) ≤ C * n := by
  set L := Quotient (R ⊔ R') with hL
  set lab : Fin i → L := fun e => Quotient.mk (R ⊔ R') e with hlab
  have surj : Function.Surjective lab := Quotient.mk_surjective
  have cardL : Fintype.card L = cl (R ⊔ R') := by
    unfold cl; exact Fintype.card_congr (Equiv.refl _)
  have Li : Fintype.card L ≤ i := cardL ▸ cl_le_card _
  have L1 : 1 ≤ Fintype.card L := Fintype.card_pos_iff.2 ⟨lab ⟨0, hi⟩⟩
  have big : ∀ N, 2 * i + 4 ≤ N → i ≤ N := fun N h => by omega
  -- the cells, the weights, the statistics
  set X : (N : ℕ) → 2 * i + 4 ≤ N → Finset (Fin i) → Finset (Fin N × Fin N) :=
    fun N h T => T.image (x0 R R' N (big N h)) with hX
  set good : (N : ℕ) → 2 * i + 4 ≤ N → Finset (Fin i) → Prop :=
    fun N h T => Set.InjOn (x0 R R' N (big N h)) T ∧ LinF (X N h T) with hgood
  set ρ : ℕ → Finset (Fin i) → ℝ := fun N T => if h : 2 * i + 4 ≤ N then
    (if good N h T then (2 : ℝ) ^ (evenP (X N h T) + oddP (X N h T)) else 0) else (if T = ∅ then 1 else 0) with hρ
  set v2 : (N : ℕ) → 2 * i + 4 ≤ N → Finset (Fin i) → ℕ := fun N h T => (T.card + oddP (X N h T)) / 2 with hv2
  set w1 : Finset (Fin i) → L → ℕ := fun T l => (T.filter fun e => lab e = l).card with hw1
  set w2 : (N : ℕ) → 2 * i + 4 ≤ N → Finset (Fin i) → L → ℕ :=
    fun N h T l => v2 N h (T.filter fun e => lab e = l) with hw2
  set ψ : (N : ℕ) → 2 * i + 4 ≤ N → Finset L → Finset (Fin i) → ℝ :=
    fun N h U T => D U (w1 T) (G1 N) 0 + D U (w2 N h T) (G2 N) 0 with hψ
  set φ : ℕ → Finset L → Finset (Fin i) → ℝ :=
    fun N U T => if h : 2 * i + 4 ≤ N then exp (ψ N h U T) - 1 else 0 with hφ
  have eo : ∀ N h, oddP (X N h ∅) = 0 ∧ evenP (X N h ∅) = 0 := by
    intro N h
    have := paths_le (S := X N h ∅)
    have e : X N h ∅ = ∅ := image_empty _
    rw [e, card_empty] at this
    rw [e]; omega
  have apart : ∀ N (h : 2 * i + 4 ≤ N) (A B : Finset (Fin i)), Disjoint (A.image lab) (B.image lab) →
      Apart2 (X N h A) (X N h B) := by
    intro N h A B dis a ha b hb
    obtain ⟨e, he, rfl⟩ := mem_image.1 ha
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hb
    have ne : lab e ≠ lab f := fun q =>
      disjoint_left.1 dis (mem_image_of_mem lab he) (q ▸ mem_image_of_mem lab hf)
    refine ⟨fun q => ne ?_, fun q => ne ?_⟩
    · have : qm R e = qm R f := Fin.castLE_injective ((cl_le_card R).trans (big N h)) q
      exact Quotient.sound ((le_sup_left : R ≤ R ⊔ R') (qm_eq.1 this))
    · have : qm R' e = qm R' f := Fin.castLE_injective ((cl_le_card R').trans (big N h)) q
      exact Quotient.sound ((le_sup_right : R' ≤ R ⊔ R') (qm_eq.1 this))
  have injU : ∀ N (h : 2 * i + 4 ≤ N) (A B : Finset (Fin i)), Disjoint (A.image lab) (B.image lab) →
      (Set.InjOn (x0 R R' N (big N h)) (A ∪ B : Finset (Fin i)) ↔
        Set.InjOn (x0 R R' N (big N h)) A ∧ Set.InjOn (x0 R R' N (big N h)) B) := by
    intro N h A B dis
    have ap := apart N h A B dis
    constructor
    · exact fun q => ⟨q.mono (by simp), q.mono (by simp)⟩
    · rintro ⟨a, b⟩ e he f hf q
      rcases mem_union.1 (mem_coe.1 he) with he | he <;> rcases mem_union.1 (mem_coe.1 hf) with hf | hf
      · exact a he hf q
      · exact absurd (congrArg Prod.fst q) (ap _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hf)).1
      · exact absurd (congrArg Prod.fst q).symm (ap _ (mem_image_of_mem _ hf) _ (mem_image_of_mem _ he)).1
      · exact b he hf q
  have ρ0 : ∀ N, ρ N ∅ = 1 := by
    intro N
    simp only [hρ]
    split_ifs with h g
    · rw [(eo N h).1, (eo N h).2, pow_zero]
    · refine absurd ?_ g
      refine ⟨by simp, ?_⟩
      have e : X N h ∅ = ∅ := image_empty _
      rw [e]
      refine ⟨fun c => by simp, fun s => by simp, fun v w hw => ?_⟩
      cases w with
      | nil => exact absurd hw SimpleGraph.Walk.not_isCycle_nil
      | cons q _ =>
        rename_i b _
        rcases v with v | v <;> rcases b with b | b
        · exact gS_ll q
        · exact notMem_empty _ (gS_lr.1 q)
        · exact notMem_empty _ (gS_lr.1 q.symm)
        · exact gS_rr q
    · rfl
  have mult : ∀ N (A B : Finset (Fin i)), Disjoint (A.image lab) (B.image lab) → ρ N (A ∪ B) = ρ N A * ρ N B := by
    intro N A B dis
    simp only [hρ]
    by_cases h : 2 * i + 4 ≤ N
    swap
    · simp only [dif_neg h, union_eq_empty]
      rw [ite_and]; split_ifs <;> simp
    simp only [dif_pos h]
    have ap := apart N h A B dis
    have u : X N h (A ∪ B) = X N h A ∪ X N h B := image_union _ _
    have g : good N h (A ∪ B) ↔ good N h A ∧ good N h B := by
      simp only [hgood]
      rw [u, linF_union ap, injU N h A B dis]
      tauto
    by_cases gA : good N h A <;> by_cases gB : good N h B
    · rw [if_pos (g.2 ⟨gA, gB⟩), if_pos gA, if_pos gB, u, oddP_union ap, evenP_union ap, ← pow_add]
      congr 1; omega
    · rw [if_neg fun q => gB (g.1 q).2, if_neg gB, mul_zero]
    · rw [if_neg fun q => gA (g.1 q).1, if_neg gA, zero_mul]
    · rw [if_neg fun q => gA (g.1 q).1, if_neg gA, zero_mul]
  have ρB : ∀ N T, |ρ N T| ≤ 2 ^ i := by
    intro N T
    have one : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    simp only [hρ]
    split_ifs with h g h'
    · rw [abs_of_nonneg (by positivity)]
      refine pow_le_pow_right₀ (by norm_num) (paths_le.trans ?_)
      exact card_image_le.trans ((card_le_univ T).trans (Fintype.card_fin i).le)
    · rw [abs_zero]; positivity
    · rwa [abs_one]
    · rw [abs_zero]; positivity
  have loc : ∀ N U T, φ N U T = φ N U (T.filter fun e => lab e ∈ U) := by
    intro N U T
    simp only [hφ]
    by_cases h : 2 * i + 4 ≤ N
    swap
    · rw [dif_neg h, dif_neg h]
    rw [dif_pos h, dif_pos h]
    have f : ∀ l ∈ U, (T.filter fun e => lab e ∈ U).filter (fun e => lab e = l) = T.filter fun e => lab e = l := by
      intro l hl
      rw [filter_filter]
      exact filter_congr fun e _ => ⟨fun q => q.2, fun q => ⟨q ▸ hl, q⟩⟩
    have a : D U (w1 T) (G1 N) 0 = D U (w1 (T.filter fun e => lab e ∈ U)) (G1 N) 0 :=
      D_congr (fun l hl => by simp only [hw1]; rw [f l hl]) _ _
    have b : D U (w2 N h T) (G2 N) 0 = D U (w2 N h (T.filter fun e => lab e ∈ U)) (G2 N) 0 :=
      D_congr (fun l hl => by simp only [hw2]; rw [f l hl]) _ _
    simp only [hψ]
    rw [a, b]
  have zero : ∀ N U T, (∃ l ∈ U, ∀ e ∈ T, lab e ≠ l) → φ N U T = 0 := by
    intro N U T ⟨l, hl, q⟩
    simp only [hφ]
    split_ifs with h
    swap
    · rfl
    have e : (T.filter fun e => lab e = l) = ∅ := filter_false_of_mem q
    have a : w1 T l = 0 := by simp only [hw1]; rw [e, card_empty]
    have b : w2 N h T l = 0 := by
      simp only [hw2, hv2]; rw [e, card_empty, (eo N h).1]
    simp only [hψ]
    rw [D_zero hl a, D_zero hl b, add_zero, exp_zero, sub_self]
  have empty : ∀ N T, φ N ∅ T = 0 := by
    intro N T
    simp only [hφ]
    split_ifs with h
    swap
    · rfl
    simp only [hψ, D_empty]
    have a : G1 N 0 = 0 := by simp [G1, Lg]
    have b : G2 N 0 = 0 := by simp [G2, Lg]
    rw [a, b, add_zero, exp_zero, sub_self]
  have oddle : ∀ N h (T : Finset (Fin i)), v2 N h T ≤ i := by
    intro N h T
    have a := paths_le (S := X N h T)
    have b : (X N h T).card ≤ T.card := card_image_le
    have c : T.card ≤ i := (card_le_univ T).trans (Fintype.card_fin i).le
    simp only [hv2]; omega
  have bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ U T, U.Nonempty → |φ N U T| ≤ C * ((N : ℝ)⁻¹) ^ max 1 (U.card - 1) := by
    obtain ⟨C1, c1, h1⟩ := Lg_bound (ι := L) (1 / 2) (1 / 2) i i
    obtain ⟨C2, c2, h2⟩ := Lg_bound (ι := L) 0 1 i i
    obtain ⟨C3, c3, h3⟩ := Lg_bound (ι := L) (1 / 2) 1 i i
    refine ⟨2 * (C1 + C2 + C3), by positivity, ?_⟩
    have small : ∀ᶠ N : ℕ in atTop, (C1 + C2 + C3) * (N : ℝ)⁻¹ ≤ 1 ∧ 1 ≤ N := by
      have t : Tendsto (fun N : ℕ => (C1 + C2 + C3) * (N : ℝ)⁻¹) atTop (nhds ((C1 + C2 + C3) * 0)) :=
        tendsto_inv_atTop_nhds_zero_nat.const_mul _
      rw [mul_zero] at t
      exact (t.eventually_le_const one_pos).and (eventually_ge_atTop 1)
    filter_upwards [h1, h2, h3, small] with N a1 a2 a3 s U T ne
    have N1 : (1 : ℝ) ≤ N := by exact_mod_cast s.2
    have i0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    have i1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ N1
    simp only [hφ]
    split_ifs with h
    swap
    · rw [abs_zero]; positivity
    have Ui : U.card ≤ i := (card_le_univ U).trans Li
    have le1 : ∀ l, w1 T l ≤ i := fun l => (card_le_univ _).trans (Fintype.card_fin i).le
    have le2 : ∀ l, w2 N h T l ≤ i := fun l => oddle N h _
    set r := max 1 (U.card - 1) with hr
    have x1 := a1 U (w1 T) ne Ui le1
    have x2 := a2 U (w2 N h T) ne Ui le2
    have x3 := a3 U (w2 N h T) ne Ui le2
    have sub : D U (w2 N h T) (G2 N) 0 = D U (w2 N h T) (Lg 0 1 N) 0 - D U (w2 N h T) (Lg (1 / 2) 1 N) 0 := by
      unfold Diff.D G2
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun V _ => mul_sub _ _ _
    have small_ : |ψ N h U T| ≤ (C1 + C2 + C3) * ((N : ℝ)⁻¹) ^ r := by
      simp only [hψ]
      rw [sub]
      refine (abs_add_le _ _).trans ?_
      have y := abs_sub (D U (w2 N h T) (Lg 0 1 N) 0) (D U (w2 N h T) (Lg (1 / 2) 1 N) 0)
      unfold G1
      linarith
    have le_one : |ψ N h U T| ≤ 1 := by
      refine small_.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) s.1)
      calc ((N : ℝ)⁻¹) ^ r ≤ ((N : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one i0 i1 (le_max_left _ _)
        _ = _ := pow_one _
    refine (abs_exp_sub_one_le le_one).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left small_ (by norm_num)
  obtain ⟨C, C0, hC⟩ := Cluster.cum_le (α := Fin i) (L := L) lab surj ⟨0, hi⟩ ρ ρ0 mult (2 ^ i)
    (one_le_pow₀ (by norm_num)) ρB φ loc zero empty bound
  refine ⟨C, C0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (2 * i + 4)] with N hN h hiN
  have n0 : 0 < N := by omega
  have nR : (0 : ℝ) < N := by exact_mod_cast n0
  have n2 : 2 ≤ N := by omega
  set m : SF (Fin i) := fun T => ρ N T * ∏ U : Finset L, (1 + φ N U T) with hm
  -- the moments are the weights
  have val : Mx (x0 R R' N hiN) = SF.scale ((N : ℝ)⁻¹) m := by
    refine SF.ext fun S => ?_
    have Si : S.card ≤ i := (card_le_univ S).trans (Fintype.card_fin i).le
    have XS : X N h S = S.image (x0 R R' N hiN) := rfl
    have XSc : (X N h S).card ≤ S.card := card_image_le
    change Mx (x0 R R' N hiN) S = ((N : ℝ)⁻¹) ^ S.card * (ρ N S * ∏ U : Finset L, (1 + φ N U S))
    have ρv : ρ N S = if good N h S then (2 : ℝ) ^ (evenP (X N h S) + oddP (X N h S)) else 0 := by
      simp only [hρ, dif_pos h]
    by_cases g : good N h S
    swap
    · rw [ρv, if_neg g, zero_mul, mul_zero]
      unfold Mx
      split_ifs with inj
      swap
      · rfl
      have nl : ¬LinF (X N h S) := fun q => g ⟨inj, q⟩
      have z : cnt (S.image (x0 R R' N hiN)) = 0 := by
        by_contra q
        exact nl (XS ▸ linF_of_cnt n2 (lt_of_le_of_lt (card_image_le.trans Si) (by omega)) q)
      rw [z, Nat.cast_zero, zero_div]
    have inj := g.1
    have lf := g.2
    have card : (X N h S).card = S.card := card_image_of_injOn inj
    set k := S.card with hk
    set o := oddP (X N h S) with ho
    set e := evenP (X N h S) with he
    have eok : e + o ≤ k := card ▸ paths_le
    have par : 2 * v2 N h S = k + o := by
      have := even_paths lf
      rw [card] at this
      simp only [hv2, ← hk, ← ho]
      exact this
    -- the statistics are additive
    have sumk : ∑ l : L, w1 S l = k := by
      simp only [hw1]
      exact (card_eq_sum_card_fiberwise fun e _ => mem_coe.2 (mem_univ (lab e))).symm
    have addo : ∀ W : Finset L, oddP (X N h (S.filter fun e => lab e ∈ W)) =
        ∑ l ∈ W, oddP (X N h (S.filter fun e => lab e = l)) := by
      intro W
      induction W using Finset.induction with
      | empty =>
        have : (S.filter fun e => lab e ∈ (∅ : Finset L)) = ∅ := filter_false_of_mem fun _ _ q => notMem_empty _ q
        rw [this, (eo N h).1, sum_empty]
      | insert l W hl ih =>
        have dis : Disjoint ((S.filter fun e => lab e = l).image lab) ((S.filter fun e => lab e ∈ W).image lab) := by
          refine disjoint_left.2 fun x a b => ?_
          obtain ⟨u, hu, rfl⟩ := mem_image.1 a
          obtain ⟨t, ht, q⟩ := mem_image.1 b
          refine hl ?_
          rw [← (mem_filter.1 hu).2, ← q]
          exact (mem_filter.1 ht).2
        have u : (S.filter fun e => lab e ∈ insert l W) =
            (S.filter fun e => lab e = l) ∪ S.filter fun e => lab e ∈ W := by
          rw [← filter_or]
          exact filter_congr fun e _ => mem_insert
        have u' : X N h ((S.filter fun e => lab e = l) ∪ S.filter fun e => lab e ∈ W) =
            X N h (S.filter fun e => lab e = l) ∪ X N h (S.filter fun e => lab e ∈ W) := image_union _ _
        rw [u, u', oddP_union (apart N h _ _ dis), ih, sum_insert hl]
    have sumh : ∑ l : L, w2 N h S l = v2 N h S := by
      have each : ∀ l, 2 * w2 N h S l = w1 S l + oddP (X N h (S.filter fun e => lab e = l)) := by
        intro l
        have sub : (S.filter fun e => lab e = l) ⊆ S := filter_subset _ _
        have c : (X N h (S.filter fun e => lab e = l)).card = (S.filter fun e => lab e = l).card :=
          card_image_of_injOn (inj.mono (by exact_mod_cast sub))
        have := even_paths (linF_sub (image_subset_image sub) lf : LinF (X N h (S.filter fun e => lab e = l)))
        rw [c] at this
        exact this
      have all : (S.filter fun e => lab e ∈ (univ : Finset L)) = S := filter_true_of_mem fun _ _ => mem_univ _
      have a := addo univ
      rw [all, ← ho] at a
      have b : 2 * ∑ l : L, w2 N h S l = k + o := by
        rw [mul_sum, sum_congr rfl fun l _ => each l, sum_add_distrib, sumk, ← a]
      omega
    have prodv : ∏ U : Finset L, (1 + φ N U S) = exp (G1 N k + G2 N (v2 N h S)) := by
      have f : ∀ U : Finset L, 1 + φ N U S = exp (ψ N h U S) := fun U => by
        simp only [hφ, dif_pos h]; ring
      rw [prod_congr rfl fun U _ => f U, ← exp_sum]
      congr 1
      simp only [hψ]
      rw [sum_add_distrib, ← powerset_univ, sum_D, sum_D, zero_add, zero_add, sumk, sumh]
    have vk : v2 N h S ≤ k := by omega
    have kN : k < N := by omega
    have fc := forestCount N n2 (X N h S) lf (N - v2 N h S) (by rw [card, ← ho]; omega)
    have cntv := fc.1 (by omega)
    rw [← he, card] at cntv
    have total : ((hp N).card : ℝ) = N.factorial * (N - 1).factorial := by
      exact_mod_cast HamBip.Zero.hamCount N (by omega)
    have w := weight (e := e) n0 kN vk (o := o) par.symm
    have Mv : Mx (x0 R R' N hiN) S = (cnt (X N h S) : ℝ) / (hp N).card := if_pos inj
    have cv : (cnt (X N h S) : ℝ) = 2 ^ e * (N - v2 N h S).factorial * (N - v2 N h S - 1).factorial *
        (2 * N - k - 1).factorial / (2 * (N - v2 N h S) - 1).factorial := cntv
    rw [Mv, cv, total, ρv, if_pos g, prodv, ← w, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ nR.ne', one_pow, one_mul]
  have m0 : m ∅ = 1 := by
    simp only [hm, ρ0, one_mul]
    refine prod_eq_one fun U _ => ?_
    rcases U.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · rw [empty, add_zero]
    · rw [zero N U ∅ ⟨l, hl, fun a ha => absurd ha (notMem_empty _)⟩, add_zero]
  have ne : (univ : Finset (Fin i)).Nonempty := ⟨⟨0, hi⟩, mem_univ _⟩
  rw [val, cum_scale m0 _ ne, card_univ, Fintype.card_fin, abs_mul, abs_of_nonneg (by positivity), ← cardL]
  have main := mul_le_mul_of_nonneg_left hN (show (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ i by positivity)
  refine (mul_le_mul_of_nonneg_right main (by positivity)).trans (le_of_eq ?_)
  obtain ⟨t, ht⟩ : ∃ t, Fintype.card L = t + 1 := ⟨Fintype.card L - 1, by omega⟩
  rw [ht, Nat.add_sub_cancel, inv_pow, inv_pow, pow_add, pow_succ]
  field_simp

/-! ## The theorem -/

theorem taylorFormH : TaylorFormH := by
  intro i hi
  set c : Setoid (Fin i) → Setoid (Fin i) → ℕ → ℝ := fun R R' n =>
    if h : i ≤ n then (i.factorial : ℝ)⁻¹ * cum (Mx (x0 R R' n h)) univ else 0 with hc
  refine ⟨c, fun R R' => ?_, ?_⟩
  · obtain ⟨C, C0, hC⟩ := cum_bound hi R R'
    refine ⟨C, C0, ?_⟩
    filter_upwards [hC, eventually_ge_atTop i] with n h1 h2
    simp only [hc, dif_pos h2]
    rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    refine le_trans (mul_le_of_le_one_left (by positivity) ?_) (h1 h2)
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt i.factorial_pos)
  · filter_upwards [eventually_ge_atTop (max i 2)] with n hn j _ _ G _
    have hin : i ≤ n := le_trans (le_max_left _ _) hn
    have n2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    set p := pdens n j with hp'
    have z : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [taylor_gen z (WH G p) (fun e => Ymat G p e.1 e.2) Mx (Mx_empty n2) Mx_loc (moment n2 G p z) hi]
    have h1 : ∑ x : Fin i → Fin n × Fin n, (∏ e, Ymat G p (x e).1 (x e).2) * cum (Mx x) univ =
        ∑ a : Fin i → Fin n, ∑ b : Fin i → Fin n,
          (∏ e, Ymat G p (a e) (b e)) * cum (Mx fun e => (a e, b e)) univ := by
      rw [← sum_product', univ_product_univ]
      exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin i) (fun _ => Fin n) fun _ => Fin n) _ _ fun x => rfl
    have h2 : ∀ a : Fin i → Fin n, ∑ b : Fin i → Fin n, (∏ e, Ymat G p (a e) (b e)) * cum (Mx fun e => (a e, b e)) univ =
        ∑ R' : Setoid (Fin i), ∑ ψ : Fin (cl R') ↪ Fin n,
          (∏ e, Ymat G p (a e) (ψ (qm R' e))) * cum (Mx fun e => (a e, ψ (qm R' e))) univ := fun a =>
      sum_maps_eq (fun b : Fin i → Fin n => (∏ e, Ymat G p (a e) (b e)) * cum (Mx fun e => (a e, b e)) univ)
    rw [h1, sum_congr rfl fun a _ => h2 a, sum_maps_eq, sum_div]
    refine sum_congr rfl fun R _ => ?_
    simp only [Function.comp_apply]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun R' _ => ?_
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun φ _ => ?_
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun ψ _ => ?_
    -- the cumulant depends on the kernels only
    obtain ⟨α, hα⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE ((cl_le_card R).trans hin)) φ
      (Fin.castLE_injective _) φ.injective
    obtain ⟨β, hβ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE ((cl_le_card R').trans hin)) ψ
      (Fin.castLE_injective _) ψ.injective
    have e : (fun e => (φ (qm R e), ψ (qm R' e))) = fun e => Prod.map α β (x0 R R' n hin e) := by
      funext t
      exact Prod.ext (hα (qm R t)).symm (hβ (qm R' t)).symm
    rw [e, Mx_relabel]
    have v : c R R' n = (i.factorial : ℝ)⁻¹ * cum (Mx (x0 R R' n hin)) univ := dif_pos hin
    have back : ∀ t, Ymat G p (φ (qm R t)) (ψ (qm R' t)) =
        Ymat G p (Prod.map α β (x0 R R' n hin t)).1 (Prod.map α β (x0 R R' n hin t)).2 := fun t => by
      have := congrFun e t
      rw [← this]
    rw [v, prod_congr rfl fun t _ => back t]
    ring

end

end HamBip.Tay
