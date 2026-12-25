module

public import Marginals.Full.Common
public import Marginals.Averaging

@[expose] public section

/-!
# Separation; order of the symbols
-/

namespace Marginals.Full
open Finset

/-! ## Duality -/

/-- Marginals of a law on Latin squares. -/
def marg {n : ℕ} (p : LatinSquare n → ℝ) (i j k : Fin n) : ℝ := ∑ L, p L * if L.1 i j = k then 1 else 0

theorem marg_tristochastic {n : ℕ} {p : LatinSquare n → ℝ} (h1 : ∑ L, p L = 1) : Tristochastic (marg p) where
  symbol i j := by
    unfold marg
    rw [sum_comm]
    simp [← mul_sum, h1]
  column i k := by
    unfold marg
    rw [sum_comm]
    refine (sum_congr rfl fun L _ => ?_).trans h1
    refine Eq.trans ?_ (mul_one (p L))
    rw [← mul_sum, (L.2.1 i).sum_comp (fun u => if u = k then (1 : ℝ) else 0)]
    simp
  row j k := by
    unfold marg
    rw [sum_comm]
    refine (sum_congr rfl fun L _ => ?_).trans h1
    refine Eq.trans ?_ (mul_one (p L))
    rw [← mul_sum, (L.2.2 j).sum_comp (fun u => if u = k then (1 : ℝ) else 0)]
    simp

/-- A linear form on the marginals. -/
theorem form_marg {n : ℕ} (p : LatinSquare n → ℝ) (l : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, l i j k * marg p i j k = ∑ L, p L * ∑ i, ∑ j, l i j (L.1 i j) := by
  have e : ∀ L : LatinSquare n, p L * ∑ i, ∑ j, l i j (L.1 i j) =
      ∑ i, ∑ j, ∑ k, l i j k * (p L * if L.1 i j = k then 1 else 0) := by
    intro L
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  simp_rw [e, marg, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]

/-- First separation: a point which every linear form reaches up to a third of its size is, up to a third, the array
of marginals of a law. -/
theorem exists_near {n : ℕ} (Y : Fin n → Fin n → Fin n → ℝ) (hY : ∀ i j k, 0 ≤ Y i j k)
    (h : ∀ l : Fin n → Fin n → Fin n → ℝ, ∃ L : LatinSquare n,
      ∑ i, ∑ j, ∑ k, l i j k * Y i j k - 1 / 3 * ∑ i, ∑ j, ∑ k, |l i j k| * Y i j k ≤ ∑ i, ∑ j, l i j (L.1 i j)) :
    ∃ p : LatinSquare n → ℝ, (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧ ∀ i j k, |marg p i j k - Y i j k| ≤ 1 / 3 * Y i j k := by
  classical
  -- the box around `Y` is the convex hull of its vertices, indexed by signs
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  obtain ⟨q, hq0, hq1, hq⟩ := exists_weights (ι := LatinSquare n × (Fin n × Fin n × Fin n → Bool))
    (E := Fin n × Fin n × Fin n)
    (fun z e => (if z.1.1 e.1 e.2.1 = e.2.2 then 1 else 0) + sg (z.2 e) * (1 / 3 * Y e.1 e.2.1 e.2.2))
    (fun e => Y e.1 e.2.1 e.2.2) (by
      intro l
      obtain ⟨L, hL⟩ := h fun i j k => l (i, j, k)
      refine ⟨(L, fun e => decide (0 ≤ l e)), ?_⟩
      have e1 : ∀ e : Fin n × Fin n × Fin n, l e * ((if L.1 e.1 e.2.1 = e.2.2 then 1 else 0) +
          sg (decide (0 ≤ l e)) * (1 / 3 * Y e.1 e.2.1 e.2.2)) =
          l e * (if L.1 e.1 e.2.1 = e.2.2 then 1 else 0) + 1 / 3 * (|l e| * Y e.1 e.2.1 e.2.2) := by
        intro e
        have : l e * sg (decide (0 ≤ l e)) = |l e| := by
          by_cases h0 : 0 ≤ l e
          · simp [sg, h0, abs_of_nonneg h0]
          · simp [sg, h0, abs_of_neg (not_le.1 h0)]
        rw [mul_add, ← mul_assoc, this]; ring
      simp only [e1, sum_add_distrib, ← mul_sum]
      simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      linarith)
  refine ⟨fun L => ∑ η, q (L, η), fun L => sum_nonneg fun η _ => hq0 _, ?_, fun i j k => ?_⟩
  · rw [← hq1, Fintype.sum_prod_type]
  · have h1 := hq (i, j, k)
    simp only [mul_add, sum_add_distrib] at h1
    have h2 : marg (fun L => ∑ η, q (L, η)) i j k = ∑ z, q z * if z.1.1 i j = k then 1 else 0 := by
      simp only [marg, sum_mul, Fintype.sum_prod_type]
    have h3 : |∑ z, q z * (sg (z.2 (i, j, k)) * (1 / 3 * Y i j k))| ≤ 1 / 3 * Y i j k := by
      calc _ ≤ ∑ z, |q z * (sg (z.2 (i, j, k)) * (1 / 3 * Y i j k))| := abs_sum_le_sum_abs _ _
        _ = ∑ z, q z * (1 / 3 * Y i j k) := by
            refine sum_congr rfl fun z _ => ?_
            have h4 : |sg (z.2 (i, j, k))| = 1 := by simp only [sg]; split_ifs <;> simp
            rw [abs_mul, abs_mul, h4, one_mul, abs_of_nonneg (hq0 z),
              abs_of_nonneg (mul_nonneg (by norm_num) (hY i j k))]
        _ = _ := by rw [← sum_mul, hq1, one_mul]
    rw [h2, ← abs_neg]
    convert h3 using 2
    linarith

theorem duality : Duality := by
  intro n w hw hwT happ
  classical
  -- line sums `0`, entries at most `w / 2`: a symmetric compact set
  let S : Set (Fin n × Fin n × Fin n → ℝ) := {F | (∀ i j, ∑ k, F (i, j, k) = 0) ∧ (∀ i k, ∑ j, F (i, j, k) = 0) ∧
    (∀ j k, ∑ i, F (i, j, k) = 0)}
  let W : Fin n × Fin n × Fin n → ℝ := fun e => w e.1 e.2.1 e.2.2 / 2
  have hSc : IsClosed S := by
    have c : ∀ T : Fin n → Fin n → Fin n → Fin n × Fin n × Fin n,
        IsClosed {F : Fin n × Fin n × Fin n → ℝ | ∀ a b, ∑ k, F (T a b k) = 0} := by
      intro T
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) continuous_const
    exact (c fun i j k => (i, j, k)).inter ((c fun i k j => (i, j, k)).inter (c fun j k i => (i, j, k)))
  have hK : IsCompact (Set.Icc (-W) W ∩ S) := isCompact_Icc.inter_right hSc
  have hW0 : ∀ e, 0 ≤ W e := fun e => by have := hw e.1 e.2.1 e.2.2; simp only [W]; linarith
  have hne : (Set.Icc (-W) W ∩ S).Nonempty := by
    refine ⟨0, ⟨fun e => ?_, fun e => hW0 e⟩, by simp [S]⟩
    have := hW0 e
    simp only [Pi.neg_apply, Pi.zero_apply]; linarith
  have key : ∀ l : Fin n × Fin n × Fin n → ℝ, ∃ L : LatinSquare n,
      ∑ e, l e * w e.1 e.2.1 e.2.2 ≤ ∑ e, l e * if L.1 e.1 e.2.1 = e.2.2 then 1 else 0 := by
    intro l
    obtain ⟨F, ⟨⟨hF1, hF2⟩, hF3, hF4, hF5⟩, hmax⟩ := hK.exists_isMaxOn hne
      (f := fun F => ∑ e, l e * F e) (by fun_prop)
    let Y : Fin n → Fin n → Fin n → ℝ := fun i j k => w i j k + F (i, j, k)
    have hYw : ∀ i j k, w i j k / 2 ≤ Y i j k ∧ Y i j k ≤ 3 / 2 * w i j k := by
      intro i j k
      have h1 := hF1 (i, j, k)
      have h2 := hF2 (i, j, k)
      simp only [W, Pi.neg_apply] at h1 h2
      constructor <;> simp only [Y] <;> linarith
    have hYT : Tristochastic Y := by
      constructor
      · intro i j; simp only [Y, sum_add_distrib, hF3, hwT.symbol, add_zero]
      · intro i k; simp only [Y, sum_add_distrib, hF4, hwT.column, add_zero]
      · intro j k; simp only [Y, sum_add_distrib, hF5, hwT.row, add_zero]
    obtain ⟨p, hp0, hp1, hp⟩ := exists_near Y
      (fun i j k => by have := (hYw i j k).1; have := hw i j k; linarith) (happ Y hYT hYw)
    have hpT := marg_tristochastic hp1
    -- `Y - marg p` is another point of the compact set
    have hG : (fun e : Fin n × Fin n × Fin n => Y e.1 e.2.1 e.2.2 - marg p e.1 e.2.1 e.2.2) ∈ Set.Icc (-W) W ∩ S := by
      refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun i j => ?_, fun i k => ?_, fun j k => ?_⟩
      · have h1 := abs_le.1 (hp e.1 e.2.1 e.2.2)
        have h2 := (hYw e.1 e.2.1 e.2.2).2
        simp only [W, Pi.neg_apply]; linarith [h1.2]
      · have h1 := abs_le.1 (hp e.1 e.2.1 e.2.2)
        have h2 := (hYw e.1 e.2.1 e.2.2).2
        simp only [W]; linarith [h1.1]
      · simp only [sum_sub_distrib, hYT.symbol, hpT.symbol, sub_self]
      · simp only [sum_sub_distrib, hYT.column, hpT.column, sub_self]
      · simp only [sum_sub_distrib, hYT.row, hpT.row, sub_self]
    have h1 : ∑ e, l e * (Y e.1 e.2.1 e.2.2 - marg p e.1 e.2.1 e.2.2) ≤ ∑ e, l e * F e := hmax hG
    have h2 : ∑ e : Fin n × Fin n × Fin n, l e * w e.1 e.2.1 e.2.2 ≤ ∑ e, l e * marg p e.1 e.2.1 e.2.2 := by
      simp only [Y, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at h1
      linarith
    have h3 : ∑ e, l e * marg p e.1 e.2.1 e.2.2 = ∑ L, p L * ∑ i, ∑ j, l (i, j, L.1 i j) := by
      rw [← form_marg p fun i j k => l (i, j, k)]
      simp only [Fintype.sum_prod_type]
    rw [h3] at h2
    obtain ⟨L, -, hL⟩ := exists_of_weighted hp0 hp1 h2
    refine ⟨L, hL.trans (le_of_eq ?_)⟩
    simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  obtain ⟨p, hp0, hp1, hp⟩ := exists_weights (ι := LatinSquare n) _ _ key
  refine ⟨p, hp0, hp1, fun i j k => ?_⟩
  rw [← hp (i, j, k), sum_filter]
  exact sum_congr rfl fun L _ => by simp

/-! ## Order of the symbols -/

theorem sum_Ico_eq_Ici {n m : ℕ} (hm : m < n) (g : ℕ → ℝ) :
    ∑ j ∈ Ico m n, g j = ∑ j ∈ Finset.Ici (⟨m, hm⟩ : Fin n), g j := by
  refine (sum_bij (fun (j : Fin n) _ => (j : ℕ)) (fun j hj => ?_) (fun i _ j _ h => Fin.ext h) (fun j hj => ?_)
    fun _ _ => rfl).symm
  · have : m ≤ j := Fin.le_def.1 (mem_Ici.1 hj)
    exact mem_Ico.2 ⟨this, j.2⟩
  · obtain ⟨h1, h2⟩ := mem_Ico.1 hj
    exact ⟨⟨j, h2⟩, mem_Ici.2 (Fin.le_def.2 h1), rfl⟩

/-- One cell: mean, over the orders of the symbols, of the cost of the last `n - m` symbols. -/
theorem cell_order {n m : ℕ} (hm : m < n) {a : ℝ} (ha : 0 < a) {α y : Fin n → ℝ} (hα : ∀ c, 0 ≤ α c)
    (hy : ∀ c, a / n ≤ y c) (h1 : ∑ c, y c = 1) :
    ∑ ρ : Equiv.Perm (Fin n), (∑ j ∈ Finset.Ici (⟨m, hm⟩ : Fin n), α (ρ j) * y (ρ j) +
        (∑ j ∈ Finset.Ici (⟨m, hm⟩ : Fin n), α (ρ j)) * (∑ j ∈ Finset.Ici (⟨m, hm⟩ : Fin n), y (ρ j)) / ((n : ℝ) - m)) ≤
      Fintype.card (Equiv.Perm (Fin n)) * ((((n : ℝ) - m) / n * (1 + 1 / a) + 1 / n) * ∑ c, α c * y c) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set S := Finset.Ici (⟨m, hm⟩ : Fin n) with hS
  have hcard : (S.card : ℝ) = (n : ℝ) - m := by
    rw [hS, Fin.card_Ici, Nat.cast_sub hm.le]
  have hy0 : ∀ c, 0 ≤ y c := fun c => (by positivity : 0 ≤ a / n).trans (hy c)
  set M := ∑ c, α c * y c with hM
  have hM0 : 0 ≤ M := sum_nonneg fun c _ => mul_nonneg (hα c) (hy0 c)
  set C : ℝ := ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) with hC
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hαM : ∑ c, α c ≤ n / a * M := by
    rw [hM, mul_sum]
    refine sum_le_sum fun c _ => ?_
    have h2 : 1 ≤ n / a * y c := by
      calc (1 : ℝ) = n / a * (a / n) := by field_simp
        _ ≤ _ := by have := hy c; gcongr
    calc α c = α c * 1 := (mul_one _).symm
      _ ≤ α c * (n / a * y c) := mul_le_mul_of_nonneg_left h2 (hα c)
      _ = _ := by ring
  -- the same symbol twice
  have hD : ∀ i : Fin n, ∑ ρ : Equiv.Perm (Fin n), α (ρ i) * y (ρ i) = C * M / n := by
    intro i
    have h := sum_equiv_one (J := Fin n) i fun c => α c * y c
    rw [Fintype.card_fin] at h
    rw [eq_div_iff hn.ne', ← h]; ring
  -- two different symbols
  have hB : ∀ i j : Fin n, i ≠ j → ∑ ρ : Equiv.Perm (Fin n), α (ρ i) * y (ρ j) ≤ C * M / (((n : ℝ) - 1) * a) := by
    intro i j hij
    have h := sum_equiv_two (J := Fin n) hij (fun c c' => if c = c' then 0 else α c * y c') (fun c => if_pos rfl)
    rw [Fintype.card_fin] at h
    have h2 : 1 < n := by
      by_contra hc
      exact hij (Fin.ext (by have := i.2; have := j.2; omega))
    have h2' : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := by exact_mod_cast h2
      linarith
    have h3 : ∀ ρ : Equiv.Perm (Fin n), (if ρ i = ρ j then 0 else α (ρ i) * y (ρ j)) = α (ρ i) * y (ρ j) := fun ρ =>
      if_neg fun e => hij (ρ.injective e)
    simp only [h3] at h
    have h4 : ∑ c, ∑ c', (if c = c' then 0 else α c * y c') ≤ n / a * M := by
      refine le_trans (sum_le_sum fun c _ => ?_) hαM
      calc ∑ c', (if c = c' then 0 else α c * y c') ≤ ∑ c', α c * y c' := by
            refine sum_le_sum fun c' _ => ?_
            split_ifs
            · exact mul_nonneg (hα c) (hy0 c')
            · exact le_rfl
        _ = α c := by rw [← mul_sum, h1, mul_one]
    rw [le_div_iff₀ (by positivity)]
    have h5 : (n : ℝ) * ((∑ ρ : Equiv.Perm (Fin n), α (ρ i) * y (ρ j)) * (((n : ℝ) - 1) * a)) ≤ n * (C * M) := by
      calc _ = a * (n * ((n : ℝ) - 1) * ∑ ρ : Equiv.Perm (Fin n), α (ρ i) * y (ρ j)) := by ring
        _ ≤ a * (C * (n / a * M)) := by rw [h]; gcongr
        _ = _ := by field_simp
    exact le_of_mul_le_mul_left h5 hn
  have hpair : ∀ i j : Fin n, ∑ ρ : Equiv.Perm (Fin n), α (ρ i) * y (ρ j) ≤
      C * M / (((n : ℝ) - 1) * a) + if i = j then C * M / n - C * M / (((n : ℝ) - 1) * a) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij; rw [hD]; linarith
    · rw [add_zero]; exact hB i j hij
  have hprod : ∑ ρ : Equiv.Perm (Fin n), (∑ j ∈ S, α (ρ j)) * (∑ j ∈ S, y (ρ j)) ≤
      ((n : ℝ) - m) * (((n : ℝ) - m - 1) * (C * M / (((n : ℝ) - 1) * a)) + C * M / n) := by
    calc ∑ ρ : Equiv.Perm (Fin n), (∑ j ∈ S, α (ρ j)) * (∑ j ∈ S, y (ρ j))
        = ∑ i ∈ S, ∑ j ∈ S, ∑ ρ : Equiv.Perm (Fin n), α (ρ i) * y (ρ j) := by
          simp only [sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, (C * M / (((n : ℝ) - 1) * a) +
            if i = j then C * M / n - C * M / (((n : ℝ) - 1) * a) else 0) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
      _ = ∑ i ∈ S, (((n : ℝ) - m - 1) * (C * M / (((n : ℝ) - 1) * a)) + C * M / n) := by
          refine sum_congr rfl fun i hi => ?_
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, sum_ite_eq, if_pos hi]; ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
  have hq : (0 : ℝ) < (n : ℝ) - m := by linarith
  -- comparison of the coefficients
  have hcoef : ((n : ℝ) - m - 1) * (C * M / (((n : ℝ) - 1) * a)) ≤ ((n : ℝ) - m) / n * (1 / a) * (C * M) := by
    have hCM : 0 ≤ C * M := mul_nonneg hC0 hM0
    rcases hn1.eq_or_lt with h2 | h2
    · rw [← h2]; simp
      rw [← h2] at hq
      positivity
    · have h2' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h3 : ((n : ℝ) - m - 1) / ((n : ℝ) - 1) ≤ ((n : ℝ) - m) / n := by
        rw [div_le_div_iff₀ h2' hn]; nlinarith
      calc _ = ((n : ℝ) - m - 1) / ((n : ℝ) - 1) * (1 / a * (C * M)) := by field_simp
        _ ≤ ((n : ℝ) - m) / n * (1 / a * (C * M)) := by gcongr
        _ = _ := by ring
  rw [sum_add_distrib, ← sum_div]
  have hfirst : ∑ ρ : Equiv.Perm (Fin n), ∑ j ∈ S, α (ρ j) * y (ρ j) = ((n : ℝ) - m) * (C * M / n) := by
    rw [sum_comm, sum_congr rfl fun j _ => hD j, sum_const, nsmul_eq_mul, hcard]
  have hsecond : (∑ ρ : Equiv.Perm (Fin n), (∑ j ∈ S, α (ρ j)) * (∑ j ∈ S, y (ρ j))) / ((n : ℝ) - m) ≤
      ((n : ℝ) - m - 1) * (C * M / (((n : ℝ) - 1) * a)) + C * M / n := by
    rw [div_le_iff₀ hq, mul_comm]; exact hprod
  rw [hfirst]
  calc _ ≤ ((n : ℝ) - m) * (C * M / n) + (((n : ℝ) - m) / n * (1 / a) * (C * M) + C * M / n) := by linarith
    _ = _ := by ring

theorem order : Order := by
  intro n m hm a ha Y hY hY1 l
  have ht : ∀ (ρ : Equiv.Perm (Fin n)) (Z : Fin n → Fin n → Fin n → ℝ) (x u : Fin n) (g : ℝ → ℝ),
      ∑ j ∈ Ico m n, g (timed ρ Z x u j) = ∑ j ∈ Finset.Ici (⟨m, hm⟩ : Fin n), g (Z x u (ρ j)) := fun ρ Z x u g => by
    rw [sum_Ico_eq_Ici hm]; simp only [timed_fin]
  have e : ∀ ρ : Equiv.Perm (Fin n), lastMass (timed ρ l) (timed ρ Y) m + lastCost (timed ρ l) (timed ρ Y) m =
      ∑ x, ∑ u, (∑ j ∈ Finset.Ici (⟨m, hm⟩ : Fin n), |l x u (ρ j)| * Y x u (ρ j) +
        (∑ j ∈ Finset.Ici (⟨m, hm⟩ : Fin n), |l x u (ρ j)|) * (∑ j ∈ Finset.Ici (⟨m, hm⟩ : Fin n), Y x u (ρ j)) /
          ((n : ℝ) - m)) := by
    intro ρ
    simp only [lastMass, lastCost, tail, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
    rw [ht ρ l x u fun t => |t|, ht ρ Y x u fun t => t, sum_Ico_eq_Ici hm]
    simp only [timed_fin]
  have hsum : ∑ ρ : Equiv.Perm (Fin n), (lastMass (timed ρ l) (timed ρ Y) m + lastCost (timed ρ l) (timed ρ Y) m) ≤
      ∑ _ρ : Equiv.Perm (Fin n), (((n : ℝ) - m) / n * (1 + 1 / a) + 1 / n) * ∑ x, ∑ u, ∑ c, |l x u c| * Y x u c := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [e]
    rw [sum_comm]
    refine (sum_le_sum fun x _ => ?_).trans (le_of_eq (mul_sum univ (fun x => (((n : ℝ) - m) / n * (1 + 1 / a) + 1 / n) *
      ∑ u, ∑ c, |l x u c| * Y x u c) (Fintype.card (Equiv.Perm (Fin n)) : ℝ)).symm |>.trans (by rw [← mul_sum]))
    rw [sum_comm]
    refine (sum_le_sum fun u _ => cell_order hm ha (fun c => abs_nonneg (l x u c)) (hY x u) (hY1 x u)).trans
      (le_of_eq ?_)
    rw [← mul_sum, ← mul_sum]
  obtain ⟨ρ, -, hρ⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨ρ, hρ⟩

end Marginals.Full
