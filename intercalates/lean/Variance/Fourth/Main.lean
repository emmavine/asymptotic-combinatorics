module

public import Variance.Steps
public import Intercalates.TheoremNormal
public import Intercalates.Process

@[expose] public section

/-!
# Proposition 9, the fourth moment of a block count (`StepFourth`)

`blockStat - blockMain = M + (sum of the B - b) + (b - blockMain)`: `M` is a martingale (`VarianceAny`,
`FourthBound`), the second term has exponential moments (`MeanMgf`), the third is `O(n)` (`MeanConc`).
-/

namespace Variance.Fourth

open Finset Equiv Intercalates
open Schedules (Kern)

variable {n : ℕ} {A S : Finset ℕ}

/-- The martingale: new intercalates of the rows of `S`, minus their conditional means. -/
noncomputable def Mg (A S : Finset ℕ) (h : List (Perm (Fin n))) : ℝ :=
  ∑ t ∈ (range h.length).filter (· ∈ S), ((YA A (h.take t) (row h t) : ℝ) - BA A (h.take t))

theorem Mg_snoc (h : List (Perm (Fin n))) (a : Perm (Fin n)) :
    Mg A S (h ++ [a]) = Mg A S h + if h.length ∈ S then (YA A h a : ℝ) - BA A h else 0 := by
  unfold Mg
  rw [List.length_append, List.length_singleton, sum_filter, sum_filter, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have tl := mem_range.1 ht
    rw [List.take_append_of_le_length tl.le, row_append _ tl]
  · rw [List.take_left, row_last]

/-- A function of the first `t` rows. -/
theorem E_prefix {t T : ℕ} (tT : t ≤ T) (hT : 2 * T ≤ n) (f : List (Perm (Fin n)) → ℝ) :
    (qKern n).E T (fun h => f (h.take t)) [] = (qKern n).E t f [] := by
  have main : ∀ k, t + k ≤ T → (qKern n).E (t + k) (fun h => f (h.take t)) [] = (qKern n).E t f [] := by
    intro k
    induction k with
    | zero =>
      intro _
      refine E_congr_rect (n := n) (show 2 * t ≤ n by omega) t [] rect_nil (by simp) fun l len _ => ?_
      rw [List.nil_append, ← len, List.take_length]
    | succ k ih =>
      intro hk
      rw [← ih (by omega), ← add_assoc, Schedules.Kern.E_succ']
      refine E_congr_rect (n := n) (show 2 * (t + k) ≤ n by omega) (t + k) [] rect_nil (by simp) fun l len rect => ?_
      rw [List.nil_append] at rect ⊢
      have ne : (nextSet l).Nonempty := matchings_nonempty (isHost_of_rect rect) (by omega)
      have m : ∑ a, (qKern n).p l a • f ((l ++ [a]).take t) =
          (qKern n).mean (fun a => f ((l ++ [a]).take t)) l := rfl
      have c : (fun a : Perm (Fin n) => f ((l ++ [a]).take t)) = fun _ => f (l.take t) := by
        funext a
        rw [List.take_append_of_le_length (by omega)]
      rw [m, c, mean_ex ne, ex_const ne]
  have h := main (T - t) (by omega)
  rwa [Nat.add_sub_cancel' tT] at h

theorem abs_le_exp (x : ℝ) : |x| ≤ Real.exp x + Real.exp (-x) := by
  have h := Real.add_one_le_exp |x|
  have e : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases abs_cases x with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q]
    · linarith [Real.exp_pos (-x)]
    · linarith [Real.exp_pos x]
  linarith

theorem pow_four_le_exp (x : ℝ) : x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  have e : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases abs_cases x with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q]
    · linarith [Real.exp_pos (-x)]
    · linarith [Real.exp_pos x]
  have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by
    have : Nat.factorial 4 = 24 := by decide
    rw [this]; norm_num
  have p : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [f, p, div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at h
  linarith

theorem three (x y z : ℝ) : (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have sq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    intro a b c
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have h1 := sq3 x y z
  have h2 := sq3 (x ^ 2) (y ^ 2) (z ^ 2)
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  calc (x + y + z) ^ 4 = ((x + y + z) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := h3
    _ = 9 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * ((x ^ 2) ^ 2 + (y ^ 2) ^ 2 + (z ^ 2) ^ 2)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by ring

/-- One step of the fourth moment. -/
theorem four_step (G : Fin n → Fin n → Prop) [DecidableRel G] (ne : (matchings G).Nonempty) (M v : ℝ)
    (ξ : Perm (Fin n) → ℝ) (mean : ex G ξ = 0) (var : ex G (fun σ => ξ σ ^ 2) ≤ v) :
    ex G (fun σ => (M + ξ σ) ^ 2) ≤ M ^ 2 + v ∧
    ex G (fun σ => (M + ξ σ) ^ 4) ≤ M ^ 4 + 8 * v * M ^ 2 + 3 * ex G (fun σ => ξ σ ^ 4) := by
  constructor
  · have e : (fun σ => (M + ξ σ) ^ 2) = fun σ => M ^ 2 + (2 * M) * ξ σ + ξ σ ^ 2 := by
      funext σ; ring
    rw [e, ex_add, ex_add, ex_const ne, ex_const_mul, mean]
    linarith
  · have point : ∀ σ ∈ matchings G, (M + ξ σ) ^ 4 ≤ M ^ 4 + (4 * M ^ 3) * ξ σ + (8 * M ^ 2) * ξ σ ^ 2 + 3 * ξ σ ^ 4 := by
      intro σ _
      have h := mul_nonneg (sq_nonneg (ξ σ)) (sq_nonneg (M - ξ σ))
      nlinarith
    refine (ex_mono point).trans ?_
    rw [ex_add, ex_add, ex_add, ex_const ne, ex_const_mul, ex_const_mul, ex_const_mul, mean]
    have h := mul_le_mul_of_nonneg_left var (show 0 ≤ 8 * M ^ 2 by positivity)
    linarith

/-- The fourth moment of the martingale. -/
theorem Mg_four {T : ℕ} (hT : 1000 * T ≤ n) {Cv C4 R : ℝ} (Cv0 : 0 ≤ Cv) (C40 : 0 ≤ C4) (R0 : 0 ≤ R)
    (var : ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n →
      ex (hostG h) (fun σ => ((YA A h σ : ℝ) - BA A h) ^ 2) ≤ Cv * n)
    (four : ∀ t ≤ T, (qKern n).E t (fun h => ex (hostG h) (fun σ => ((YA A h σ : ℝ) - BA A h) ^ 4)) [] ≤ C4 * R) :
    (qKern n).E T (fun h => Mg A S h ^ 4) [] ≤ T * (8 * (Cv * n) * (T * (Cv * n)) + 3 * (C4 * R)) := by
  have v0 : 0 ≤ Cv * n := mul_nonneg Cv0 (Nat.cast_nonneg _)
  set v := Cv * n with hv
  have T2 : 2 * T ≤ n := by omega
  have induct : ∀ k ≤ T, (qKern n).E k (fun h => Mg A S h ^ 2) [] ≤ k * v ∧
      (qKern n).E k (fun h => Mg A S h ^ 4) [] ≤ k * (8 * v * (T * v) + 3 * (C4 * R)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have z : Mg (n := n) A S [] = 0 := by simp [Mg]
      rw [Schedules.Kern.E_zero, Schedules.Kern.E_zero, z]
      simp
    | succ k ih =>
      intro hk
      obtain ⟨I2, I4⟩ := ih (by omega)
      have one : ∀ h : List (Perm (Fin n)), h.length = k → Rect h →
          (∑ a, (qKern n).p h a • (Mg A S (h ++ [a])) ^ 2 ≤ Mg A S h ^ 2 + v) ∧
          (∑ a, (qKern n).p h a • (Mg A S (h ++ [a])) ^ 4 ≤ Mg A S h ^ 4 + 8 * v * Mg A S h ^ 2 +
            3 * ex (hostG h) (fun σ => ((YA A h σ : ℝ) - BA A h) ^ 4)) := by
        intro h len rect
        have ne : (nextSet h).Nonempty := matchings_nonempty (isHost_of_rect rect) (by omega)
        have m : ∀ p : ℕ, ∑ a, (qKern n).p h a • (Mg A S (h ++ [a])) ^ p =
            ex (hostG h) (fun a => (Mg A S (h ++ [a])) ^ p) := by
          intro p
          have m1 : ∑ a, (qKern n).p h a • (Mg A S (h ++ [a])) ^ p =
              (qKern n).mean (fun a => (Mg A S (h ++ [a])) ^ p) h := rfl
          rw [m1, mean_ex ne]
        have e : ∀ p : ℕ, (fun a => (Mg A S (h ++ [a])) ^ p) =
            fun a => (Mg A S h + if h.length ∈ S then (YA A h a : ℝ) - BA A h else 0) ^ p := by
          intro p; funext a; rw [Mg_snoc]
        rw [m 2, m 4, e 2, e 4]
        have E4 : 0 ≤ ex (hostG h) (fun σ => ((YA A h σ : ℝ) - BA A h) ^ 4) :=
          ex_nonneg fun _ => by positivity
        by_cases q : h.length ∈ S
        · simp only [if_pos q]
          have mean : ex (hostG h) (fun σ => (YA A h σ : ℝ) - BA A h) = 0 := by
            rw [ex_sub, ex_const ne]
            exact sub_self _
          exact four_step (hostG h) ne (Mg A S h) v _ mean (var h rect (by omega))
        · simp only [if_neg q, add_zero]
          rw [ex_const ne, ex_const ne]
          have p : 0 ≤ 8 * v * Mg A S h ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          exact ⟨by linarith, by linarith⟩
      have a2 : (qKern n).E (k + 1) (fun h => Mg A S h ^ 2) [] ≤ (qKern n).E k (fun h => Mg A S h ^ 2 + v) [] := by
        rw [Schedules.Kern.E_succ']
        exact E_mono_rect (T := k) (by omega) fun h len rect => (one h len rect).1
      have a4 : (qKern n).E (k + 1) (fun h => Mg A S h ^ 4) [] ≤ (qKern n).E k (fun h => Mg A S h ^ 4 +
          8 * v * Mg A S h ^ 2 + 3 * ex (hostG h) (fun σ => ((YA A h σ : ℝ) - BA A h) ^ 4)) [] := by
        rw [Schedules.Kern.E_succ']
        exact E_mono_rect (T := k) (by omega) fun h len rect => (one h len rect).2
      constructor
      · refine a2.trans ?_
        rw [Schedules.Kern.E_add, Schedules.Kern.E_const]
        push_cast
        linarith
      · refine a4.trans ?_
        rw [Schedules.Kern.E_add, Schedules.Kern.E_add, Schedules.Kern.E_mul, Schedules.Kern.E_mul]
        have f := four k (by omega)
        have kT : (k : ℝ) * v ≤ T * v := mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ T by omega)) v0
        have h2 := mul_le_mul_of_nonneg_left (I2.trans kT) (show 0 ≤ 8 * v by linarith)
        push_cast
        linarith
  exact (induct T le_rfl).2

/-! ## The blocks -/

def blk (a w : ℕ) : Finset ℕ := Ico a (a + w)

theorem card_At_blk_full {s w t : ℕ} (h : s + w ≤ t) : At (blk s w) t = blk s w := by
  ext i
  rw [mem_At]
  unfold blk
  rw [mem_Ico]
  omega

theorem sum_blk (s w : ℕ) (f : ℕ → ℝ) : ∑ t ∈ blk s w, f t = ∑ k ∈ range w, f (s + k) := by
  unfold blk
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem sum_range_cast (w : ℕ) : ∑ k ∈ range w, (k : ℝ) = (w : ℝ) * ((w : ℝ) - 1) / 2 := by
  induction w with
  | zero => simp
  | succ w ih => rw [sum_range_succ, ih]; push_cast; ring

theorem start_add_le {l : ℕ} (ℓ : Fin l → ℕ) (a : Fin l) : Schedules.blockStart ℓ a + ℓ a ≤ ∑ b, ℓ b := by
  unfold Schedules.blockStart
  rw [add_comm, ← sum_insert (by simp)]
  exact sum_le_sum_of_subset (subset_univ _)

theorem start_add_le_of_lt {l : ℕ} (ℓ : Fin l → ℕ) {a b : Fin l} (ab : a < b) :
    Schedules.blockStart ℓ a + ℓ a ≤ Schedules.blockStart ℓ b := by
  unfold Schedules.blockStart
  rw [add_comm, ← sum_insert (by simp)]
  refine sum_le_sum_of_subset fun x hx => ?_
  rcases mem_insert.1 hx with rfl | hx
  · exact mem_Iio.2 ab
  · exact mem_Iio.2 ((mem_Iio.1 hx).trans ab)

/-- `aA` summed over the second block, halved, is the main term. -/
theorem sum_aA {l : ℕ} (ℓ : Fin l → ℕ) (a b : Fin l) (ab : a ≤ b) :
    ∑ t ∈ blk (Schedules.blockStart ℓ b) (ℓ b), aA (blk (Schedules.blockStart ℓ a) (ℓ a)) t / 2 = blockMain ℓ a b := by
  unfold blockMain
  rcases eq_or_lt_of_le ab with rfl | lt
  · rw [if_pos rfl, sum_blk]
    set s := Schedules.blockStart ℓ a
    have e : ∀ k ∈ range (ℓ a), aA (blk s (ℓ a)) (s + k) / 2 = (k : ℝ) / 2 := by
      intro k hk
      have kl := mem_range.1 hk
      have : At (blk s (ℓ a)) (s + k) = Ico s (s + k) := by
        ext i
        rw [mem_At]
        unfold blk
        rw [mem_Ico, mem_Ico]
        omega
      unfold aA
      rw [this, Nat.card_Ico, Nat.add_sub_cancel_left]
    rw [sum_congr rfl e, ← sum_div, sum_range_cast]
    ring
  · rw [if_neg lt.ne]
    have e : ∀ t ∈ blk (Schedules.blockStart ℓ b) (ℓ b),
        aA (blk (Schedules.blockStart ℓ a) (ℓ a)) t / 2 = (ℓ a : ℝ) / 2 := by
      intro t ht
      have h1 := start_add_le_of_lt ℓ lt
      have h2 := (mem_Ico.1 ht).1
      unfold aA
      rw [card_At_blk_full (h1.trans h2)]
      unfold blk
      rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    rw [sum_congr rfl e, sum_const]
    unfold blk
    rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
    ring

/-- The block count is the sum of the new intercalates of the rows of the second block. -/
theorem blockStat_eq {l : ℕ} (ℓ : Fin l → ℕ) (a b : Fin l) (ab : a ≤ b) (h : List (Perm (Fin n)))
    (len : (∑ x, ℓ x) ≤ h.length) :
    (blockStat h ℓ a b : ℝ) =
      ∑ t ∈ blk (Schedules.blockStart ℓ b) (ℓ b), (YA (blk (Schedules.blockStart ℓ a) (ℓ a)) (h.take t) (row h t) : ℝ) := by
  rw [sum_blk]
  unfold blockStat
  set sa := Schedules.blockStart ℓ a with hsa
  set sb := Schedules.blockStart ℓ b with hsb
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have kl := mem_range.1 hk
  have bl := start_add_le ℓ b
  rw [← hsb] at bl
  have tl : (h.take (sb + k)).length = sb + k := by
    rw [List.length_take]; omega
  unfold YA
  rw [tl]
  have rows : ∀ i ∈ At (blk sa (ℓ a)) (sb + k), (rowX (row (h.take (sb + k)) i) (row h (sb + k)) : ℝ) =
      (rowX (row h i) (row h (sb + k)) : ℝ) := by
    intro i hi
    rw [row_take (mem_At.1 hi).1]
  rw [sum_congr rfl rows]
  have set_eq : At (blk sa (ℓ a)) (sb + k) = ((range (ℓ a)).filter fun i => a < b ∨ i < k).image (sa + ·) := by
    ext j
    rw [mem_At, mem_image]
    unfold blk
    rw [mem_Ico]
    constructor
    · rintro ⟨j1, j2, j3⟩
      refine ⟨j - sa, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, by omega⟩
      rcases eq_or_lt_of_le ab with q | q
      · right
        have : sa = sb := by rw [hsa, hsb, q]
        omega
      · exact Or.inl q
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨i1, i2⟩ := mem_filter.1 hi
      have i3 := mem_range.1 i1
      refine ⟨?_, by omega, by omega⟩
      rcases i2 with q | q
      · have := start_add_le_of_lt ℓ q
        rw [← hsa, ← hsb] at this
        omega
      · have : sa ≤ sb := by
          rcases eq_or_lt_of_le ab with e | e
          · rw [hsa, hsb, e]
          · have := start_add_le_of_lt ℓ e
            rw [← hsa, ← hsb] at this
            omega
        omega
  rw [set_eq, sum_image fun x _ y _ q => by simpa using q, sum_filter]

theorem lt_total {l : ℕ} (ℓ : Fin l → ℕ) (b : Fin l) : ∀ t ∈ blk (Schedules.blockStart ℓ b) (ℓ b), t < ∑ x, ℓ x := by
  intro t ht
  have := (mem_Ico.1 ht).2
  have := start_add_le ℓ b
  omega

theorem sumB_blk {l : ℕ} (ℓ : Fin l → ℕ) (b : Fin l) (A : Finset ℕ) (h : List (Perm (Fin n)))
    (len : h.length = ∑ x, ℓ x) :
    sumB A (blk (Schedules.blockStart ℓ b) (ℓ b)) h =
      ∑ t ∈ blk (Schedules.blockStart ℓ b) (ℓ b), BA A (h.take t) := by
  unfold sumB
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  rw [mem_filter, mem_range, len]
  exact ⟨fun q => q.2, fun q => ⟨lt_total ℓ b t q, q⟩⟩

/-- The conditional means are close to the main term in `L¹`. -/
theorem Ed_le {l : ℕ} {ℓ : Fin l → ℕ} (hℓ : 1000 * ∑ x, ℓ x ≤ n) (a b : Fin l) (ab : a ≤ b) {Cc₀ Cc : ℝ}
    (Cc0 : 0 ≤ Cc) (hCc : Cc₀ ≤ Cc)
    (conc : ∃ β : ℕ → ℝ, ∀ t ≤ n / 1000,
      (qKern n).E t (fun h => |BA (blk (Schedules.blockStart ℓ a) (ℓ a)) h - β t|) [] ≤
          Cc₀ * (n : ℝ) ^ (-(1 : ℝ) / 5) ∧
        |β t - aA (blk (Schedules.blockStart ℓ a) (ℓ a)) t / 2| ≤
          Cc₀ * (aA (blk (Schedules.blockStart ℓ a) (ℓ a)) t * ((t : ℝ) + 1) / (n : ℝ) ^ 2 +
            (n : ℝ) ^ (-(1 : ℝ) / 5)))
    (n1000 : 2000 ≤ n) :
    (qKern n).E (∑ x, ℓ x) (fun h => |sumB (blk (Schedules.blockStart ℓ a) (ℓ a))
      (blk (Schedules.blockStart ℓ b) (ℓ b)) h - blockMain ℓ a b|) [] ≤ 3 * Cc * n := by
  set T := ∑ x, ℓ x with hTdef
  set A := blk (Schedules.blockStart ℓ a) (ℓ a) with hA
  set S := blk (Schedules.blockStart ℓ b) (ℓ b) with hS
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have T2 : 2 * T ≤ n := by omega
  have Tn : (T : ℝ) ≤ n := by exact_mod_cast (show T ≤ n by omega)
  have Tsmall : T ≤ n / 1000 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have St : ∀ t ∈ S, t < T := lt_total ℓ b
  have lbT : ℓ b ≤ T := by
    have := start_add_le ℓ b
    omega
  have cardS : S.card = ℓ b := by
    rw [hS]; unfold blk
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have sumBS : ∀ h : List (Perm (Fin n)), h.length = T → sumB A S h = ∑ t ∈ S, BA A (h.take t) :=
    fun h len => sumB_blk ℓ b A h len
  obtain ⟨β, hβ⟩ := conc
  have main : ∑ t ∈ S, aA A t / 2 = blockMain ℓ a b := sum_aA ℓ a b ab
  have le : (qKern n).E T (fun h => |sumB A S h - blockMain ℓ a b|) [] ≤
      (qKern n).E T (fun h => ∑ t ∈ S, (|BA A (h.take t) - β t| + |β t - aA A t / 2|)) [] := by
    refine E_mono_rect (T := T) T2 fun h len _ => ?_
    rw [sumBS h len, ← main, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => abs_sub_le _ _ _)
  refine le.trans ?_
  rw [Schedules.Kern.E_sum]
  have each : ∀ t ∈ S, (qKern n).E T (fun h => |BA A (h.take t) - β t| + |β t - aA A t / 2|) [] ≤ 3 * Cc := by
    intro t ht
    have tT := St t ht
    obtain ⟨c1, c2⟩ := hβ t (tT.le.trans Tsmall)
    rw [Schedules.Kern.E_add, Schedules.Kern.E_const,
      E_prefix (n := n) tT.le T2 (fun h => |BA A h - β t|)]
    have r1 : (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num)
    have r0 : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg n0.le _
    have le' : Cc₀ * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ Cc := (mul_le_mul_of_nonneg_right hCc r0).trans
      (mul_le_of_le_one_right Cc0 r1)
    have a0 : 0 ≤ aA A t := by unfold aA; positivity
    have at_ : aA A t ≤ t := aA_le A t
    have tn : (t : ℝ) + 1 ≤ n := by exact_mod_cast (show t + 1 ≤ n by omega)
    have q : aA A t * ((t : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), sq]
      exact mul_le_mul (by linarith) tn (by positivity) n0.le
    have c3 : |β t - aA A t / 2| ≤ 2 * Cc := by
      refine c2.trans ?_
      have s0 : 0 ≤ aA A t * ((t : ℝ) + 1) / (n : ℝ) ^ 2 + (n : ℝ) ^ (-(1 : ℝ) / 5) :=
        add_nonneg (div_nonneg (mul_nonneg a0 (by positivity)) (by positivity)) r0
      refine (mul_le_mul_of_nonneg_right hCc s0).trans ?_
      have := mul_le_mul_of_nonneg_left (add_le_add q r1) Cc0
      linarith
    have := c1.trans le'
    linarith
  refine (sum_le_sum each).trans ?_
  rw [sum_const, cardS, nsmul_eq_mul]
  have : (ℓ b : ℝ) ≤ n := (Nat.cast_le.2 lbT).trans Tn
  exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by ring))

theorem stepFourth : StepFourth := by
  rintro ⟨Cm₀, nm, mgf⟩
  have R := Intercalates.results
  have mom := R.moments R.expansion
  have var := R.variance mom
  have reg := R.regular R.edge
  have mot := R.motif (R.coloured R.expansion)
  have cod := R.codegree mot
  have any := R.varianceAny mom var
  have opp := R.opposite R.expansion var reg mot cod (R.collision mom var) (R.squares R.expansion var reg) any
  obtain ⟨Cc₀, nc, conc⟩ := R.meanConc R.expansion reg opp (R.meanRow R.expansion)
  obtain ⟨C4₀, n4, four⟩ := R.fourth mom reg
  obtain ⟨Cv₀, nv, va⟩ := any
  set Cm := max Cm₀ 0 with hCm
  set Cc := max Cc₀ 0 with hCc
  set C4 := max C4₀ 0 with hC4
  set Cv := max Cv₀ 0 with hCv
  have Cm0 : 0 ≤ Cm := le_max_right _ _
  have Cc0 : 0 ≤ Cc := le_max_right _ _
  have C40 : 0 ≤ C4 := le_max_right _ _
  have Cv0 : 0 ≤ Cv := le_max_right _ _
  set K := Real.exp (2 * Cm) with hK
  have K0 : 0 < K := Real.exp_pos _
  refine ⟨27 * ((8 * Cv ^ 2 + 3 * C4) + 48 * K + (4 * K + 3 * Cc) ^ 4), max (max nm nc) (max (max n4 nv) 2000),
    fun n hn l ℓ hℓ a b ab => ?_⟩
  have h1 : nm ≤ n := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hn
  have h2 : nc ≤ n := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hn
  have h3 : n4 ≤ n := le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hn
  have h4 : nv ≤ n := le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hn
  have h5 : 2000 ≤ n := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set T := ∑ x, ℓ x with hTdef
  have T2 : 2 * T ≤ n := by omega
  set A := blk (Schedules.blockStart ℓ a) (ℓ a) with hA
  set S := blk (Schedules.blockStart ℓ b) (ℓ b) with hS
  have bT : Schedules.blockStart ℓ b + ℓ b ≤ T := start_add_le ℓ b
  have lbT : ℓ b ≤ T := by omega
  have Tn : (T : ℝ) ≤ n := by exact_mod_cast (show T ≤ n by omega)
  have Tsmall : T ≤ n / 1000 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have St : ∀ t ∈ S, t < T := by
    intro t ht
    have := (mem_Ico.1 ht).2
    omega
  have cardS : S.card = ℓ b := by
    rw [hS]; unfold blk
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  -- the martingale part
  have Rn0 : 0 ≤ Rn n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have Rnn : Rn n ≤ n := by
    unfold Rn
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
  have EM : (qKern n).E T (fun h => Mg A S h ^ 4) [] ≤ (8 * Cv ^ 2 + 3 * C4) * (n : ℝ) ^ 4 := by
    have h := Mg_four (n := n) (A := A) (S := S) (T := T) hℓ (Cv := Cv) (C4 := C4) (R := (n : ℝ) ^ 2 * Rn n)
      Cv0 C40 (by positivity)
      (fun h rect hl => (va n h4 A h rect hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n0.le))
      (fun t ht => (four n h3 A t (ht.trans Tsmall)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    refine h.trans ?_
    have a1 : (T : ℝ) * (Cv * n) ≤ n * (Cv * n) := mul_le_mul_of_nonneg_right Tn (by positivity)
    have a2 : 8 * (Cv * n) * (T * (Cv * n)) ≤ 8 * Cv ^ 2 * (n : ℝ) ^ 3 := by
      refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (le_of_eq (by ring))
    have a3 : 3 * (C4 * ((n : ℝ) ^ 2 * Rn n)) ≤ 3 * C4 * (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left Rnn (show 0 ≤ 3 * C4 * (n : ℝ) ^ 2 by positivity)
      nlinarith
    refine (mul_le_mul Tn (add_le_add a2 a3) (by positivity) n0.le).trans (le_of_eq (by ring))
  -- the fluctuations of the conditional means
  obtain ⟨c, hc⟩ := mgf n h1 A S T hℓ
  have expb : ∀ lam : ℝ, |lam| = 1 / n →
      (qKern n).E T (fun h => Real.exp (lam * (sumB A S h - c))) [] ≤ K := by
    intro lam q
    refine (hc lam).trans (Real.exp_le_exp.2 ?_)
    have e : lam ^ 2 * (n : ℝ) ^ 2 + |lam| * n = 2 := by
      rw [← sq_abs lam, q]
      have := n0.ne'
      field_simp
      ring
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_left Cm₀ 0) (by rw [e]; norm_num)) (le_of_eq ?_)
    rw [e, ← hCm, mul_comm]
  have both : (qKern n).E T (fun h => Real.exp ((sumB A S h - c) / n) + Real.exp (-((sumB A S h - c) / n))) [] ≤
      2 * K := by
    rw [Schedules.Kern.E_add]
    have p := expb (1 / n) (abs_of_pos (by positivity))
    have m := expb (-(1 / n)) (by rw [abs_neg, abs_of_pos (by positivity)])
    have e1 : (fun h : List (Perm (Fin n)) => Real.exp ((sumB A S h - c) / n)) =
        fun h => Real.exp (1 / n * (sumB A S h - c)) := by
      funext h; congr 1; ring
    have e2 : (fun h : List (Perm (Fin n)) => Real.exp (-((sumB A S h - c) / n))) =
        fun h => Real.exp (-(1 / n) * (sumB A S h - c)) := by
      funext h; congr 1; ring
    rw [e1, e2]
    linarith
  have Ey4 : (qKern n).E T (fun h => (sumB A S h - c) ^ 4) [] ≤ 48 * K * (n : ℝ) ^ 4 := by
    have le : (qKern n).E T (fun h => (sumB A S h - c) ^ 4) [] ≤ (qKern n).E T (fun h => (24 * (n : ℝ) ^ 4) *
        (Real.exp ((sumB A S h - c) / n) + Real.exp (-((sumB A S h - c) / n)))) [] := by
      refine E_mono_rect (T := T) T2 fun h _ _ => ?_
      have q := mul_le_mul_of_nonneg_left (pow_four_le_exp ((sumB A S h - c) / n)) (show 0 ≤ (n : ℝ) ^ 4 by positivity)
      have e : (n : ℝ) ^ 4 * ((sumB A S h - c) / n) ^ 4 = (sumB A S h - c) ^ 4 := by
        have := n0.ne'
        field_simp
      rw [e] at q
      exact q.trans (le_of_eq (by ring))
    refine le.trans ?_
    rw [Schedules.Kern.E_mul]
    refine (mul_le_mul_of_nonneg_left both (by positivity)).trans (le_of_eq (by ring))
  have Ey1 : (qKern n).E T (fun h => |sumB A S h - c|) [] ≤ 2 * K * n := by
    have le : (qKern n).E T (fun h => |sumB A S h - c|) [] ≤ (qKern n).E T (fun h => (n : ℝ) *
        (Real.exp ((sumB A S h - c) / n) + Real.exp (-((sumB A S h - c) / n)))) [] := by
      refine E_mono_rect (T := T) T2 fun h _ _ => ?_
      have q := mul_le_mul_of_nonneg_left (abs_le_exp ((sumB A S h - c) / n)) n0.le
      have e : (n : ℝ) * |(sumB A S h - c) / n| = |sumB A S h - c| := by
        rw [abs_div, abs_of_pos n0, mul_div_cancel₀ _ n0.ne']
      rwa [e] at q
    refine le.trans ?_
    rw [Schedules.Kern.E_mul]
    refine (mul_le_mul_of_nonneg_left both n0.le).trans (le_of_eq (by ring))
  -- the centre
  have sumBS : ∀ h : List (Perm (Fin n)), h.length = T → sumB A S h = ∑ t ∈ S, BA A (h.take t) :=
    fun h len => sumB_blk ℓ b A h len
  have Ed : (qKern n).E T (fun h => |sumB A S h - blockMain ℓ a b|) [] ≤ 3 * Cc * n :=
    Ed_le (n := n) hℓ a b ab Cc0 (le_max_left _ _) (conc n h2 A) h5
  have centre : |c - blockMain ℓ a b| ≤ (4 * K + 3 * Cc) * n := by
    have le : (qKern n).E T (fun _ => |c - blockMain ℓ a b|) [] ≤ (qKern n).E T (fun h =>
        |sumB A S h - c| + |sumB A S h - blockMain ℓ a b|) [] := by
      refine E_mono_rect (T := T) T2 fun h _ _ => ?_
      rw [abs_sub_comm (sumB A S h) c]
      exact abs_sub_le _ _ _
    rw [Schedules.Kern.E_const, Schedules.Kern.E_add] at le
    have p : 0 ≤ K * n := mul_nonneg K0.le n0.le
    linarith
  -- assembly
  have le : (qKern n).E T (fun h => zst h ℓ a b ^ 4) [] ≤ (qKern n).E T (fun h => (27 / (n : ℝ) ^ 4) *
      (Mg A S h ^ 4 + (sumB A S h - c) ^ 4 + (c - blockMain ℓ a b) ^ 4)) [] := by
    refine E_mono_rect (T := T) T2 fun h len _ => ?_
    have bs : (blockStat h ℓ a b : ℝ) = Mg A S h + sumB A S h := by
      rw [blockStat_eq ℓ a b ab h (by rw [← hTdef, len]), sumBS h len, ← hA, ← hS]
      have : Mg A S h = ∑ t ∈ S, ((YA A (h.take t) (row h t) : ℝ) - BA A (h.take t)) := by
        unfold Mg
        refine sum_congr ?_ fun _ _ => rfl
        ext t
        rw [mem_filter, mem_range, len]
        exact ⟨fun q => q.2, fun q => ⟨St t q, q⟩⟩
      rw [this, sum_sub_distrib]
      ring
    have e : zst h ℓ a b ^ 4 = (Mg A S h + (sumB A S h - c) + (c - blockMain ℓ a b)) ^ 4 / (n : ℝ) ^ 4 := by
      unfold zst
      rw [bs, div_pow]
      congr 2
      ring
    rw [e, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (three _ _ _) (by positivity)
  refine le.trans ?_
  rw [Schedules.Kern.E_mul, Schedules.Kern.E_add, Schedules.Kern.E_add, Schedules.Kern.E_const]
  have z4 : (c - blockMain ℓ a b) ^ 4 ≤ (4 * K + 3 * Cc) ^ 4 * (n : ℝ) ^ 4 := by
    rw [← mul_pow]
    have h := pow_le_pow_left₀ (abs_nonneg _) centre 4
    have p : |c - blockMain ℓ a b| ^ 4 = (c - blockMain ℓ a b) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rwa [p] at h
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add EM Ey4) z4) (by positivity)).trans (le_of_eq ?_)
  have := n0.ne'
  field_simp

end Variance.Fourth
