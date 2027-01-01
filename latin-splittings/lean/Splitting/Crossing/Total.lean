module

public import Splitting.Crossing.Size
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Total of the parts that cross charged cuts -/

namespace Splitting.Crossing
open Finset ProperPlex.LatinParity

variable {n : ℕ} [NeZero n] {E : Type} [Fintype E]

namespace Labels

variable (d : Labels E n) {a b c : Fin 3} {R K μ T l m h ν : ℕ}

/-- Letters with more than T jumps in their star. -/
def heavy (T : ℕ) (c : Fin 3) : Finset (Fin n) :=
  univ.filter fun x => T < (univ.filter fun e => d.j e ≠ 0 ∧ d.p c e = x).card

theorem heavy_card (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (T : ℕ) (c : Fin 3) :
    T * (d.heavy T c).card ≤ n * K := by
  classical
  calc
    _ = ∑ _x ∈ d.heavy T c, T := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ d.heavy T c, (univ.filter fun e => d.j e ≠ 0 ∧ d.p c e = x).card :=
      sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x, (univ.filter fun e => d.j e ≠ 0 ∧ d.p c e = x).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = d.jumps.card := by
      rw [card_eq_sum_card_fiberwise (f := d.p c) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun x _ => congrArg card ?_
      ext e
      simp [jumps]
    _ ≤ _ := d.jumps_card hK

theorem degree_abs (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (c : Fin 3) : |d.J| ≤ K := by
  apply le_of_mul_le_mul_left _ (pos (n := n))
  have h : (n : ℤ) * d.J = ∑ e, d.j e := by
    rw [← sum_lines d.p c, sum_congr rfl fun x _ => d.hstar c x, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = |(n : ℤ) * d.J| := by rw [abs_mul, abs_of_pos (pos (n := n))]
    _ = |∑ e, d.j e| := by rw [h]
    _ ≤ _ := (abs_sum_le_sum_abs _ _).trans (by exact_mod_cast hK)

/-- Common bound for all exceptional sums. -/
def waste (n R K l m : ℕ) : ℤ := (R * K : ℕ) * (l * K + n * K) + l * (l * m)

/-- All hypotheses on the sizes of the exceptional sets. -/
structure Sizes (R K μ T l m h ν : ℕ) : Prop where
  norm : (∑ e, |d.j e|) ≤ (n * K : ℕ)
  mult : ∀ a t, (univ.filter fun x => d.ψ a x = t).card ≤ μ
  rate : 8 ≤ R
  light : 8 * T ≤ n
  few : 32 * K ≤ n
  spread : 8 * (μ * K) ≤ n
  cut : 0 < l
  near : ∀ a, (d.nearLetters R l a).card ≤ ν
  rare : ∀ c, (d.heavy T c).card ≤ h
  pairs : ν * ν ≤ m
  mixed : ν * h ≤ m

variable {d}

theorem Sizes.double (hs : d.Sizes R K μ T l m h ν) (hab : a ≠ b) (i : Fin 3) :
    (l : ℤ) * ∑ e with d.part R a e ≠ 0 ∧ d.part R b e ≠ 0, |d.part R i e| ≤
      waste n R K l m := by
  refine d.sum_part hs.norm R hs.cut i _ ?_
  refine (d.cells_card hab (d.nearLetters R l a) (d.nearLetters R l b) _ ?_).trans
    ((Nat.mul_le_mul (hs.near a) (hs.near b)).trans hs.pairs)
  intro e he
  obtain ⟨h₁, h₂⟩ := mem_filter.mp he
  obtain ⟨_, h₃, h₄⟩ := mem_filter.mp h₁
  exact ⟨d.part_near h₂ h₃, d.part_near h₂ h₄⟩

theorem Sizes.single (hs : d.Sizes R K μ T l m h ν) (hac : a ≠ c) :
    (l : ℤ) * ∑ e with d.p c e ∈ d.heavy T c, |d.part R a e| ≤ waste n R K l m := by
  have he : ∑ e with d.p c e ∈ d.heavy T c, |d.part R a e| =
      ∑ e with d.p c e ∈ d.heavy T c ∧ d.part R a e ≠ 0, |d.part R a e| := by
    symm
    refine sum_subset (fun e he => ?_) fun e he hne => ?_
    · obtain ⟨_, h₁, _⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_univ _, h₁⟩
    · have h₁ := (mem_filter.mp he).2
      by_contra hz
      exact hne (mem_filter.mpr ⟨mem_univ _, h₁, fun h => hz (by rw [h, abs_zero])⟩)
  rw [he]
  refine d.sum_part hs.norm R hs.cut a _ ?_
  refine (d.cells_card hac (d.nearLetters R l a) (d.heavy T c) _ ?_).trans
    ((Nat.mul_le_mul (hs.near a) (hs.rare c)).trans hs.mixed)
  intro e he
  obtain ⟨h₁, h₂⟩ := mem_filter.mp he
  obtain ⟨_, h₃, h₄⟩ := mem_filter.mp h₁
  exact ⟨d.part_near h₂ h₄, h₃⟩

theorem Sizes.both_total (hs : d.Sizes R K μ T l m h ν) (ht : Triple c a b) :
    (l : ℤ) * |∑ e, d.both R a b c e| ≤ waste n R K l m := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hs.double ht.bc a)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not univ (fun e => d.part R a e ≠ 0 ∧ d.part R b e ≠ 0)]
  have h₂ : ∑ e with ¬ (d.part R a e ≠ 0 ∧ d.part R b e ≠ 0), |d.both R a b c e| = 0 := by
    refine sum_eq_zero fun e he => ?_
    obtain ⟨h₃, h₄⟩ := d.both_part (R := R) ht e
    have h₅ := (mem_filter.mp he).2
    have h₀ := abs_nonneg (d.both R a b c e)
    by_cases h₆ : d.part R a e = 0
    · rw [h₆, abs_zero] at h₃
      omega
    · have h₇ : d.part R b e = 0 := by
        by_contra hne
        exact h₅ ⟨h₆, hne⟩
      rw [h₇, abs_zero] at h₄
      omega
  rw [h₂, add_zero]
  exact sum_le_sum fun e _ => (d.both_part ht e).1

theorem Sizes.joint_total (hs : d.Sizes R K μ T l m h ν) (ht : Triple c a b) :
    (l : ℤ) * |(∑ e, d.joint R a b c e) - n * d.J| ≤
      l * (h * K) + 3 * waste n R K l m := by
  classical
  have hJ := d.degree_abs hs.norm c
  have light (x : Fin n) (hx : x ∉ d.heavy T c) :
      ∑ e ∈ line d.p c x, d.joint R a b c e = d.J :=
    d.joint_star ht hs.norm (hs.mult c) x (by simpa [heavy] using hx) hs.rate hs.light hs.few
      hs.spread
  have e₁ : (∑ e, d.joint R a b c e) - n * d.J =
      ∑ x ∈ d.heavy T c, ((∑ e ∈ line d.p c x, d.joint R a b c e) - d.J) := by
    have e₂ : (n : ℤ) * d.J = ∑ _x : Fin n, d.J := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← sum_lines d.p c, e₂, ← sum_sub_distrib]
    exact (sum_subset (subset_univ _) fun x _ hx => by rw [light x hx, sub_self]).symm
  have e₃ : ∑ x ∈ d.heavy T c, ∑ e ∈ line d.p c x, |d.joint R a b c e| =
      ∑ e with d.p c e ∈ d.heavy T c, |d.joint R a b c e| := by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun e => d.p c e ∈ d.heavy T c)
      (t := d.heavy T c) (g := d.p c) (fun e he => (mem_filter.mp he).2)]
    refine sum_congr rfl fun x hx => sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [mem_line, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hx, h⟩, fun h => h.2⟩
  have bound : |(∑ e, d.joint R a b c e) - n * d.J| ≤ h * K +
      (2 * (∑ e with d.p c e ∈ d.heavy T c, |d.part R a e|) +
        ∑ e with d.p c e ∈ d.heavy T c, |d.part R b e|) := by
    rw [e₁]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun x _ => abs_sub _ _).trans ?_
    rw [sum_add_distrib, add_comm]
    apply add_le_add
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul (by exact_mod_cast hs.rare c) hJ (abs_nonneg _) (by positivity)
    · refine (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _).trans ?_
      rw [e₃, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      rw [d.joint_eq ht]
      have h₁ := (d.both_part (R := R) ht e).1
      have h₂ := abs_sub (d.part R a e + d.part R b e) (d.both R a b c e)
      have h₃ := abs_add_le (d.part R a e) (d.part R b e)
      linarith
  have h₁ := mul_le_mul_of_nonneg_left bound (show (0 : ℤ) ≤ l by positivity)
  have h₂ := hs.single (c := c) (a := a) ht.ib.symm
  have h₃ := hs.single (c := c) (a := b) ht.ic.symm
  linarith

variable (d) in
/-- Sum of the three parts. -/
def parts (R : ℕ) (e : E) : ℤ := d.part R 0 e + d.part R 1 e + d.part R 2 e

theorem Sizes.total (hs : d.Sizes R K μ T l m h ν) :
    (l : ℤ) * |2 * (∑ e, d.parts R e) - 3 * (n * d.J)| ≤
      3 * (l * (h * K)) + 12 * waste n R K l m := by
  have t₀ : Triple 0 1 2 := by constructor <;> decide
  have t₁ : Triple 1 0 2 := by constructor <;> decide
  have t₂ : Triple 2 0 1 := by constructor <;> decide
  have j₀ := hs.joint_total t₀
  have j₁ := hs.joint_total t₁
  have j₂ := hs.joint_total t₂
  have b₀ := hs.both_total t₀
  have b₁ := hs.both_total t₁
  have b₂ := hs.both_total t₂
  have s₀ := sum_congr rfl fun e (_ : e ∈ (univ : Finset E)) => d.joint_eq (R := R) t₀ e
  have s₁ := sum_congr rfl fun e (_ : e ∈ (univ : Finset E)) => d.joint_eq (R := R) t₁ e
  have s₂ := sum_congr rfl fun e (_ : e ∈ (univ : Finset E)) => d.joint_eq (R := R) t₂ e
  simp only [sum_sub_distrib, sum_add_distrib] at s₀ s₁ s₂
  have e₁ : 2 * (∑ e, d.parts R e) - 3 * (n * d.J) =
      ((∑ e, d.joint R 1 2 0 e) - n * d.J) + ((∑ e, d.joint R 0 2 1 e) - n * d.J) +
      ((∑ e, d.joint R 0 1 2 e) - n * d.J) + (∑ e, d.both R 1 2 0 e) +
      (∑ e, d.both R 0 2 1 e) + ∑ e, d.both R 0 1 2 e := by
    simp only [parts, sum_add_distrib]
    linarith
  rw [e₁]
  have a₁ (x y : ℤ) : |x + y| ≤ |x| + |y| := abs_add_le x y
  have key : |((∑ e, d.joint R 1 2 0 e) - n * d.J) + ((∑ e, d.joint R 0 2 1 e) - n * d.J) +
      ((∑ e, d.joint R 0 1 2 e) - n * d.J) + (∑ e, d.both R 1 2 0 e) +
      (∑ e, d.both R 0 2 1 e) + ∑ e, d.both R 0 1 2 e| ≤
      |(∑ e, d.joint R 1 2 0 e) - n * d.J| + |(∑ e, d.joint R 0 2 1 e) - n * d.J| +
      |(∑ e, d.joint R 0 1 2 e) - n * d.J| + |∑ e, d.both R 1 2 0 e| +
      |∑ e, d.both R 0 2 1 e| + |∑ e, d.both R 0 1 2 e| := by
    refine (a₁ _ _).trans (add_le_add_left ?_ _)
    refine (a₁ _ _).trans (add_le_add_left ?_ _)
    refine (a₁ _ _).trans (add_le_add_left ?_ _)
    refine (a₁ _ _).trans (add_le_add_left ?_ _)
    exact a₁ _ _
  have := mul_le_mul_of_nonneg_left key (show (0 : ℤ) ≤ l by positivity)
  linarith

end Labels

end Splitting.Crossing
