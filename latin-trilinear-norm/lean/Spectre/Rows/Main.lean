module

public import Spectre.Steps
public import Discrepancy.Main

/-!
# From the first rows to all rows (`Transfer`)

The rows are cut into the 1001 classes modulo 1001; each class is moved to the first rows by exchangeability, and the
first rows of a uniform Latin square are compared with the sequential construction in total variation.
-/

@[expose] public section


namespace Spectre.Rows

open Filter Finset Equiv Intercalates Intercalates.Assembly Discrepancy
open scoped Topology Classical

variable {n : ℕ}

theorem tri_rows (F : Fin n → Perm (Fin n)) (x y z : Fin n → ℝ) :
    tri F x y z = ∑ r, x r * (∑ c, y c * z (F r c) - (∑ c, y c) * (∑ s, z s) / n) := by
  unfold tri
  rw [sum_congr rfl fun r (_ : r ∈ (univ : Finset (Fin n))) => mul_sub (x r) _ _, sum_sub_distrib, ← sum_mul]
  congr 1
  · refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun c _ => mul_assoc _ _ _
  · ring

/-- The bound for all `x` carried by the rows of `J`. -/
def Good (C : ℝ) (J : Finset (Fin n)) (F : Fin n → Perm (Fin n)) : Prop :=
  ∀ x y z : Fin n → ℝ, (∀ r ∉ J, x r = 0) → |tri F x y z| ≤ C * (norm2 x * norm2 y * norm2 z)

/-- The event of `FirstRows`. -/
def Bad (C : ℝ) (h : List (Perm (Fin n))) : Prop :=
  ∃ x y z : Fin n → ℝ, C * (norm2 x * norm2 y * norm2 z) < |firstTri h x y z|

theorem norm2_perm (ρ : Perm (Fin n)) (x : Fin n → ℝ) : norm2 (x ∘ ρ) = norm2 x := by
  unfold norm2
  congr 1
  exact Equiv.sum_comp ρ fun i => x i ^ 2

theorem prob_bad_class {C : ℝ} {J : Finset (Fin n)} (hJ : J.card ≤ n / 1000) :
    prob n (fun F => ¬Good C J F) ≤ EU n (fun F => if Bad C (rounds (n / 1000) F) then (1 : ℝ) else 0) := by
  obtain ⟨ρ, hρ⟩ := exists_first J
  rw [prob_EU, ← EU_comp_perm ρ (fun F => if Bad C (rounds (n / 1000) F) then (1 : ℝ) else 0)]
  refine EU_mono fun F => ?_
  by_cases g : Good C J F
  · rw [if_neg (not_not.2 g)]; split_ifs <;> norm_num
  rw [if_pos g, if_pos]
  by_contra nb
  apply g
  intro x y z supp
  have small : ∀ i : Fin n, ¬i.val < n / 1000 → (x ∘ ρ) i = 0 := by
    intro i hi
    refine supp (ρ i) fun m => hi ?_
    have := hρ (ρ i) m
    rw [symm_apply_apply] at this
    omega
  have first : firstTri (rounds (n / 1000) (F ∘ ρ)) (x ∘ ρ) y z = tri (F ∘ ρ) (x ∘ ρ) y z := by
    rw [tri_rows]
    unfold firstTri
    refine sum_congr rfl fun r _ => ?_
    split_ifs with q
    · rw [row_rounds q r.isLt]
    · rw [small r q, zero_mul]
  have same : tri (F ∘ ρ) (x ∘ ρ) y z = tri F x y z := by
    rw [tri_rows, tri_rows]
    exact Equiv.sum_comp ρ fun r => x r * (∑ c, y c * z (F r c) - (∑ c, y c) * (∑ s, z s) / n)
  have h := le_of_not_gt fun q => nb ⟨x ∘ ρ, y, z, q⟩
  rwa [first, same, norm2_perm] at h

theorem tri_classes (F : Fin n → Perm (Fin n)) {C : ℝ} (C0 : 0 ≤ C) {m : ℕ} (hm : 0 < m)
    (h : ∀ a < m, Good C (univ.filter fun i : Fin n => i.val % m = a) F) (x y z : Fin n → ℝ) :
    |tri F x y z| ≤ C * Real.sqrt m * (norm2 x * norm2 y * norm2 z) := by
  set xa : ℕ → Fin n → ℝ := fun a r => if r.val % m = a then x r else 0 with hxa
  have maps : ∀ r : Fin n, r.val % m ∈ range m := fun r => mem_range.2 (Nat.mod_lt _ hm)
  have split : tri F x y z = ∑ a ∈ range m, tri F (xa a) y z := by
    simp only [tri_rows]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_mul]
    congr 1
    simp only [hxa]
    rw [sum_ite_eq, if_pos (maps r)]
  have each : ∀ a ∈ range m, |tri F (xa a) y z| ≤ C * (norm2 y * norm2 z) * norm2 (xa a) := by
    intro a ha
    have g := h a (mem_range.1 ha) (xa a) y z (fun r hr => by
      simp only [hxa]
      rw [if_neg]
      exact fun q => hr (mem_filter.2 ⟨mem_univ _, q⟩))
    refine g.trans (le_of_eq (by ring))
  have sq : ∑ a ∈ range m, norm2 (xa a) ^ 2 = norm2 x ^ 2 := by
    have e : ∀ v : Fin n → ℝ, norm2 v ^ 2 = ∑ i, v i ^ 2 := fun v =>
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have p : ∀ a, xa a r ^ 2 = if r.val % m = a then x r ^ 2 else 0 := by
      intro a
      simp only [hxa]
      split_ifs <;> simp
    simp only [p]
    rw [sum_ite_eq, if_pos (maps r)]
  have cs : ∑ a ∈ range m, norm2 (xa a) ≤ Real.sqrt m * norm2 x := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := range m) (f := fun a => norm2 (xa a))
    rw [card_range, sq] at h1
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [split]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
  rw [← mul_sum]
  have p : 0 ≤ C * (norm2 y * norm2 z) := mul_nonneg C0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact (mul_le_mul_of_nonneg_left cs p).trans (le_of_eq (by ring))

theorem transferStep : Transfer := by
  rintro ⟨C₁, hC⟩
  set C := max C₁ 0 with hCdef
  have C0 : 0 ≤ C := le_max_right _ _
  refine ⟨C * Real.sqrt 1001, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 4004 with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨n1, T⟩ := transfer LatinSeq.theoremTVLinear δ0
  obtain ⟨n2, H⟩ := Metric.tendsto_atTop.1 hC δ δ0
  refine ⟨max n1 (max n2 2000000), fun n hn => ?_⟩
  have h1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  have h2 : n2 ≤ n := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
  have h3 : 2000000 ≤ n := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
  set f : List (Perm (Fin n)) → ℝ := fun h => if Bad C h then 1 else 0 with hf
  have close := T n h1 (n / 1000) (by omega) f fun h => by
    simp only [hf]; split_ifs <;> simp
  have q := H n h2
  rw [Real.dist_eq, sub_zero] at q
  rw [Real.norm_eq_abs] at close
  -- the same event with the constant of `FirstRows`
  have mono : (qKern n).E (n / 1000) f [] ≤ δ := by
    refine le_trans ?_ ((le_abs_self _).trans q.le)
    refine E_mono_rect (T := n / 1000) (by omega) fun h _ _ => ?_
    simp only [hf]
    by_cases b : Bad C h
    · have b1 : ∃ x y z : Fin n → ℝ, C₁ * (norm2 x * norm2 y * norm2 z) < |firstTri h x y z| := by
        obtain ⟨x, y, z, w⟩ := b
        refine ⟨x, y, z, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_) w⟩
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      rw [if_pos b, if_pos b1]
    · rw [if_neg b]; split_ifs <;> norm_num
  have U : EU n (fun F => f (rounds (n / 1000) F)) ≤ 2 * δ := by
    have a := (abs_le.1 close).2
    linarith
  have each : ∀ a ∈ range 1001, prob n (fun F => ¬Good C (univ.filter fun i : Fin n => i.val % 1001 = a) F) ≤
      2 * δ := fun a _ => (prob_bad_class (card_class h3 a)).trans U
  set P : (Fin n → Perm (Fin n)) → Prop := fun F => ∀ x y z : Fin n → ℝ,
    |tri F x y z| ≤ C * Real.sqrt 1001 * (norm2 x * norm2 y * norm2 z) with hP
  have low : 1 - 1001 * (2 * δ) ≤ prob n P := by
    have pt : ∀ F : Fin n → Perm (Fin n), 1 - (∑ a ∈ range 1001,
        if ¬Good C (univ.filter fun i : Fin n => i.val % 1001 = a) F then (1 : ℝ) else 0) ≤
        if P F then 1 else 0 := by
      intro F
      have nn : ∀ a ∈ range 1001, (0 : ℝ) ≤
          if ¬Good C (univ.filter fun i : Fin n => i.val % 1001 = a) F then (1 : ℝ) else 0 :=
        fun a _ => by split_ifs <;> norm_num
      by_cases all : ∀ a < 1001, Good C (univ.filter fun i : Fin n => i.val % 1001 = a) F
      · have low : P F := by
          intro x y z
          have := tri_classes F C0 (show 0 < 1001 by norm_num) all x y z
          simpa using this
        rw [if_pos low]
        linarith [sum_nonneg nn]
      · push Not at all
        obtain ⟨a, ha, bad⟩ := all
        have s := single_le_sum nn (mem_range.2 ha)
        rw [if_pos bad] at s
        have : (0 : ℝ) ≤ if P F then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
    have m := EU_mono pt
    have e : EU n (fun F => 1 - ∑ a ∈ range 1001,
        if ¬Good C (univ.filter fun i : Fin n => i.val % 1001 = a) F then (1 : ℝ) else 0) =
        1 - ∑ a ∈ range 1001, prob n (fun F => ¬Good C (univ.filter fun i : Fin n => i.val % 1001 = a) F) := by
      have ne : ((latinSquares n).card : ℝ) ≠ 0 := card_latin_ne n
      simp only [prob_EU]
      unfold EU
      simp only [smul_eq_mul]
      rw [sum_sub_distrib, sum_comm, sum_const, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ ne, mul_sum]
      congr!
    rw [e, ← prob_EU] at m
    refine le_trans ?_ m
    have s := sum_le_sum each
    rw [sum_const, card_range, nsmul_eq_mul] at s
    push_cast at s
    linarith
  have up := prob_le_one (n := n) P
  rw [Real.dist_eq, abs_lt]
  have : 1001 * (2 * δ) < ε := by rw [hδ]; linarith
  constructor
  · linarith
  · linarith

end Spectre.Rows
