module

public import Mathlib

/-!
# Disjoint subsets of a finite set

`Conf m r α` is the set of the families of `m` disjoint subsets with `r` elements of a finite type `α`. We bound its
size from below, and compute the probability that a given element is covered.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace GrayFine.Contact

/-- `w` is a family of disjoint subsets of size `r`. -/
def IsConf {m : ℕ} (r : ℕ) {α : Type} [Fintype α] (w : Fin m → Finset α) : Prop :=
  (∀ i, (w i).card = r) ∧ ∀ i j, i ≠ j → Disjoint (w i) (w j)

/-- Families of `m` disjoint subsets of size `r`. -/
def Conf (m r : ℕ) (α : Type) [Fintype α] : Type := {w : Fin m → Finset α // IsConf r w}

instance (m r : ℕ) (α : Type) [Fintype α] : Fintype (Conf m r α) := by unfold Conf; infer_instance

instance (m r : ℕ) (α : Type) [Fintype α] : DecidableEq (Conf m r α) := fun _ _ => Classical.propDecidable _

variable {m r : ℕ} {α : Type} [Fintype α]

/-- The union of the sets with index in `I`. -/
def cover (I : Finset (Fin m)) (w : Fin m → Finset α) : Finset α := I.biUnion w

lemma cover_card (I : Finset (Fin m)) {w : Fin m → Finset α} (hw : IsConf r w) : (cover I w).card = I.card * r := by
  rw [cover, card_biUnion fun i _ j _ h => hw.2 i j h, sum_congr rfl fun i _ => hw.1 i, sum_const, smul_eq_mul]

lemma isConf_cons {w : Fin m → Finset α} (hw : IsConf r w) {s : Finset α} (hs : s ∈ (univ \ cover univ w).powersetCard r) :
    IsConf r (Fin.cons s w : Fin (m + 1) → Finset α) := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hs
  have h3 (i : Fin m) : Disjoint s (w i) :=
    disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (h1 hx)).2 (mem_biUnion.mpr ⟨i, mem_univ _, hx'⟩)
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using h2
    · simpa using hw.1 i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _; simpa using h3 j
    · intro _; simpa using (h3 i).symm
    · intro h; simpa using hw.2 i j fun h' => h (congrArg Fin.succ h')

/-- The size of `Conf`. -/
theorem conf_card (m r : ℕ) (α : Type) [Fintype α] :
    (Fintype.card α - m * r).choose r ^ m ≤ Fintype.card (Conf m r α) := by
  have hF (k : ℕ) : Fintype.card (Conf k r α) = (univ.filter fun w : Fin k → Finset α => IsConf r w).card :=
    Fintype.card_subtype _
  rw [hF]
  induction m with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨fun i => i.elim0, mem_filter.mpr ⟨mem_univ _, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k ih =>
    set S : Finset (Σ _ : Fin k → Finset α, Finset α) :=
      (univ.filter fun w : Fin k → Finset α => IsConf r w).sigma fun w => (univ \ cover univ w).powersetCard r
    have h1 : S.card = (univ.filter fun w : Fin k → Finset α => IsConf r w).card * (Fintype.card α - k * r).choose r := by
      rw [card_sigma]
      refine (sum_congr rfl fun w hw => ?_).trans ((sum_const _).trans (smul_eq_mul _ _))
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), cover_card univ (mem_filter.mp hw).2, card_univ,
        card_univ, Fintype.card_fin]
    have h2 : S.card ≤ (univ.filter fun w : Fin (k + 1) → Finset α => IsConf r w).card := by
      refine card_le_card_of_injOn (fun a => Fin.cons a.2 a.1) (fun a ha => ?_) fun a _ b _ hab => ?_
      · obtain ⟨h1, h2⟩ := mem_sigma.mp ha
        exact mem_filter.mpr ⟨mem_univ _, isConf_cons (mem_filter.mp h1).2 h2⟩
      · obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        obtain ⟨h1, h2⟩ := Fin.cons_injective2 hab
        subst h1 h2
        rfl
    refine le_trans ?_ h2
    rw [h1, pow_succ]
    have h3 : (Fintype.card α - (k + 1) * r).choose r ≤ (Fintype.card α - k * r).choose r := by
      refine Nat.choose_le_choose r (Nat.sub_le_sub_left ?_ _)
      exact Nat.mul_le_mul_right r (Nat.le_succ k)
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left h3 k).trans ih) h3

/-- The configurations that cover `x`. -/
def covers (I : Finset (Fin m)) (x : α) : Finset (Conf m r α) := univ.filter fun w => x ∈ cover I w.1

lemma covers_swap (I : Finset (Fin m)) (x y : α) :
    (covers I x : Finset (Conf m r α)).card ≤ (covers I y : Finset (Conf m r α)).card := by
  let σ := (Equiv.swap x y).toEmbedding
  let f (w : Conf m r α) : Conf m r α := ⟨fun i => (w.1 i).map σ, fun i => by rw [card_map]; exact w.2.1 i,
    fun i j h => (disjoint_map σ).mpr (w.2.2 i j h)⟩
  refine card_le_card_of_injOn f (fun w hw => ?_) fun w _ w' _ h => ?_
  · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, hi, mem_map.mpr ⟨x, hx, ?_⟩⟩⟩
    exact Equiv.swap_apply_left x y
  · apply Subtype.ext
    funext i
    have h1 := congrFun (congrArg Subtype.val h) i
    exact map_injective σ h1

/-- The probability that `x` is covered. -/
theorem covers_card (I : Finset (Fin m)) (x : α) :
    (covers I x : Finset (Conf m r α)).card * Fintype.card α = I.card * r * Fintype.card (Conf m r α) := by
  have h1 : ∑ y : α, (covers I y : Finset (Conf m r α)).card = ∑ w : Conf m r α, (cover I w.1).card := by
    simp only [covers, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  have h2 : ∑ y : α, (covers I y : Finset (Conf m r α)).card = Fintype.card α * (covers I x : Finset (Conf m r α)).card := by
    rw [sum_congr rfl fun y _ => le_antisymm (covers_swap I y x) (covers_swap I x y), sum_const, card_univ, smul_eq_mul]
  rw [mul_comm, ← h2, h1, sum_congr rfl fun w _ => cover_card I w.2, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- Lower bound for the logarithm of the number of configurations. -/
theorem log_conf_card {n m r : ℕ} (α : Type) [Fintype α] (hα : Fintype.card α = n) (hr : 0 < r)
    (h : 2 * ((m + 1) * r) ≤ n) :
    m * r * (Real.log (n / r) + 1 - (Real.log r + 1) / r - 2 * ((m + 1) * r) / n) ≤
      Real.log (Fintype.card (Conf m r α)) := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (by positivity) h
    exact_mod_cast this
  set N := n - m * r
  have hN : N - r + r = N := by
    refine Nat.sub_add_cancel ?_
    have : (m + 1) * r = m * r + r := by ring
    omega
  have h1 : ((N - r : ℕ) : ℝ) = n - (m + 1) * r := by
    have h2 : N - r + (m + 1) * r = n := by
      have : (m + 1) * r = m * r + r := by ring
      omega
    have h3 : ((N - r : ℕ) : ℝ) + (m + 1) * r = n := by exact_mod_cast h2
    linarith
  have hmr : ((m : ℝ) + 1) * r ≤ n / 2 := by
    have : 2 * (((m : ℝ) + 1) * r) ≤ n := by exact_mod_cast h
    linarith
  have hNr : (0 : ℝ) < (N - r : ℕ) := by rw [h1]; linarith
  -- one binomial coefficient
  have hchoose : ((N - r : ℕ) : ℝ) ^ r / r.factorial ≤ N.choose r := by
    have h2 := Nat.pow_sub_le_descFactorial N r
    have h3 : (N - r) ^ r ≤ N.descFactorial r := (Nat.pow_le_pow_left (by omega) r).trans h2
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h3
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast h3
  have hfact : Real.log r.factorial ≤ r * Real.log r - r + Real.log r + 1 := by
    have h2 : ∀ k : ℕ, 0 < k → Real.log k.factorial ≤ k * Real.log k - k + Real.log k + 1 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
        have h3 := ih hk0
        rw [Nat.factorial_succ]
        push_cast
        rw [Real.log_mul (by positivity) (by positivity)]
        have h4 : Real.log (k + 1) - Real.log k ≥ 1 / (k + 1) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          have h5 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (k + 1) / k by positivity)
          refine le_trans (le_of_eq ?_) h5
          field_simp
          ring
        have h6 : (k + 1) * (Real.log (k + 1) - Real.log k) ≥ 1 := by
          have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ k + 1 by positivity)
          rwa [mul_one_div_cancel (by positivity)] at this
        nlinarith
    exact h2 r hr
  have hlogc : r * (Real.log (n / r) + 1 - (Real.log r + 1) / r - 2 * ((m + 1) * r) / n) ≤ Real.log (N.choose r) := by
    have h2 := Real.log_le_log (by positivity) hchoose
    refine le_trans ?_ h2
    have e2 : Real.log (((N - r : ℕ) : ℝ) ^ r / r.factorial) = r * Real.log ((N - r : ℕ) : ℝ) - Real.log r.factorial := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    rw [e2, Real.log_div hn.ne' hrr.ne']
    have h3 : Real.log n - 2 * ((m + 1) * r) / n ≤ Real.log ((N - r : ℕ) : ℝ) := by
      set x := ((m : ℝ) + 1) * r / n
      have hx : x ≤ 1 / 2 := by
        rw [div_le_iff₀ hn]; linarith
      have hx0 : 0 ≤ x := by positivity
      have h4 : ((N - r : ℕ) : ℝ) = n * (1 - x) := by rw [h1]; simp only [x]; field_simp
      rw [h4, Real.log_mul hn.ne' (by linarith)]
      have h5 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - x by linarith)
      have h6 : 1 - (1 - x)⁻¹ ≥ -(2 * x) := by
        have h7 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
        linarith
      have h8 : 2 * (((m : ℝ) + 1) * r) / n = 2 * x := by simp only [x]; ring
      rw [h8]
      linarith
    have h9 : r * ((Real.log r + 1) / r) = Real.log r + 1 := by field_simp
    have h10 := mul_le_mul_of_nonneg_left h3 hrr.le
    nlinarith
  have hc0 : (0 : ℝ) < N.choose r := lt_of_lt_of_le (by positivity) hchoose
  have h2 := conf_card m r α
  rw [hα] at h2
  have h3 : ((N.choose r : ℝ)) ^ m ≤ Fintype.card (Conf m r α) := by exact_mod_cast h2
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  refine le_trans ?_ h4
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hlogc (Nat.cast_nonneg m)

end GrayFine.Contact
