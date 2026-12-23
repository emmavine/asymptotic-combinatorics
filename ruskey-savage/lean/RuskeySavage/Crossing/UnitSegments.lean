module

public import Mathlib

@[expose] public section

/-!
# The crossing proposition: intervals laid end to end on a line, cut into unit segments

`v x ≥ 0` is the length of the interval of `x ∈ A`. `piece x k` is the length of its intersection with
`[k, k+1)`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Position of `t` clamped to `[l, r]`. -/
def cl (l r t : ℝ) : ℝ := max l (min r t)

lemma cl_mono (l r : ℝ) {s t : ℝ} (h : s ≤ t) : cl l r s ≤ cl l r t :=
  max_le_max le_rfl (min_le_min le_rfl h)

lemma cl_of_mem {l r t : ℝ} (h1 : l ≤ t) (h2 : t ≤ r) : cl l r t = t := by
  unfold cl; rw [min_eq_right h2, max_eq_right h1]

lemma cl_le_left {l r t : ℝ} (h : t ≤ l) : cl l r t = l := by
  unfold cl; exact max_eq_left ((min_le_right _ _).trans h)

lemma cl_ge_right {l r t : ℝ} (hlr : l ≤ r) (h : r ≤ t) : cl l r t = r := by
  unfold cl; rw [min_eq_left h, max_eq_right hlr]

/-- Total length. -/
def tot (A : Finset α) (v : α → ℝ) : ℝ := ∑ x ∈ A, v x

/-- Length of the `i`-th interval (zero beyond the end). -/
noncomputable def wid (A : Finset α) (v : α → ℝ) (i : ℕ) : ℝ :=
  if h : i < A.card then v (A.equivFin.symm ⟨i, h⟩).1 else 0

/-- Left end of the `i`-th interval. -/
noncomputable def cum (A : Finset α) (v : α → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, wid A v j

/-- Rank of `x`. -/
noncomputable def rk (A : Finset α) (x : α) : ℕ := if h : x ∈ A then A.equivFin ⟨x, h⟩ else 0

/-- Left and right end of the interval of `x`. -/
noncomputable def lo (A : Finset α) (v : α → ℝ) (x : α) : ℝ := cum A v (rk A x)
noncomputable def hi (A : Finset α) (v : α → ℝ) (x : α) : ℝ := cum A v (rk A x + 1)

variable {A : Finset α} {v : α → ℝ}

lemma wid_rk {x : α} (hx : x ∈ A) : wid A v (rk A x) = v x := by
  have h1 : rk A x = (A.equivFin ⟨x, hx⟩ : ℕ) := by unfold rk; rw [dif_pos hx]
  have h2 : rk A x < A.card := h1 ▸ (A.equivFin ⟨x, hx⟩).2
  unfold wid
  rw [dif_pos h2]
  have : (⟨rk A x, h2⟩ : Fin A.card) = A.equivFin ⟨x, hx⟩ := Fin.ext h1
  rw [this, Equiv.symm_apply_apply]

lemma hi_eq {x : α} (hx : x ∈ A) : hi A v x = lo A v x + v x := by
  unfold hi lo cum
  rw [sum_range_succ, wid_rk hx]

/-- Telescoping over the intervals. -/
lemma sum_tele (φ : ℝ → ℝ) : ∑ x ∈ A, (φ (hi A v x) - φ (lo A v x)) = φ (tot A v) - φ 0 := by
  have h1 : ∑ x ∈ A, (φ (hi A v x) - φ (lo A v x)) =
      ∑ i ∈ range A.card, (φ (cum A v (i + 1)) - φ (cum A v i)) := by
    rw [sum_range fun i => φ (cum A v (i + 1)) - φ (cum A v i)]
    rw [← sum_coe_sort]
    refine Fintype.sum_equiv A.equivFin _ _ fun x => ?_
    have : rk A x.1 = (A.equivFin x : ℕ) := by unfold rk; rw [dif_pos x.2]
    unfold hi lo
    rw [this]
  have h2 : cum A v A.card = tot A v := by
    unfold cum tot
    rw [sum_range, ← sum_coe_sort A]
    refine (Fintype.sum_equiv A.equivFin _ _ fun x => ?_).symm
    have h3 := wid_rk (v := v) x.2
    have : rk A x.1 = (A.equivFin x : ℕ) := by unfold rk; rw [dif_pos x.2]
    rw [← this, h3]
  rw [h1, sum_range_sub (fun i => φ (cum A v i)), h2]
  simp [cum]

lemma wid_nonneg (hv : ∀ x ∈ A, 0 ≤ v x) (i : ℕ) : 0 ≤ wid A v i := by
  unfold wid
  split_ifs with h
  · exact hv _ (A.equivFin.symm ⟨i, h⟩).2
  · exact le_rfl

lemma lo_nonneg (hv : ∀ x ∈ A, 0 ≤ v x) (x : α) : 0 ≤ lo A v x := by
  unfold lo cum
  exact sum_nonneg fun i _ => wid_nonneg hv i

lemma hi_le_tot (hv : ∀ x ∈ A, 0 ≤ v x) {x : α} (hx : x ∈ A) : hi A v x ≤ tot A v := by
  have h1 : rk A x < A.card := by
    unfold rk; rw [dif_pos hx]; exact (A.equivFin ⟨x, hx⟩).2
  have h2 : cum A v A.card = tot A v := by
    unfold cum tot
    rw [sum_range, ← sum_coe_sort A]
    refine (Fintype.sum_equiv A.equivFin _ _ fun x => ?_).symm
    have h3 := wid_rk (v := v) x.2
    have : rk A x.1 = (A.equivFin x : ℕ) := by unfold rk; rw [dif_pos x.2]
    rw [← this, h3]
  rw [← h2]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h1) fun _ _ _ => wid_nonneg hv _

/-- Length of the intersection of the interval of `x` with `[k, k+1)`. -/
noncomputable def piece (A : Finset α) (v : α → ℝ) (k : ℕ) (x : α) : ℝ :=
  cl k (k + 1) (hi A v x) - cl k (k + 1) (lo A v x)

lemma piece_nonneg (hv : ∀ x ∈ A, 0 ≤ v x) (k : ℕ) {x : α} (hx : x ∈ A) : 0 ≤ piece A v k x := by
  unfold piece
  have := cl_mono (k : ℝ) (k + 1) (show lo A v x ≤ hi A v x by
    rw [hi_eq hx]; linarith [hv x hx])
  linarith

/-- The pieces of the first `K` segments add up to the intersection with `[0, K]`. -/
lemma sum_cl (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k ∈ range K, (cl k (k + 1) t - k) = cl 0 K t := by
  induction K with
  | zero =>
    rw [sum_range_zero, Nat.cast_zero]
    unfold cl; rw [min_eq_left ht, max_self]
  | succ K ih =>
    rw [sum_range_succ, ih]
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    push_cast
    rcases le_total t K with h | h
    · rw [cl_of_mem ht h, cl_le_left h, cl_of_mem ht (h.trans (by linarith))]; ring
    · rw [cl_ge_right hK h]
      rcases le_total t (K + 1) with h' | h'
      · rw [cl_of_mem h h', cl_of_mem ht h']; ring
      · rw [cl_ge_right (by linarith) h', cl_ge_right (by linarith) h']; ring

lemma sum_piece_k (hv : ∀ x ∈ A, 0 ≤ v x) {x : α} (hx : x ∈ A) :
    ∑ k ∈ range (⌊tot A v⌋₊ + 1), piece A v k x = v x := by
  set K := ⌊tot A v⌋₊ with hK
  have hlo := lo_nonneg hv x
  have hhi : hi A v x ≤ ((K + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (tot A v)
    rw [← hK] at this
    push_cast
    exact (hi_le_tot hv hx).trans this.le
  have hle : lo A v x ≤ hi A v x := by rw [hi_eq hx]; linarith [hv x hx]
  have e : ∀ k : ℕ, piece A v k x = (cl k (k + 1) (hi A v x) - k) - (cl k (k + 1) (lo A v x) - k) :=
    fun k => by unfold piece; ring
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_cl _ (hlo.trans hle), sum_cl _ hlo,
    cl_of_mem (hlo.trans hle) hhi, cl_of_mem hlo (hle.trans hhi), hi_eq hx]
  ring

lemma tot_nonneg (hv : ∀ x ∈ A, 0 ≤ v x) : 0 ≤ tot A v := sum_nonneg hv

/-- A full segment has length one, the last one the fractional part. -/
lemma sum_piece_x (hv : ∀ x ∈ A, 0 ≤ v x) {k : ℕ} (hk : k ≤ ⌊tot A v⌋₊) :
    ∑ x ∈ A, piece A v k x = if k < ⌊tot A v⌋₊ then 1 else tot A v - ⌊tot A v⌋₊ := by
  have h0 := tot_nonneg hv
  have hfl := Nat.floor_le h0
  unfold piece
  rw [sum_tele (cl k (k + 1)), cl_le_left (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  split_ifs with h
  · have h1 : ((k + 1 : ℕ) : ℝ) ≤ tot A v := (Nat.cast_le.2 h).trans hfl
    push_cast at h1
    rw [cl_ge_right (by linarith) h1]; ring
  · have h1 : k = ⌊tot A v⌋₊ := le_antisymm hk (not_lt.1 h)
    have h2 := Nat.lt_floor_add_one (tot A v)
    rw [h1, cl_of_mem hfl h2.le]

/-- Few intervals of length at least `δ` meet a segment. -/
lemma card_meet_le (hv : ∀ x ∈ A, 0 ≤ v x) (hv1 : ∀ x ∈ A, v x ≤ 1) (k : ℕ) {δ : ℝ}
    (S : Finset α) (hS : S ⊆ A) (hp : ∀ x ∈ S, 0 < piece A v k x) (hδ : ∀ x ∈ S, δ ≤ v x) :
    (S.card : ℝ) * δ ≤ 3 := by
  set φ := cl ((k : ℝ) - 1) (k + 2) with hφ
  have h1 : ∀ x ∈ S, v x ≤ φ (hi A v x) - φ (lo A v x) := by
    intro x hx
    have hxA := hS hx
    have hpx := hp x hx
    have hhi := hi_eq (v := v) hxA
    have h1 := hv1 x hxA
    have h2 : (k : ℝ) < hi A v x := by
      by_contra h
      push Not at h
      unfold piece at hpx
      rw [cl_le_left h, cl_le_left (by rw [hhi] at h; linarith [hv x hxA])] at hpx
      linarith
    have h3 : lo A v x < (k : ℝ) + 1 := by
      by_contra h
      push Not at h
      unfold piece at hpx
      rw [cl_ge_right (by linarith) h,
        cl_ge_right (by linarith) (by rw [hhi]; linarith [hv x hxA])] at hpx
      linarith
    rw [hφ, cl_of_mem (by linarith) (by linarith), cl_of_mem (by linarith) (by linarith), hhi]
    linarith
  have h2 : ∑ x ∈ A, (φ (hi A v x) - φ (lo A v x)) ≤ 3 := by
    rw [sum_tele φ]
    have e1 : φ (tot A v) ≤ k + 2 := max_le (by linarith) (min_le_left _ _)
    have e2 : (k : ℝ) - 1 ≤ φ 0 := le_max_left _ _
    linarith
  calc (S.card : ℝ) * δ = ∑ _x ∈ S, δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, (φ (hi A v x) - φ (lo A v x)) := sum_le_sum fun x hx => (hδ x hx).trans (h1 x hx)
    _ ≤ ∑ x ∈ A, (φ (hi A v x) - φ (lo A v x)) := sum_le_sum_of_subset_of_nonneg hS fun x hx _ => by
        have := cl_mono ((k : ℝ) - 1) (k + 2) (show lo A v x ≤ hi A v x by
          rw [hi_eq hx]; linarith [hv x hx])
        rw [hφ]; linarith
    _ ≤ 3 := h2

/-- An interval of length less than one meets at most two segments. -/
lemma card_segments_le (hv : ∀ x ∈ A, 0 ≤ v x) {x : α} (hx : x ∈ A) (h1 : v x < 1) (R : Finset ℕ)
    (hR : ∀ k ∈ R, 0 < piece A v k x) : R.card ≤ 2 := by
  have hlo := lo_nonneg hv x
  have hhi := hi_eq (v := v) hx
  have hsub : R ⊆ {⌊lo A v x⌋₊, ⌊lo A v x⌋₊ + 1} := by
    intro k hk
    have hp := hR k hk
    have h2 : (k : ℝ) < hi A v x := by
      by_contra h
      push Not at h
      unfold piece at hp
      rw [cl_le_left h, cl_le_left (by rw [hhi] at h; linarith [hv x hx])] at hp
      linarith
    have h3 : lo A v x < (k : ℝ) + 1 := by
      by_contra h
      push Not at h
      unfold piece at hp
      rw [cl_ge_right (by linarith) h,
        cl_ge_right (by linarith) (by rw [hhi]; linarith [hv x hx])] at hp
      linarith
    have h4 := Nat.floor_le hlo
    have h5 := Nat.lt_floor_add_one (lo A v x)
    have h6 : ⌊lo A v x⌋₊ < k + 1 := by
      exact_mod_cast (show ((⌊lo A v x⌋₊ : ℕ) : ℝ) < k + 1 by linarith)
    have h7 : k < ⌊lo A v x⌋₊ + 2 := by
      exact_mod_cast (show (k : ℝ) < ⌊lo A v x⌋₊ + 2 by linarith)
    rw [mem_insert, mem_singleton]; omega
  exact (card_le_card hsub).trans card_le_two

end Combined.Proofs.Cr
