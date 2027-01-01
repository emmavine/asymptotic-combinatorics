module

public import BlockLaws.High.Isolation

@[expose] public section

/-!
# Deterministic choice of rows

The score subtracts collisions in both directions. Each successive row
is chosen by averaging over all candidates, charging a penalty to rows
that were already selected.
-/

namespace BlockLaws.High

open Finset

noncomputable section

variable {n D l : ℕ} {L δ : ℝ} {A : Array3 n D} {v : Mark D}

def score (A : Array3 n D) (v : Mark D) (S : Finset (Fin n)) : ℝ :=
  ∑ x ∈ S, (rowCount A v x - ∑ w ∈ S, overlap A x w)

def gain (A : Array3 n D) (v : Mark D) (L : ℝ) (S : Finset (Fin n)) (x : Fin n) : ℝ :=
  rowCount A v x - 2 * (∑ w ∈ S, overlap A w x) - if x ∈ S then L*n else 0

theorem score_insert (A : Array3 n D) (v : Mark D) (L : ℝ)
    {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) :
    score A v (insert x S) = score A v S + gain A v L S x := by
  have he : (∑ w ∈ S, overlap A x w) = ∑ w ∈ S, overlap A w x :=
    sum_congr rfl fun w _ => overlap_symm x w A
  unfold score gain
  simp only [sum_insert hx, if_neg hx, overlap_diag, he, sum_sub_distrib, sum_add_distrib]
  ring

theorem gain_selected (hA : Bounded A L) (hv : v ≠ 0)
    {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) : gain A v L S x ≤ 0 := by
  rw [gain, if_pos hx]
  have hnn : 0 ≤ ∑ w ∈ S, overlap A w x := sum_nonneg fun _ _ => overlap_nn _ _ _
  linarith [rowCount_le x hA hv]

theorem total_gain (hA : Bounded A L) (S : Finset (Fin n)) (v : Mark D) :
    occurrences A v - S.card * (L + 2 * L^2) * n ≤ ∑ x, gain A v L S x := by
  have h : (∑ x, ∑ w ∈ S, overlap A w x) ≤ (S.card:ℝ) * (L^2 * n) := by
    rw [sum_comm]
    exact (sum_le_sum (fun w _ => total_overlap w hA)).trans_eq (by simp)
  have he : (∑ x : Fin n, if x ∈ S then L*n else 0) = (S.card:ℝ) * (L*n) := by
    rw [sum_ite_mem_eq S (fun _ => L*n)]
    simp
  unfold gain
  rw [sum_sub_distrib, sum_sub_distrib, he, ← mul_sum, rowCount_sum]
  linarith

theorem sufficient_reserve (hδ : 0 < δ) (hn : reserve L δ * l ≤ n) :
    (l:ℝ) * (L + 2 * L^2) * n ≤ δ * (n:ℝ)^2 / 2 := by
  have h := (mul_le_mul_of_nonneg_right
    (le_max_right (2:ℝ) (2 * (L + 2 * L^2) / δ)) (Nat.cast_nonneg (α := ℝ) l)).trans hn
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

theorem exists_gain (hδ : 0 < δ) (hA : Bounded A L) (hv : v ≠ 0)
    (hf : δ * (n:ℝ)^2 ≤ occurrences A v) (hn : 0 < (n:ℝ))
    {S : Finset (Fin n)} (hs : reserve L δ * S.card ≤ n) :
    ∃ x ∉ S, δ * n / 2 ≤ gain A v L S x := by
  have hn' : 0 < n := by exact_mod_cast hn
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn'⟩,mem_univ _⟩
  obtain ⟨x, _, hx⟩ := exists_max_image univ (gain A v L S) hne
  have hsum : (∑ w, gain A v L S w) ≤ (n:ℝ) * gain A v L S x :=
    (sum_le_sum hx).trans_eq (by simp)
  have hx' : δ * n / 2 ≤ gain A v L S x := by
    apply le_of_mul_le_mul_left _ hn
    linarith [total_gain hA S v, sufficient_reserve hδ hs]
  refine ⟨x, ?_, hx'⟩
  intro hxs
  have hpos : 0 < δ * n / 2 := by positivity
  exact not_lt.mpr (gain_selected hA hv hxs) (hpos.trans_le hx')

theorem select_score (hδ : 0 < δ) (hA : Bounded A L) (hv : v ≠ 0)
    (hf : δ * (n:ℝ)^2 ≤ occurrences A v) (hn : reserve L δ * l ≤ n) :
    ∃ S : Finset (Fin n), S.card = l ∧ (l:ℝ) * (δ * n / 2) ≤ score A v S := by
  induction l with
  | zero => exact ⟨∅, by simp, by simp [score]⟩
  | succ l ih =>
    have hn' : reserve L δ * l ≤ n := by
      refine le_trans ?_ hn
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ l) (reserve_pos L δ).le
    obtain ⟨S,hS,hsc⟩ := ih hn'
    obtain ⟨x,hx,hg⟩ := exists_gain hδ hA hv hf (size_pos (by omega) hn)
      (S := S) (by rwa [hS])
    refine ⟨insert x S, by rw [card_insert_of_notMem hx,hS], ?_⟩
    rw [score_insert A v L hx, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add hsc hg

theorem select_rows (hδ : 0 < δ) (hA : Bounded A L) (hv : v ≠ 0)
    (hf : δ * (n:ℝ)^2 ≤ occurrences A v) (hn : reserve L δ * l ≤ n) :
    ∃ S : Finset (Fin n), S.card = l ∧
      (l:ℝ) * (δ * n / 2) ≤ ∑ x ∈ S, reward A v S x := by
  obtain ⟨S,hS,hsc⟩ := select_score hδ hA hv hf hn
  exact ⟨S,hS,hsc.trans (sum_le_sum fun x _ => row_score_le S x A hv)⟩

end
end BlockLaws.High
