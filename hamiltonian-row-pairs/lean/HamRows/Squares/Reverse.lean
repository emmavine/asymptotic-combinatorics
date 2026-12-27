module

public import HamRows.Steps

/-!
# The sum of the squares and the reversal of the rows

* `rev_close`: the law of the first `m` rows under the row by row construction and the law of the same rows in the reverse order are at
  distance at most `4 tvDist` (both are close to the uniform law, for which the rows are exchangeable);
* `PhiL_eq`, `PhiL_reverse`: the sum of the squares, and the same sum for the reversed rows: the row `s` is compared with the following
  rows `r > s`, with the coefficients `ref u m r s = u (m - 1 - r) (m - 1 - s)`.
-/

@[expose] public section

namespace HamRows.Squares

open Finset Equiv Intercalates
open Intercalates.Assembly
open Schedules (Kern)
open scoped Classical

noncomputable section

variable {n : ℕ}

/-! ## The indicator -/

theorem hamI_symm (σ τ : Perm (Fin n)) : hamI σ τ = hamI τ σ := by
  unfold hamI
  refine if_congr ⟨fun h c d => ?_, fun h c d => ?_⟩ rfl rfl
  · have : τ⁻¹ * σ = (σ⁻¹ * τ)⁻¹ := by rw [mul_inv_rev, inv_inv]
    rw [this]; exact Perm.sameCycle_inv.2 (h c d)
  · have : σ⁻¹ * τ = (τ⁻¹ * σ)⁻¹ := by rw [mul_inv_rev, inv_inv]
    rw [this]; exact Perm.sameCycle_inv.2 (h c d)

theorem hamI_nonneg (σ τ : Perm (Fin n)) : 0 ≤ hamI σ τ := by unfold hamI; split_ifs <;> norm_num
theorem hamI_le_one (σ τ : Perm (Fin n)) : hamI σ τ ≤ 1 := by unfold hamI; split_ifs <;> norm_num
theorem hamI_sq (σ τ : Perm (Fin n)) : hamI σ τ ^ 2 = hamI σ τ := by unfold hamI; split_ifs <;> norm_num

/-! ## The reversal of the first rows -/

theorem row_reverse {h : List (Perm (Fin n))} {i : ℕ} (hi : i < h.length) : row h.reverse i = row h (h.length - 1 - i) := by
  unfold row
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; exact hi), List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]

/-- The permutation of the rows which reverses the first `m`. -/
def flip_ (n m : ℕ) (hm : m ≤ n) : Perm (Fin n) :=
  Function.Involutive.toPerm (fun i => if h : (i : ℕ) < m then ⟨m - 1 - i, by omega⟩ else i) fun i => by
    by_cases h : (i : ℕ) < m
    · have h2 : m - 1 - (i : ℕ) < m := by omega
      refine Fin.ext ?_
      simp only [dif_pos h, dif_pos h2]
      omega
    · simp only [dif_neg h]

theorem get_rounds {t j : ℕ} (F : Fin n → Perm (Fin n)) (hj : j < (rounds t F).length) : (rounds t F)[j] = ext F j := by
  simp [rounds]

theorem rounds_flip {m : ℕ} (hm : m ≤ n) (F : Fin n → Perm (Fin n)) : rounds m (F ∘ flip_ n m hm) = (rounds m F).reverse := by
  refine List.ext_getElem (by rw [List.length_reverse, length_rounds, length_rounds]) fun i h1 h2 => ?_
  have hi : i < m := by rwa [length_rounds] at h1
  rw [List.getElem_reverse, get_rounds, get_rounds, length_rounds]
  rw [ext_of_lt _ (hi.trans_le hm), ext_of_lt _ (by omega : m - 1 - i < n), Function.comp_apply]
  congr 1
  refine Fin.ext ?_
  change ((if h : i < m then (⟨m - 1 - i, _⟩ : Fin n) else ⟨i, _⟩ : Fin n) : ℕ) = _
  rw [dif_pos hi]

theorem EU_reverse {m : ℕ} (hm : m ≤ n) (f : List (Perm (Fin n)) → ℝ) :
    EU n (fun F => f (rounds m F).reverse) = EU n fun F => f (rounds m F) := by
  rw [← EU_comp_perm (flip_ n m hm) fun F => f (rounds m F)]
  simp only [rounds_flip hm]

theorem rev_close {m : ℕ} (hm : m ≤ n) (f : List (Perm (Fin n)) → ℝ) (hf : ∀ h, |f h| ≤ 1) :
    |(qKern n).E m f [] - (qKern n).E m (fun h => f h.reverse) []| ≤ 4 * LatinSeq.tvDist n m := by
  have a := norm_EU_sub_le hm f hf
  have b := norm_EU_sub_le hm (fun h => f h.reverse) fun h => hf _
  rw [EU_reverse hm f] at b
  rw [Real.norm_eq_abs] at a b
  have a := abs_le.1 a
  have b := abs_le.1 b
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The sum of the squares -/

/-- The reversed coefficients. -/
def ref (u : ℕ → ℕ → ℝ) (m r s : ℕ) : ℝ := u (m - 1 - r) (m - 1 - s)

/-- `D_s`: the centred number of the rows `r > s` which form a Hamiltonian pair with the row `s`. -/
def Dd (a : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) (s : ℕ) : ℝ :=
  ∑ r ∈ range h.length, if s < r then a r s * (hamI (row h s) (row h r) - Real.exp 1 / n) else 0

theorem PhiL_eq (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) :
    PhiL u h = (∑ s ∈ range h.length, (∑ r ∈ range s, u r s * (hamI (row h r) (row h s) - Real.exp 1 / n)) ^ 2) / Vu u h.length n := by
  unfold PhiL
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  have len : (h.take s).length = s := by rw [List.length_take]; omega
  congr 1
  unfold Yu
  rw [len, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [row_take (mem_range.1 hr)]; ring

theorem sum_lt_ite (f : ℕ → ℝ) {s m : ℕ} (hs : s ≤ m) : ∑ r ∈ range s, f r = ∑ r ∈ range m, if r < s then f r else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext r; rw [mem_filter, mem_range, mem_range]; omega

/-- Reversal of a double sum over the pairs `r < s`. -/
theorem reflect_pairs (f : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (m : ℕ) :
    ∑ s ∈ range m, g (∑ r ∈ range s, f r s) = ∑ s ∈ range m, g (∑ r ∈ range m, if s < r then f (m - 1 - r) (m - 1 - s) else 0) := by
  rw [← sum_range_reflect (fun s => g (∑ r ∈ range s, f r s)) m]
  refine sum_congr rfl fun s hs => congrArg g ?_
  have hs := mem_range.1 hs
  rw [sum_lt_ite (fun r => f r (m - 1 - s)) (by omega : m - 1 - s ≤ m), ← sum_range_reflect]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.1 hr
  exact if_congr (by omega) rfl rfl

theorem PhiL_reverse (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) :
    PhiL u h.reverse = (∑ s ∈ range h.length, Dd (ref u h.length) h s ^ 2) / Vu u h.length n := by
  rw [PhiL_eq, List.length_reverse]
  congr 1
  rw [reflect_pairs (fun r s => u r s * (hamI (row h.reverse r) (row h.reverse s) - Real.exp 1 / n)) (fun x => x ^ 2)]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  congr 1
  unfold Dd
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.1 hr
  refine if_congr Iff.rfl ?_ rfl
  rw [row_reverse (by omega), row_reverse (by omega), show h.length - 1 - (h.length - 1 - r) = r by omega,
    show h.length - 1 - (h.length - 1 - s) = s by omega, hamI_symm]
  rfl

theorem Vu_reverse (u : ℕ → ℕ → ℝ) (m n : ℕ) :
    Vu u m n = Real.exp 1 / n * ∑ r ∈ range m, ∑ s ∈ range r, ref u m r s ^ 2 := by
  unfold Vu
  congr 1
  rw [reflect_pairs (fun r s => u r s ^ 2) (fun x => x) m, sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_lt_ite _ (mem_range.1 hr).le]
  rfl

end

end HamRows.Squares
