module

public import LatinPlexes.SliceLimit.Factors
public import LatinPlexes.Stationary.Conclusion

@[expose] public section

/-! A uniform two-hole estimate from the full-size flat-slice bound. -/

namespace LatinPlexes.SliceLimit

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {N : ℕ} {a b : Fin N} {i : Fin 3} {T : Array3 N}

open LatinPlexes.SliceRedistribution LatinPlexes.SliceCounting

variable {k h : ℕ}

/-- The order threshold in the full-size estimate is independent of the two indices. -/
theorem of_slice (hs : SliceInput) : HoleBound := by
  intro h hh ε he
  let δ := ε * Real.exp (-6) / cost h
  have hc := cost_pos h
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ * cost h = ε * Real.exp (-6) := div_mul_cancel₀ _ hc.ne'
  obtain ⟨M,hM⟩ := hs δ hd
  refine ⟨max M (2*h),?_⟩
  intro N hn T ht i a b hab
  obtain ⟨hm,hk⟩ := max_le_iff.mp hn
  have hn' : 4 ≤ N := by omega
  have hp : 0 < N := by omega
  have hp' : (0:ℝ) < N := by exact_mod_cast hp
  let S := slices i a b T
  have hfull : permanent S N ≤ δ * N * latinFactor N N :=
    hM N hm S (poly hn' hab ht i) (uniform i a b T)
  have hc' := comparison hn' (show h ≤ N by omega) ht hab i
  have hret := retention_bound hn' (Nat.sub_le N h)
  have ht' := mass_nonneg ht (N-h) i a b
  change (N:ℝ) * mass (N-h) i a b T ≤ ε * latinFactor N (N-h)
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) * Real.exp (-6) by positivity)
  calc
    _ = (N:ℝ)^2 * Real.exp (-6) * mass (N-h) i a b T := by ring
    _ ≤ (N:ℝ)^2 * retention N ^ (N-h) * mass (N-h) i a b T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hret (sq_nonneg _)) ht'
    _ ≤ ((N:ℝ)^2)^h * permanent S N := hc'
    _ ≤ ((N:ℝ)^2)^h * (δ * N * latinFactor N N) :=
      mul_le_mul_of_nonneg_left hfull (by positivity)
    _ = δ * N * (((N:ℝ)^2)^h * latinFactor N N) := by ring
    _ ≤ δ * N * (cost h * latinFactor N (N-h)) :=
      mul_le_mul_of_nonneg_left (scale_bound hp hk) (by positivity)
    _ = δ * cost h * (N * latinFactor N (N-h)) := by ring
    _ = _ := by rw [hd']; ring

theorem bound : HoleBound := of_slice StationaryResults.slice_input

end

end LatinPlexes.SliceLimit
