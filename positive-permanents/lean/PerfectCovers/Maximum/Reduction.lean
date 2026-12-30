module

public import PerfectCovers.Maximum.Statement
public import PerfectCovers.Groups.Comparison

@[expose] public section

/-! At the non-exceptional orders every maximizing square is an admissible table. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Maximum

variable {n : ℕ} {L A : Square n}

theorem universal (h : UpperBound) : UniversalUpper := by
  intro δ hd
  obtain ⟨C,hC,N,hN,h⟩ := h
  obtain ⟨M,hM⟩ := exists_nat_ge ((C/δ)^2)
  refine ⟨max N M,by omega,?_⟩
  intro m hm S hS
  have hp : 0 < m := by omega
  have he : C/δ ≤ Real.sqrt m :=
    Real.le_sqrt_of_sq_le (hM.trans (by exact_mod_cast (show M ≤ m by omega)))
  have ht : C/Real.sqrt m ≤ δ := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hd).mp he
  exact ((h m (by omega)).1 S hS).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Groups.top_pos hp).le)

theorem example_of_sharp (h : LatinSharp) : NearExample := by
  intro δ hd
  obtain ⟨N,hN,h⟩ := h δ hd
  refine ⟨N,hN,?_⟩
  intro m hm ha
  obtain ⟨S,hS,hb⟩ := h m hm ha
  exact ⟨S,hS,by linarith [(abs_le.mp hb).1]⟩

theorem maximal_exists (hL : IsLatin L) : ∃ A : Square n, Maximizes A := by
  let S := (univ : Finset (Square n)).filter IsLatin
  have h : S.Nonempty := ⟨L,mem_filter.mpr ⟨mem_univ _,hL⟩⟩
  obtain ⟨A,ha,hm⟩ := S.exists_max_image (fun M => count M n) h
  exact ⟨A,(mem_filter.mp ha).2,fun M hM => hm M (mem_filter.mpr ⟨mem_univ _,hM⟩)⟩

theorem exact_reduction (hl : NearExample) (hf : ForwardStability) (hs : StrictLoss) :
    AdmissibleMaximizers := by
  obtain ⟨r,hr,M,hM,g⟩ := hs
  obtain ⟨η,he,_,N,hN,h⟩ := hf r hr
  obtain ⟨P,hP,k⟩ := hl η he
  refine ⟨max M (max N P),by omega,?_⟩
  intro m hm ha
  obtain ⟨S,hS,hb⟩ := k m (by omega) ha
  refine ⟨maximal_exists hS,?_⟩
  intro T hT
  have hc : (count S m:ℝ) ≤ (count T m:ℝ) := by exact_mod_cast hT.2 S hS
  obtain ⟨A,hA,hD⟩ := h m (by omega) T hT.1 (hb.trans hc)
  rcases Nat.eq_zero_or_pos (editDistance T A) with ht|ht
  · rw [zero_distance ht]
    exact hA
  · exact False.elim ((not_lt.mpr (hT.2 A hA.latin)) (g m (by omega) T A hT.1 hA ht hD))

end Maximum

end

end PerfectCovers
