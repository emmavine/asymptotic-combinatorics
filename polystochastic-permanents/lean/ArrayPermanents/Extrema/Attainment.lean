module

public import ArrayPermanents.Extrema.Skeleton
public import ArrayPermanents.Law.Basic

@[expose] public section

/-! Compactness and existence of a maximizer at every positive order. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

theorem uniform_polystochastic (d : ℕ) (hn : 0 < n) :
    Polystochastic (fun _ : Cell d n => 1 / (n:ℝ)) := by
  refine ⟨fun _ => by positivity,fun i x => ?_⟩
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp [hn']

theorem closed_constraints (d n : ℕ) : IsClosed {w : Weights d n | Polystochastic w} := by
  have he : {w : Weights d n | Polystochastic w} =
      (⋂ x : Cell d n, {w | 0 ≤ w x}) ∩
        (⋂ i : Fin d, ⋂ x : Cell d n,
          {w | (∑ a, w (Function.update x i a)) = 1}) := by
    ext w
    simp only [Set.mem_setOf,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨h.nonneg,h.line⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  refine IsClosed.inter (isClosed_iInter fun x =>
    isClosed_le continuous_const (continuous_apply x)) ?_
  exact isClosed_iInter fun i => isClosed_iInter fun x =>
    isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply _) continuous_const

theorem compact_constraints (hd : 0 < d) (n : ℕ) :
    IsCompact {w : Weights d n | Polystochastic w} := by
  refine (isCompact_Icc (a := (0 : Weights d n)) (b := 1)).of_isClosed_subset
    (closed_constraints d n) ?_
  intro w hw
  change Polystochastic w at hw
  exact ⟨hw.nonneg,hw.le_one hd⟩

theorem continuous_value (d n : ℕ) : Continuous (value (d:=d) (n:=n)) := by
  unfold value permanent
  fun_prop

theorem attained (hd : 0 < d) : Attained d := by
  intro n hn
  obtain ⟨w,hw,h⟩ := (compact_constraints hd n).exists_isMaxOn
    ⟨_,uniform_polystochastic d hn⟩ (continuous_value d n).continuousOn
  exact ⟨w,hw,fun v hv => h hv⟩

end

end ArrayPermanents.Extrema
