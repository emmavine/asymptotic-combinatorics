module

public import RuskeySavage.Grid.Extremes.Cycle
public import RuskeySavage.Grid.Extremes.Chord

@[expose] public section

/-!
# The lemma on extreme ranks

No bound on the ranks or on `n` is used: the threshold is `n₀ = 0`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Extremes

open Finset SimpleGraph RuskeySavage

/-- A chord of `chords M G ∅`, with its ends named as in `ExtremeRanks`. -/
lemma chord_of_mem {n : ℕ} (X : Ctx n) {u v : V n} (hch : s(u, v) ∈ chords X.M X.G ∅)
    (hbb : s(u, v) ∈ wsupp (fun e => X.B e + movedW X.M X.k X.f e)) (hu : IsEvenV u)
    (hv : ¬ IsEvenV v) (hclean : CleanComp X.M X.G X.k u) : Chord X u v := by
  classical
  unfold chords at hch
  obtain ⟨hfree, a, b, hab, hends, _⟩ := mem_filter.1 hch
  refine ⟨hfree, ?_, hbb, hu, hv, hclean⟩
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hends
  · exact ⟨hends.1.symm, hends.2.2.1, hends.2.1, hends.2.2.2.symm'⟩

/-- **The lemma on extreme ranks**. -/
theorem stepExtremes : Combined.StepExtremes := by
  intro c C _ _
  refine ⟨0, fun n _ M f G₀ B Sat k hmax hdata G hsub hdeg => ?_⟩
  let X : Ctx n := ⟨c, C, M, f, G₀, B, Sat, k, G, hmax, hdata, hsub, hdeg⟩
  exact
    { cycle_lt := fun _ hc hclean => cycle_lt X hc hclean
      cycle_top := fun _ hc hclean _ hg => cycle_top X hc hclean hg
      cycle_bottom := fun _ hc hclean _ hg => cycle_bottom X hc hclean hg
      chord_top := fun _ _ hch hbb hu hv hclean hcov _ hg =>
        (chord_of_mem X hch hbb hu hv hclean).top hcov hg
      chord_bottom := fun _ _ hch hbb hu hv hclean hcov _ hg =>
        (chord_of_mem X hch hbb hu hv hclean).bottom hcov hg }

end Combined.Extremes
