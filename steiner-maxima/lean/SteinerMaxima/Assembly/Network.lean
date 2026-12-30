module

public import SteinerMaxima.Assembly.Skeleton

@[expose] public section

/-! Extend an arbitrary prescribed seed while retaining the packing estimates. -/

namespace SteinerMaxima.Assembly

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Directions SteinerMatchings.Sectors
open SteinerMatchings.Localization (bracket)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {S : Finset (Vec (Fin n))} {H : Finset (Fin n)} {w : Laws.Table d n}
  {α ε b ξ B : ℝ} {E : System n}

/-- Seed-preserving variant of SteinerMatchings.Directions.maximal_net. -/
theorem maximal_extension (hw : Laws.Balanced w) (hn : 0 < n) (hd : 3 ≤ d)
    (g : Accuracy ε b ξ) {seed : Finset (Vec (Fin n))} (hseed : Net w ε seed) :
    ∃ S, seed ⊆ S ∧ Net w ε S ∧ ∀ v, Peak w ε v → ∃ u ∈ axes S, 1/2 < ‖herm u v‖ := by
  let R := (range (2*n+1)).filter (fun j => ∃ A, seed ⊆ A ∧ Net w ε A ∧ A.card = j)
  have he : R.Nonempty := ⟨seed.card,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ.mpr (hseed.size_nat hw hn hd g)),seed,Subset.rfl,hseed,rfl⟩⟩
  obtain ⟨A,hsub,hA,hcard⟩ := (mem_filter.mp (max'_mem R he)).2
  refine ⟨A,hsub,hA,?_⟩
  intro v hv
  by_contra! hno
  have ha := hA.add hv hno
  have hr : (insert v A).card ∈ R := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ.mpr (ha.size_nat hw hn hd g)),_,
      hsub.trans (subset_insert _ _),ha,rfl⟩
  have hv' : v ∉ A := by
    intro hm
    have hu := hno v (mem_insert_of_mem hm)
    rw [herm_self,hv.unit,Complex.ofReal_one,norm_one] at hu
    norm_num at hu
  have hu : (insert v A).card ≤ R.max' he := le_max' R _ hr
  rw [card_insert_of_notMem hv',hcard] at hu
  omega

/-- Seed-preserving variant of SteinerMatchings.Directions.cover. -/
theorem extension : Extension := by
  intro j m W e a x hw hs hn hd g seed hseed
  obtain ⟨A,hsub,hA,hm⟩ := maximal_extension hw hn hd g hseed
  refine ⟨A,hsub,hA,?_⟩
  intro z hz he
  obtain ⟨v,hv,hzv⟩ := capture hw hs hn hd hz he (by linarith [g.small]) g.split g.thin
  obtain ⟨u,hu,huv⟩ := hm v hv
  have hp := hA.axis hw hs hn hd g.positive.le hu
  have hc := (split_overlap hw hn hd hp.unit hv.unit hp.high_abs hv.high_abs g.split).2 huv.le
  exact ⟨u,hu,overlap_triangle hp.unit hv.unit hz hzv hc⟩

end

end SteinerMaxima.Assembly
