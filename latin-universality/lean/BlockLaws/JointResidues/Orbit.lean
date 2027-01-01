module

public import BlockLaws.Exact.Exchange

@[expose] public section

namespace BlockLaws.JointResidues

open Finset Filter
open scoped Topology

variable {n D i j k : ℕ}

noncomputable section


variable {s : Sizes i}

theorem transitive {X Y : Paint n i} (hx : Fits s X) (hy : Fits s Y) :
    ∃ σ : Equiv.Perm (Fin n), Y ∘ σ = X := by
  let e (c : Colour i) : {x // X x = c} ≃ {x // Y x = c} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype,Fintype.card_subtype]
      exact congrFun (hx.trans hy.symm) c)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

def orbit (f : Paint n i → ℝ) (X : Paint n i) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), f (X ∘ σ)

theorem orbit_constant (f : Paint n i → ℝ) {X Y : Paint n i}
    (hx : Fits s X) (hy : Fits s Y) : orbit f X = orbit f Y := by
  obtain ⟨σ,rfl⟩ := transitive hx hy
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => f (Y ∘ τ))

theorem orbit_mean (s : Sizes i) (f : Paint n i → ℝ) :
    avg (uniform n s) (orbit f) =
      (Fintype.card (Equiv.Perm (Fin n)):ℝ) * avg (uniform n s) f := by
  unfold orbit
  rw [Exposure.avg_sum]
  simp_rw [Exact.reindex s _ f]
  simp

/-- An equivariant map that sends one entire fiber into the other preserves
the uniform law, without an injectivity assumption. -/
theorem pushforward {v : Sizes j} (hs : (∑ c, s c) = n) (hv : (∑ c, v c) = n)
    (g : Paint n i → Paint n j) (hg : ∀ X, Fits s X → Fits v (g X))
    (he : ∀ X (σ : Equiv.Perm (Fin n)), g (X ∘ σ) = g X ∘ σ)
    (f : Paint n j → ℝ) :
    avg (uniform n s) (fun X => f (g X)) = avg (uniform n v) f := by
  obtain ⟨Y,hy⟩ := Exact.exists_fit hv
  apply mul_left_cancel₀ (show (Fintype.card (Equiv.Perm (Fin n)):ℝ) ≠ 0 by positivity)
  rw [← orbit_mean, ← orbit_mean]
  calc
    _ = avg (uniform n s) (fun _ => orbit f Y) := by
      apply Exact.avg_uniform_congr
      intro X hx
      rw [← orbit_constant f (hg X hx) hy]
      exact sum_congr rfl fun σ _ => congrArg f (he X σ)
    _ = orbit f Y := Exposure.avg_const (Exact.uniform_law hs) _
    _ = avg (uniform n v) (fun _ => orbit f Y) :=
      (Exposure.avg_const (Exact.uniform_law hv) _).symm
    _ = _ := Exact.avg_uniform_congr fun _ hx => orbit_constant f hy hx

end
end BlockLaws.JointResidues
