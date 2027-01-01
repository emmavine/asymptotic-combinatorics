module

public import ProperPlex.Selection.Reserve
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n k K : ℕ} {ok : ℕ → Prop}
  {D G : Finset E} {θ : ι → V → ℝ} {δ : ι → E → ℝ}

def evalRow (A : E → Finset V) (q : ℕ) (δ : ι → E → ℝ)
    (x : ι → ℝ) (f : E) : ℝ := ∑ i, x i * psi A q (δ i) f

def relations (A : E → Finset V) (q : ℕ) (G : Finset E) (δ : ι → E → ℝ) :
    Submodule ℝ (ι → ℝ) where
  carrier := {x | ∀ f ∈ G, ∀ g ∈ G, evalRow A q δ x f = evalRow A q δ x g}
  zero_mem' := by simp [evalRow]
  add_mem' := by
    intro x y hx hy f hf g hg
    have hu (e) : evalRow A q δ (x+y) e = evalRow A q δ x e + evalRow A q δ y e := by
      simp [evalRow,add_mul,sum_add_distrib]
    rw [hu,hu,hx f hf g hg,hy f hf g hg]
  smul_mem' := by
    intro t x hx f hf g hg
    have hu (e) : evalRow A q δ (t • x) e = t * evalRow A q δ x e := by
      simp [evalRow,mul_assoc,mul_sum]
    rw [hu,hu,hx f hf g hg]

def relDim (A : E → Finset V) (q : ℕ) (G : Finset E) (δ : ι → E → ℝ) : ℕ :=
  Module.finrank ℝ (relations A q G δ)

theorem relDim_le (A : E → Finset V) (q : ℕ) (G : Finset E) (δ : ι → E → ℝ) :
    relDim A q G δ ≤ Fintype.card ι := by
  simpa only [relDim,Module.finrank_pi] using (relations A q G δ).finrank_le

theorem mem_relations (A : E → Finset V) (q : ℕ) (G : Finset E)
    (δ : ι → E → ℝ) (a : ι → ℤ) :
    (fun i => (a i : ℝ)) ∈ relations A q G δ ↔
      ∃ P, ∀ f ∈ G, psi A q (combination δ a) f = P := by
  let g := psi A q (combination δ a)
  have he (f) : evalRow A q δ (fun i => (a i : ℝ)) f = g f :=
    (psi_combination A q δ a f).symm
  change (∀ f ∈ G, ∀ e ∈ G, evalRow A q δ (fun i => (a i : ℝ)) f =
    evalRow A q δ (fun i => (a i : ℝ)) e) ↔ _
  simp_rw [he]
  constructor
  · intro h
    by_cases hG : G.Nonempty
    · obtain ⟨e,he'⟩ := hG
      exact ⟨g e,fun f hf => h f hf e he'⟩
    exact ⟨0,fun f hf => (hG ⟨f,hf⟩).elim⟩
  · rintro ⟨P,hP⟩ f hf e he'
    exact (hP f hf).trans (hP e he').symm

theorem relDim_step {G' : Finset E} {a : ι → ℤ}
    (hsub : G' ⊆ G) (hold : ¬∃ P, ∀ f ∈ G, psi A q (combination δ a) f = P)
    (hnew : ∀ f ∈ G', ∀ g ∈ G', psi A q (combination δ a) f = psi A q (combination δ a) g) :
    relDim A q G δ < relDim A q G' δ := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · exact fun _ hx f hf g hg => hx f (hsub hf) g (hsub hg)
  · intro h
    apply hold
    rw [← mem_relations]
    apply h
    intro f hf g hg
    change dot a (fun i => psi A q (δ i) f) = dot a (fun i => psi A q (δ i) g)
    rw [← psi_combination,← psi_combination]
    exact hnew f hf g hg

end

end ProperPlex.Selection
