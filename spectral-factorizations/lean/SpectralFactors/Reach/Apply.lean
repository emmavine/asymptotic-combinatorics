module

public import SpectralFactors.Reach.Law

@[expose] public section

/-! Bisections used at the first and second stages. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Budget Scale Bits

namespace Reach

variable {V I : Type} [Fintype V] [Fintype I] {A S T : Finset V} {R d k j : ℕ}
variable {x y : V} {P : FinProd} {G H : Edges V} {p : V → ℝ} {a : ℝ}

def First (G : Edges V) (b : V → Bool) (R d : ℕ) :=
  ∀ v, Expands (induced G (level b v)) (level b v) (gap R d 6)

def Both (G : Edges V) (b c : V → Bool) (R d : ℕ) :=
  ∀ a v, Expands (induced G (level b a ∩ level c v))
    (level b a ∩ level c v) (gap R d 10)

variable (L : Survey P I A (tile R) k p (slack R))

lemma first (z : Large R d) (hp : Interior R p) (hg : Simple G)
    (hd : ∀ x, deg G x ≤ d) (hx : Expands G univ (Scale.unit R*d/4)) (i : I) :
    Guard P d 4 (fun ω => First G (fun x => L.bit i x ω) R d) := by
  apply (row L z (by decide : 2 ≤ 6) hp hg (carried_univ G) hd
    (hx.weaken (start z)) i).imp
  intro ω h v
  simpa only [univ_inter] using h v

lemma both (z : Large R d) (hp : Interior R p) (hg : Simple G)
    (hd : ∀ x, deg G x ≤ d) {b : V → Bool} (hx : First G b R d) (i : I) :
    Guard P d 8 (fun ω => Both G b (fun x => L.bit i x ω) R d) := by
  let f (a : Bool) (ω : P.Outcome) :=
    Works (induced G (level b a)) (level b a) (fun x => L.bit i x ω) (gap R d 10)
  have hv (a : Bool) (_ : a ∈ univ) : Guard P d 4 (f a) :=
    row L z (le_refl 6) hp (hg.induced _) (induced_carried _ _)
      (fun x => (deg_mono (induced_sub _ _) x).trans (hd x)) (hx a) i
  have he : ((univ : Finset Bool).card : ℝ)*4 = 8 := by norm_num
  have hh := Guard.all univ f hv
  rw [he] at hh
  apply hh.imp
  intro ω h a v
  have ht := h a (mem_univ _) v
  rw [twice_induced,← inter_assoc, inter_self] at ht
  exact ht

end Reach

end

end SpectralFactors
