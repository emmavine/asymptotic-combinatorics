module

public import SpectralFactors.Reach.Rule

@[expose] public section

/-! Both symbols in a row preserve enough expansion for further sampling. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Budget Scale Bits

namespace Reach

variable {V I : Type} [Fintype V] [Fintype I] {A S T : Finset V} {R d k j : ℕ}
variable {x y : V} {P : FinProd} {G H : Edges V} {p : V → ℝ} {a : ℝ}

def Interior (R : ℕ) (p : V → ℝ) : Prop :=
  ∀ x b, Scale.unit R/4 ≤ side (p x) b

lemma Interior.margin (z : Large R d) (hp : Interior R p) :
    Margin p (slack R) := by
  refine ⟨z.tiny_pos _,z.tiny_one _,?_⟩
  intro x
  have hh := hp x true
  have hh' := hp x false
  rw [yes] at hh
  rw [no] at hh'
  constructor <;> linarith only [hh,hh',z.slack_le,z.unit_pos]

variable (L : Survey P I A (tile R) k p (slack R))

lemma density (z : Large R d) (hp : Interior R p) (i : I) (b : Bool) (x : V) :
    floorRate R ≤ (L.sample i b).density x := by
  have he := (abs_le.mp (L.marginal i b x)).1
  unfold floorRate
  have hlo : slack R ≤ Scale.unit R/32 := by
    have hh := z.absorb (c:=32) (by norm_num) (by decide : 1 < 150)
    change 32 * slack R ≤ tiny R 1 at hh
    rw [show tiny R 1 = Scale.unit R by simp [tiny, Scale.unit]] at hh
    linarith
  linarith only [hlo,he,z.unit_pos,hp x b]

def Works (G : Edges V) (S : Finset V) (b : V → Bool) (a : ℝ) :=
  ∀ v, Expands (induced G (S ∩ level b v)) (S ∩ level b v) a

lemma row (z : Large R d) (hj : j ≤ 6) (hp : Interior R p)
    (hg : Simple G) (hu : Carried G S) (hd : ∀ x, deg G x ≤ d)
    (hx : Expands G S (gap R d j)) (i : I) :
    Guard P d 4 (fun ω => Works G S (fun x => L.bit i x ω) (gap R d (j+4))) := by
  let f (v : Bool) (ω : P.Outcome) :=
    Expands (induced G (S ∩ level (fun x => L.bit i x ω) v))
      (S ∩ level (fun x => L.bit i x ω) v) (gap R d (j+4))
  have hv (v : Bool) (_ : v ∈ univ) : Guard P d 2 (f v) := by
    simpa only [f,sample_sel] using restrict z hj hg hu hd hx
      (L.sample i v) (L.size i v S) (fun x _ => density L z hp i v x)
  have he : ((univ : Finset Bool).card : ℝ)*2 = 4 := by norm_num
  have hh := Guard.all univ f hv
  rw [he] at hh
  exact hh.imp (fun _ hw v => hw v (mem_univ _))

end Reach

end

end SpectralFactors
