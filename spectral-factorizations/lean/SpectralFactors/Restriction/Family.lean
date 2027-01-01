module

public import SpectralFactors.Restriction.Size

@[expose] public section

/-! The costs of testing all connected seeds and all neighborhoods. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Restrict

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G : Edges V} {U T S K : Finset V} {x y : V} {d j : ℕ}
variable {R : Sample P V}

/-- Connected seeds of one specified size. -/
def seeds (G : Edges V) (U : Finset V) (j : ℕ) :=
  U.powerset.filter fun S => S.card = j ∧ Joined (Trees.ball G 3) S

lemma mem_seeds : S ∈ seeds G U j ↔ S ⊆ U ∧ S.card = j ∧ Joined (Trees.ball G 3) S := by
  simp [seeds]

lemma incidences (hg : Simple G) (hd : ∀ x, deg G x ≤ d) (hd1 : 1 ≤ d)
    (hB : ∀ i, (R.bag U i).card ≤ d) (hj : 1 ≤ j) (i : P.ι) :
    ((seeds G U j).filter (fun S => i ∈ R.uses (area G U S d))).card ≤ ((d+1)^10)^j := by
  refine rank_count hg hd hd1 hj _ _ (roots_size hg hd hd1 hB hj i) ?_
  intro S hs
  obtain ⟨hs,hi⟩ := mem_filter.mp hs
  obtain ⟨hs,hc,hj'⟩ := mem_seeds.mp hs
  exact ⟨hc,hj',hc ▸ root_hit hs hj'.1 hi⟩

lemma all_seeds (hg : Simple G) (hd : ∀ x, deg G x ≤ d) (hd1 : 1 ≤ d)
    (hB : ∀ i, (R.bag U i).card ≤ d) (g : Finset V → P.Outcome → Prop)
    {t w : ℝ} (hb : 2 * (((d:ℝ)+1)^10 * exp (-t)) ≤ w) (hw : w ≤ 1)
    (h : ∀ S ⊆ U, Joined (Trees.ball G 3) S →
      Cert P r (fun i => if i ∈ R.uses (area G U S d) then exp (-(t * S.card)) else 0)
        (g S)) :
    Cert P r (fun _ => w) (fun ω => ∀ S ⊆ U, Joined (Trees.ball G 3) S → g S ω) := by
  have hc (j) (hj : j ∈ Ico 1 (U.card + 1)) (i) :
      (((seeds G U j).filter (fun S => i ∈ R.uses (area G U S d))).card : ℝ) ≤
        (((d:ℝ)+1)^10)^j := by
    exact_mod_cast incidences hg hd hd1 hB (mem_Ico.mp hj).1 i
  have hp (j) (_hj : j ∈ Ico 1 (U.card+1)) (S) (hs : S ∈ seeds G U j) :
      Cert P r (fun i => if i ∈ R.uses (area G U S d) then exp (-(t * j)) else 0)
        (g S) := by
    obtain ⟨hu,rfl,hj'⟩ := mem_seeds.mp hs
    exact h S hu hj'
  apply (Cert.ranked (U.card+1) (seeds G U) (fun S => R.uses (area G U S d)) g
    (by positivity) (by linarith only [hb,hw]) hb hc hp).imp
  intro ω hω S hs hj
  exact hω S.card (mem_Ico.mpr ⟨card_pos.mpr hj.1, Nat.lt_succ.mpr (card_le_card hs)⟩) S
    (mem_seeds.mpr ⟨hs,rfl,hj⟩)

lemma touches (hg : Simple G) (hu : Carried G U) (hd : ∀ x, deg G x ≤ d)
    (hB : ∀ i, (R.bag U i).card ≤ d) (i : P.ι) :
    (U.filter (fun x => i ∈ R.uses (nbr G x))).card ≤ d*d := by
  have hsub : U.filter (fun x => i ∈ R.uses (nbr G x)) ⊆ (R.bag U i).biUnion (nbr G) := by
    intro x hx
    obtain ⟨y,hy,hi⟩ := mem_image.mp (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,R.mem_bag.mpr ⟨hu.nbr_sub x hy,hi⟩,nbr_symm.mp hy⟩
  exact (card_le_card hsub).trans ((union_size _ _
    (fun x => (card_nbr hg x).le.trans (hd x))).trans (Nat.mul_le_mul_left d (hB i)))

lemma all_neighbors (hg : Simple G) (hu : Carried G U) (hd : ∀ x, deg G x ≤ d)
    (hB : ∀ i, (R.bag U i).card ≤ d) (g : V → P.Outcome → Prop)
    {t w : ℝ} (hb : 2 * (((d:ℝ)+1)^10 * exp (-t)) ≤ w)
    (h : ∀ x ∈ U, Cert P r (fun i => if i ∈ R.uses (nbr G x) then exp (-t) else 0)
      (g x)) :
    Cert P r (fun _ => w) (fun ω => ∀ x ∈ U, g x ω) := by
  have hh (i : P.ι) :
      ((U.filter (fun x => i ∈ R.uses (nbr G x))).card : ℝ) ≤ (d:ℝ)*d :=
    by exact_mod_cast touches hg hu hd hB i
  apply (Cert.indexed U (fun x => R.uses (nbr G x)) (exp (-t)) ((d:ℝ)*d) g h
    (exp_pos _).le hh).mono
  intro i
  have hl : (d:ℝ)*d ≤ ((d:ℝ)+1)^10 := by
    rw [← sq]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : (d:ℝ) ≤ d+1) 2).trans
      (pow_le_pow_right₀ (by simp) (by decide))
  linarith only [hb,mul_le_mul_of_nonneg_right hl (exp_pos (-t)).le,
    show 0 ≤ ((d:ℝ)+1)^10 * exp (-t) by positivity]

end Restrict

end

end SpectralFactors
