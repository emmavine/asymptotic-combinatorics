module

public import SpectralFactors.Reopen.Enlarge
public import SpectralFactors.Reopen.Keep

@[expose] public section

/-! Adding the original holes to the sampled sets in both copies. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

open Double Bisect

variable {V : Type} [Fintype V] {G R : Edges V}
    {d D s : ℕ} {P : Fin D → Edges V} {Z : Fin D → Finset V} {L a ε p b : ℝ}

lemma depth_tube (hs : Simple R) (x : V × Bool) (U : Finset V) :
    depth (copies R) x (tube U) = depth R x.1 U := by
  rw [depth,depth,← restricted_neighbors hs]
  congr 1
  ext
  simp

lemma depth_missing (hr : R ⊆ G) (hg : Nibble.Good G (G \ R) b P) (i : Fin D)
    (x : V) : (depth R x (missing (P i)) : ℝ) ≤ b := by
  apply le_trans _ (hg.2.2.2 x i)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hn,hm⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨nbr_mono hr x hn,mem_missing.mp hm⟩

lemma depth_union (G : Edges V) (x : V) (S T : Finset V) :
    depth G x (S ∪ T) ≤ depth G x S + depth G x T := by
  rw [depth,inter_union_distrib_left]
  exact card_union_le _ _

lemma depth_upper (hr : R ⊆ G) (hg : Nibble.Good G (G \ R) b P) (i : Fin D)
    (x : V) (S : Finset V) :
    (depth R x (S ∪ missing (P i)) : ℝ) ≤ depth R x S + b := by
  have hh : (depth R x (S ∪ missing (P i)) : ℝ) ≤
      depth R x S + (depth R x (missing (P i)) : ℝ) := by
    exact_mod_cast depth_union R x S (missing (P i))
  exact hh.trans (add_le_add_right (depth_missing hr hg i x) _)

lemma scale (r : Setup d D s L a ε p b) : 0 < p*a/128 ∧ 4*ε ≤ p*s ∧ p*a/128 ≤ p*s/2 := by
  have hp := r.restriction.probability
  have ha := r.restriction.positive
  have ht := mul_le_mul_of_nonneg_left r.restriction.gap hp.le
  have h₀ := mul_le_mul_of_nonneg_left ha hp.le
  refine ⟨?_,?_,?_⟩ <;> linarith only [hp,ht,h₀,r.small]

theorem extend : ExtendStep := by
  intro V _ G R d D s L a ε p b P Z r hs hr hg hc i
  let T := Z i ∪ missing (P i)
  have hZ : Z i ⊆ T := subset_union_left
  have hs' := hs.sub hr
  have hv (x) : |(depth R x (Z i) : ℝ) - p*s| ≤ ε := hc.neighbors i x
  have hu (x) : (depth R x T : ℝ) ≤ depth R x (Z i) + b :=
    depth_upper hr hg i x (Z i)
  obtain ⟨ht,h₁,h₂⟩ := scale r
  constructor
  · intro x hx
    rw [deg_induced hs' hx]
    change |(depth R x T : ℝ) - p*s| ≤ 2*ε
    have hh : (depth R x (Z i) : ℝ) ≤ depth R x T := Nat.cast_le.mpr (depth_mono R x hZ)
    have h := abs_le.mp (hv x)
    exact abs_le.mpr (by constructor <;> linarith only [hh,h.1,h.2,hu x,r.missing,r.restriction.error])
  have he := hc.expansion i
  rw [copies_induced hs',show p*a/64 = 2*(p*a/128) by ring] at he
  rw [copies_induced hs']
  apply enlarge (simple hs') (tube_mono hZ) ht.le he
  · intro x _
    rw [depth_tube hs']
    linarith only [(abs_le.mp (hv x.1)).1,h₁,h₂]
  intro x _
  rw [depth_tube hs',depth_tube hs']
  linarith only [hu x.1,r.missing,r.small]
end

end SpectralFactors.Reopen
