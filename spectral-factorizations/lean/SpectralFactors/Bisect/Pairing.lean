module

public import SpectralFactors.Bisect.Statement

@[expose] public section

/-! Pairing consecutive weights before orienting the pairs. -/

namespace SpectralFactors.Bisect

open Finset Real
open scoped Classical

noncomputable section

/-- Each pair uses a common key and opposite labels. -/
structure Pairing (V : Type) where
  key : V → Finset V
  bit : V → Bool

namespace Pairing

variable {V : Type} {S : Finset V} {x y : V} {w : V → ℝ} {l h : ℝ}

def valid (P : Pairing V) (S : Finset V) : Prop :=
  ∀ x ∈ S, x ∈ P.key x ∧ (P.key x).card ≤ 2

def score (P : Pairing V) (ω : Finset V → Bool) (w : V → ℝ) (x : V) : ℝ :=
  if ω (P.key x) = P.bit x then w x else - w x

def put (P : Pairing V) (x y : V) : Pairing V where
  key z := if z = x ∨ z = y then {x,y} else P.key z
  bit z := if z = x then true else if z = y then false else P.bit z

lemma valid_put {P : Pairing V} (hv : P.valid S) (hxy : x ≠ y) :
    (P.put x y).valid (insert x (insert y S)) := by
  intro z hz
  simp only [mem_insert] at hz
  by_cases h : z = x ∨ z = y
  · rcases h with rfl | rfl <;> simp [put,card_pair hxy]
  have hs : z ∈ S := by tauto
  simpa only [put,if_neg h] using hv z hs

lemma score_put (P : Pairing V) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (ω : Finset V → Bool) (w : V → ℝ) :
    (∑ z ∈ insert x (insert y S), (P.put x y).score ω w z) =
      (if ω {x,y} then w x - w y else w y - w x) + ∑ z ∈ S, P.score ω w z := by
  have he (z) (hz : z ∈ S) : (P.put x y).score ω w z = P.score ω w z := by
    have h₁ : z ≠ x := fun e => hx (e ▸ hz)
    have h₂ : z ≠ y := fun e => hy (e ▸ hz)
    simp [score,put,h₁,h₂]
  rw [sum_insert (by simp [hx,hxy]),sum_insert hy,sum_congr rfl he]
  rw [← add_assoc]
  apply congrArg (· + ∑ z ∈ S, P.score ω w z)
  cases hb : ω {x,y} <;> simp [score,put,hxy.symm,hb] <;> ring

/-- All orientations have zero size discrepancy and weight discrepancy no
greater than the length of the interval containing the weights. -/
theorem sorted (hev : Even S.card) (hlh : l ≤ h)
    (hw : ∀ x ∈ S, l ≤ w x ∧ w x ≤ h) :
    ∃ P : Pairing V, P.valid S ∧ ∀ ω : Finset V → Bool,
      (∑ x ∈ S, P.score ω (fun _ => 1) x) = 0 ∧
      |∑ x ∈ S, P.score ω w x| ≤ h - l := by
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨⟨fun _ => ∅,fun _ => false⟩,by simp [valid],by simp [hlh]⟩
    obtain ⟨x,hx,hmin⟩ := S.exists_min_image w hS
    have hn : (S.erase x).Nonempty := by
      have hp := card_pos.mpr hS
      rw [← card_pos,card_erase_of_mem hx]
      obtain ⟨k,hk⟩ := hev
      omega
    obtain ⟨y,hy,hmin'⟩ := (S.erase x).exists_min_image w hn
    obtain ⟨hyx,hy'⟩ := mem_erase.mp hy
    let T := (S.erase x).erase y
    have hT : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hxT : x ∉ T := fun h => notMem_erase _ _ (erase_subset _ _ h)
    have hyT : y ∉ T := notMem_erase _ _
    have ht : T ⊂ S := ⟨hT,fun h => hxT (h hx)⟩
    have ev : Even T.card := by
      unfold T
      rw [card_erase_of_mem hy,card_erase_of_mem hx]
      obtain ⟨k,hk⟩ := hev
      exact ⟨k-1,by omega⟩
    obtain ⟨P,hv,hω⟩ := ih T ht ev (hw y hy').2
      (fun z hz => ⟨hmin' z (erase_subset _ _ hz),(hw z (hT hz)).2⟩)
    have he : S = insert x (insert y T) := by
      unfold T
      rw [insert_erase hy,insert_erase hx]
    rw [he]
    refine ⟨P.put x y,valid_put hv hyx.symm,?_⟩
    intro ω
    rw [score_put P hxT hyT hyx.symm,score_put P hxT hyT hyx.symm,(hω ω).1]
    constructor
    · simp
    apply (abs_add_le _ _).trans
    have he' : |if ω {x,y} then w x - w y else w y - w x| = w y - w x := by
      have hxy := hmin y hy'
      split
      · rw [abs_of_nonpos (by linarith : w x - w y ≤ 0)]; ring
      rw [abs_of_nonneg (by linarith : 0 ≤ w y - w x)]
    rw [he']
    linarith only [(hω ω).2,(hw x hx).1]

end Pairing
end

end SpectralFactors.Bisect
