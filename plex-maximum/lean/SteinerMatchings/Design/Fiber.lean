module

public import SteinerMatchings.Design.Lines

@[expose] public section

/-! The number of injective extensions of any restriction is independent of its labels. -/

namespace SteinerMatchings.Design

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Function

variable {d n k h : ℕ} {E : System n}

variable {r : ℕ}

def injections (d n : ℕ) : Finset (Word d n) := univ.filter Injective

@[simp] theorem mem_injections (x : Word d n) : x ∈ injections d n ↔ Injective x := by
  simp [injections]

theorem injections_card (d n : ℕ) : (injections d n).card = n.descFactorial d := by
  let f := fun e : Fin d ↪ Fin n => (e : Word d n)
  have he : injections d n = univ.image f := by
    ext x
    rw [mem_injections, mem_image]
    constructor
    · exact fun hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    · rintro ⟨e, _, rfl⟩
      exact e.injective
  have hi : Injective f := by
    intro e g heg
    exact DFunLike.ext _ _ (congrFun heg)
  rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

/-- The injective words extending a prescribed restriction. -/
def extensions (e : Fin r ↪ Fin d) (y : Word r n) : Finset (Word d n) :=
  (injections d n).filter (fun x => x ∘ e = y)

@[simp] theorem mem_extensions (e : Fin r ↪ Fin d) (y : Word r n) (x : Word d n) :
    x ∈ extensions e y ↔ Injective x ∧ x ∘ e = y := by
  simp [extensions]

theorem extension_count_eq (e : Fin r ↪ Fin d) {y z : Word r n}
    (hy : Injective y) (hz : Injective z) :
    (extensions e y).card = (extensions e z).card := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair y z hy hz
  refine card_bij' (fun x _ => σ ∘ x) (fun x _ => σ.symm ∘ x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hi, he⟩ := (mem_extensions e y x).mp hx
    refine (mem_extensions _ _ _).mpr ⟨σ.injective.comp hi, ?_⟩
    rw [comp_assoc, he]
    exact funext hσ
  · intro x hx
    obtain ⟨hi, he⟩ := (mem_extensions e z x).mp hx
    refine (mem_extensions _ _ _).mpr ⟨σ.symm.injective.comp hi, ?_⟩
    rw [comp_assoc, he]
    exact funext fun a => σ.symm_apply_eq.mpr (hσ a).symm
  · intro x _
    funext a
    simp
  · intro x _
    funext a
    simp

theorem extension_count (e : Fin r ↪ Fin d) {y : Word r n} (hy : Injective y) :
    n.descFactorial r * (extensions e y).card = n.descFactorial d := by
  have hm : Set.MapsTo (fun x : Word d n => x ∘ e) (injections d n) (injections r n) := by
    intro x hx
    exact (mem_injections _).mpr (((mem_injections _).mp hx).comp e.injective)
  have he (z) (hz : z ∈ injections r n) :
      (extensions e z).card = (extensions e y).card :=
    extension_count_eq e ((mem_injections _).mp hz) hy
  rw [← injections_card d n, card_eq_sum_card_fiberwise hm]
  change _ = ∑ z ∈ injections r n, (extensions e z).card
  rw [sum_congr rfl he, sum_const, smul_eq_mul, injections_card]

end

end SteinerMatchings.Design
