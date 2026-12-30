module

public import PerfectCovers.Stability.Skeleton
public import Mathlib.GroupTheory.Subgroup.Centralizer

@[expose] public section

/-! A large commuting family of Latin rows determines a regular abelian group. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

structure Core (U : NormalRows L) where
  rows : Finset (Fin n)
  size : 3*n ≤ 4*rows.card
  comm : ∀ x ∈ rows, ∀ z ∈ rows, U.row x * U.row z = U.row z * U.row x

variable {U : NormalRows L}

theorem collision (U : NormalRows L) (y t : Fin n) (A B : Finset (Fin n))
    (h : n < A.card + B.card) :
    ∃ x ∈ A, ∃ z ∈ B, U.row x y = U.row z t := by
  let S := A.image fun x => U.row x y
  let T := B.image fun x => U.row x t
  have hs : S.card = A.card := card_image_of_injective _ (U.latin y).1
  have ht : T.card = B.card := card_image_of_injective _ (U.latin t).1
  have hst := card_union_add_card_inter S T
  have hu : (S ∪ T).card ≤ n := by simpa using card_le_univ (S ∪ T)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (S ∩ T).card by omega)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_inter.mp hv).1
  obtain ⟨z,hz,hz'⟩ := mem_image.mp (mem_inter.mp hv).2
  exact ⟨x,hx,z,hz,hz'.symm⟩

namespace Core
variable (G : Core U)

def central : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.centralizer (U.row '' (G.rows : Set (Fin n)))

theorem member {x : Fin n} (hx : x ∈ G.rows) : U.row x ∈ G.central := by
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨z,hz,rfl⟩
  exact G.comm z hz x hx

theorem swap (u : G.central) {x : Fin n} (hx : x ∈ G.rows) (y : Fin n) :
    U.row x (u.val y) = u.val (U.row x y) :=
  DFunLike.congr_fun (Subgroup.mem_centralizer_iff.mp u.property _ ⟨x,hx,rfl⟩) y

theorem meet (y t : Fin n) :
    ∃ x ∈ G.rows, ∃ z ∈ G.rows, U.row x y = U.row z t := by
  apply collision
  have := G.size
  have := y.isLt
  omega

theorem regular (y : Fin n) : Function.Bijective (fun u : G.central => u.val y) := by
  constructor
  · intro u v huv
    change u.val y = v.val y at huv
    apply Subtype.ext
    ext t : 1
    obtain ⟨x,hx,z,hz,he⟩ := G.meet t y
    apply (U.row x).injective
    rw [G.swap u hx, G.swap v hx, he, ← G.swap u hz, ← G.swap v hz, huv]
  · intro t
    obtain ⟨x,hx,z,hz,he⟩ := G.meet y t
    refine ⟨⟨(U.row z)⁻¹ * U.row x, G.central.mul_mem
      (G.central.inv_mem (G.member hz)) (G.member hx)⟩,?_⟩
    change (U.row z).symm (U.row x y) = t
    exact (U.row z).symm_apply_eq.mpr he

theorem commutes (u v : G.central) : u * v = v * u := by
  apply Subtype.ext
  ext t : 1
  obtain ⟨x,hx,z,hz,he⟩ := G.meet t (v.val t)
  change u.val (v.val t) = v.val (u.val t)
  have he' : (U.row x) = U.row z * v.val := by
    have hu := (G.regular t).1 (a₁ := ⟨U.row x,G.member hx⟩)
      (a₂ := ⟨U.row z * v.val, G.central.mul_mem (G.member hz) v.property⟩) he
    exact congrArg Subtype.val hu
  apply (U.row z).injective
  rw [G.swap u hz, ← he, ← G.swap u hx, he']
  rfl

end Core

end Stability

end

end PerfectCovers
