module

public import ArrayPermanents.Deletion.Kernel

@[expose] public section

/-! The remaining cells inject into diagonals of smaller order. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Deletion

variable {d n m : ℕ} {w : Weights d n}

variable {x y : Cell d n} {S : Finset (Cell d n)}

def marked (x y : Cell d n) := (diagonals d n n).filter (fun T => x ∈ T ∧ y ∈ T)

theorem data (h : S ∈ marked x y) :
    S.card = n ∧ Diagonal S ∧ x ∈ S ∧ y ∈ S := by
  simpa [marked,diagonals,and_assoc] using h

theorem separate (h : S ∈ marked x y) (i : Fin d) : Set.InjOn (fun e => e i) (S : Set (Cell d n)) :=
  card_image_iff.mp ((data h).2.1 i)

def rest (x y : Cell d n) (S : Finset (Cell d n)) := (S.erase x).erase y

theorem parts (hn : n = m + 2) (h : ∀ i, x i ≠ y i) :
    ∃ f : Choice d m n, ∀ i t, t ≠ x i → t ≠ y i → ∃ b, f i b = t := by
  let s (i : Fin d) := ((univ : Finset (Fin n)).erase (x i)).erase (y i)
  have hc (i : Fin d) : Fintype.card ↥(s i) = m := by
    have hy : y i ∈ (univ : Finset (Fin n)).erase (x i) := by simp [(h i).symm]
    rw [Fintype.card_coe,show s i = _ from rfl,card_erase_of_mem hy,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  let e (i : Fin d) := (Fintype.equivFinOfCardEq (hc i)).symm
  refine ⟨fun i => (e i).toEmbedding.trans (Function.Embedding.subtype _),?_⟩
  intro i t hx hy
  let a : ↥(s i) := ⟨t,by simp [s,hx,hy]⟩
  exact ⟨(e i).symm a,congrArg Subtype.val ((e i).apply_symm_apply a)⟩

theorem extend_inj (f : Choice d m n) : Function.Injective (extend f) :=
  fun _ _ he => funext fun i => (f i).injective (congrFun he i)

def shrink (f : Choice d m n) (x y : Cell d n) (S : Finset (Cell d n)) :=
  univ.filter fun b => extend f b ∈ rest x y S

theorem image_shrink (f : Choice d m n)
    (hf : ∀ i t, t ≠ x i → t ≠ y i → ∃ b, f i b = t) (h : S ∈ marked x y) :
    (shrink f x y S).image (extend f) = rest x y S := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hb).2
  · intro ha
    obtain ⟨hy,hx,hs⟩ : a ≠ y ∧ a ≠ x ∧ a ∈ S := by simpa [rest] using ha
    have hb (i : Fin d) : ∃ t, f i t = a i := hf i (a i)
      (fun he => hx (separate h i hs (data h).2.2.1 he))
      (fun he => hy (separate h i hs (data h).2.2.2 he))
    choose b hb using hb
    have he : extend f b = a := funext hb
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,he.symm ▸ ha⟩,he⟩

theorem restore (hxy : x ≠ y) (h : S ∈ marked x y) :
    insert x (insert y (rest x y S)) = S := by
  obtain ⟨-, -, hx, hy⟩ := data h
  have he := mem_erase.mpr ⟨hxy.symm,hy⟩
  rw [rest,insert_erase he,insert_erase hx]

theorem reduced (hn : n = m+2) (hxy : x ≠ y) (f : Choice d m n)
    (hf : ∀ i t, t ≠ x i → t ≠ y i → ∃ b, f i b = t)
    (h : S ∈ marked x y) : shrink f x y S ∈ diagonals d m m := by
  obtain ⟨hc, -, hx, hy⟩ := data h
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
  · rw [← card_image_of_injective _ (extend_inj f),image_shrink f hf h,rest,
      card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩),card_erase_of_mem hx,hc]
    omega
  · intro i
    apply card_image_iff.mpr
    intro a ha b hb he
    have inner {c : Cell d m} (hu : c ∈ shrink f x y S) : extend f c ∈ S :=
      mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hu).2)
    exact extend_inj f (separate h i (inner ha) (inner hb) (congrArg (f i) he))

end Deletion

end

end ArrayPermanents
