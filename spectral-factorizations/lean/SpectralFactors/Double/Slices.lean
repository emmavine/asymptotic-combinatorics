module

public import SpectralFactors.Double.Tube

@[expose] public section

/-! Compare arbitrary cuts with the two sets of exceptional vertices. -/

namespace SpectralFactors.Double

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G : Edges V} {e : Finset V} {S : Finset (V × Bool)} {i : Bool} {x : V}

def slice (S : Finset (V × Bool)) (i : Bool) : Finset V :=
  (S.filter fun p => p.2 = i).image Prod.fst

@[simp] lemma mem_slice : x ∈ slice S i ↔ (x,i) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,hx⟩ := mem_image.mp h
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    change a = x at hx
    change b = i at hb
    rwa [← hx,← hb]
  intro h
  exact mem_image.mpr ⟨(x,i),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma slice_card (S : Finset (V × Bool)) :
    (slice S false).card + (slice S true).card = S.card := by
  let f (i : Bool) (x : V) := (x,i)
  have he : (slice S false).image (f false) ∪ (slice S true).image (f true) = S := by
    ext ⟨x,i⟩
    cases i <;> simp [f]
  have hd : Disjoint ((slice S false).image (f false)) ((slice S true).image (f true)) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨x,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨y,_,he⟩ := mem_image.mp h₂
    simp [f] at he
  have hi (i) : Function.Injective (f i) := fun _ _ h => congrArg Prod.fst h
  simpa only [card_union_of_disjoint hd,card_image_of_injective _ (hi _)]
    using congrArg card he

lemma slice_charge [Fintype V] (he : e.card = 2) (S : Finset (V × Bool)) :
    let X := slice S false
    let Y := slice S true
    let I := X ∩ Y
    let W := X ∪ Y
    toll I e + toll W e ≤ (cut (sheet e) S).card ∧
    2 * (if (e ∩ X).card = 1 then 0 else 1) ≤
      (cut (sheet e) S).card + 2 * ((e ∩ I).card + (e ∩ (univ \ W)).card) := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
  dsimp only
  rw [← show link a b = ({a,b} : Finset V) from rfl, toll_link hab,toll_link hab,
    sheet_cut (link_card hab) _ (x:=a) (y:=b) rfl,inter_link hab,inter_link hab,inter_link hab]
  by_cases ha : (a,false) ∈ S <;> by_cases hb : (b,false) ∈ S <;>
    by_cases hc : (a,true) ∈ S <;> by_cases hd : (b,true) ∈ S <;> simp [ha,hb,hc,hd]

lemma uncut_sum (G : Edges V) (X : Finset V) :
    (∑ e ∈ G, if (e ∩ X).card = 1 then 0 else 1) = (G \ cut G X).card := by
  have he : G \ cut G X = G.filter (fun e => ¬(e ∩ X).card = 1) := by
    ext e
    simp
    tauto
  have ht (e : Finset V) :
      (if (e ∩ X).card = 1 then 0 else 1) = (if ¬(e ∩ X).card = 1 then 1 else 0) := by
    simp
  rw [he,sum_congr rfl (fun e _ => ht e),← sum_filter]
  simp

theorem slices : Slices := by
  intro V _ G d hs hr S
  let X := slice S false
  let Y := slice S true
  let I := X ∩ Y
  let W := X ∪ Y
  have hc : I.card + W.card = S.card := by
    rw [add_comm,card_union_add_card_inter]
    exact slice_card S
  have h (e) (he : e ∈ G) := slice_charge (hs _ he) S
  have h₁ := sum_le_sum (s:=G) fun e he => (h e he).1
  have h₂ := sum_le_sum (s:=G) fun e he => (h e he).2
  rw [sum_add_distrib,toll_total,toll_total,← cut_sum hs] at h₁
  rw [← mul_sum,uncut_sum,sum_add_distrib,← cut_sum hs,← mul_sum,sum_add_distrib,
    ← sum_deg,← sum_deg] at h₂
  refine ⟨X,I,W,inter_subset_left.trans subset_union_left,hc,h₁,?_⟩
  unfold Regular at hr
  simpa only [hr,sum_const,smul_eq_mul] using h₂
end

end SpectralFactors.Double
