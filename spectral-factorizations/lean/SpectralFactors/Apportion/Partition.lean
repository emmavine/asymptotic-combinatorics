module

public import SpectralFactors.Apportion.Shift

@[expose] public section

/-! A partition of any small side by individually eligible rows. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse Dealer 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable {C Q : I → Edges V} {q : I → ℕ}

def portion (H : Edges V) (w : H → I) (i : I) : Edges V :=
  (univ.filter fun e => w e = i).map (Function.Embedding.subtype _)

lemma in_portion {w : H → I} :
    e ∈ portion H w i ↔ ∃ he : e ∈ H, w ⟨e,he⟩ = i := by
  constructor
  · intro h
    obtain ⟨⟨e',h'⟩,h₁,h₂⟩ := mem_map.mp h
    change e' = e at h₂
    subst e'
    exact ⟨h',(mem_filter.mp h₁).2⟩
  · rintro ⟨he,h⟩
    exact mem_map.mpr ⟨⟨e,he⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma portion_size (w : H → I) (i : I) :
    (portion H w i).card = ∑ e, if w e = i then 1 else 0 := by
  rw [portion,card_map,← sum_filter,sum_const,smul_eq_mul,mul_one]

lemma valid_portion (w : H → I) (hw : ∀ e : H, e.val ∈ eligibleF H B (w e)) :
    Valid H (eligibleF H B) (portion H w) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i e he
    exact (in_portion.mp he).choose
  · intro i e he
    obtain ⟨he',rfl⟩ := in_portion.mp he
    exact hw ⟨e,he'⟩
  · intro e he
    exact ⟨w ⟨e,he⟩,in_portion.mpr ⟨he,rfl⟩⟩
  · intro i j e hi hj
    obtain ⟨he,hi⟩ := in_portion.mp hi
    obtain ⟨_,hj⟩ := in_portion.mp hj
    exact hi.symm.trans hj

lemma portion_equal {S : Edges V} (δ : H ≃ S) (w : H → I) (i : I) :
    (portion H w i).card = (portion S (w ∘ δ.symm) i).card := by
  rw [portion_size,portion_size]
  simpa only [Function.comp_apply] using
    (Equiv.sum_comp δ.symm (fun e => if w e = i then (1:ℕ) else 0)).symm

lemma free_side (h : f.MatrixOK B) (hs : f.Side H) (hn : (H.card:ℝ) < small R) :
    ∃ Q, f.Stock H B Q := by
  have hh (e : H) : ∃ i, e.val ∈ eligibleF H B i :=
    h.local_eligible f (f.side_sub hs) e.property
  choose w hw using hh
  exact ⟨portion H w,f.small_side hs hn (valid_portion w hw)⟩

end Zero.Frame

end

end SpectralFactors
