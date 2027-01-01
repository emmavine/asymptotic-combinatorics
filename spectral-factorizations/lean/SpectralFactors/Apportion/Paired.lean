module

public import SpectralFactors.Apportion.Partition

@[expose] public section

/-! Mixed sizes and a common allocation for two small sides. -/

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

lemma paired (h : f.MatrixOK B) (hx : (f.X.card:ℝ) < small R) :
    ∃ C, f.Assigned B C := by
  have ha := f.zero_if_small hx
  have hy := (real_card f.sides_le).trans_lt hx
  have he : f.X.card = f.Y.card := by simpa [ha] using f.diffF
  let δ : f.X ≃ f.Y :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,he])
  have hh (e : f.X) :
      ∃ i, e.val ∈ eligibleF f.X B i ∧ (δ e).val ∈ eligibleF f.Y B i :=
    h.small hx hy _ e.property _ (δ e).property
  choose w hw using hh
  have h₁ := f.small_side (B:=B) (H:=f.X) (.inl rfl) hx (valid_portion w fun e => (hw e).1)
  have he' (e : f.Y) : e.val ∈ eligibleF f.Y B ((w ∘ δ.symm) e) := by
    simpa only [Equiv.apply_symm_apply,Function.comp_apply] using (hw (δ.symm e)).2
  have h₂ := f.small_side (B:=B) (H:=f.Y) (.inr rfl) hy (valid_portion _ he')
  refine ⟨_,f.join h₁ h₂ ?_⟩
  intro i
  rw [ha,zero_mul,add_zero]
  exact portion_equal δ w i

lemma mixed_case (h : f.MatrixOK B) (hx : small R ≤ f.X.card)
    (hy : (f.Y.card:ℝ) < small R) : ∃ C, f.Assigned B C := by
  obtain ⟨Q,hq⟩ := f.free_side h (.inr rfl) hy
  have ht := f.mixed_quotas (q:=fun i => (Q i).card) h.rows hx hy hq.valid.size
  obtain ⟨C,hc,he⟩ := f.large_side h (.inl rfl) hx ht
  exact ⟨_,f.join hc hq he⟩

end Zero.Frame

end

end SpectralFactors
