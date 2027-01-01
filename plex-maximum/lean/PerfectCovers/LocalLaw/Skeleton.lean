module

public import PerfectCovers.LocalLaw.Statement

@[expose] public section

/-! The three independent parts of the local estimate. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

def Factorization : Prop :=
  ∀ C n : ℕ, ∀ (L : Square n) (G : Type) [AddCommGroup G] [Fintype G]
    (a : Coord n → G) (χ : AddChar G ℂ) (u : Point n),
    Input L (scaled u) (frequency a χ) C ‖form (graph L) u‖ →
    weight L u = conj (χ (∑ v, a v)) *
      (main (scaled u) (frequency a χ) ‖form (graph L) u‖ ^ n *
        ∏ w, (1+ratio (scaled u) (frequency a χ) w))

theorem frequency_flat (a : Coord n → G) (χ : AddChar G ℂ) : flat (frequency a χ) :=
  fun _ => χ.norm_apply _

theorem sufficient (hf : Factorization) (hc : Control) (hr : Replace) : Half.LocalLaw := by
  intro K hK δ hd
  obtain ⟨ρ,hp,h⟩ := hr K hK δ hd
  refine ⟨ρ,hp,?_⟩
  intro B
  obtain ⟨N,hN,hB⟩ := h B
  refine ⟨max N (2*K+1),by omega,?_⟩
  intro m hm S H hH hF b E hS hE hb hs ψ u hu hd
  have hn : 0 < m := by omega
  have hi : Input S (scaled u) (frequency b ψ) K ‖form (graph S) u‖ :=
    ⟨hS, by exact_mod_cast hK, by exact_mod_cast (show 2*K < m by omega),
      hu.2.frame hn, by linarith [hu.1.2],frequency_flat _ _,hd⟩
  rw [hf K m S H b ψ u hi]
  exact hB m (by omega) S H b E hS hE hb hs ψ _ _ (hc K hK m (by omega) S H b ψ _ _ hi hb)

end Local

end

end PerfectCovers
