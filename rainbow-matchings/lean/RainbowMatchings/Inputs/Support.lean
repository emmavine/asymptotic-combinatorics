module

public import RainbowMatchings.Inputs.Laws

@[expose] public section

/-! Weights of a genuine and a centred tiling. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model Reading Packing

namespace Inputs

variable {n j m : ℕ} {s : Fin n} {χ : Coloring n}

theorem support {J : Law n} (hs : ∀ a b, a ≠ b → J a b s = 0) : Supported s (canon J) := by
  rintro ⟨a,b,c⟩ h he
  change a ≠ b at he
  change a < b ∧ c ≠ s
  constructor
  · by_contra hl
    exact h (by simp [canon,hl,he])
  · rintro rfl
    exact h (by simp [canon,hs a b he])

theorem no_extra (h : Factorization s χ) (a b : Fin n) (he : a ≠ b) :
    exactLaw χ a b s = 0 := by
  have hh : χ a b ≠ s := fun H => he ((h.row a).1 ((h.diag a).trans H.symm))
  exact if_neg hh

theorem actual_support (h : Factorization s χ) : Supported s (canon (exactLaw χ)) :=
  support (no_extra h)

theorem signed_support (h : Factorization s χ) : Supported s (canon (diff s χ)) := by
  apply support
  intro a b he
  rw [diff,no_extra h a b he,base,if_pos rfl,sub_zero]

theorem actual_weight (χ : Coloring n) {e : Tile n} (ha : Valid s e) :
    canon (exactLaw χ) e = if χ e.1 e.2.1 = e.2.2 then 2/(n:ℂ)^2 else 0 := by
  rw [canon,if_pos ha.1,exactLaw]
  split <;> simp

theorem signed_weight (χ : Coloring n) {e : Tile n} (ha : Valid s e) :
    canon (diff s χ) e = 2/(n:ℂ) * (wt s χ e:ℂ) := by
  rw [canon,if_pos ha.1,diff,exactLaw,base,if_neg ha.2,wt,t,
    if_neg (not_or.mpr ⟨ha.1.ne,ha.2⟩)]
  push_cast
  split <;> simp <;> ring

theorem sum_actual (s : Fin n) (χ : Coloring n) (j : ℕ) :
    (∑ F ∈ packings s j, ∏ e ∈ F, canon (exactLaw χ) e) =
      (2/(n:ℂ)^2)^j * (rainbowCount s χ j:ℂ) := by
  let P := fun e : Tile n => χ e.1 e.2.1 = e.2.2
  calc
    _ = ∑ F ∈ packings s j, if ∀ e ∈ F, P e then (2/(n:ℂ)^2)^j else 0 := by
      refine sum_congr rfl fun F hF => ?_
      obtain ⟨hc,ha,_⟩ := Packing.mem.mp hF
      split
      · rename_i h
        rw [← hc,← prod_const]
        exact prod_congr rfl fun e he => (actual_weight χ (ha e he)).trans (if_pos (h e he))
      · rename_i h
        push Not at h
        obtain ⟨e,he,hne⟩ := h
        exact prod_eq_zero he ((actual_weight χ (ha e he)).trans (if_neg hne))
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem sum_signed (s : Fin n) (χ : Coloring n) (j : ℕ) :
    (∑ F ∈ packings s j, ∏ e ∈ F, canon (diff s χ) e) =
      (2/(n:ℂ))^j * (b s χ j:ℂ) := by
  rw [b,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨hc,ha,_⟩ := Packing.mem.mp hF
  rw [Complex.ofReal_prod,← hc,← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun e he => signed_weight χ (ha e he)

end Inputs

end

end RainbowMatchings
