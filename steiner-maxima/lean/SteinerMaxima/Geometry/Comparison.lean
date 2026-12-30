module

public import SteinerMaxima.Geometry.Removal

@[expose] public section

/-! Bounding marked incidences with the two deletion estimates. -/

namespace SteinerMaxima.Geometry

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

theorem lower_sum (h : Sizes d n) (he : IsDesign d E) (hd : Single d E) (F : System n) :
    ((E \ F).card:ℝ)*((n:ℝ)*oneCost d n/10) ≤
      ∑ M ∈ full d E, singles (E \ F) M := by
  unfold singles
  rw [sum_comm]
  have hh := sum_le_sum (s := E \ F) fun B hb => hit_lower h he hd (mem_sdiff.mp hb).1
  rwa [sum_const,nsmul_eq_mul] at hh

theorem upper_sum (h : Sizes d n) (he : IsDesign d E) (hd : Double d n) (D : System n) :
    ∑ M ∈ full d E, doubles D M ≤
      (D.card:ℝ)^2*(1000000*n*twoCost d n) := by
  unfold doubles
  rw [sum_comm]
  calc
    _ ≤ ∑ _B ∈ D, ∑ _C ∈ D, 1000000*(n:ℝ)*twoCost d n := by
      refine sum_le_sum fun B _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun C _ => pair_upper h he hd B C
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,sq,mul_assoc]

theorem comparison : Comparison := by
  intro b m q k u hn hf E G he hg hG hd hd' hle
  have h : Sizes b m := ⟨hf.bounds.1,hf.bounds.2,hn,hf.dvd (by omega)⟩
  have hb : 1 ≤ b := by have := h.lower; omega
  rcases equal_or_pos hb he hg with heq|hp
  · exact .inl heq
  right
  refine ⟨hp,?_⟩
  have hh := (lower_sum h hg hd E).trans ((incidence_le (by omega) hf hG he hle).trans
    (add_le_add (upper_sum h he hd' (E \ G)) (upper_sum h hg hd' (G \ E))))
  rw [difference_size hb hg he] at hh
  exact hh.trans_eq (by ring)

end

end SteinerMaxima.Geometry
