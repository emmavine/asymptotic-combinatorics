module

public import ArrayPermanents.Maxima.Gradient

@[expose] public section

/-! The constant point and overlaps in the two normalizations. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

def origin (d n : ℕ) : Bundle d n := fun _ => Laws.center n

theorem origin_unit (d : ℕ) (hn : 0 < n) : unit (origin d n) :=
  fun _ => Laws.center_energy hn

theorem origin_lift (d : ℕ) (hn : 0 < n) : lift (origin d n) = 1 := by
  funext p
  have hp : (√(n:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  simp [lift,origin,Laws.center,hp]

theorem origin_value (hw : Polystochastic w) (hd : 0 < d) (hn : 0 < n) :
    form w (origin d n) = 1 := by
  rw [form_eq hd hn,origin_lift d hn]
  simp [ArrayPermanents.eval,← Complex.ofReal_sum,hw.total hd hn]

theorem origin_winner (hw : Polystochastic w) (hd : 3 ≤ d) (hn : 0 < n) (he : 0 ≤ ε) :
    Winner w ε (origin d n) := by
  have ha := origin_value hw (by omega) hn
  refine ⟨⟨origin_unit d hn,?_⟩,?_,?_⟩
  · rw [ha,norm_one]
    linarith
  · rw [ha,norm_one,Complex.ofReal_one]
  · intro v hv _
    rw [ha,norm_one]
    exact hv.le hw hd hn

theorem origin_herm (u : Vec (Fin n)) :
    herm (Laws.center n) u = Laws.linear u := by
  simp only [herm,Laws.center,Laws.linear,map_div₀,map_one,Complex.conj_ofReal,one_div,
    div_eq_mul_inv,map_inv₀,map_mul,one_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem lift_inner (hn : 0 < n) (u v : Bundle d n) (i : Fin d) :
    (∑ t, conj (lift u (i,t)) * lift v (i,t)) = (n:ℂ)*herm (u i) (v i) := by
  rw [mul_comm]
  exact (div_eq_iff (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)).mp (avg hn _ _)

theorem lift_sum (hn : 0 < n) (u : Bundle d n) (i : Fin d) :
    (∑ t, lift u (i,t)) = (n:ℂ)*herm (origin d n i) (u i) := by
  simpa only [origin_lift d hn,Pi.one_apply,map_one,one_mul] using
    lift_inner hn (origin d n) u i

end Bundles

end

end ArrayPermanents
