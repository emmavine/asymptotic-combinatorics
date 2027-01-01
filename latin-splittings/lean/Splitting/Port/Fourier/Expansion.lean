module

/- Adapted from ProperPlex/Fourier/Expansion.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Degrees
public import Splitting.Port.Fourier.Waves

/-! # Expansion of the integrand into characters indexed by colourings -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m M : ℕ} [NeZero M] {b : Fin m}

/-- Collect the contributions of a single star by colour. -/
theorem star_angles (A : E → Finset V) (θ : Angles b V) (c : E → Fin m) (v : V) :
    (∑ e ∈ star A v, extend θ (c e) v) =
      ∑ i : Free b, (tally A c i.val v : ℝ) * θ i v := by
  calc
    _ = ∑ i, (tally A c i v : ℝ) * extend θ i v := by
      rw [← sum_fiberwise_of_maps_to (s := star A v) (t := univ) (g := c)
        (fun _ _ => mem_univ _) (fun e => extend θ (c e) v)]
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ _e ∈ (star A v).filter (fun e => c e = i), extend θ i v :=
          sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
        _ = _ := by rw [sum_const, nsmul_eq_mul, tally_card]
    _ = _ := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ b]
      simp only [extend_b, Pi.zero_apply, mul_zero, zero_add, extend_free]

theorem coloring_angles (A : E → Finset V) (θ : Angles b V) (c : E → Fin m) :
    (∑ e, cell A θ e (c e)) =
      ∑ i : Free b, ∑ v, (tally A c i.val v : ℝ) * θ i v := by
  rw [sum_comm (s := (univ : Finset (Free b)))]
  exact (swap_stars A (fun e v => extend θ (c e) v)).symm.trans
    (sum_congr rfl fun v _ => star_angles A θ c v)

/-- Identify the summed phase of a colouring with its grid character. -/
theorem character_at (A : E → Finset V) (k : Fin m → ℕ) (c : E → Fin m)
    (a : Domain b V M) :
    wave ((∑ e, cell A (angles a) e (c e)) - linear k (angles a)) =
      ZMod.stdAddChar (pairing a (gridPoint M (gap A k b c))) := by
  refine Eq.trans ?_ (grid_phase a (gap A k b c)).symm
  congr 1
  rw [coloring_angles, linear, dot, Fintype.sum_prod_type, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [angles, gap, Int.cast_sub, Int.cast_natCast]
  ring

/-- The probability weight of each colouring appears exactly once. -/
theorem expansion (A : E → Finset V) (k : Fin m → ℕ) (p : E → Fin m → ℝ)
    (a : Domain b V M) :
    integrand A k p (angles a) =
      ∑ c : E → Fin m, ((∏ e, p e (c e) : ℝ) : ℂ) *
        ZMod.stdAddChar (pairing a (gridPoint M (gap A k b c))) := by
  unfold integrand char
  rw [← sum_colours (fun e i => (p e i : ℂ) * wave (cell A (angles a) e i)), sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [prod_mul_distrib, ← Complex.ofReal_prod, ← wave_sum, mul_assoc,
    ← wave_add, ← sub_eq_add_neg, character_at]

end ProperPlex.Fourier

end
