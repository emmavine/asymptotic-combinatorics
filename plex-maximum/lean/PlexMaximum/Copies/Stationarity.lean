module

public import PlexMaximum.Copies.Contraction

@[expose] public section

/-! The correspondence preserves stationarity, the critical value and the phase. -/

namespace PlexMaximum.Copies

open NearTransversals PerfectCovers Finset
open NearTransversals.Geometry
open LatinPlexes (copies base flat Supported)
open scoped Classical ComplexConjugate

noncomputable section

variable {n r : ℕ} {L : Square n} {T : Array3 (r*n)} {lam ε : ℝ}

/-- The stationary equations expressed using coordinates of mean square one. -/
theorem stationary_scaled_iff {w : Array3 n} {v : Point n} (hn : 0 < n) :
    Stationary w v lam ↔ Frame w (scaled v) lam := by
  refine ⟨fun h => h.frame hn,fun h => ⟨?_,h.pos,h.le,?_⟩⟩
  · intro i
    have hc := h.square i
    simp only [scaled,norm_mul,mul_pow,← mul_sum,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (Nat.cast_nonneg n)] at hc
    exact mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity) (hc.trans (mul_one _).symm)
  · intro i x
    have hc := h.coord i x
    rw [contract_scale,scaled,map_mul,Complex.conj_ofReal] at hc
    rw [form_coord,div_eq_iff (sqrt_complex_ne hn)]
    exact mul_left_cancel₀ (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne') (hc.trans (by ring))

theorem square_repeat (r : ℕ) (a : Point n) (i : Fin 3) :
    ∑ y, ‖repeatBlock r a (i,y)‖^2 = (r:ℝ) * ∑ y, ‖a (i,y)‖^2 :=
  repeat_sum r (fun y => ‖a (i,y)‖^2)

theorem frame_repeat_iff (hr : 0 < r) (hn : 0 < n) (hL : IsLatin L)
    (ht : Polystochastic T) (hs : Supported L r T) (a : Point n) :
    Frame T (repeatBlock r a) lam ↔ Frame (graph L) a lam := by
  constructor
  · intro h
    refine ⟨hn,?_,h.pos,h.le,?_⟩
    · intro i
      have hh := h.square i
      rw [square_repeat,Nat.cast_mul] at hh
      exact mul_left_cancel₀ (show (r:ℝ) ≠ 0 by positivity) hh
    · intro i y
      obtain ⟨x,rfl⟩ := base_surjective n hr y
      have hh := h.coord i x
      rw [contract_repeat hL ht hs,repeatBlock,Nat.cast_mul] at hh
      exact mul_left_cancel₀ (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne') (hh.trans (by ring))
  · intro h
    refine ⟨Nat.mul_pos hr hn,?_,h.pos,h.le,?_⟩
    · intro i
      rw [square_repeat,h.square,Nat.cast_mul]
    · intro i x
      rw [contract_repeat hL ht hs,h.coord,repeatBlock,Nat.cast_mul]
      ring

theorem scaled_inflate (hr : 0 < r) (hn : 0 < n) (u : Point n) :
    scaled (inflate r u) = repeatBlock r (scaled u) :=
  Groups.scale_direction (Nat.mul_pos hr hn) _

theorem stationary_inflate_iff (hr : 0 < r) (hn : 0 < n) (hL : IsLatin L)
    (ht : Polystochastic T) (hs : Supported L r T) (u : Point n) :
    Stationary T (inflate r u) lam ↔ Stationary (graph L) u lam := by
  rw [stationary_scaled_iff (Nat.mul_pos hr hn),scaled_inflate hr hn,
    frame_repeat_iff hr hn hL ht hs,stationary_scaled_iff hn]

theorem value_inflate (hr : 0 < r) (hn : 0 < n) (hL : IsLatin L)
    (ht : Polystochastic T) (hs : Supported L r T) {u : Point n}
    (hu : Stationary (graph L) u lam) :
    form T (inflate r u) = form (graph L) u := by
  have hc := (stationary_inflate_iff hr hn hL ht hs u).mpr hu
  rw [form_scaled (Nat.mul_pos hr hn),(hc.frame (Nat.mul_pos hr hn)).cubic_eq,
    form_scaled hn,(hu.frame hn).cubic_eq]

theorem peak_inflate (hr : 0 < r) (hn : 0 < n) (hL : IsLatin L)
    (ht : Polystochastic T) (hs : Supported L r T) {u : Point n}
    (hu : Peak (graph L) ε u) : Peak T ε (inflate r u) :=
  peak_of_stationary (Nat.mul_pos hr hn)
    ((stationary_inflate_iff hr hn hL ht hs u).mpr hu.2) hu.1.2

theorem peak_project (hr : 0 < r) (hn : 0 < n) (hL : IsLatin L)
    (ht : Polystochastic T) (hs : Supported L r T) {u : Point n}
    (hu : Peak T ε (inflate r u)) : Peak (graph L) ε u :=
  peak_of_stationary hn ((stationary_inflate_iff hr hn hL ht hs u).mp hu.2) hu.1.2

/-- Each original coordinate occurs exactly once in every copy. -/
theorem phase_inflate (hr : 0 < r) (hn : 0 < n) (u : Point n) :
    Z (inflate r u) = Z u ^ r := by
  change conj (∏ i, ∏ x, scaled (inflate r u) (i,x)) = conj (∏ i, ∏ x, scaled u (i,x)) ^ r
  rw [scaled_inflate hr hn,← map_pow,← prod_pow]
  exact congrArg (conj : ℂ → ℂ) (prod_congr rfl fun i _ =>
    repeat_prod r (fun x => scaled u (i,x)))

theorem weight_inflate (hr : 0 < r) (hn : 0 < n) (hL : IsLatin L)
    (ht : Polystochastic T) (hs : Supported L r T) {u : Point n}
    (hu : Peak (graph L) ε u) :
    (‖form T (inflate r u)‖ : ℂ)^(r*n) * Z (inflate r u) = (Half.weight L u)^r := by
  rw [value_inflate hr hn hL ht hs hu.2,phase_inflate hr hn,Half.weight,
    mul_pow,Nat.mul_comm r n,pow_mul]

end

end PlexMaximum.Copies
