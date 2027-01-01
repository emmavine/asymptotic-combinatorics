module

public import PlexMaximum.Copies.Stationarity
public import LatinPlexes.Stationary.Deformation

@[expose] public section

/-! Every high stationary class of a supported perturbation comes from the base. -/

namespace PlexMaximum.Copies

open NearTransversals PerfectCovers Finset
open NearTransversals.Geometry
open LatinPlexes (copies base flat Supported)
open scoped Classical ComplexConjugate

noncomputable section

variable {n r : ℕ} {L : Square n} {T : Array3 (r*n)} {lam ε : ℝ}

theorem flat_supported (hr : 0 < r) (hL : IsLatin L) :
    Supported L r (flat L r) := by
  refine ⟨fun x y z h => by simp [flat,h],fun x y z => ?_⟩
  linarith [(LatinPlexes.Deficits.flat_stochastic hr hL).nonneg x y z]

/-- At the flat array the contraction depends only on the base letter,
for every cyclic choice of the distinguished block. -/
theorem flat_fiber {u : Point (r*n)} (hu : Stationary (flat L r) u lam) (i : Fin 3)
    {x y : Fin (r*n)} (hxy : base x = base y) : u (i,x) = u (i,y) := by
  have he (a b : Fin (r*n)) (j : Fin 3) :
      base (put i x a b j) = base (put i y a b j) := by
    simp only [put,apply_ite base,hxy]
  have hc : contract (flat L r) u i x = contract (flat L r) u i y := by
    simp only [contract,wheel,raw,flat,he]
  have hx := hu.2.2.2 i x
  have hy := hu.2.2.2 i y
  rw [form_coord,hc] at hx
  rw [form_coord] at hy
  exact (starRingEnd ℂ).injective
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu.2.1.ne') (hx.symm.trans hy))

theorem flat_descends (hr : 0 < r) (hn : 0 < n) {u : Point (r*n)}
    (hu : Stationary (flat L r) u lam) : ∃ v : Point n, inflate r v = u := by
  let a : Point n := fun p => scaled u (p.1,copies n r (⟨0,hr⟩,p.2))
  refine ⟨Groups.direction a,?_⟩
  funext p
  obtain ⟨i,x⟩ := p
  apply mul_left_cancel₀ (sqrt_complex_ne (Nat.mul_pos hr hn))
  change scaled (inflate r (Groups.direction a)) (i,x) = scaled u (i,x)
  rw [scaled_inflate hr hn,Groups.scale_direction hn,repeatBlock]
  change scaled u (i,copies n r (⟨0,hr⟩,base x)) = scaled u (i,x)
  have he : base (copies n r (⟨0,hr⟩,base x)) = base x := by simp [base]
  rw [scaled,scaled,flat_fiber hu i he]

theorem equivalent_inflate_iff (hr : 0 < r) (hn : 0 < n) (u v : Point n) :
    Equivalent (inflate r u) (inflate r v) ↔ Equivalent u v := by
  let c : ℂ := (Real.sqrt n : ℂ) / (Real.sqrt (r*n : ℕ) : ℂ)
  have hc : c ≠ 0 := div_ne_zero (sqrt_complex_ne hn) (sqrt_complex_ne (Nat.mul_pos hr hn))
  have hi (w : Point n) (i : Fin 3) (x : Fin (r*n)) :
      inflate r w (i,x) = c * w (i,base x) := by
    simp only [inflate,Groups.direction,repeatBlock,scaled,c]
    ring
  constructor
  · rintro ⟨a,ha,hp,he⟩
    refine ⟨a,ha,hp,?_⟩
    intro i y
    obtain ⟨x,rfl⟩ := base_surjective n hr y
    have hh := he i x
    rw [hi,hi] at hh
    exact mul_left_cancel₀ hc (hh.trans (by ring))
  · rintro ⟨a,ha,hp,he⟩
    refine ⟨a,ha,hp,?_⟩
    intro i x
    rw [hi,hi,he]
    ring

/-- The factor two in the intermediate threshold disappears by equivalence of peaks. -/
theorem classify (hr : 0 < r) (hn : 0 < n) (hL : IsLatin L)
    (ht : Polystochastic T) (hs : Supported L r T)
    (he : 0 ≤ ε) (hsmall : 2*ε ≤ 1/10000) {u : Point (r*n)} (hu : Peak T ε u) :
    ∃ v : Point n, Peak (graph L) ε v ∧ Equivalent (inflate r v) u := by
  have hN := Nat.mul_pos hr hn
  have he' : 0 ≤ 2*ε := by positivity
  have hf := LatinPlexes.Deficits.flat_stochastic hr hL
  have hh := LatinPlexes.StationaryResults.high_transfer hN ht hf hs.2 hu.1
  obtain ⟨w,_,hw,hd⟩ := full_approximation hf hN he' hsmall u trivial hh
  obtain ⟨v,rfl⟩ := flat_descends hr hn hw.2
  have hg := peak_project hr hn hL hf (flat_supported hr hL) hw
  have hv := peak_inflate hr hn hL ht hs hg
  have hu' : Peak T (2*ε) u := ⟨⟨hu.1.1,by linarith [hu.1.2]⟩,hu.2⟩
  have eq : Equivalent (inflate r v) u := by
    have hm := pow_le_pow_left₀ (distance_nonneg _ _ _) (hd 0) 2
    rw [distance_sq hw.1.1 hu.1.1,mul_pow,Real.sq_sqrt he'] at hm
    refine (Directions.unique ht hN he' hsmall _ _ hv hu').mp ?_
    intro h
    linarith only [hm,hsmall,h 0]
  have hp : Peak T ε (inflate r v) := by
    refine ⟨⟨hv.1.1,?_⟩,hv.2⟩
    rw [eq.form_eq T]
    exact hu.1.2
  exact ⟨v,peak_project hr hn hL ht hs hp,eq⟩

end

end PlexMaximum.Copies
