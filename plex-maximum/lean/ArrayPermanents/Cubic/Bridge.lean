module

public import ArrayPermanents.Capacity.Family
public import ArrayPermanents.Triples.Partial
public import NearTransversals.ChordTransfer

@[expose] public section

/-! Three-part stationary points in the trilinear conventions. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 raw UnitBlocks Stationary ZeroMeans scaled center overlap allAxes block replaceBlock) 
open Bundles

namespace Cubic

variable {n : ℕ} {a : Array3 n} {u v : Bundle 3 n} {ε : ℝ} {A : Finset (Bundle 3 n)}

def join (u : Bundle 3 n) : NearTransversals.Point n := fun p => u p.1 p.2

theorem join_inj : Function.Injective (join (n:=n)) :=
  fun _ _ he => funext fun i => funext fun x => congrFun he (i,x)

@[simp] theorem join_origin (n : ℕ) : join (origin 3 n) = center n := rfl

theorem agree (hn : 0 < n) (a : Array3 n) (u : Bundle 3 n) :
    NearTransversals.form a (join u) = form (raw a) u := by
  rw [NearTransversals.form_scaled hn,form_eq (by decide) hn]
  rfl

theorem joined (hn : 0 < n) (hw : Polystochastic (raw a)) (he : small ε)
    (hu : Winner (raw a) ε u) : Stationary a (join u) ‖form (raw a) u‖ := by
  have hp := hu.peak (by decide) hn
  refine ⟨hu.good.1,by linarith [hp.lower he],hu.good.1.le hw (by decide) hn,?_⟩
  intro i x
  have hr : replaceBlock (join u) i (Pi.single x 1) =
      join (Function.update u i (Pi.single x 1)) := by
    funext p
    by_cases h : p.1 = i
    · simp [join,replaceBlock,h]
    · simp [join,replaceBlock,h]
  rw [hr,agree hn]
  change slot (raw a) u i _ = _
  rw [hp.stationary]
  simp [NearTransversals.herm,Pi.single_apply,join]

def axes (A : Finset (Bundle 3 n)) := (A.image join).erase (center n)

theorem axes_eq (ha : Bundles.Cover (raw a) ε A) : allAxes (axes A) = A.image join := by
  rw [axes,allAxes,insert_erase (mem_image.mpr ⟨_,ha.center,join_origin _⟩)]

theorem uncentered (ha : Bundles.Cover (raw a) ε A) (hn : 0 < n)
    (hw : Polystochastic (raw a)) (he : small ε) (hu : u ∈ A) (hx : join u ≠ center n) :
    ZeroMeans (join u) := by
  have hne : origin 3 n ≠ u := fun h => hx ((congrArg join h).symm.trans (join_origin _))
  intro i
  have hh := centered ((ha.good _ hu).peak (by decide) hn) hw hn (by decide) he
    (ha.apart _ ha.center _ hu hne) i
  have hp := lift_sum hn u i
  simp only [hh,mul_zero,lift,← mul_sum] at hp
  exact (mul_eq_zero.mp hp).resolve_left (NearTransversals.sqrt_complex_ne hn)

theorem sine (hu : High (raw a) ε u) (hv : High (raw a) ε v)
    (hx : Meets u v) (hw : Polystochastic (raw a)) (hn : 0 < n)
    (he : small ε) (i : Fin 3) : 1-‖overlap (join u) (join v) i‖^2 ≤ 256*ε := by
  have hg (j : Fin 3) : 24/25 ≤ ‖overlap (join u) (join v) j‖ := by
    have hc := pow_le_pow_left₀ (NearTransversals.Geometry.gap_nonneg _)
      (hu.close hv hw hn (by decide) he.1 hx j) 2
    rw [NearTransversals.Geometry.gap_sq (show corr u v j ≤ 1 from hu.1.inner hv.1 j),
      mul_pow,Real.sq_sqrt he.1] at hc
    change 24/25 ≤ corr u v j
    linarith [he.2]
  have hu' : NearTransversals.Geometry.High a ε (join u) := ⟨hu.1,by rw [agree hn]; exact hu.2⟩
  have hv' : NearTransversals.Geometry.High a ε (join v) := ⟨hv.1,by rw [agree hn]; exact hv.2⟩
  have ht := hu'.close hv' (raw_valid.mp hw) hn he.1 ⟨0,hg 0⟩ i
  have hb := pow_le_pow_left₀ (NearTransversals.Geometry.distance_nonneg _ _ _) ht 2
  rw [mul_pow,Real.sq_sqrt he.1] at hb
  exact (NearTransversals.Geometry.distance_sine hu'.1 hv'.1 i).trans (by linarith [he.1])

end Cubic

end

end ArrayPermanents
