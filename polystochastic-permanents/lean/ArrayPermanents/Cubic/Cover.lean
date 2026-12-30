module

public import ArrayPermanents.Cubic.Bridge
public import PerfectCovers.Full.Local
public import PerfectCovers.Full.Endpoint
public import ArrayPermanents.Consequences.Near

@[expose] public section

/-! Trilinear cover, weights and exact extraction at full degree. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 raw UnitBlocks Stationary ZeroMeans scaled center overlap allAxes block replaceBlock)
open Bundles
open Filter PerfectCovers.Full
open NearTransversals (Parameters pairing partialForm residual part)

namespace Cubic

variable {n : ℕ} {a : Array3 n} {u v : Bundle 3 n} {ε : ℝ} {A : Finset (Bundle 3 n)}

set_option maxHeartbeats 600000 in
theorem cubic_cover (ha : Bundles.Cover (raw a) ε A) (hn : 0 < n)
    (hw : Polystochastic (raw a)) (he : small ε) :
    NearTransversals.Cover a ε (axes A) where
  size := card_erase_le.trans (card_image_le.trans (ha.size hw hn (by decide) he))
  good x hx := by
    obtain ⟨hc,hm⟩ := mem_erase.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact ⟨uncentered ha hn hw he hu hc,_,(ha.good _ hu).good.2,joined hn hw he (ha.good _ hu)⟩
  separate x hx y hy hxy i := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_erase.mp hx).2
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_erase.mp hy).2
    have hu' := (ha.good _ hu).peak (by decide) hn
    have hv' := (ha.good _ hv).peak (by decide) hn
    have ht := linear_est hu' hv' hw hn (by decide) he
      (ha.apart _ hu _ hv (fun h => hxy (congrArg join h))) he.1 hu'.high hv'.high i
    exact ht.trans (by linarith [he.1])
  covers z hz hf := by
    let v : Bundle 3 n := fun i x => z (i,x)
    have hv : High (raw a) ε v := ⟨hz,by rw [← agree hn]; exact hf⟩
    obtain ⟨u,hu,hm,_⟩ := ha.near _ hv
    have hx : join u ∈ allAxes (axes A) := by
      rw [axes_eq ha]
      exact mem_image_of_mem _ hu
    exact ⟨join u,mem_insert.mp hx,sine (ha.good _ hu).good hv hm hw hn he⟩

theorem phase_eq (hn : 0 < n) (a : Array3 n) (u : Bundle 3 n) :
    weight (raw a) (lift u) = PerfectCovers.Full.multiplier (join u) ‖form (raw a) u‖ := by
  rw [weight,level_lift (by decide) hn,PerfectCovers.Full.multiplier,PerfectCovers.Z,
    NearTransversals.test,Fintype.prod_prod_type]
  simp only [map_prod,lift,join]

theorem residual_eq (p : Parameters) (hn : 0 < n) (hw : Polystochastic (raw a))
    (ha : Bundles.Cover (raw a) p.ε A) (he : small p.ε) :
    (n:ℂ) * (value (raw a):ℂ) - (∑ u ∈ A, part a n p.α (join u)) =
      pairing (partialForm a n) (residual p.α (axes A)) := by
  have hc := cubic_cover ha hn hw he
  have ht := endpoint_test a hn (le_refl n)
  have he' : normalized (raw a) n = NearTransversals.normalized a n :=
    normalized_three a n
  rw [← he',top_normalized _ (by decide) hn,Complex.ofReal_mul,Complex.ofReal_natCast,
    NearTransversals.pairing_sectors a n p.α (axes A)] at ht
  rw [ht,← sum_image join_inj.injOn,← axes_eq ha,allAxes,sum_insert (hc.center_out hn)]
  ring

end Cubic

end

end ArrayPermanents
