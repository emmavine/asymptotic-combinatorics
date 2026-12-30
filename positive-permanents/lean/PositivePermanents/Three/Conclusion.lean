module

public import PositivePermanents.Three.Series
public import PositivePermanents.Sectors.Cover
public import ArrayPermanents.Cubic.Local

@[expose] public section

/-! Uniform expansion for three parts. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Bundles

namespace Three

open Filter PerfectCovers.Full
open NearTransversals (raw part)

theorem uniform : Sectors.Uniform 3 := by
  obtain ⟨s,p,hp⟩ := NearTransversals.compatible_parameters
  let C := max 1 (max p.C (2 * constant s))
  have hc : p.C ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : 2*constant s ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨Sectors.constant p.ε,C,Sectors.one_le_constant _,le_max_left _ _,?_⟩
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℕ)).and ((localized_test p).and
      (Cubic.weighted_local hp.fits hδ)))
  refine ⟨N,(hN N le_rfl).1,?_⟩
  intro n hn w hw
  obtain ⟨hn',hr,hl⟩ := hN n hn
  let a := uncurry3 w
  have hw' : Polystochastic (raw a) := by simpa [a] using hw
  obtain ⟨A,ha⟩ := Bundles.cover hw' hn' (by decide) (Cubic.tiny p)
  rw [← raw_uncurry3 w]
  apply Sectors.of_cover (by decide) hn' hw' p.epsilon_pos (Cubic.tiny p) ha
    (fun u => part a n p.α (Cubic.join u))
  · rw [top_normalized _ (by decide) hn',Complex.ofReal_mul,Complex.ofReal_natCast,
      Cubic.residual_eq p hn' hw' ha (Cubic.tiny p)]
    exact (hr a (raw_valid.mp hw') _ (Cubic.cubic_cover ha hn' hw' (Cubic.tiny p))).trans
      (div_le_div_of_nonneg_right hc (by positivity))
  · exact (Cubic.weighted_center hp.fits hn' hw').trans
      (div_le_div_of_nonneg_right (hp.main.trans hc) (by positivity))
  · exact fun u hu => hl a hw' _ (ha.good _ hu)
  · intro u hu _
    rw [level_lift (by decide) hn']
    exact (series (Cubic.joined hn' hw' (Cubic.tiny p) (ha.good _ hu))
      (raw_valid.mp hw') hn' hp.fits (ha.good _ hu).good.2).trans
        (mul_le_mul_of_nonneg_right he (Envelope.rate_pos _ _).le)

end Three

end

end PositivePermanents
