module

public import ArrayPermanents.Cubic.Cover
public import NearTransversals.ChoiceParameters

@[expose] public section

/-! The weighted central value and a uniform local comparison. -/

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

variable {p : Parameters} {s : NearTransversals.Savings}

theorem tiny (p : Parameters) : small p.ε := by
  exact ⟨p.epsilon_pos.le,by linarith [p.epsilon_small,p.alpha_small]⟩

theorem weighted_center (hs : s.Fits p.α p.ε) (hn : 0 < n) (hw : Polystochastic (raw a)) :
    ‖part a n p.α (center n) - (ArrayPermanents.multiplier (raw a) : ℂ)‖ ≤
      NearTransversals.Reveal.constantCost s p.α / n := by
  have he : NearTransversals.leading a n = ArrayPermanents.multiplier (raw a) := by
    rw [NearTransversals.leading,ArrayPermanents.multiplier,if_pos rfl,raw_density]
    congr 1
    field_simp
  rw [← he]
  exact central_bound hs (raw_valid.mp hw) hn

theorem weighted_local (hs : s.Fits p.α p.ε) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Array3 n, Polystochastic (raw a) → ∀ u : Bundle 3 n,
    Winner (raw a) p.ε u → ‖part a n p.α (join u) -
      (ArrayPermanents.multiplier (raw a):ℂ)*weight (raw a) (lift u)‖ ≤ δ := by
  have hd' : 0 < δ/2 := by positivity
  have ht := tendsto_const_div_atTop_nhds_zero_nat (NearTransversals.Reveal.constantCost s p.α)
  filter_upwards [eventually_ge_atTop 1,eventual_sum hs hd',ht.eventually (gt_mem_nhds hd')]
    with n hn hm ht
  intro a hw u hu
  have hw' := raw_valid.mp hw
  have hv := joined hn hw (tiny p) hu
  have hf := hv.frame hn
  have ha := hm _ hw' (join u) hv.1 _ hf hu.good.2
  rw [← compare_identity hw' hn hv] at ha
  have hz : ‖weight (raw a) (lift u)‖ ≤ 1 := hu.good.1.mass hw (by decide) hn
  rw [← phase_eq hn] at ha
  rw [mul_comm (ArrayPermanents.multiplier _ : ℂ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (weight (raw a) (lift u) * part a n p.α (center n)) _).trans ?_
  rw [← mul_sub,norm_mul]
  have hb := (mul_le_of_le_one_left (norm_nonneg _) hz).trans (weighted_center hs hn hw)
  exact (add_le_add ha (hb.trans ht.le)).trans_eq (by ring)

theorem assemble {I : Type*} (hn : 0 < n) (S : Finset I) (hs : S.card ≤ 2*n)
    (X Y : I → ℂ) (z c : ℂ) {δ : ℝ} (hd : 0 < δ)
    (hg : ‖(n:ℂ)*z - (∑ i ∈ S, X i)‖ ≤ δ/2)
    (hl : ∀ i ∈ S, ‖X i - c*Y i‖ ≤ δ/4) :
    ‖z - c*(∑ i ∈ S, Y i)/(n:ℂ)‖ ≤ δ := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : ‖(∑ i ∈ S, X i) - c*(∑ i ∈ S, Y i)‖ ≤ 2*n*(δ/4) := by
    rw [mul_sum,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum hl).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  have ht := norm_sub_le_norm_sub_add_norm_sub ((n:ℂ)*z) (∑ i ∈ S, X i) (c*∑ i ∈ S, Y i)
  rw [← mul_le_mul_iff_right₀ (show 0 < (n:ℝ) by positivity)]
  conv_lhs => lhs; rw [← Complex.norm_natCast n]
  rw [← norm_mul,mul_sub,mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  exact ht.trans ((add_le_add hg hh).trans (by nlinarith))

theorem at_cubic (hs : s.Fits p.α p.ε) :
    StationaryFormula 3 := by
  let C := max 1089 (1/p.ε)
  have hc : 1089 ≤ C := le_max_left _ _
  have hce : 1 ≤ C*p.ε := (div_le_iff₀ p.epsilon_pos).mp (le_max_right _ _)
  refine ⟨C,by linarith,?_⟩
  intro δ hd
  have ht := tendsto_const_div_atTop_nhds_zero_nat p.C
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℕ)).and ((localized_test p).and
      ((ht.eventually (gt_mem_nhds (show (0:ℝ) < δ/2 by positivity))).and
      (weighted_local hs (show (0:ℝ) < δ/4 by positivity)))))
  refine ⟨N,(hN N le_rfl).1,?_⟩
  intro n hn w hw
  obtain ⟨hn',hr,ht',hl⟩ := hN n hn
  let a := uncurry3 w
  have hw' : Polystochastic (raw a) := by simpa [a] using hw
  obtain ⟨A,ha⟩ := Bundles.cover hw' hn' (by decide) (tiny p)
  rw [← raw_uncurry3 w]
  refine ⟨A.image lift,ha.family hw' (by decide) hn' (tiny p) hc hce,?_⟩
  rw [sum_image (lift_inj hn').injOn]
  apply assemble hn' A (ha.size hw' hn' (by decide) (tiny p))
    (fun u => part a n p.α (join u)) (fun u => weight (raw a) (lift u)) _ _ hd
  · rw [residual_eq p hn' hw' ha (tiny p)]
    exact (hr a (raw_valid.mp hw') _ (cubic_cover ha hn' hw' (tiny p))).trans ht'.le
  · exact fun u hu => hl a hw' _ (ha.good _ hu)

theorem stationary_three : StationaryFormula 3 := by
  obtain ⟨s,p,hp⟩ := NearTransversals.compatible_parameters
  exact at_cubic hp.fits

end Cubic

end

end ArrayPermanents
