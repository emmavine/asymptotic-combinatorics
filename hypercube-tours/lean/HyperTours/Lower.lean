module

public import HyperTours.Basic

/-!
# The lower bound (article, Lemma 3.3 applied to the cube)

Everything comes from `Tours.Gmax_conc` and `Tours.tendsto_gLim`, proved for all simple regular
graphs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace HyperTours

open Tours

variable {s : ℝ} {ρ μ : Measure ℝ}

lemma tendsto_exp_neg_two_pow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-c * 2 ^ n))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop_of_neg (neg_lt_zero.2 hc)

/-- With high probability every `2`-factor of `Q n` costs at least `(β - ε) 2^n n^{-1/s}`. -/
theorem lower_factor (hs : 0 < s) (hρ : IsCostLaw s ρ) (hμ : IsSolution 2 s μ) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n : ℕ => cubeCosts n ρ
      {z | scale s n * factorCost n z < beta s μ - ε}) atTop (𝓝 0) := by
  have := hρ.prob
  have h1 := tendsto_gLim (r := 2) (by norm_num) hs hμ
  obtain ⟨L, hL1, hL⟩ := ((h1.eventually (lt_mem_nhds
    (show beta s μ - ε/2 < beta s μ by linarith))).and (eventually_gt_atTop 0)).exists
  push_cast at hL1
  obtain ⟨c, hc, h⟩ := Gmax_conc (r := 2) (by norm_num) hs hL hρ (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_two_pow hc) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually h, eventually_ge_atTop 2] with n hn h2n
  have hm1 : n - 1 + 1 = n := by omega
  -- the cube with vertices renamed `Fin (2^n)`
  set e : Cube n ≃ Fin (2^n) := Fintype.equivFinOfCardEq (by simp) with he
  set G : SimpleGraph (Fin (2^n)) := (Q n).map e.toEmbedding with hG
  haveI : DecidableRel G.Adj := Classical.decRel _
  have hGadj : ∀ x y, G.Adj x y ↔ (Q n).Adj (e.symm x) (e.symm y) := by
    intro x y
    rw [hG, SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rw [← ha, ← hb]
      simpa using hab
    · intro hab
      exact ⟨_, _, hab, e.apply_symm_apply x, e.apply_symm_apply y⟩
  have hreg : G.IsRegularOfDegree (n - 1 + 1) := by
    intro v
    refine (Eq.trans ?_ (regular_cube n (e.symm v))).trans hm1.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun a _ => e.symm a) (fun a ha => ?_) (fun a _ b _ h => e.symm.injective h)
      fun b hb => ⟨e b, ?_, e.symm_apply_apply b⟩
    · rw [SimpleGraph.mem_neighborFinset] at ha ⊢
      exact (hGadj _ _).1 ha
    · rw [SimpleGraph.mem_neighborFinset] at hb ⊢
      rw [hGadj, e.symm_apply_apply]
      exact hb
  have h3 := (hn (2^n) G hreg).1
  rw [hm1] at h3
  have := isProb_rsc hρ n
  -- the costs on the renamed cube
  set d : ℝ := (n:ℝ) ^ (1/s) with hd
  have hd0 : 0 ≤ d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsc : Measurable fun x : ℝ => d * x := measurable_id.const_mul d
  have hinj : Function.Injective (Sym2.map e.symm) := Sym2.map.injective e.symm.injective
  have hmp : MeasurePreserving
      (fun (z : Sym2 (Cube n) → ℝ) (f : Sym2 (Fin (2^n))) => d * z (Sym2.map e.symm f))
      (cubeCosts n ρ) (Measure.pi fun _ => rsc s ρ n) := by
    have a : MeasurePreserving (fun (z : Sym2 (Cube n) → ℝ) e' => d * z e') (cubeCosts n ρ)
        (Measure.pi fun _ => rsc s ρ n) :=
      measurePreserving_pi _ _ fun _ => ⟨hsc, rfl⟩
    exact (mp_inj (rsc s ρ n) hinj).comp a
  have h4 : cubeCosts n ρ {z | scale s n * factorCost n z < beta s μ - ε}
      ≤ (Measure.pi fun _ => rsc s ρ n)
        {W | (gLim 2 s L + ε/2) * ((2^n : ℕ):ℝ) ≤ Gmax G 2 L W} := by
    refine le_trans ?_ (hmp.map_eq ▸ Measure.le_map_apply hmp.measurable.aemeasurable _)
    refine measure_mono_ae ?_
    filter_upwards [cubeCosts_ae_nonneg hρ n] with z hz hlt
    change scale s n * factorCost n z < beta s μ - ε at hlt
    change (gLim 2 s L + ε/2) * ((2^n : ℕ):ℝ)
      ≤ Gmax G 2 L (fun f => d * z (Sym2.map e.symm f))
    obtain ⟨M, hM, hc'⟩ := exists_leastCost (P := IsTwoFactor (Q n))
      ((exists_tour_cube h2n).imp fun M h => IsTour.isTwoFactor h) z
    set M' : Finset (Sym2 (Fin (2^n))) := M.image (Sym2.map e) with hM'
    have hcancel : ∀ a : Sym2 (Cube n), Sym2.map e.symm (Sym2.map e a) = a := fun a => by
      rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id]
    have hei : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
    have hdeg : ∀ v, #{f ∈ M' | v ∈ f} = 2 := by
      intro v
      have : {f ∈ M' | v ∈ f} = {a ∈ M | e.symm v ∈ a}.image (Sym2.map e) := by
        rw [hM', filter_image]
        congr 1
        refine filter_congr fun a _ => ?_
        rw [Sym2.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩; simpa using hx
        · intro h'; exact ⟨_, h', e.apply_symm_apply v⟩
      rw [this, card_image_of_injective _ hei]
      exact hM.2 _
    have hp : M' ∈ pfac G 2 := by
      refine mem_pfac.2 ⟨fun f hf => ?_, fun v => (hdeg v).le⟩
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hf
      rw [SimpleGraph.mem_edgeFinset]
      have h5 := hM.1 a ha
      revert h5
      induction a using Sym2.ind with
      | _ x y =>
        intro h5
        rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, hGadj]
        simpa using h5
    have hcard : #M' = 2^n := by
      have h6 : ∑ v : Fin (2^n), #{f ∈ M' | v ∈ f} = 2 * 2^n := by
        rw [sum_congr rfl fun v _ => hdeg v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm]
      have h7 : ∑ v : Fin (2^n), #{f ∈ M' | v ∈ f} = 2 * #M' := by
        simp_rw [card_filter]
        rw [sum_comm]
        have : ∀ f ∈ M', (∑ v : Fin (2^n), if v ∈ f then 1 else 0) = 2 := fun f hf => by
          rw [← card_filter]
          have h8 : univ.filter (fun v => v ∈ f) = f.toFinset := by ext; simp
          have h9 : ¬ f.IsDiag :=
            G.not_isDiag_of_mem_edgeSet (by simpa using (mem_pfac.1 hp).1 hf)
          rw [h8, Sym2.card_toFinset_of_not_isDiag f h9]
        rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
      omega
    have h8 : ∑ f ∈ M', gainφ L (d * z (Sym2.map e.symm f))
        = 2 * L * ((2^n : ℕ):ℝ) - d * factorCost n z := by
      have h9 : ∀ f, gainφ L (d * z (Sym2.map e.symm f))
          = 2 * L - d * z (Sym2.map e.symm f) := fun f => by
        unfold gainφ; rw [max_eq_left (mul_nonneg hd0 (hz _))]
      rw [sum_congr rfl fun f _ => h9 f, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul]
      unfold factorCost
      rw [hc', mul_sum, hM', sum_image fun a _ b _ h => hei h]
      simp_rw [hcancel]
      ring
    have h10 : ∑ f ∈ M', gainφ L (d * z (Sym2.map e.symm f))
        ≤ Gmax G 2 L (fun f => d * z (Sym2.map e.symm f)) :=
      le_sup' (fun M => ∑ f ∈ M, gainφ L (d * z (Sym2.map e.symm f))) hp
    have h11 : scale s n * factorCost n z = d * factorCost n z / ((2^n : ℕ):ℝ) := by
      unfold scale; rw [← hd]; push_cast; ring
    have hpos : (0:ℝ) < ((2^n : ℕ):ℝ) := by positivity
    have h12 : d * factorCost n z < (beta s μ - ε) * ((2^n : ℕ):ℝ) := by
      rw [h11] at hlt
      rwa [div_lt_iff₀ hpos] at hlt
    have h13 : (gLim 2 s L + ε/2) * ((2^n : ℕ):ℝ)
        ≤ (2 * L - (beta s μ - ε)) * ((2^n : ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    nlinarith
  refine h4.trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h3.trans (le_of_eq ?_))
  push_cast; ring_nf

end HyperTours
