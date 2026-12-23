module

public import Tours.Potential
public import Tours.Concentration

/-!
# The random array and the number of cycles (Lemma 5.1, symmetry)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Tours

variable {n k : ℕ}

/-- The arcs which are the cheapest of their row or column in one of the `k` layers. -/
def Jar (y : Fin k × Fin n × Fin n → ℝ) (u v : Fin n) : Prop :=
  ∃ ℓ, (∀ v', y (ℓ, u, v) ≤ y (ℓ, u, v')) ∨ ∀ u', y (ℓ, u, v) ≤ y (ℓ, u', v)

open Classical in
/-- The cost of an arc: `0` in `P`, `1` in `J`, and `M` otherwise. -/
noncomputable def cst (Q : Equiv.Perm (Fin n)) (F : Finset (Fin n)) (M : ℕ)
    (y : Fin k × Fin n × Fin n → ℝ) (u v : Fin n) : ℕ :=
  if isP Q F u v then 0 else if Jar y u v then 1 else M

/-- The permutations of least cost. -/
noncomputable def Opt (Q : Equiv.Perm (Fin n)) (F : Finset (Fin n)) (M : ℕ)
    (y : Fin k × Fin n × Fin n → ℝ) : Finset (Equiv.Perm (Fin n)) :=
  {σ | ∀ τ : Equiv.Perm (Fin n), ∑ u, cst Q F M y u (σ u) ≤ ∑ u, cst Q F M y u (τ u)}

variable {Q : Equiv.Perm (Fin n)} {F : Finset (Fin n)} {M : ℕ}

lemma Opt_nonempty (y : Fin k × Fin n × Fin n → ℝ) : (Opt Q F M y).Nonempty := by
  obtain ⟨σ, -, h⟩ := exists_min_image univ
    (fun σ : Equiv.Perm (Fin n) => ∑ u, cst Q F M y u (σ u)) univ_nonempty
  exact ⟨σ, mem_filter.2 ⟨mem_univ _, fun τ => h τ (mem_univ _)⟩⟩

/-- The relabelled array. -/
noncomputable def act {S : Finset (Fin n)} (K : Equiv.Perm S) (hK : K ∈ kperm (kindC Q F S))
    (y : Fin k × Fin n × Fin n → ℝ) : Fin k × Fin n × Fin n → ℝ :=
  fun i => y (i.1, rowR Q F K hK i.2.1, colK K i.2.2)

section
variable {S : Finset (Fin n)} {K : Equiv.Perm S} (hK : K ∈ kperm (kindC Q F S))

lemma Jar_act (y : Fin k × Fin n × Fin n → ℝ) (u v : Fin n) :
    Jar (act K hK y) u v ↔ Jar y (rowR Q F K hK u) (colK K v) := by
  unfold Jar act
  refine exists_congr fun ℓ => or_congr ?_ ?_
  · exact ((colK K).surjective.forall (p := fun v' => y (ℓ, rowR Q F K hK u, colK K v)
      ≤ y (ℓ, rowR Q F K hK u, v'))).symm
  · exact ((rowR Q F K hK).surjective.forall (p := fun u' => y (ℓ, rowR Q F K hK u, colK K v)
      ≤ y (ℓ, u', colK K v))).symm

lemma cst_act (y : Fin k × Fin n × Fin n → ℝ) (u v : Fin n) :
    cst Q F M (act K hK y) u v = cst Q F M y (rowR Q F K hK u) (colK K v) := by
  classical
  unfold cst
  exact if_congr (isP_relabel hK u v).symm rfl (if_congr (Jar_act hK y u v) rfl rfl)

lemma sum_cst_act (y : Fin k × Fin n × Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ u, cst Q F M (act K hK y) u (σ u) = ∑ u, cst Q F M y u (relab Q F K hK σ u) := by
  rw [← Equiv.sum_comp (rowR Q F K hK) fun u => cst Q F M y u (relab Q F K hK σ u)]
  exact sum_congr rfl fun u _ => by rw [cst_act hK, relab_apply hK]

/-- The relabelling of permutations, as a bijection. -/
noncomputable def relabE : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  Equiv.equivCongr (rowR Q F K hK) (colK K)

lemma relabE_apply (σ : Equiv.Perm (Fin n)) : relabE hK σ = relab Q F K hK σ := rfl

lemma mem_Opt_act (y : Fin k × Fin n × Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    relab Q F K hK σ ∈ Opt Q F M y ↔ σ ∈ Opt Q F M (act K hK y) := by
  simp only [Opt, mem_filter, mem_univ, true_and, sum_cst_act hK]
  exact (relabE hK).surjective.forall

lemma card_Opt_act (y : Fin k × Fin n × Fin n → ℝ) :
    #(Opt Q F M (act K hK y)) = #(Opt Q F M y) := by
  refine card_bij (fun σ _ => relab Q F K hK σ) (fun σ h => (mem_Opt_act hK y σ).2 h)
    (fun σ _ τ _ h => (relabE hK).injective h) fun τ hτ => ?_
  obtain ⟨σ, rfl⟩ := (relabE hK).surjective τ
  exact ⟨σ, (mem_Opt_act hK y σ).1 hτ, rfl⟩

lemma act_injective : Function.Injective fun i : Fin k × Fin n × Fin n =>
    (i.1, rowR Q F K hK i.2.1, colK K i.2.2) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext ((rowR Q F K hK).injective h.2.1) ((colK K).injective h.2.2))

end

/-- The part of the average coming from the permutations with new columns `S`. -/
noncomputable def gS (Q : Equiv.Perm (Fin n)) (F : Finset (Fin n)) (M : ℕ) (S : Finset (Fin n))
    (y : Fin k × Fin n × Fin n → ℝ) : ℝ :=
  ∑ σ ∈ Opt Q F M y with newC Q F σ = S, (cyc2 σ : ℝ) / #(Opt Q F M y)

lemma gS_eq {S : Finset (Fin n)} {K : Equiv.Perm S} (hK : K ∈ kperm (kindC Q F S))
    (y : Fin k × Fin n × Fin n → ℝ) :
    gS Q F M S y = ∑ σ ∈ Opt Q F M (act K hK y) with newC Q F σ = S,
      (cyc2 (relab Q F K hK σ) : ℝ) / #(Opt Q F M (act K hK y)) := by
  unfold gS
  rw [card_Opt_act hK]
  symm
  refine sum_bij (fun σ _ => relab Q F K hK σ) (fun σ h => ?_)
    (fun σ _ τ _ h => (relabE hK).injective h) (fun τ hτ => ?_) fun σ _ => rfl
  · obtain ⟨h1, h2⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨(mem_Opt_act hK y σ).2 h1, (newC_relab hK).2 h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hτ
    obtain ⟨σ, rfl⟩ := (relabE hK).surjective τ
    exact ⟨σ, mem_filter.2 ⟨(mem_Opt_act hK y σ).1 h1, (newC_relab hK).1 h2⟩, rfl⟩

/-! ## Measurability -/

lemma measurableSet_Jar (u v : Fin n) :
    MeasurableSet {y : Fin k × Fin n × Fin n → ℝ | Jar y u v} := by
  have : {y : Fin k × Fin n × Fin n → ℝ | Jar y u v}
      = ⋃ ℓ, ((⋂ v', {y | y (ℓ, u, v) ≤ y (ℓ, u, v')}) ∪ ⋂ u', {y | y (ℓ, u, v) ≤ y (ℓ, u', v)}) := by
    ext y; simp [Jar]
  rw [this]
  refine MeasurableSet.iUnion fun ℓ => (MeasurableSet.iInter fun v' => ?_).union
    (MeasurableSet.iInter fun u' => ?_)
  · exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  · exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

lemma measurable_cst (u v : Fin n) :
    Measurable fun y : Fin k × Fin n × Fin n → ℝ => cst Q F M y u v := by
  classical
  unfold cst
  split_ifs
  · exact measurable_const
  · exact Measurable.ite (measurableSet_Jar u v) measurable_const measurable_const

lemma measurableSet_Opt (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {y : Fin k × Fin n × Fin n → ℝ | σ ∈ Opt Q F M y} := by
  have : {y : Fin k × Fin n × Fin n → ℝ | σ ∈ Opt Q F M y}
      = ⋂ τ : Equiv.Perm (Fin n), {y | ∑ u, cst Q F M y u (σ u) ≤ ∑ u, cst Q F M y u (τ u)} := by
    ext y; simp [Opt]
  rw [this]
  exact MeasurableSet.iInter fun τ => measurableSet_le
    (Finset.measurable_sum _ fun u _ => measurable_cst _ _)
    (Finset.measurable_sum _ fun u _ => measurable_cst _ _)

/-- A weighted average over the optimal permutations. -/
noncomputable def avgO (Q : Equiv.Perm (Fin n)) (F : Finset (Fin n)) (M : ℕ)
    (w : Equiv.Perm (Fin n) → ℝ) (y : Fin k × Fin n × Fin n → ℝ) : ℝ :=
  ∑ σ ∈ Opt Q F M y, w σ / #(Opt Q F M y)

lemma measurable_avgO (w : Equiv.Perm (Fin n) → ℝ) :
    Measurable fun y : Fin k × Fin n × Fin n → ℝ => avgO Q F M w y := by
  classical
  have hcard : Measurable fun y : Fin k × Fin n × Fin n → ℝ => (#(Opt Q F M y) : ℝ) := by
    have : ∀ y : Fin k × Fin n × Fin n → ℝ, (#(Opt Q F M y) : ℝ)
        = ∑ σ : Equiv.Perm (Fin n), if σ ∈ Opt Q F M y then (1:ℝ) else 0 := fun y => by simp
    simp_rw [this]
    exact Finset.measurable_sum _ fun σ _ =>
      Measurable.ite (measurableSet_Opt σ) measurable_const measurable_const
  have : ∀ y : Fin k × Fin n × Fin n → ℝ, avgO Q F M w y
      = ∑ σ : Equiv.Perm (Fin n), if σ ∈ Opt Q F M y then w σ / #(Opt Q F M y) else 0 := by
    intro y; unfold avgO; rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  exact Finset.measurable_sum _ fun σ _ =>
    Measurable.ite (measurableSet_Opt σ) (measurable_const.div hcard) measurable_const

lemma avgO_bound (w : Equiv.Perm (Fin n) → ℝ) {B : ℝ} (hw : ∀ σ, |w σ| ≤ B)
    (y : Fin k × Fin n × Fin n → ℝ) : |avgO Q F M w y| ≤ B := by
  have hc : (0:ℝ) < #(Opt Q F M y) := by exact_mod_cast card_pos.2 (Opt_nonempty y)
  unfold avgO
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun σ _ => (show |w σ / #(Opt Q F M y)| ≤ B / #(Opt Q F M y) by
    rw [abs_div, abs_of_pos hc]; exact div_le_div_of_nonneg_right (hw σ) hc.le)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']

lemma gS_avgO (S : Finset (Fin n)) (w : Equiv.Perm (Fin n) → ℝ)
    (y : Fin k × Fin n × Fin n → ℝ) :
    ∑ σ ∈ Opt Q F M y with newC Q F σ = S, w σ / #(Opt Q F M y)
      = avgO Q F M (fun σ => if newC Q F σ = S then w σ else 0) y := by
  unfold avgO
  rw [sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : newC Q F σ = S <;> simp [h]

/-- **The expected number of cycles** of an optimal permutation, in exponential form. -/
theorem cycles_mean (ν : Measure ℝ) [IsProbabilityMeasure ν] (hM : 1 ≤ M)
    (pos : Fin n → ℕ) (hpos : ∀ u, u ∉ F → pos u < pos (Q u)) :
    ∫ y, avgO Q F M (fun σ => (cyc2 σ : ℝ)) y
      ∂(Measure.pi fun _ : Fin k × Fin n × Fin n => ν) ≤ ((n:ℝ) + 1) ^ 2 := by
  classical
  set P := Measure.pi fun _ : Fin k × Fin n × Fin n => ν with hP
  have hPp : IsProbabilityMeasure P := by unfold P; infer_instance
  have hint : ∀ w : Equiv.Perm (Fin n) → ℝ, Integrable (avgO Q F M w) P := fun w => by
    refine Integrable.of_bound (measurable_avgO w).aestronglyMeasurable
      (∑ σ, |w σ|) (ae_of_all _ fun y => ?_)
    exact avgO_bound w (fun σ => single_le_sum (f := fun σ => |w σ|)
      (fun _ _ => abs_nonneg _) (mem_univ σ)) y
  -- split according to the new columns
  have hsplit : ∀ w : Equiv.Perm (Fin n) → ℝ, ∀ y : Fin k × Fin n × Fin n → ℝ,
      avgO Q F M w y = ∑ S : Finset (Fin n),
        avgO Q F M (fun σ => if newC Q F σ = S then w σ else 0) y := by
    intro w y
    simp_rw [← gS_avgO]
    unfold avgO
    exact (sum_fiberwise_of_maps_to (fun σ _ => mem_univ (newC Q F σ)) _).symm
  have hone : ∀ y : Fin k × Fin n × Fin n → ℝ, avgO Q F M (fun _ => 1) y = 1 := by
    intro y
    have hc : (#(Opt Q F M y) : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (Opt_nonempty y)).ne'
    unfold avgO; rw [sum_const, nsmul_eq_mul]; field_simp
  -- the bound for each `S`
  have key : ∀ S : Finset (Fin n),
      ∫ y, avgO Q F M (fun σ => if newC Q F σ = S then (cyc2 σ : ℝ) else 0) y ∂P
        ≤ ((n:ℝ) + 1) ^ 2 * ∫ y, avgO Q F M (fun σ => if newC Q F σ = S then 1 else 0) y ∂P := by
    intro S
    set 𝒦 := kperm (kindC Q F S) with h𝒦
    have h𝒦pos : 0 < #𝒦 := card_pos.2 ⟨1, by simp [h𝒦, kperm]⟩
    set I := ∫ y, avgO Q F M (fun σ => if newC Q F σ = S then (cyc2 σ : ℝ) else 0) y ∂P with hI
    have h1 : ∀ K : 𝒦, I = ∫ y, avgO Q F M
        (fun σ => if newC Q F σ = S then (cyc2 (relab Q F K.1 K.2 σ) : ℝ) else 0) y ∂P := by
      intro K
      have hmp : MeasurePreserving (act (k := k) K.1 K.2) P P := mp_inj ν (act_injective K.2)
      have h2 : ∀ y : Fin k × Fin n × Fin n → ℝ,
          avgO Q F M (fun σ => if newC Q F σ = S then (cyc2 σ : ℝ) else 0) y
          = avgO Q F M (fun σ => if newC Q F σ = S then (cyc2 (relab Q F K.1 K.2 σ) : ℝ) else 0)
            (act K.1 K.2 y) := by
        intro y
        rw [← gS_avgO, ← gS_avgO]; exact gS_eq K.2 y
      rw [hI]
      simp_rw [h2]
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable
        (measurable_avgO _).aestronglyMeasurable).symm
    have h3 : (#𝒦 : ℝ) * I = ∫ y, ∑ K : 𝒦, avgO Q F M
        (fun σ => if newC Q F σ = S then (cyc2 (relab Q F K.1 K.2 σ) : ℝ) else 0) y ∂P := by
      rw [integral_finsetSum _ fun K _ => hint _, ← sum_congr rfl fun K _ => h1 K, sum_const,
        card_univ, Fintype.card_coe, nsmul_eq_mul]
    have h4 : ∀ y : Fin k × Fin n × Fin n → ℝ, ∑ K : 𝒦, avgO Q F M
        (fun σ => if newC Q F σ = S then (cyc2 (relab Q F K.1 K.2 σ) : ℝ) else 0) y
        ≤ ((n:ℝ) + 1) ^ 2 * #𝒦 * avgO Q F M (fun σ => if newC Q F σ = S then 1 else 0) y := by
      intro y
      have hc : (0:ℝ) < #(Opt Q F M y) := by exact_mod_cast card_pos.2 (Opt_nonempty y)
      unfold avgO
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun σ hσ => ?_
      rw [← sum_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hc.le
      by_cases h : newC Q F σ = S
      · simp only [h, if_true, mul_one]
        subst h
        obtain ⟨a, b, hab, haσ⟩ := exists_dual (cst Q F M y) σ (mem_filter.1 hσ).2
        have h5 := relab_average pos hpos (σ := σ) (fun v => (b v : ℤ)) (by
          intro u hu hne
          have h6 := hab u (Q u)
          have h7 := haσ u
          have h8 : cst Q F M y u (Q u) = 0 := by unfold cst; rw [if_pos ⟨hu, rfl⟩]
          have h9 : 1 ≤ cst Q F M y u (σ u) := by
            unfold cst
            rw [if_neg fun h => hne h.2]
            split_ifs <;> omega
          exact_mod_cast (by omega : b (σ u) < b (Q u)))
        have h6 : ∑ K : 𝒦, cyc2 (relab Q F K.1 K.2 σ) ≤ (n+1)^2 * #𝒦 := h5
        exact_mod_cast h6
      · simp [h]
    have h5 := integral_mono (integrable_finsetSum _ fun K _ => hint _)
      ((hint _).const_mul _) h4
    rw [← h3, integral_const_mul] at h5
    have h𝒦' : (0:ℝ) < #𝒦 := by exact_mod_cast h𝒦pos
    refine le_of_mul_le_mul_left ?_ h𝒦'
    calc (#𝒦 : ℝ) * I ≤ _ := h5
      _ = _ := by ring
  calc _ = ∑ S : Finset (Fin n),
        ∫ y, avgO Q F M (fun σ => if newC Q F σ = S then (cyc2 σ : ℝ) else 0) y ∂P := by
        rw [← integral_finsetSum _ fun S _ => hint _]
        exact integral_congr_ae (ae_of_all _ fun y => hsplit _ y)
    _ ≤ ∑ S : Finset (Fin n), ((n:ℝ) + 1) ^ 2
        * ∫ y, avgO Q F M (fun σ => if newC Q F σ = S then 1 else 0) y ∂P :=
        sum_le_sum fun S _ => key S
    _ = ((n:ℝ) + 1) ^ 2 := by
        rw [← mul_sum, ← integral_finsetSum _ fun S _ => hint _]
        have : ∀ y : Fin k × Fin n × Fin n → ℝ, ∑ S : Finset (Fin n),
            avgO Q F M (fun σ => if newC Q F σ = S then (1:ℝ) else 0) y = 1 := fun y => by
          rw [← hsplit (fun _ => 1) y, hone]
        simp_rw [this]; simp

end Tours
