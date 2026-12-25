module

public import LargeDegrees.Imported.Vertex

@[expose] public section

/-!
# Localisation: outside the two boxes the integral of the modulus is negligible
-/

namespace LargeDegrees.Imported

open Finset BoundedDegree BoundedDegree.Local MeasureTheory LargeDegrees.Spectral Filter
open scoped Classical Real ENNReal

noncomputable section

variable {N s d : ℕ}

/-- Lebesgue measure on the cube `(-π, π]^N`. -/
abbrev cubeM (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => per

/-- The cube. -/
def cube (N : ℕ) : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Ioc (-π) π

lemma ae_cube : ∀ᵐ θ ∂cubeM N, θ ∈ cube N := by
  have : ∀ᵐ θ ∂cubeM N, ∀ v, θ v ∈ Set.Ioc (-π) π := by
    refine ae_all_iff.2 fun v => ?_
    have h : ∀ᵐ x ∂per, x ∈ Set.Ioc (-π) π := ae_restrict_mem measurableSet_Ioc
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => per) v).ae h
  filter_upwards [this] with θ hθ v _
  exact hθ v

lemma cubeM_univ : cubeM N Set.univ = ENNReal.ofReal ((2 * π) ^ N) := by
  rw [Measure.pi_univ]
  simp only [per_univ, prod_const, card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

@[fun_prop]
lemma continuous_chord : Continuous chord := by
  unfold chord; exact (continuous_circ.sub continuous_const).norm

lemma continuous_psi (l : ℝ) : Continuous (psi l) := by
  unfold psi; exact (continuous_const.add (continuous_const.mul continuous_circ)).norm

lemma continuous_esum (e : Sym2 (Fin N)) : Continuous fun θ : Fin N → ℝ => esum θ e := by
  induction e using Sym2.ind with
  | _ a b => simp only [esum_mk]; fun_prop

lemma continuous_fmod (H : SimpleGraph (Fin N)) (l : ℝ) : Continuous (fmod H l) :=
  continuous_finsetProd _ fun e _ => (continuous_psi l).comp (continuous_esum e)

/-- `fmod` with values in `ℝ≥0∞`. -/
def fE (H : SimpleGraph (Fin N)) (l : ℝ) (θ : Fin N → ℝ) : ℝ≥0∞ := ENNReal.ofReal (fmod H l θ)

lemma measurable_fE (H : SimpleGraph (Fin N)) (l : ℝ) : Measurable (fE H l) :=
  ENNReal.measurable_ofReal.comp (continuous_fmod H l).measurable

/-- `R(k) = {∑ |e^{iθ_v} - 1|² ≤ k}`. -/
def Rk (N : ℕ) (k : ℝ) : Set (Fin N → ℝ) := {θ | ∑ v, chord (θ v) ^ 2 ≤ k}

/-- All chords `< h/2`. -/
def Small (N : ℕ) (h : ℝ) : Set (Fin N → ℝ) := {θ | ∀ v, chord (θ v) < h / 2}

/-- The chord of `θ_v` is at least `h/2`. -/
def Far (v : Fin N) (h : ℝ) : Set (Fin N → ℝ) := {θ | h / 2 ≤ chord (θ v)}

lemma measurableSet_Rk (k : ℝ) : MeasurableSet (Rk N k) :=
  measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const

lemma measurableSet_Far (v : Fin N) (h : ℝ) : MeasurableSet (Far v h) :=
  measurableSet_le measurable_const (Continuous.measurable (by fun_prop))

lemma measurableSet_Small (h : ℝ) : MeasurableSet (Small N h) := by
  have : Small N h = ⋂ v, {θ : Fin N → ℝ | chord (θ v) < h / 2} := by
    ext; simp [Small]
  rw [this]
  exact MeasurableSet.iInter fun v => measurableSet_lt (Continuous.measurable (by fun_prop)) measurable_const

lemma measurableSet_cube : MeasurableSet (cube N) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- The bound of the conditional tail. -/
def delt (N s : ℕ) (l k h : ℝ) : ℝ :=
  2 * π * N * Real.exp (-(l * (1 - l) * s * h ^ 2 / 64) + (k + 1) + 4 * k * Real.log (16 * π * k * N))

/-- **One vertex.** -/
lemma vertex_step {H : SimpleGraph (Fin N)} (hH : IsRegular H s) {l k h : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hN : 2 ≤ N) (hs : 0 < s) (hsN : s ≤ N) (hk1 : 1 ≤ k) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hks : 512 * k ≤ s * h ^ 2) (hks' : 8 * k ≤ s) (hNh : 8 / (N : ℝ) ≤ h) (v : Fin N) :
    ∫⁻ θ in Rk N k ∩ Far v h, fE H l θ ∂cubeM N
      ≤ ENNReal.ofReal (delt N s l k h) * ∫⁻ θ in Rk N (k + h ^ 2 / 4), fE H l θ ∂cubeM N := by
  have hN' : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  set δ := ENNReal.ofReal (delt N s l k h) with hδ
  set A := cube N ∩ (Rk N k ∩ Far v h) with hA
  set B := Rk N (k + h ^ 2 / 4) with hB
  have hAm : MeasurableSet A := measurableSet_cube.inter ((measurableSet_Rk _).inter (measurableSet_Far _ _))
  have hBm : MeasurableSet B := measurableSet_Rk _
  have e1 : ∫⁻ θ in Rk N k ∩ Far v h, fE H l θ ∂cubeM N = ∫⁻ θ, A.indicator (fE H l) θ ∂cubeM N := by
    rw [lintegral_indicator hAm]
    refine setLIntegral_congr ?_
    filter_upwards [ae_cube (N := N)] with θ hθ
    exact ⟨fun h => ⟨hθ, h⟩, fun h => h.2⟩
  have e2 : δ * ∫⁻ θ in B, fE H l θ ∂cubeM N = ∫⁻ θ, δ * B.indicator (fE H l) θ ∂cubeM N := by
    rw [lintegral_const_mul _ ((measurable_fE H l).indicator hBm), lintegral_indicator hBm]
  rw [e1, e2]
  refine lintegral_le_of_lmarginal_le {v} ((measurable_fE H l).indicator hAm)
    (((measurable_fE H l).indicator hBm).const_mul _) fun θ => ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  dsimp only
  have hmu : Measurable fun y => B.indicator (fE H l) (Function.update θ v y) :=
    ((measurable_fE H l).indicator hBm).comp (measurable_update θ)
  rw [lintegral_const_mul δ hmu]
  by_cases hθ : (∀ u, u ≠ v → θ u ∈ Set.Ioc (-π) π) ∧ ∑ u ∈ univ.erase v, chord (θ u) ^ 2 ≤ k
  swap
  · have h0 : ∀ y, A.indicator (fE H l) (Function.update θ v y) = 0 := by
      intro y
      refine Set.indicator_of_notMem (fun hy => hθ ⟨fun u hu => ?_, ?_⟩) _
      · have := hy.1 u (Set.mem_univ _)
        rwa [Function.update_of_ne hu] at this
      · have h1 : ∑ u, chord (Function.update θ v y u) ^ 2 ≤ k := hy.2.1
        refine le_trans ?_ h1
        rw [← sum_erase_add univ _ (mem_univ v)]
        refine le_add_of_le_of_nonneg (le_of_eq (sum_congr rfl fun u hu => ?_)) (sq_nonneg _)
        rw [Function.update_of_ne (ne_of_mem_erase hu)]
    simp [h0]
  obtain ⟨hmem, hsum⟩ := hθ
  set θ0 := Function.update θ v 0 with hθ0
  have habs : ∀ u, |θ0 u| ≤ π := by
    intro u
    by_cases hu : u = v
    · subst hu; rw [hθ0, Function.update_self, abs_zero]; exact Real.pi_pos.le
    · rw [hθ0, Function.update_of_ne hu]
      exact abs_le.2 ⟨(hmem u hu).1.le, (hmem u hu).2⟩
  have hnb : ∀ u ∈ H.neighborFinset v, u ≠ v := fun u hu => ((H.mem_neighborFinset v u).1 hu).ne'
  have hsumn : ∑ u ∈ H.neighborFinset v, chord (θ0 u) ^ 2 ≤ k := by
    have h1 : ∑ u ∈ H.neighborFinset v, chord (θ0 u) ^ 2 = ∑ u ∈ H.neighborFinset v, chord (θ u) ^ 2 :=
      sum_congr rfl fun u hu => by rw [hθ0, Function.update_of_ne (hnb u hu)]
    rw [h1]
    exact le_trans (sum_le_sum_of_subset_of_nonneg
      (fun u hu => mem_erase.2 ⟨hnb u hu, mem_univ _⟩) fun _ _ _ => sq_nonneg _) hsum
  have hup : ∀ y, Function.update θ0 v y = Function.update θ v y := fun y => by
    rw [hθ0, Function.update_idem]
  have hf : ∀ y, fE H l (Function.update θ v y)
      = ENNReal.ofReal (rest H l v θ0) * ENNReal.ofReal (star H l v θ0 y) := by
    intro y
    rw [fE, ← hup, fmod_update, ENNReal.ofReal_mul]
    exact prod_nonneg fun _ _ => psi_nonneg _ _
  set T := Real.exp (-(l * (1 - l) * s * h ^ 2 / 64)) with hT
  set c := Real.exp (-(k + 1) - 4 * k * Real.log (16 * π * k * N)) with hc
  have up : ∫⁻ y, A.indicator (fE H l) (Function.update θ v y) ∂per
      ≤ ENNReal.ofReal (rest H l v θ0) * ENNReal.ofReal T * ENNReal.ofReal (2 * π) := by
    have h1 : ∀ y, A.indicator (fE H l) (Function.update θ v y)
        ≤ ENNReal.ofReal (rest H l v θ0) * ENNReal.ofReal T := by
      intro y
      refine Set.indicator_apply_le' (fun hy => ?_) fun _ => zero_le
      rw [hf]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
      have hfar : h / 2 ≤ chord y := by
        have := hy.2.2
        simpa [Far, Function.update_self] using this
      exact star_tail hH hl0 hl1 hs hh hsumn (le_trans (by linarith) hks) hks' hfar
    refine (lintegral_mono h1).trans (le_of_eq ?_)
    rw [lintegral_const, per_univ]
  obtain ⟨S, hSm, hSsub, hSvol, hSfar, hSstar⟩ :=
    star_center hH hl0 hl1 hN hs hsN habs hk1 hh hh1 hsumn hks hks' hNh
  have low : ENNReal.ofReal (rest H l v θ0) * ENNReal.ofReal c * ENNReal.ofReal (1 / N)
      ≤ ∫⁻ y, B.indicator (fE H l) (Function.update θ v y) ∂per := by
    have h1 : ∀ y ∈ S, ENNReal.ofReal (rest H l v θ0) * ENNReal.ofReal c
        ≤ B.indicator (fE H l) (Function.update θ v y) := by
      intro y hy
      have hyB : Function.update θ v y ∈ B := by
        change ∑ u, chord (Function.update θ v y u) ^ 2 ≤ k + h ^ 2 / 4
        rw [← sum_erase_add univ _ (mem_univ v), Function.update_self]
        refine add_le_add (le_of_eq_of_le (sum_congr rfl fun u hu => ?_) hsum) ?_
        · rw [Function.update_of_ne (ne_of_mem_erase hu)]
        · have := pow_le_pow_left₀ (chord_nonneg _) (hSfar y hy).le 2
          refine this.trans (le_of_eq (by ring))
      rw [Set.indicator_of_mem hyB, hf]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hSstar y hy)) _
    have hper : per S = volume S := by
      rw [per, Measure.restrict_apply hSm, Set.inter_eq_left.2 hSsub]
    calc _ ≤ ENNReal.ofReal (rest H l v θ0) * ENNReal.ofReal c * per S :=
          mul_le_mul_right (hper ▸ hSvol) _
      _ = ∫⁻ _ in S, ENNReal.ofReal (rest H l v θ0) * ENNReal.ofReal c ∂per := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in S, B.indicator (fE H l) (Function.update θ v y) ∂per := setLIntegral_mono' hSm h1
      _ ≤ _ := setLIntegral_le_lintegral _ _
  refine up.trans (le_trans (le_of_eq ?_) (mul_le_mul_right low δ))
  have key : T * (2 * π) = delt N s l k h * (c * (1 / N)) := by
    have e : delt N s l k h * (c * (1 / N)) = 2 * π * (Real.exp (-(l * (1 - l) * s * h ^ 2 / 64) + (k + 1)
        + 4 * k * Real.log (16 * π * k * N)) * c) := by
      unfold delt; field_simp
    rw [e, hc, ← Real.exp_add, mul_comm, hT]
    congr 2; ring
  have hd0 : 0 ≤ delt N s l k h := by unfold delt; positivity
  have hT0 : 0 ≤ T := (Real.exp_pos _).le
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  rw [hδ, mul_assoc, ← ENNReal.ofReal_mul hT0, key, ENNReal.ofReal_mul hd0, ENNReal.ofReal_mul hc0]
  ring

/-- Union over the vertices. -/
lemma far_sum {H : SimpleGraph (Fin N)} (hH : IsRegular H s) {l k h q : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hN : 2 ≤ N) (hs : 0 < s) (hsN : s ≤ N) (hk1 : 1 ≤ k) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hks : 512 * k ≤ s * h ^ 2) (hks' : 8 * k ≤ s) (hNh : 8 / (N : ℝ) ≤ h) (hq : N * delt N s l k h ≤ q) :
    ∫⁻ θ in Rk N k \ Small N h, fE H l θ ∂cubeM N
      ≤ ENNReal.ofReal q * ∫⁻ θ in Rk N (k + h ^ 2 / 4), fE H l θ ∂cubeM N := by
  have hsub : Rk N k \ Small N h ⊆ ⋃ v ∈ (univ : Finset (Fin N)), Rk N k ∩ Far v h := by
    rintro θ ⟨h1, h2⟩
    simp only [Small, Set.mem_setOf_eq, not_forall, not_lt] at h2
    obtain ⟨v, hv⟩ := h2
    exact Set.mem_biUnion (mem_univ v) ⟨h1, hv⟩
  have hU : ∀ (t : Finset (Fin N)), ∫⁻ θ in ⋃ v ∈ t, Rk N k ∩ Far v h, fE H l θ ∂cubeM N
      ≤ ∑ v ∈ t, ∫⁻ θ in Rk N k ∩ Far v h, fE H l θ ∂cubeM N := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [sum_insert ha, set_biUnion_insert]
      exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
  refine (lintegral_mono_set hsub).trans ((hU _).trans ?_)
  refine (sum_le_sum fun v _ => vertex_step hH hl0 hl1 hN hs hsN hk1 hh hh1 hks hks' hNh v).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hq) _

/-- The iteration. -/
lemma iterate {J : ℝ → ℝ≥0∞} {B q U : ℝ≥0∞} {h T : ℝ} (hh : 0 ≤ h) (hq : 2 * q ≤ 1) (hU : ∀ k, J k ≤ U)
    {k1 : ℝ} (step : ∀ k, k1 ≤ k → k ≤ T → J k ≤ B + q * J (k + h)) (M : ℕ) :
    ∀ k0, k1 ≤ k0 → k0 + M * h ≤ T → J k0 ≤ 2 * B + q ^ M * U := by
  induction M with
  | zero =>
    intro k0 _ _
    rw [pow_zero, one_mul]
    exact (hU _).trans le_add_self
  | succ M ih =>
    intro k0 h1 h2
    push_cast at h2
    have hMh : 0 ≤ (M : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
    have h3 := ih (k0 + h) (by linarith) (by linarith)
    refine (step k0 h1 (by linarith)).trans ?_
    refine (add_le_add le_rfl (mul_le_mul_right h3 q)).trans ?_
    have e : B + q * (2 * B + q ^ M * U) = (B + (2 * q) * B) + q ^ (M + 1) * U := by
      rw [pow_succ]; ring
    rw [e, two_mul B]
    exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left' hq)) le_rfl

/-! ### The half-turn -/

/-- `x ↦ x + π` modulo `2π`. -/
def turn (x : ℝ) : ℝ := if x ≤ 0 then x + π else x - π

lemma measurable_turn : Measurable turn :=
  Measurable.ite measurableSet_Iic (measurable_id.add_const _) (measurable_id.sub_const _)

lemma circ_turn (x : ℝ) : circ (turn x) = -circ x := by
  have h1 : circ π = -1 := by unfold circ; exact Complex.exp_pi_mul_I
  have h2 : circ (-π) = -1 := by
    unfold circ
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  unfold turn
  split_ifs
  · rw [circ_add, h1, mul_neg_one]
  · rw [sub_eq_add_neg, circ_add, h2, mul_neg_one]

lemma measurePreserving_turn : MeasurePreserving turn per per := by
  have hπ := Real.pi_pos
  refine ⟨measurable_turn, Measure.ext fun t ht => ?_⟩
  rw [Measure.map_apply measurable_turn ht]
  have split : ∀ u : Set ℝ, per u = volume (u ∩ Set.Ioc (-π) 0) + volume (u ∩ Set.Ioc 0 π) := by
    intro u
    have h1 : Set.Ioc (-π) π = Set.Ioc (-π) 0 ∪ Set.Ioc 0 π :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hπ.le).symm
    have h2 : Disjoint (Set.Ioc (-π) (0 : ℝ)) (Set.Ioc 0 π) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [per, h1, Measure.restrict_union h2 measurableSet_Ioc, Measure.add_apply,
      Measure.restrict_apply' measurableSet_Ioc, Measure.restrict_apply' measurableSet_Ioc]
  have a : turn ⁻¹' t ∩ Set.Ioc (-π) 0 = (fun x => x + π) ⁻¹' (t ∩ Set.Ioc 0 π) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, turn]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [if_pos h3] at h1
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : x ≤ 0 := by linarith
      rw [if_pos h4]
      exact ⟨h1, by linarith, h4⟩
  have b : turn ⁻¹' t ∩ Set.Ioc 0 π = (fun x => x + -π) ⁻¹' (t ∩ Set.Ioc (-π) 0) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, turn, ← sub_eq_add_neg]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [if_neg (not_le.2 h2)] at h1
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : 0 < x := by linarith
      rw [if_neg (not_le.2 h4)]
      exact ⟨h1, h4, by linarith⟩
  rw [split, split t, a, b, measure_preimage_add_right, measure_preimage_add_right, add_comm]

/-- The half-turn of all the angles. -/
def Turn (θ : Fin N → ℝ) : Fin N → ℝ := fun v => turn (θ v)

lemma measurePreserving_Turn : MeasurePreserving (Turn (N := N)) (cubeM N) (cubeM N) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_turn

lemma psi_congr {l t t' : ℝ} (h : circ t = circ t') : psi l t = psi l t' := by
  unfold psi; rw [h]

lemma fmod_Turn (H : SimpleGraph (Fin N)) (l : ℝ) (θ : Fin N → ℝ) : fmod H l (Turn θ) = fmod H l θ := by
  refine prod_congr rfl fun e _ => psi_congr ?_
  induction e using Sym2.ind with
  | _ a b =>
    simp only [esum_mk, Turn]
    rw [circ_add, circ_add, circ_turn, circ_turn, neg_mul_neg]

lemma setLIntegral_Turn (H : SimpleGraph (Fin N)) (l : ℝ) {S : Set (Fin N → ℝ)} (hS : MeasurableSet S) :
    ∫⁻ θ in Turn ⁻¹' S, fE H l θ ∂cubeM N = ∫⁻ θ in S, fE H l θ ∂cubeM N := by
  have h := measurePreserving_Turn.setLIntegral_comp_preimage hS (measurable_fE H l)
  rw [← h]
  refine lintegral_congr fun θ => ?_
  unfold fE; rw [fmod_Turn]

/-! ### The coarse boxes -/

lemma coarse {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) {r K l : ℝ} (hr : SpecBound H r)
    (hr0 : 0 ≤ r) (hrs : r ≤ s / 2) (hK : 0 ≤ K) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {θ : Fin N → ℝ}
    (h1 : θ ∉ Rk N K) (h2 : Turn θ ∉ Rk N K) : fmod H l θ ≤ Real.exp (-(l * (1 - l) * s * K / 32)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set X := ∑ v, Real.cos (θ v) with hX
  set Y := ∑ v, Real.sin (θ v) with hY
  have hM : ‖∑ v, circ (θ v)‖ ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [circ_re, circ_im, ← hX, ← hY]; ring
  have c1 : ∑ v, chord (θ v) ^ 2 = 2 * N - 2 * X := by
    simp only [chord_sq, mul_sub, mul_one, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← hX]
    ring
  have c2 : ∑ v, chord (Turn θ v) ^ 2 = 2 * N + 2 * X := by
    have : ∀ v, chord (Turn θ v) ^ 2 = 2 + 2 * Real.cos (θ v) := by
      intro v
      have h : Real.cos (Turn θ v) = -Real.cos (θ v) := by
        rw [← circ_re, Turn, circ_turn, Complex.neg_re, circ_re]
      rw [chord_sq, h]; ring
    simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← hX]
    ring
  have hXN : |X| ≤ N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun v _ => Real.abs_cos_le_one _).trans (le_of_eq ?_)
    simp
  have k1 : K < 2 * N - 2 * X := c1 ▸ not_le.1 h1
  have k2 : K < 2 * N + 2 * X := c2 ▸ not_le.1 h2
  have kX : K < 2 * N - 2 * |X| := by
    rcases abs_cases X with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have mf := mean_field_phase hN hH hr θ
  rw [hM, ← hY] at mf
  set D := (N : ℝ) - (X ^ 2 + Y ^ 2) / N with hD
  have hD0 : 0 ≤ D := by
    have h := defect_nonneg hN θ
    rwa [hM] at h
  have hY0 : 0 ≤ (s : ℝ) * Y ^ 2 / N := by positivity
  have hsr : (s : ℝ) / 2 ≤ s - r := by linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have key : (s : ℝ) * K / 32 ≤ ∑ e ∈ H.edgeFinset, (1 - Real.cos (esum θ e)) := by
    refine le_trans ?_ mf
    by_cases hDK : K / 8 < D
    · have := mul_le_mul (show (s : ℝ) / 4 ≤ (s - r) / 2 by linarith) hDK.le (by positivity) (by linarith)
      linarith
    · have hY2 : K / 8 ≤ Y ^ 2 / N := by
        by_contra hc
        push Not at hDK hc
        have e : X ^ 2 / N = N - D - Y ^ 2 / N := by rw [hD]; field_simp; ring
        have h3 : X ^ 2 / N ≤ |X| := by
          rw [div_le_iff₀ hN', ← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left hXN (abs_nonneg _)
        linarith
      have h4 : (s : ℝ) * K / 8 ≤ s * Y ^ 2 / N := by
        rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hY2 hs0
      have h5 : 0 ≤ ((s : ℝ) - r) / 2 * D := mul_nonneg (by linarith) hD0
      have h6 : 0 ≤ (s : ℝ) * K := mul_nonneg hs0 hK
      linarith
  refine (fmod_le_exp H θ).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have := mul_le_mul_of_nonneg_left key (mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ 1 - l))
  refine le_trans (le_of_eq (by ring)) this

/-! ### The Gaussian value -/

/-- `∑_{uv ∈ E} (θ_u + θ_v)²`. -/
def Qf (H : SimpleGraph (Fin N)) (θ : Fin N → ℝ) : ℝ := ∑ e ∈ H.edgeFinset, esum θ e ^ 2

/-- The Gaussian integral `∫_{ℝ^N} exp(-(Λ/2) ∑ (θ_u+θ_v)²)`. -/
def Gm (H : SimpleGraph (Fin N)) (L : ℝ) : ℝ := ∫ θ : Fin N → ℝ, Real.exp (-(L / 2 * Qf H θ))

lemma Qf_eq {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (θ : Fin N → ℝ) :
    Qf H θ = s * ∑ v, θ v ^ 2 + quad H θ := by
  have key : ∀ f : Fin N → Fin N → ℝ, (∀ u v, f u v = f v u) → ∀ g : Sym2 (Fin N) → ℝ,
      (∀ u v, g s(u, v) = f u v) → ∑ u, ∑ v, H.adjMatrix ℝ u v * f u v = 2 * ∑ e ∈ H.edgeFinset, g e := by
    intro f _ g hg
    set F : Finset (Fin N × Fin N) := univ.filter fun p => H.Adj p.1 p.2 with hF
    have h1 : ∑ u, ∑ v, H.adjMatrix ℝ u v * f u v = ∑ p ∈ F, g s(p.1, p.2) := by
      rw [← Fintype.sum_prod_type', hF, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      rw [SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp [hg]
    have maps : ∀ p ∈ F, s(p.1, p.2) ∈ H.edgeFinset := fun p hp => by
      rw [SimpleGraph.mem_edgeFinset]; exact (mem_filter.1 hp).2
    rw [h1, ← sum_fiberwise_of_maps_to' maps g, mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [sum_const, nsmul_eq_mul]
    congr 1
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have : F.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨p, q⟩
        simp only [hF, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · exact fun h => h.2
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨he.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [this, card_pair (by simp [he.ne])]
      norm_num
  have h := key (fun u v => (θ u + θ v) ^ 2) (fun u v => by ring) (fun e => esum θ e ^ 2) (fun u v => rfl)
  have hcol : ∀ v, ∑ u, H.adjMatrix ℝ u v = s := fun v => by
    rw [← adj_row hH v]
    exact sum_congr rfl fun u _ => by simp [SimpleGraph.adjMatrix_apply, H.adj_comm]
  have e : ∀ u v, H.adjMatrix ℝ u v * (θ u + θ v) ^ 2
      = θ u ^ 2 * H.adjMatrix ℝ u v + θ v ^ 2 * H.adjMatrix ℝ u v + 2 * (H.adjMatrix ℝ u v * (θ u * θ v)) :=
    fun u v => by ring
  simp only [e, sum_add_distrib, ← mul_sum] at h
  have h1 : ∑ u, θ u ^ 2 * ∑ v, H.adjMatrix ℝ u v = s * ∑ v, θ v ^ 2 := by
    simp only [adj_row hH, mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ∑ u : Fin N, ∑ v, θ v ^ 2 * H.adjMatrix ℝ u v = s * ∑ v, θ v ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum, hcol]
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2] at h
  unfold Qf quad; linarith

lemma Qf_le {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (θ : Fin N → ℝ) : Qf H θ ≤ 2 * s * ∑ v, θ v ^ 2 := by
  have h1 := Qf_eq hH θ
  have h2 : quad H θ ≤ s * ∑ v, θ v ^ 2 := by
    have h3 : quad H θ ≤ ∑ u, ∑ v, H.adjMatrix ℝ u v * ((θ u ^ 2 + θ v ^ 2) / 2) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ ?_
      · nlinarith [sq_nonneg (θ u - θ v)]
      · rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    refine h3.trans (le_of_eq ?_)
    have hcol : ∀ v, ∑ u, H.adjMatrix ℝ u v = s := fun v => by
      rw [← adj_row hH v]
      exact sum_congr rfl fun u _ => by simp [SimpleGraph.adjMatrix_apply, H.adj_comm]
    have e : ∀ u v, H.adjMatrix ℝ u v * ((θ u ^ 2 + θ v ^ 2) / 2)
        = θ u ^ 2 / 2 * H.adjMatrix ℝ u v + θ v ^ 2 / 2 * H.adjMatrix ℝ u v := fun u v => by ring
    simp only [e, sum_add_distrib]
    rw [sum_comm (f := fun u v => θ v ^ 2 / 2 * H.adjMatrix ℝ u v)]
    simp only [← mul_sum, adj_row hH, hcol, ← sum_add_distrib]
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  linarith

lemma Qf_ge {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) {r : ℝ} (hr : SpecBound H r) (hr0 : 0 ≤ r)
    (θ : Fin N → ℝ) : (s - r) * ∑ v, θ v ^ 2 ≤ Qf H θ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set m := (∑ v, θ v) / N with hm
  have h0 : ∑ v, (θ v - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm]; field_simp; ring
  have h1 := quad_split hH (fun v => θ v - m) m h0
  rw [show (fun v => m + (θ v - m)) = θ from by funext v; ring] at h1
  have h2 := (abs_le.1 (hr _ h0)).1
  have h3 : ∑ v, (θ v - m) ^ 2 ≤ ∑ v, θ v ^ 2 := by
    have e : ∀ v, θ v ^ 2 = m ^ 2 + 2 * m * (θ v - m) + (θ v - m) ^ 2 := fun v => by ring
    simp only [e, sum_add_distrib, ← mul_sum, h0, mul_zero, add_zero]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 hr0
  have h5 : 0 ≤ (s : ℝ) * N * m ^ 2 := by positivity
  rw [Qf_eq hH, h1]
  linarith

lemma integrable_gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun θ : Fin N → ℝ => Real.exp (-(b * ∑ v, θ v ^ 2))) := by
  have e : (fun θ : Fin N → ℝ => Real.exp (-(b * ∑ v, θ v ^ 2))) = fun θ => ∏ v, Real.exp (-b * θ v ^ 2) := by
    funext θ; rw [← Real.exp_sum, mul_sum, ← sum_neg_distrib]; simp
  rw [e]
  exact Integrable.fintype_prod (f := fun _ x => Real.exp (-b * x ^ 2)) fun _ => integrable_exp_neg_mul_sq hb

lemma integral_gauss {b : ℝ} :
    ∫ θ : Fin N → ℝ, Real.exp (-(b * ∑ v, θ v ^ 2)) = √(π / b) ^ N := by
  have e : (fun θ : Fin N → ℝ => Real.exp (-(b * ∑ v, θ v ^ 2))) = fun θ => ∏ v, Real.exp (-b * θ v ^ 2) := by
    funext θ; rw [← Real.exp_sum, mul_sum, ← sum_neg_distrib]; simp
  rw [e, integral_fintype_prod_volume_eq_pow (fun x => Real.exp (-b * x ^ 2)), Fintype.card_fin, integral_gaussian]

lemma continuous_Qf (H : SimpleGraph (Fin N)) : Continuous (Qf H) :=
  continuous_finsetSum _ fun e _ => (continuous_esum e).pow 2

lemma integrable_Gm {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) {r L : ℝ} (hr : SpecBound H r)
    (hr0 : 0 ≤ r) (hrs : r < s) (hL : 0 < L) : Integrable (fun θ => Real.exp (-(L / 2 * Qf H θ))) := by
  refine (integrable_gauss (N := N) (b := L / 2 * (s - r)) (mul_pos (by linarith) (by linarith))).mono'
    (Real.continuous_exp.comp (continuous_const.mul (continuous_Qf H)).neg).aestronglyMeasurable
    (Eventually.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Qf_ge hH hN hr hr0 θ) (by linarith)

lemma Gm_ge {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) (hs : 0 < s) {r L : ℝ} (hr : SpecBound H r)
    (hr0 : 0 ≤ r) (hrs : r < s) (hL : 0 < L) : √(π / (L * s)) ^ N ≤ Gm H L := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← integral_gauss]
  refine integral_mono (integrable_gauss (mul_pos hL hs')) (integrable_Gm hH hN hr hr0 hrs hL) fun θ => ?_
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have := mul_le_mul_of_nonneg_left (Qf_le hH θ) (show 0 ≤ L / 2 by linarith)
  exact this.trans (le_of_eq (by ring))

/-- The integral over a box of radius `b` is at most `e^E` times the Gaussian value. -/
lemma box_le {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) {r l b E : ℝ} (hr : SpecBound H r)
    (hr0 : 0 ≤ r) (hrs : r < s) (hl0 : 0 < l) (hl1 : l < 1) (hsN : s ≤ N) (hb : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hE : (N : ℝ) ^ 2 * b ^ 4 ≤ E) :
    ∫⁻ θ in Small N b, fE H l θ ∂cubeM N ≤ ENNReal.ofReal (Real.exp E * Gm H (l * (1 - l))) := by
  set L := l * (1 - l) with hLdef
  have hL0 : 0 < L := mul_pos hl0 (by linarith)
  have hL : L ≤ 1 / 4 := by rw [hLdef]; nlinarith [sq_nonneg (l - 1 / 2)]
  set g : (Fin N → ℝ) → ℝ := fun θ => Real.exp E * Real.exp (-(L / 2 * Qf H θ)) with hg
  have hgm : Measurable fun θ => ENNReal.ofReal (g θ) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_Qf H)).neg)).measurable
  have h1 : ∀ᵐ θ ∂cubeM N, θ ∈ Small N b → fE H l θ ≤ ENNReal.ofReal (g θ) := by
    filter_upwards [ae_cube (N := N)] with θ hθ hS
    refine ENNReal.ofReal_le_ofReal ((fmod_le_exp H θ).trans ?_)
    rw [hg]; dsimp only
    rw [← Real.exp_add, Real.exp_le_exp, ← hLdef]
    have habs : ∀ v, |θ v| ≤ b := by
      intro v
      have h2 := hθ v (Set.mem_univ _)
      have h3 := abs_le_chord (abs_le.2 ⟨h2.1.le, h2.2⟩)
      have h4 := hS v
      linarith
    have h5 : ∀ e ∈ H.edgeFinset, esum θ e ^ 2 / 2 - 5 / 6 * b ^ 4 ≤ 1 - Real.cos (esum θ e) := by
      intro e _
      have ht : |esum θ e| ≤ 2 * b := by
        induction e using Sym2.ind with
        | _ u w =>
          rw [esum_mk]
          exact (abs_add_le _ _).trans (by linarith [habs u, habs w])
      have h6 := (abs_le.1 (Real.cos_bound (x := esum θ e) (ht.trans (by linarith)))).2
      have h7 := pow_le_pow_left₀ (abs_nonneg _) ht 4
      have e1 : (2 * b) ^ 4 = 16 * b ^ 4 := by ring
      linarith
    have h8 := sum_le_sum h5
    rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, ← Qf] at h8
    have hcard : (H.edgeFinset.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
      have h9 : (2 : ℝ) * H.edgeFinset.card = N * s := by exact_mod_cast two_card_edges hH
      have h10 : (s : ℝ) ≤ N := by exact_mod_cast hsN
      have h11 := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg (α := ℝ) N)
      rw [sq]; linarith
    have h12 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 5 / 6 * b ^ 4 by positivity)
    have h13 := mul_le_mul_of_nonneg_left h8 hL0.le
    have h14 : 0 ≤ (N : ℝ) ^ 2 * b ^ 4 := by positivity
    have h15 := mul_le_mul hL (le_refl ((N : ℝ) ^ 2 * b ^ 4)) h14 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h16 := mul_le_mul_of_nonneg_left h12 hL0.le
    linarith
  have h2 : cubeM N ≤ volume := by
    rw [volume_pi]
    have : ∀ (n : ℕ), (Measure.pi fun _ : Fin n => per) ≤ Measure.pi fun _ : Fin n => volume := by
      intro n
      have : (Measure.pi fun _ : Fin n => per)
          = (Measure.pi fun _ : Fin n => volume).restrict (Set.univ.pi fun _ => Set.Ioc (-π) π) := by
        rw [Measure.restrict_pi_pi]; rfl
      rw [this]; exact Measure.restrict_le_self
    exact this N
  calc ∫⁻ θ in Small N b, fE H l θ ∂cubeM N
      ≤ ∫⁻ θ in Small N b, ENNReal.ofReal (g θ) ∂cubeM N := by
        refine lintegral_mono_ae ((ae_restrict_iff' (measurableSet_Small b)).2 h1)
    _ ≤ ∫⁻ θ, ENNReal.ofReal (g θ) ∂cubeM N := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ θ, ENNReal.ofReal (g θ) := lintegral_mono' h2 le_rfl
    _ = ENNReal.ofReal (∫ θ, g θ) :=
        (ofReal_integral_eq_lintegral_ofReal ((integrable_Gm hH hN hr hr0 hrs hL0).const_mul _)
          (Eventually.of_forall fun θ => by positivity)).symm
    _ = _ := by rw [hg, integral_const_mul, Gm]

end

end LargeDegrees.Imported
