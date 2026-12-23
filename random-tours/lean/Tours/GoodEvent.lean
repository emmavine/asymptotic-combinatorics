module

public import Tours.Construct

/-!
# The probability that the construction succeeds
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace Tours

variable {n k m : ℕ}

/-! ## Choices depending on finite data -/

lemma measurable_finite {X T : Type*} [MeasurableSpace X] [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] {τ : X → T} (h : ∀ t, MeasurableSet {x | τ x = t}) :
    Measurable τ := measurable_to_countable' h

lemma measurable_finset {X T : Type*} [MeasurableSpace X] [Fintype T] [DecidableEq T]
    [MeasurableSpace (Finset T)] [MeasurableSingletonClass (Finset T)] {τ : X → Finset T}
    (h : ∀ t, MeasurableSet {x | t ∈ τ x}) : Measurable τ := by
  refine measurable_finite fun S => ?_
  have : {x | τ x = S} = ⋂ t, {x | t ∈ τ x ↔ t ∈ S} := by
    ext x; simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun t => ?_
  by_cases ht : t ∈ S
  · simpa [ht] using h t
  · have h1 := (h t).compl
    convert h1 using 1
    ext x; simp [ht]

/-- The optimal partial `2`-factors of the complete graph for the costs `W`. -/
noncomputable def optF (L : ℝ) (W : Sym2 (Fin n) → ℝ) : Finset (Finset (Sym2 (Fin n))) :=
  {M ∈ pfac (⊤ : SimpleGraph (Fin n)) 2 | ∀ M' ∈ pfac (⊤ : SimpleGraph (Fin n)) 2,
    ∑ e ∈ M', gainφ L (W e) ≤ ∑ e ∈ M, gainφ L (W e)}

lemma optF_nonempty (L : ℝ) (W : Sym2 (Fin n) → ℝ) : (optF L W).Nonempty := by
  obtain ⟨M, hM, h⟩ := exists_max_image (pfac (⊤ : SimpleGraph (Fin n)) 2)
    (fun M => ∑ e ∈ M, gainφ L (W e)) ⟨∅, empty_mem_pfac 2⟩
  exact ⟨M, mem_filter.2 ⟨hM, h⟩⟩

open Classical in
/-- An element of a finite set of sets of edges. -/
noncomputable def pickM (S : Finset (Finset (Sym2 (Fin n)))) : Finset (Sym2 (Fin n)) :=
  if h : S.Nonempty then h.choose else ∅

/-- The chosen optimal partial factor. -/
noncomputable def Mopt (L : ℝ) (W : Sym2 (Fin n) → ℝ) : Finset (Sym2 (Fin n)) := pickM (optF L W)

lemma Mopt_mem (L : ℝ) (W : Sym2 (Fin n) → ℝ) : Mopt L W ∈ optF L W := by
  unfold Mopt pickM
  rw [dif_pos (optF_nonempty L W)]; exact (optF_nonempty L W).choose_spec

lemma Mopt_pfac (L : ℝ) (W : Sym2 (Fin n) → ℝ) : Mopt L W ∈ pfac (⊤ : SimpleGraph (Fin n)) 2 :=
  (mem_filter.1 (Mopt_mem L W)).1

lemma Mopt_gain (L : ℝ) (W : Sym2 (Fin n) → ℝ) :
    ∑ e ∈ Mopt L W, gainφ L (W e) = Gmax (⊤ : SimpleGraph (Fin n)) 2 L W :=
  le_antisymm (le_sup' (fun M => ∑ e ∈ M, gainφ L (W e)) (Mopt_pfac L W))
    (sup'_le _ _ fun M hM => (mem_filter.1 (Mopt_mem L W)).2 M hM)

/-- The edges of the chosen factor are open. -/
lemma Mopt_open (L : ℝ) (W : Sym2 (Fin n) → ℝ) (hW : ∀ e, 0 ≤ W e) :
    ∀ e ∈ Mopt L W, W e ≤ 2 * L := by
  intro e he
  by_contra hc
  rw [not_le] at hc
  have h1 := (mem_filter.1 (Mopt_mem L W)).2 _
    (erase_mem_pfac (Mopt_pfac L W) (erase_subset e _))
  rw [← add_sum_erase _ _ he] at h1
  have : gainφ L (W e) < 0 := by unfold gainφ; rw [max_eq_left (hW e)]; linarith
  linarith

/-- The data of a path family: the paths, the partial permutation and its free rows. -/
def PDat (M : Finset (Sym2 (Fin n)))
    (q : List (List (Fin n)) × Equiv.Perm (Fin n) × Finset (Fin n)) : Prop := by
  classical
  exact PathFam M q.1 ∧ #M + q.1.length ≤ n + (q.1.filter fun c => IsClosed M c).length ∧
    #q.2.2 ≤ q.1.length ∧ (∀ u, u ∉ q.2.2 → (u, q.2.1 u) ∈ arcs q.1) ∧
    ∃ pos : Fin n → ℕ, ∀ u, u ∉ q.2.2 → pos u < pos (q.2.1 u)

lemma exists_pdat {M : Finset (Sym2 (Fin n))} (hM : M ∈ pfac (⊤ : SimpleGraph (Fin n)) 2) :
    ∃ q, PDat M q := by
  classical
  obtain ⟨h1, h2⟩ := mem_pfac.1 hM
  obtain ⟨C, hC, hlen⟩ := exists_paths (fun e he => edge_not_diag _ (h1 he)) h2
  obtain ⟨Q, F, hF, hQ, hpos⟩ := exists_perm hC.cov
  exact ⟨(C, Q, F), hC, by convert hlen, hF, hQ, _, hpos⟩

open Classical in
noncomputable def pdat (M : Finset (Sym2 (Fin n))) :
    List (List (Fin n)) × Equiv.Perm (Fin n) × Finset (Fin n) :=
  if h : ∃ q, PDat M q then h.choose else ([], 1, ∅)

lemma pdat_spec {M : Finset (Sym2 (Fin n))} (hM : M ∈ pfac (⊤ : SimpleGraph (Fin n)) 2) :
    PDat M (pdat M) := by
  unfold pdat; rw [dif_pos (exists_pdat hM)]; exact (exists_pdat hM).choose_spec

open Classical in
/-- A permutation with the least number of cycles in a finite set. -/
noncomputable def selS (S : Finset (Equiv.Perm (Fin n))) : Equiv.Perm (Fin n) :=
  if h : S.Nonempty then (exists_min_image S cyc2 h).choose else 1

lemma selS_mem {S : Finset (Equiv.Perm (Fin n))} (h : S.Nonempty) : selS S ∈ S := by
  unfold selS; rw [dif_pos h]; exact (exists_min_image S cyc2 h).choose_spec.1

lemma selS_min {S : Finset (Equiv.Perm (Fin n))} (h : S.Nonempty) :
    ∀ σ ∈ S, cyc2 (selS S) ≤ cyc2 σ := by
  unfold selS; rw [dif_pos h]; exact (exists_min_image S cyc2 h).choose_spec.2

/-- The cycles of a permutation. -/
noncomputable def cycL (σ : Equiv.Perm (Fin n)) : List (List (Fin n)) := (exists_cov σ).choose

lemma cycL_spec (σ : Equiv.Perm (Fin n)) : Cov (cycL σ) ∧ 2 ^ (cycL σ).length ≤ cyc2 σ ∧
    ∀ ℓ : Fin n → Fin n → ℝ, scost ℓ (cycL σ) = ∑ u, ℓ u (σ u) := (exists_cov σ).choose_spec

/-! ## The construction as a function of the sample -/

/-- The primary costs. -/
noncomputable def primW (s : ℝ) (ρ : Measure ℝ) (a : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  ((n - 1 : ℕ) : ℝ) ^ (1/s) * gF ρ (a e)

/-- The graph of the variables below `τ`. -/
noncomputable def thr (τ : ℝ) (c : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) : Bool := decide (c e ≤ τ)

/-- The optimal permutation. -/
noncomputable def sigOf (s : ℝ) (ρ : Measure ℝ) (L : ℝ) (a : Sym2 (Fin n) → ℝ)
    (y : Fin k × Fin n × Fin n → ℝ) : Equiv.Perm (Fin n) :=
  selS (Opt (pdat (Mopt L (primW s ρ a))).2.1 (pdat (Mopt L (primW s ρ a))).2.2 (6*n+1) y)

/-- The construction succeeds. -/
structure Succ (s : ℝ) (ρ : Measure ℝ) (L τ : ℝ) (i₀ M : ℕ) (x : Smp n k m) : Prop where
  ex : Expand (Jar x.2.1) ((n:ℝ)/100)
  ex0 : Expand0 (Jb (thr τ x.2.2.1)) ((n:ℝ)/100)
  cl : Closed (Jb (thr τ x.2.2.1)) i₀ M m (cycL (sigOf s ρ L x.1 x.2.1))
    (fun j => thr τ (x.2.2.2 j))

/-- The law of the presence of an edge. -/
noncomputable def kap (τ : ℝ) : Measure Bool := (expMeasure 1).map fun t => decide (t ≤ τ)

lemma measurable_dec (τ : ℝ) : Measurable fun t : ℝ => decide (t ≤ τ) :=
  measurable_to_bool (by
    have : (fun t : ℝ => decide (t ≤ τ)) ⁻¹' {true} = Set.Iic τ := by ext; simp
    rw [this]; exact measurableSet_Iic)

instance (τ : ℝ) : IsProbabilityMeasure (kap τ) :=
  ⟨by unfold kap; rw [Measure.map_apply (measurable_dec τ) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

lemma kap_false {τ : ℝ} (hτ : 0 ≤ τ) : (kap τ).real {false} = Real.exp (-τ) := by
  unfold kap
  rw [map_measureReal_apply (measurable_dec τ) (measurableSet_singleton _), ← exp_Ioi hτ]
  congr 1; ext t; simp

lemma mp_thr (τ : ℝ) : MeasurePreserving (thr (n := n) τ) (Measure.pi fun _ => expMeasure 1)
    (gLaw (kap τ) n) := measurePreserving_pi _ _ fun _ => ⟨measurable_dec τ, rfl⟩

lemma mp_thrs (τ : ℝ) : MeasurePreserving (fun (d : Fin m → Sym2 (Fin n) → ℝ) j => thr τ (d j))
    (Measure.pi fun _ => Measure.pi fun _ => expMeasure 1)
    (Measure.pi fun _ => gLaw (kap τ) n) := measurePreserving_pi _ _ fun _ => mp_thr τ

section
variable {s L τ : ℝ} {ρ : Measure ℝ}

lemma measurable_primW (hρ : IsCostLaw s ρ) (e : Sym2 (Fin n)) :
    Measurable fun a : Sym2 (Fin n) → ℝ => primW s ρ a e :=
  ((gF_mono hρ).measurable.comp (measurable_pi_apply e)).const_mul _

/-- The choice of the partial permutation is measurable. -/
lemma measurable_optF (hρ : IsCostLaw s ρ) [MeasurableSpace (Finset (Finset (Sym2 (Fin n))))]
    [MeasurableSingletonClass (Finset (Finset (Sym2 (Fin n))))] :
    Measurable fun a : Sym2 (Fin n) → ℝ => optF L (primW s ρ a) := by
  refine measurable_finset fun M => ?_
  have hg : ∀ M : Finset (Sym2 (Fin n)),
      Measurable fun a : Sym2 (Fin n) → ℝ => ∑ e ∈ M, gainφ L (primW s ρ a e) := fun M => by
    refine Finset.measurable_sum _ fun e _ => ?_
    have := measurable_primW (n := n) hρ e
    unfold gainφ; fun_prop
  by_cases hM : M ∈ pfac (⊤ : SimpleGraph (Fin n)) 2
  · have : {a : Sym2 (Fin n) → ℝ | M ∈ optF L (primW s ρ a)}
        = ⋂ M' ∈ pfac (⊤ : SimpleGraph (Fin n)) 2,
          {a | ∑ e ∈ M', gainφ L (primW s ρ a e) ≤ ∑ e ∈ M, gainφ L (primW s ρ a e)} := by
      ext a; simp [optF, hM]
    rw [this]
    exact Finset.measurableSet_biInter _ fun M' _ => measurableSet_le (hg _) (hg _)
  · have : {a : Sym2 (Fin n) → ℝ | M ∈ optF L (primW s ρ a)} = ∅ := by ext a; simp [optF, hM]
    rw [this]; exact MeasurableSet.empty

lemma measurable_Opt (Q : Equiv.Perm (Fin n)) (F : Finset (Fin n)) (B : ℕ)
    [MeasurableSpace (Finset (Equiv.Perm (Fin n)))]
    [MeasurableSingletonClass (Finset (Equiv.Perm (Fin n)))] :
    Measurable fun y : Fin k × Fin n × Fin n → ℝ => Opt Q F B y :=
  measurable_finset fun σ => measurableSet_Opt σ

/-- The configurations for which the closings fail. -/
def badC (n m : ℕ) (τ : ℝ) (i₀ : ℕ) (t : Equiv.Perm (Fin n) × (Sym2 (Fin n) → Bool)) :
    Set (Fin m → Sym2 (Fin n) → ℝ) :=
  {d | Expand0 (Jb t.2) ((n:ℝ)/100) ∧ (cycL t.1).length ≤ m ∧
    ¬ Closed (Jb t.2) i₀ m m (cycL t.1) fun j => thr τ (d j)}

lemma badC_prob (hn : 100 ≤ n) (hτ : 0 ≤ τ) {i₀ : ℕ} (hi₀ : (n:ℝ) < 4 ^ i₀)
    (t : Equiv.Perm (Fin n) × (Sym2 (Fin n) → Bool)) :
    (Measure.pi fun _ : Fin m => Measure.pi fun _ : Sym2 (Fin n) => expMeasure 1).real
      (badC n m τ i₀ t) ≤ m * Real.exp (-(τ * (((n:ℝ)/100) ^ 2 / 2))) := by
  by_cases ht : Expand0 (Jb t.2) ((n:ℝ)/100) ∧ (cycL t.1).length ≤ m
  · have h4 := closing_prob (κ := kap τ) hn hτ (kap_false hτ).le ht.1 hi₀ m m
      (cycL t.1) (cycL_spec t.1).1 (by omega) ht.2
    refine le_trans ?_ h4
    refine ENNReal.toReal_mono (measure_ne_top _ _) (le_trans (measure_mono ?_)
      ((mp_thrs τ).measure_preimage_le {ω | ¬ Closed (Jb t.2) i₀ m m (cycL t.1) ω}))
    exact fun d hd => hd.2.2
  · have : badC n m τ i₀ t = ∅ := by
      ext d
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hd => ht ⟨hd.1, hd.2.1⟩
    rw [this, measureReal_empty]; positivity

lemma close_part [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hn : 100 ≤ n) (hτ : 0 ≤ τ) {i₀ : ℕ}
    (hi₀ : (n:ℝ) < 4 ^ i₀)
    {sg : (Sym2 (Fin n) → ℝ) × (Fin k × Fin n × Fin n → ℝ) → Equiv.Perm (Fin n)}
    (hsg : Measurable sg) :
    (smpLaw n k m).real {x | x.2.2.2 ∈ badC n m τ i₀ (sg (x.1, x.2.1), thr τ x.2.2.1)}
      ≤ m * Real.exp (-(τ * (((n:ℝ)/100) ^ 2 / 2))) := by
  set PA : Measure (Sym2 (Fin n) → ℝ) := Measure.pi fun _ => expMeasure 1 with hPA
  set PB : Measure (Fin k × Fin n × Fin n → ℝ) := Measure.pi fun _ => expMeasure 1 with hPB
  set PD : Measure (Fin m → Sym2 (Fin n) → ℝ) :=
    Measure.pi fun _ => Measure.pi fun _ => expMeasure 1 with hPD
  have hmp : MeasurePreserving (fun x : Smp n k m => (((x.1, x.2.1), x.2.2.1), x.2.2.2))
      (smpLaw n k m) (((PA.prod PB).prod PA).prod PD) := by
    have h1 := (measurePreserving_prodAssoc PA PB (PA.prod PD)).symm
    have h2 := (measurePreserving_prodAssoc (PA.prod PB) PA PD).symm
    exact h2.comp h1
  have hτm : Measurable fun q : ((Sym2 (Fin n) → ℝ) × (Fin k × Fin n × Fin n → ℝ)) ×
      (Sym2 (Fin n) → ℝ) => (sg q.1, thr τ q.2) :=
    (hsg.comp measurable_fst).prodMk ((mp_thr τ).measurable.comp measurable_snd)
  have h3 := section_bound (P := (PA.prod PB).prod PA) (R := PD) hτm (badC n m τ i₀)
    (ε := m * Real.exp (-(τ * (((n:ℝ)/100) ^ 2 / 2)))) (by positivity)
    (fun t => badC_prob hn hτ hi₀ t)
  refine le_trans ?_ h3
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hmp.measure_preimage_le
    {q | q.2 ∈ badC n m τ i₀ (sg q.1.1, thr τ q.1.2)})

lemma measurable_pair_finite {X Y T T' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace T']
    {τ : X → T} (hτ : Measurable τ) {f : T → Y → T'} (hf : ∀ t, Measurable (f t)) :
    Measurable fun q : X × Y => f (τ q.1) q.2 := by
  have h2 : Measurable fun q : T × Y => f q.1 q.2 := measurable_from_prod_countable_right hf
  exact h2.comp ((hτ.comp measurable_fst).prodMk measurable_snd)

/-- The permutation chosen from the finite data. -/
noncomputable def sigS (S : Finset (Finset (Sym2 (Fin n))))
    (y : Fin k × Fin n × Fin n → ℝ) : Equiv.Perm (Fin n) :=
  selS (Opt (pdat (pickM S)).2.1 (pdat (pickM S)).2.2 (6*n+1) y)

lemma measurable_sigS (S : Finset (Finset (Sym2 (Fin n)))) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    Measurable fun y : Fin k × Fin n × Fin n → ℝ => sigS S y := by
  letI : MeasurableSpace (Finset (Equiv.Perm (Fin n))) := ⊤
  haveI : DiscreteMeasurableSpace (Finset (Equiv.Perm (Fin n))) := ⟨fun _ => trivial⟩
  have h1 : Measurable (selS (n := n)) := Measurable.of_discrete
  exact h1.comp (measurable_Opt _ _ _)

lemma measurable_sigOf (hρ : IsCostLaw s ρ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    Measurable fun q : (Sym2 (Fin n) → ℝ) × (Fin k × Fin n × Fin n → ℝ) =>
      sigOf s ρ L q.1 q.2 := by
  letI : MeasurableSpace (Finset (Finset (Sym2 (Fin n)))) := ⊤
  haveI : DiscreteMeasurableSpace (Finset (Finset (Sym2 (Fin n)))) := ⟨fun _ => trivial⟩
  exact measurable_pair_finite (measurable_optF (L := L) hρ) (f := fun S y => sigS S y)
    fun S => measurable_sigS S

set_option maxHeartbeats 1000000 in
/-- **Success with high probability.** -/
theorem succ_prob (hρ : IsCostLaw s ρ) {K : ℕ} (hK : 10400 ≤ K) (hk : k = 5 + 2 * K)
    (hn : 40000 ≤ n) (hτ1 : 100000 ≤ τ * n)
    (hτ2 : Real.exp (-(τ * n / 2)) ≤ (1 / (n:ℝ)) ^ (14 + K)) {i₀ : ℕ} (hi₀ : (n:ℝ) < 4 ^ i₀)
    (hm : ((n+1 : ℕ):ℝ) ^ (2 + K) < 2 ^ (m+1)) (L : ℝ) :
    (smpLaw n k m).real {x | ¬ Succ s ρ L τ i₀ m x}
      ≤ 4 * (1 / (n:ℝ)) ^ K + 2 * (1/2) ^ n + m * Real.exp (-(τ * (((n:ℝ)/100) ^ 2 / 2))) := by
  classical
  subst hk
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hτ : 0 ≤ τ := by
    by_contra h
    have : τ * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le hn'.le
    linarith
  letI : MeasurableSpace (Finset (Finset (Sym2 (Fin n)))) := ⊤
  letI : MeasurableSpace (Finset (Equiv.Perm (Fin n))) := ⊤
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  haveI : DiscreteMeasurableSpace (Finset (Finset (Sym2 (Fin n)))) := ⟨fun _ => trivial⟩
  haveI : DiscreteMeasurableSpace (Finset (Equiv.Perm (Fin n))) := ⟨fun _ => trivial⟩
  haveI : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  haveI : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
  set PA : Measure (Sym2 (Fin n) → ℝ) := Measure.pi fun _ => expMeasure 1 with hPA
  set PB : Measure (Fin (5+2*K) × Fin n × Fin n → ℝ) := Measure.pi fun _ => expMeasure 1 with hPB
  set PD : Measure (Fin m → Sym2 (Fin n) → ℝ) :=
    Measure.pi fun _ => Measure.pi fun _ => expMeasure 1 with hPD
  have hlaw : smpLaw n (5+2*K) m = PA.prod (PB.prod (PA.prod PD)) := rfl
  -- the pieces of the failure event
  set E1 : Set (Fin (5+2*K) × Fin n × Fin n → ℝ) := {y | ¬ Expand (Jar y) ((n:ℝ)/100)} with hE1
  set E2 : Set (Sym2 (Fin n) → ℝ) := {c | ¬ Expand0 (Jb (thr τ c)) ((n:ℝ)/100)} with hE2
  let QF : Finset (Finset (Sym2 (Fin n))) → Equiv.Perm (Fin n) × Finset (Fin n) :=
    fun S => (pdat (pickM S)).2
  let E3 : Finset (Finset (Sym2 (Fin n))) → Set ((Fin (5+2*K) × Fin n × Fin n → ℝ) ×
      ((Sym2 (Fin n) → ℝ) × (Fin m → Sym2 (Fin n) → ℝ))) := fun S =>
    if pickM S ∈ pfac (⊤ : SimpleGraph (Fin n)) 2 then
      {q | m < (cycL (selS (Opt (QF S).1 (QF S).2 (6*n+1) q.1))).length} else ∅
  set E4 := badC n m τ i₀ with hE4
  let sg : (Sym2 (Fin n) → ℝ) × (Fin (5+2*K) × Fin n × Fin n → ℝ) → Equiv.Perm (Fin n) :=
    fun q => sigOf s ρ L q.1 q.2
  have hsub : {x : Smp n (5+2*K) m | ¬ Succ s ρ L τ i₀ m x} ⊆
      ((fun x => x.2.1) ⁻¹' E1 ∪ (fun x => x.2.2.1) ⁻¹' E2) ∪
      ({x | x.2 ∈ E3 (optF L (primW s ρ x.1))} ∪
        {x | x.2.2.2 ∈ E4 (sg (x.1, x.2.1), thr τ x.2.2.1)}) := by
    intro x hx
    by_contra hc
    simp only [Set.mem_union, not_or, Set.mem_preimage, Set.mem_setOf_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    have h1' : Expand (Jar x.2.1) ((n:ℝ)/100) := not_not.1 h1
    have h2' : Expand0 (Jb (thr τ x.2.2.1)) ((n:ℝ)/100) := not_not.1 h2
    refine hx ⟨h1', h2', ?_⟩
    have hM : pickM (optF L (primW s ρ x.1)) ∈ pfac (⊤ : SimpleGraph (Fin n)) 2 :=
      Mopt_pfac L (primW s ρ x.1)
    have h5 : (cycL (sigOf s ρ L x.1 x.2.1)).length ≤ m := by
      simp only [E3] at h3
      rw [if_pos hM] at h3
      exact not_lt.1 h3
    by_contra h6
    exact h4 ⟨h2', h5, h6⟩
  have b1 : (smpLaw n (5+2*K) m).real ((fun x => x.2.1) ⁻¹' E1)
      ≤ 2 * (1 / (n:ℝ)) ^ K + (1/2) ^ n := by
    refine le_trans ?_ (expand_prob (expMeasure 1) (by omega) hK)
    have hmp : MeasurePreserving (fun x : Smp n (5+2*K) m => x.2.1) (smpLaw n (5+2*K) m) PB :=
      (measurePreserving_fst).comp (measurePreserving_snd (μ := PA) (ν := PB.prod (PA.prod PD)))
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hmp.measure_preimage_le _)
  have b2 : (smpLaw n (5+2*K) m).real ((fun x => x.2.2.1) ⁻¹' E2)
      ≤ (1 / (n:ℝ)) ^ K + (1/2) ^ n := by
    refine le_trans ?_ (expand0_prob (κ := kap τ) (p := τ) hn (kap_false hτ).le hτ1 hτ2)
    have hmp : MeasurePreserving (fun x : Smp n (5+2*K) m => thr τ x.2.2.1)
        (smpLaw n (5+2*K) m) (gLaw (kap τ) n) :=
      (mp_thr τ).comp ((measurePreserving_fst).comp ((measurePreserving_snd).comp
        (measurePreserving_snd (μ := PA) (ν := PB.prod (PA.prod PD)))))
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (hmp.measure_preimage_le {ω | ¬ Expand0 (Jb ω) ((n:ℝ)/100)})
  have b3 : (smpLaw n (5+2*K) m).real {x | x.2 ∈ E3 (optF L (primW s ρ x.1))}
      ≤ (1 / (n:ℝ)) ^ K := by
    refine section_bound (measurable_optF hρ) E3 (by positivity) fun S => ?_
    simp only [E3]
    split_ifs with hS
    swap
    · rw [measureReal_empty]; positivity
    obtain ⟨-, -, -, -, pos, hpos⟩ := pdat_spec hS
    have hmean := cycles_mean (k := 5+2*K) (M := 6*n+1) (expMeasure 1) (by omega) pos hpos
    have hsub2 : {q : (Fin (5+2*K) × Fin n × Fin n → ℝ) ×
        ((Sym2 (Fin n) → ℝ) × (Fin m → Sym2 (Fin n) → ℝ)) |
        m < (cycL (selS (Opt (QF S).1 (QF S).2 (6*n+1) q.1))).length}
        ⊆ Prod.fst ⁻¹' {y | ((n:ℝ)+1) ^ (2+K)
          ≤ avgO (QF S).1 (QF S).2 (6*n+1) (fun σ => (cyc2 σ : ℝ)) y} := by
      intro q hq
      have hq : m < _ := hq
      have hne := Opt_nonempty (Q := (QF S).1) (F := (QF S).2) (M := 6*n+1) q.1
      set σ₀ := selS (Opt (QF S).1 (QF S).2 (6*n+1) q.1)
      have c1 : (2:ℝ) ^ (m+1) ≤ cyc2 σ₀ := by
        have := (pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hq).trans (cycL_spec σ₀).2.1
        exact_mod_cast this
      have c2 : (cyc2 σ₀ : ℝ) ≤ avgO (QF S).1 (QF S).2 (6*n+1) (fun σ => (cyc2 σ : ℝ)) q.1 := by
        have hc : (0:ℝ) < #(Opt (QF S).1 (QF S).2 (6*n+1) q.1) := by
          exact_mod_cast card_pos.2 hne
        unfold avgO
        rw [← sum_div, le_div_iff₀ hc, mul_comm, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun σ hσ => by exact_mod_cast selS_min hne σ hσ
      change ((n:ℝ)+1) ^ (2+K) ≤ _
      push_cast at hm
      linarith
    refine (measureReal_mono hsub2).trans ?_
    have hmp := (measurePreserving_fst (μ := PB) (ν := PA.prod PD))
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (hmp.measure_preimage_le _)).trans ?_
    -- Markov
    have hnn : 0 ≤ᵐ[PB] avgO (QF S).1 (QF S).2 (6*n+1) (fun σ => (cyc2 σ : ℝ)) :=
      ae_of_all _ fun y => sum_nonneg fun σ _ => by positivity
    have hint : Integrable (avgO (QF S).1 (QF S).2 (6*n+1) (fun σ => (cyc2 σ : ℝ))) PB :=
      Integrable.of_bound (measurable_avgO _).aestronglyMeasurable (∑ σ, |(cyc2 σ : ℝ)|)
        (ae_of_all _ fun y => avgO_bound _ (fun σ => single_le_sum
          (f := fun σ => |(cyc2 σ : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ σ)) y)
    have hmk := mul_meas_ge_le_integral_of_nonneg hnn hint (((n:ℝ)+1) ^ (2+K))
    have h1 : ((n:ℝ)+1) ^ (2+K) * PB.real {y | ((n:ℝ)+1) ^ (2+K)
          ≤ avgO (QF S).1 (QF S).2 (6*n+1) (fun σ => (cyc2 σ : ℝ)) y} ≤ ((n:ℝ)+1) ^ 2 :=
      hmk.trans hmean
    rw [pow_add, mul_assoc] at h1
    have h2 := le_of_mul_le_mul_left (h1.trans_eq (mul_one _).symm) (by positivity)
    change PB.real _ ≤ _
    calc _ ≤ 1 / ((n:ℝ)+1) ^ K := by rw [le_div_iff₀ (by positivity), mul_comm, pow_add]; exact h2
      _ ≤ 1 / (n:ℝ) ^ K := by gcongr; linarith
      _ = _ := by rw [one_div_pow]
  have hsg : Measurable sg := measurable_sigOf hρ
  have b4 : (smpLaw n (5+2*K) m).real {x | x.2.2.2 ∈ E4 (sg (x.1, x.2.1), thr τ x.2.2.1)}
      ≤ m * Real.exp (-(τ * (((n:ℝ)/100) ^ 2 / 2))) :=
    close_part (by omega) hτ hi₀ hsg
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have c1 := measureReal_union_le (μ := smpLaw n (5+2*K) m) ((fun x => x.2.1) ⁻¹' E1)
    ((fun x => x.2.2.1) ⁻¹' E2)
  have c2 := measureReal_union_le (μ := smpLaw n (5+2*K) m)
    {x | x.2 ∈ E3 (optF L (primW s ρ x.1))}
    {x | x.2.2.2 ∈ E4 (sg (x.1, x.2.1), thr τ x.2.2.1)}
  linarith

end

end Tours
