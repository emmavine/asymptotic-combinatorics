module

public import HyperTours.Prob.Truncation

/-!
# The erasures are rarely near a given edge
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace HyperTours.Rule

open Tours

/-- Events depending on disjoint sets of coordinates are independent. -/
lemma pi_indep {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (I : Finset ι) (A B : Set (ι → ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAd : ∀ Y Y' : ι → ℝ, (∀ e ∈ I, Y e = Y' e) → (Y ∈ A ↔ Y' ∈ A))
    (hBd : ∀ Y Y' : ι → ℝ, (∀ e ∉ I, Y e = Y' e) → (Y ∈ B ↔ Y' ∈ B)) :
    (Measure.pi fun _ : ι => μ).real (A ∩ B)
      = (Measure.pi fun _ : ι => μ).real A * (Measure.pi fun _ : ι => μ).real B := by
  have hind : iIndepFun (fun (e : ι) (Y : ι → ℝ) => Y e) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h2 := hind.indepFun_finset I Iᶜ disjoint_compl_right fun e => measurable_pi_apply e
  have hext : ∀ J : Finset ι,
      Measurable fun (z : J → ℝ) (e : ι) => if he : e ∈ J then z ⟨e, he⟩ else 0 := by
    intro J
    refine measurable_pi_iff.2 fun e => ?_
    by_cases he : e ∈ J
    · simp only [dif_pos he]; exact measurable_pi_apply _
    · simp only [dif_neg he]; exact measurable_const
  set f := fun (J : Finset ι) (z : J → ℝ) (e : ι) => if he : e ∈ J then z ⟨e, he⟩ else 0 with hf
  have e1 : A = (fun Y (i : I) => Y i) ⁻¹' (f I ⁻¹' A) := by
    ext Y
    exact hAd _ _ fun e he => by simp only [hf, dif_pos he]
  have e2 : B = (fun Y (i : (Iᶜ : Finset ι)) => Y i) ⁻¹' (f Iᶜ ⁻¹' B) := by
    ext Y
    exact hBd _ _ fun e he => by simp only [hf, dif_pos (mem_compl.2 he)]
  have h3 := h2.measure_inter_preimage_eq_mul _ _ (hA.preimage (hext I)) (hB.preimage (hext Iᶜ))
  rw [← e1, ← e2] at h3
  rw [measureReal_def, h3, ENNReal.toReal_mul]
  rfl

lemma pi_all_le {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (T : Finset ι) (lam : ℝ) :
    (Measure.pi fun _ : ι => μ).real {W | ∀ e ∈ T, W e ≤ lam} = μ.real (Set.Iic lam) ^ #T := by
  have h : {W : ι → ℝ | ∀ e ∈ T, W e ≤ lam}
      = Set.pi Set.univ fun e => if e ∈ T then Set.Iic lam else Set.univ := by
    ext W
    rw [Set.mem_univ_pi]
    refine forall_congr' fun e => ?_
    split_ifs with he
    · exact ⟨fun H => H he, fun H _ => H⟩
    · exact ⟨fun _ => Set.mem_univ _, fun _ H => absurd H he⟩
  have h2 : ∀ e : ι, μ (if e ∈ T then Set.Iic lam else Set.univ)
      = if e ∈ T then μ (Set.Iic lam) else 1 := by
    intro e
    split_ifs
    exacts [rfl, measure_univ]
  rw [h, measureReal_def, Measure.pi_pi, prod_congr rfl fun e _ => h2 e, prod_ite_mem,
    univ_inter, prod_const, ENNReal.toReal_pow]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- There is an open path of length at most `k` from `v`, avoiding `S`, ending at a vertex with
`m` open edges leaving `S`. -/
def Far (lam : ℝ) (W : Sym2 V → ℝ) (m : ℕ) : ℕ → Finset V → V → Prop
  | 0, S, v => m ≤ #(openNb G lam W v \ S)
  | k + 1, S, v => m ≤ #(openNb G lam W v \ S) ∨
      ∃ x ∈ openNb G lam W v \ S, Far lam W m k (insert v S) x

variable {G} {lam : ℝ} {W : Sym2 V → ℝ} {m : ℕ}

lemma Far.mono {k : ℕ} : ∀ {S : Finset V} {v : V}, Far G lam W m k S v → Far G lam W m (k+1) S v := by
  induction k with
  | zero => intro S v h; exact Or.inl h
  | succ k ih =>
    intro S v h
    rcases h with h | ⟨x, hx, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, ih h⟩

/-- A path either avoids `v`, or gives a shorter path from `v`. -/
lemma ball_avoid {N : V → Finset V} (v z : V) (k : ℕ) : ∀ w : V, w ≠ v → z ∈ ball N k w →
    z ∈ ball (fun x => (N x).erase v) k w ∨ z ∈ ball N k v := by
  induction k with
  | zero => intro w _ h; exact Or.inl h
  | succ k ih =>
    intro w hw h
    rcases mem_insert.1 h with h | h
    · exact Or.inl (h ▸ self_mem_ball _ _)
    obtain ⟨y, hy, hz⟩ := mem_biUnion.1 h
    by_cases hyv : y = v
    · exact Or.inr (ball_mono _ _ (hyv ▸ hz))
    rcases ih y hyv hz with h' | h'
    · exact Or.inl (mem_insert_of_mem (mem_biUnion.2 ⟨y, mem_erase.2 ⟨hyv, hy⟩, h'⟩))
    · exact Or.inr (ball_mono _ _ h')

lemma far_of_ball (k : ℕ) : ∀ (S : Finset V) (v z : V), v ∉ S →
    z ∈ ball (fun x => openNb G lam W x \ S) k v → m + k + #S ≤ #(openNb G lam W z) →
    Far G lam W m k S v := by
  have hbase : ∀ (k : ℕ) (S : Finset V) (v : V), m + k + #S ≤ #(openNb G lam W v) →
      m ≤ #(openNb G lam W v \ S) := by
    intro k S v h
    have := le_card_sdiff S (openNb G lam W v)
    omega
  induction k with
  | zero =>
    intro S v z _ hz h
    have : z = v := mem_singleton.1 hz
    exact hbase 0 S v (this ▸ h)
  | succ k ih =>
    intro S v z hv hz h
    rcases mem_insert.1 hz with hzv | hz
    · exact Or.inl (hbase (k+1) S v (hzv ▸ h))
    obtain ⟨w, hw, hz'⟩ := mem_biUnion.1 hz
    have hwv : w ≠ v := by
      have := (mem_filter.1 (mem_sdiff.1 hw).1).1
      exact ((SimpleGraph.mem_neighborFinset _ _ _).1 this).ne'
    rcases ball_avoid v z k w hwv hz' with h' | h'
    · refine Or.inr ⟨w, hw, ih (insert v S) w z ?_ ?_ ?_⟩
      · rw [mem_insert, not_or]; exact ⟨hwv, (mem_sdiff.1 hw).2⟩
      · have e : (fun x => (openNb G lam W x \ S).erase v)
            = fun x => openNb G lam W x \ insert v S := by
          funext x; rw [sdiff_insert]
        rwa [e] at h'
      · rw [card_insert_of_notMem hv]; omega
    · exact (ih S v z hv h' (by omega)).mono

/-- `Far` does not look at the edges meeting `S`. -/
lemma far_dep {W W' : Sym2 V → ℝ} (k : ℕ) : ∀ (S : Finset V) (v : V), v ∉ S →
    (∀ a b, a ∉ S → b ∉ S → W s(a, b) = W' s(a, b)) →
    (Far G lam W m k S v ↔ Far G lam W' m k S v) := by
  have hnb : ∀ (W W' : Sym2 V → ℝ) (S : Finset V) (v : V), v ∉ S →
      (∀ a b, a ∉ S → b ∉ S → W s(a, b) = W' s(a, b)) →
      openNb G lam W v \ S = openNb G lam W' v \ S := by
    intro W W' S v hv h
    ext x
    simp only [mem_sdiff, openNb, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h v x hv h3 ▸ h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (h v x hv h3).symm ▸ h2⟩, h3⟩
  induction k with
  | zero =>
    intro S v hv h
    simp only [Far, hnb W W' S v hv h]
  | succ k ih =>
    intro S v hv h
    simp only [Far, hnb W W' S v hv h]
    refine or_congr_right (exists_congr fun x => and_congr_right fun hx => ?_)
    have hxv : x ≠ v :=
      ((SimpleGraph.mem_neighborFinset _ _ _).1 (mem_filter.1 (mem_sdiff.1 hx).1).1).ne'
    refine ih (insert v S) x ?_ fun a b ha hb => h a b (fun c => ha (mem_insert_of_mem c))
      fun c => hb (mem_insert_of_mem c)
    rw [mem_insert, not_or]; exact ⟨hxv, (mem_sdiff.1 hx).2⟩

lemma measurableSet_openNb (v x : V) :
    MeasurableSet {W : Sym2 V → ℝ | x ∈ openNb G lam W v} := by
  have h : {W : Sym2 V → ℝ | x ∈ openNb G lam W v}
      = {_W | x ∈ G.neighborFinset v} ∩ {W | W s(v, x) ≤ lam} := by
    ext W; simp [openNb]
  rw [h]
  exact (MeasurableSet.const _).inter (measurableSet_le (measurable_pi_apply _) measurable_const)

lemma measurableSet_many (v : V) (S : Finset V) :
    MeasurableSet {W : Sym2 V → ℝ | m ≤ #(openNb G lam W v \ S)} := by
  classical
  have h : {W : Sym2 V → ℝ | m ≤ #(openNb G lam W v \ S)}
      = ⋃ T ∈ (univ : Finset (Finset V)).filter (fun T => m ≤ #T ∧ Disjoint T S),
          ⋂ x ∈ T, {W | x ∈ openNb G lam W v} := by
    ext W
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, mem_filter, mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      exact ⟨openNb G lam W v \ S, ⟨h, sdiff_disjoint⟩, fun x hx => (mem_sdiff.1 hx).1⟩
    · rintro ⟨T, ⟨h1, h2⟩, h3⟩
      exact h1.trans (card_le_card fun x hx =>
        mem_sdiff.2 ⟨h3 x hx, disjoint_left.1 h2 hx⟩)
  rw [h]
  exact Finset.measurableSet_biUnion _ fun T _ =>
    Finset.measurableSet_biInter _ fun x _ => measurableSet_openNb v x

lemma measurableSet_far (k : ℕ) : ∀ (S : Finset V) (v : V),
    MeasurableSet {W : Sym2 V → ℝ | Far G lam W m k S v} := by
  induction k with
  | zero => intro S v; exact measurableSet_many v S
  | succ k ih =>
    intro S v
    have h : {W : Sym2 V → ℝ | Far G lam W m (k+1) S v}
        = {W | m ≤ #(openNb G lam W v \ S)}
          ∪ ⋃ x : V, ({W | x ∈ openNb G lam W v} ∩ {_W | x ∉ S})
              ∩ {W | Far G lam W m k (insert v S) x} := by
      ext W
      simp only [Far, Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        mem_sdiff]
    rw [h]
    exact (measurableSet_many v S).union (MeasurableSet.iUnion fun x =>
      ((measurableSet_openNb v x).inter (MeasurableSet.const _)).inter (ih _ _))

/-! ## The probability -/

/-- The weights with the edge `f` forced open. -/
def force (lam : ℝ) (f : Sym2 V) (W : Sym2 V → ℝ) : Sym2 V → ℝ := Function.update W f lam

lemma measurable_force (f : Sym2 V) : Measurable (force (V := V) lam f) := by
  refine measurable_pi_iff.2 fun e => ?_
  unfold force
  by_cases h : e = f
  · subst h; simp
  · simp only [Function.update_of_ne h]; exact measurable_pi_apply _

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma prob_far {d : ℕ} (hdeg : ∀ v, #(G.neighborFinset v) ≤ d) {Lam : ℝ}
    (hLam : (d:ℝ) * μ.real (Set.Iic lam) ≤ Lam) (f : Sym2 V) (hm : 1 ≤ m) (k : ℕ) :
    ∀ (S : Finset V) (v : V), v ∉ S →
      (Measure.pi fun _ : Sym2 V => μ).real {W | Far G lam (force lam f W) m k S v}
        ≤ Lam ^ (m-1) / (m-1).factorial * (2 + Lam) ^ k := by
  classical
  set P : Measure (Sym2 V → ℝ) := Measure.pi fun _ => μ with hP
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  set p := μ.real (Set.Iic lam) with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hL0 : 0 ≤ Lam := (mul_nonneg (Nat.cast_nonneg d) hp0).trans hLam
  set a : ℝ := Lam ^ (m-1) / (m-1).factorial with ha
  have ha0 : 0 ≤ a := div_nonneg (pow_nonneg hL0 _) (Nat.cast_nonneg _)
  -- many open edges at one vertex
  have hstar : ∀ (S : Finset V) (v : V),
      P.real {W | m ≤ #(openNb G lam (force lam f W) v \ S)} ≤ a := by
    intro S v
    set Ns := (G.neighborFinset v).filter fun x => s(v, x) ≠ f with hNs
    have hsub : {W : Sym2 V → ℝ | m ≤ #(openNb G lam (force lam f W) v \ S)}
        ⊆ ⋃ T ∈ Ns.powersetCard (m-1),
            {W | ∀ e ∈ T.image (fun x => s(v, x)), W e ≤ lam} := by
      intro W hW
      set O := (openNb G lam (force lam f W) v \ S).filter fun x => s(v, x) ≠ f with hO
      have hOc : m - 1 ≤ #O := by
        have h1 : #((openNb G lam (force lam f W) v \ S).filter fun x => ¬ s(v, x) ≠ f) ≤ 1 := by
          refine card_le_one.2 fun x hx y hy => ?_
          rw [mem_filter, not_not] at hx hy
          exact Sym2.congr_right.1 (hx.2.trans hy.2.symm)
        have h2 := card_filter_add_card_filter_not (s := openNb G lam (force lam f W) v \ S)
          (fun x => s(v, x) ≠ f)
        have h3 : m ≤ #(openNb G lam (force lam f W) v \ S) := hW
        rw [← hO] at h2
        omega
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hOc
      refine Set.mem_iUnion₂.2 ⟨T, mem_powersetCard.2 ⟨fun x hx => ?_, hTc⟩, fun e he => ?_⟩
      · have h := mem_filter.1 (hT hx)
        exact mem_filter.2 ⟨(mem_filter.1 (mem_sdiff.1 h.1).1).1, h.2⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
        have h := mem_filter.1 (hT hx)
        have h2 := (mem_filter.1 (mem_sdiff.1 h.1).1).2
        unfold force at h2
        rwa [Function.update_of_ne h.2] at h2
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    have hT : ∀ T ∈ Ns.powersetCard (m-1),
        P.real {W | ∀ e ∈ T.image (fun x => s(v, x)), W e ≤ lam} ≤ p ^ (m-1) := by
      intro T hT
      refine le_of_eq ((pi_all_le μ _ lam).trans ?_)
      rw [card_image_of_injective _ fun x y h => Sym2.congr_right.1 h, (mem_powersetCard.1 hT).2]
    refine (sum_le_card_nsmul _ _ _ hT).trans ?_
    rw [nsmul_eq_mul, card_powersetCard]
    have h1 : (#Ns).choose (m-1) ≤ d.choose (m-1) :=
      Nat.choose_le_choose _ ((card_filter_le _ _).trans (hdeg v))
    have h2 : ((d.choose (m-1) : ℕ) : ℝ) ≤ (d:ℝ) ^ (m-1) / (m-1).factorial :=
      Nat.choose_le_pow_div (m-1) d
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 h1).trans h2) (pow_nonneg hp0 _)).trans ?_
    rw [ha, div_mul_eq_mul_div, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) hp0)
      hLam _) (Nat.cast_nonneg _)
  induction k with
  | zero =>
    intro S v _
    rw [pow_zero, mul_one]
    exact hstar S v
  | succ k ih =>
    intro S v hv
    set b := a * (2 + Lam) ^ k with hb
    have hb0 : 0 ≤ b := mul_nonneg ha0 (pow_nonneg (by linarith) _)
    set Nv := G.neighborFinset v \ S with hNv
    set E : V → Set (Sym2 V → ℝ) := fun x =>
      {W | force lam f W s(v, x) ≤ lam} ∩ {W | Far G lam (force lam f W) m k (insert v S) x}
      with hE
    have hsub : {W : Sym2 V → ℝ | Far G lam (force lam f W) m (k+1) S v}
        ⊆ {W | m ≤ #(openNb G lam (force lam f W) v \ S)} ∪ ⋃ x ∈ Nv, E x := by
      rintro W (h | ⟨x, hx, h⟩)
      · exact Or.inl h
      · rw [mem_sdiff, openNb, mem_filter] at hx
        exact Or.inr (Set.mem_iUnion₂.2 ⟨x, mem_sdiff.2 ⟨hx.1.1, hx.2⟩, hx.1.2, h⟩)
    have hEx : ∀ x ∈ Nv, P.real (E x) ≤ (if s(v, x) = f then b else 0) + p * b := by
      intro x hx
      have hxv : x ≠ v :=
        ((SimpleGraph.mem_neighborFinset _ _ _).1 (mem_sdiff.1 hx).1).ne'
      have hxS : x ∉ insert v S := by
        rw [mem_insert, not_or]; exact ⟨hxv, (mem_sdiff.1 hx).2⟩
      have hfar : P.real {W | Far G lam (force lam f W) m k (insert v S) x} ≤ b :=
        ih (insert v S) x hxS
      by_cases hf : s(v, x) = f
      · rw [if_pos hf]
        exact ((measureReal_mono Set.inter_subset_right).trans hfar).trans
          (le_add_of_nonneg_right (mul_nonneg hp0 hb0))
      rw [if_neg hf, zero_add]
      have e1 : {W : Sym2 V → ℝ | force lam f W s(v, x) ≤ lam}
          = {W | ∀ e ∈ ({s(v, x)} : Finset (Sym2 V)), W e ≤ lam} := by
        ext W
        simp only [Set.mem_setOf_eq, mem_singleton, forall_eq, force, Function.update_of_ne hf]
      have h1 : P.real (E x) = P.real {W | force lam f W s(v, x) ≤ lam}
          * P.real {W | Far G lam (force lam f W) m k (insert v S) x} := by
        refine pi_indep μ {s(v, x)} _ _ ?_ ?_ (fun Y Y' h => ?_) fun Y Y' h => ?_
        · exact measurableSet_le ((measurable_pi_apply _).comp (measurable_force f))
            measurable_const
        · exact (measurableSet_far k _ _).preimage (measurable_force f)
        · have := h _ (mem_singleton_self _)
          simp only [Set.mem_setOf_eq, force, Function.update_of_ne hf, this]
        · refine far_dep k _ _ hxS fun a b ha hb => ?_
          have hne : s(a, b) ∉ ({s(v, x)} : Finset (Sym2 V)) := by
            rw [mem_singleton, Sym2.eq_iff]
            rintro (⟨h1, -⟩ | ⟨-, h2⟩)
            · exact ha (h1 ▸ mem_insert_self _ _)
            · exact hb (h2 ▸ mem_insert_self _ _)
          unfold force
          by_cases hab : s(a, b) = f
          · rw [hab, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hab, Function.update_of_ne hab, h _ hne]
      rw [h1, e1, pi_all_le μ, card_singleton, pow_one]
      exact mul_le_mul_of_nonneg_left hfar hp0
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add (hstar S v) ((measureReal_biUnion_finset_le _ _).trans
      (sum_le_sum hEx))).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    have h1 : ∑ x ∈ Nv, (if s(v, x) = f then b else 0) ≤ b := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_of_le_one_left hb0 (Nat.cast_le_one.2 (card_le_one.2 fun x hx y hy => ?_))
      rw [mem_filter] at hx hy
      exact Sym2.congr_right.1 (hx.2.trans hy.2.symm)
    have h2 : (#Nv : ℝ) * (p * b) ≤ Lam * b := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ((card_le_card sdiff_subset).trans (hdeg v))) hp0) hLam) hb0
    have h3 : a ≤ b := le_mul_of_one_le_right ha0 (one_le_pow₀ (by linarith))
    have e : a * (2 + Lam) ^ (k+1) = b + b + Lam * b := by rw [hb, pow_succ]; ring
    rw [e]
    linarith

/-- The edge `vu` is open and a vertex with `> Δ` open edges is near `v`. -/
lemma prob_open_far {d : ℕ} (hdeg : ∀ v, #(G.neighborFinset v) ≤ d) {Lam : ℝ}
    (hLam : (d:ℝ) * μ.real (Set.Iic lam) ≤ Lam) (f : Sym2 V) (hm : 1 ≤ m) (k : ℕ) (v : V) :
    (Measure.pi fun _ : Sym2 V => μ).real {W | W f ≤ lam ∧ Far G lam W m k ∅ v}
      ≤ μ.real (Set.Iic lam) * (Lam ^ (m-1) / (m-1).factorial * (2 + Lam) ^ k) := by
  set P : Measure (Sym2 V → ℝ) := Measure.pi fun _ => μ with hP
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have hsub : {W : Sym2 V → ℝ | W f ≤ lam ∧ Far G lam W m k ∅ v}
      ⊆ {W | ∀ e ∈ ({f} : Finset (Sym2 V)), W e ≤ lam}
        ∩ {W | Far G lam (force lam f W) m k ∅ v} := by
    rintro W ⟨h1, h2⟩
    refine ⟨fun e he => (mem_singleton.1 he) ▸ h1, ?_⟩
    have mono : ∀ (W W' : Sym2 V → ℝ), (∀ e, W e ≤ lam → W' e ≤ lam) → ∀ (k : ℕ) (S : Finset V)
        (v : V), Far G lam W m k S v → Far G lam W' m k S v := by
      intro W W' h
      have hs : ∀ (v : V) (S : Finset V), openNb G lam W v \ S ⊆ openNb G lam W' v \ S := by
        intro v S x hx
        rw [mem_sdiff, openNb, mem_filter] at hx ⊢
        exact ⟨⟨hx.1.1, h _ hx.1.2⟩, hx.2⟩
      intro k
      induction k with
      | zero => intro S v hf; exact le_trans hf (card_le_card (hs v S))
      | succ k ih =>
        intro S v hf
        rcases hf with hf | ⟨x, hx, hf⟩
        · exact Or.inl (le_trans hf (card_le_card (hs v S)))
        · exact Or.inr ⟨x, hs v S hx, ih _ _ hf⟩
    refine mono W _ (fun e he => ?_) k ∅ v h2
    unfold force
    by_cases h : e = f
    · rw [h, Function.update_self]
    · rwa [Function.update_of_ne h]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  have h1 : P.real ({W | ∀ e ∈ ({f} : Finset (Sym2 V)), W e ≤ lam}
        ∩ {W | Far G lam (force lam f W) m k ∅ v})
      = P.real {W | ∀ e ∈ ({f} : Finset (Sym2 V)), W e ≤ lam}
        * P.real {W | Far G lam (force lam f W) m k ∅ v} := by
    refine pi_indep μ {f} _ _ ?_ ((measurableSet_far k _ _).preimage (measurable_force f))
      (fun Y Y' h => ?_) fun Y Y' h => ?_
    · have e : {W : Sym2 V → ℝ | ∀ e ∈ ({f} : Finset (Sym2 V)), W e ≤ lam}
          = {W | W f ≤ lam} := by ext W; simp
      rw [e]
      exact measurableSet_le (measurable_pi_apply _) measurable_const
    · simp only [Set.mem_setOf_eq, mem_singleton, forall_eq, h f (mem_singleton_self _)]
    · have e : force lam f Y = force lam f Y' := by
        funext e
        unfold force
        by_cases he : e = f
        · rw [he, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne he, Function.update_of_ne he,
            h e (by rwa [mem_singleton])]
      simp only [Set.mem_setOf_eq, e]
  rw [h1, pi_all_le μ, card_singleton, pow_one]
  exact mul_le_mul_of_nonneg_left (prob_far μ hdeg hLam f hm k ∅ v (notMem_empty v))
    measureReal_nonneg

end HyperTours.Rule
