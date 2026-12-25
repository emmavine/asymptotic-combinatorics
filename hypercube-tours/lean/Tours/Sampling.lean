module

public import Tours.Basic

/-!
# Adaptive sampling without repetition

Taken from the formalization in the folder `random-assignment` of the repository.

Coordinates of an i.i.d. family are read one at a time, the choice of each coordinate
depending on the values read before, never the same twice. The values read are i.i.d.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Tours

variable {I α : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace α] (μ : Measure α)
  [IsProbabilityMeasure μ]

/-- Resampling one coordinate preserves the product measure. -/
lemma measurePreserving_update (i₀ : I) :
    MeasurePreserving (fun x : α × (I → α) => Function.update x.2 i₀ x.1)
      (μ.prod (Measure.pi fun _ : I => μ)) (Measure.pi fun _ : I => μ) := by
  have hm : Measurable fun x : α × (I → α) => Function.update x.2 i₀ x.1 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = i₀
    · subst h; simpa using measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq (μ := fun _ : I => μ) fun s hs => ?_).symm⟩
  have hpre : (fun x : α × (I → α) => Function.update x.2 i₀ x.1) ⁻¹' Set.pi Set.univ s
      = s i₀ ×ˢ Set.pi Set.univ (Function.update s i₀ Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i₀, fun i => ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = i₀
      · subst hi; simpa using h1
      · simpa [Function.update_of_ne hi] using h2 i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => μ (s i)) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun i => μ (Function.update s i₀ Set.univ i))
      (Finset.mem_univ i₀), Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- A rule choosing the `k`-th coordinate to be read from the values already read. -/
structure Selection (I α : Type*) [MeasurableSpace α] (N : ℕ) where
  sel : Fin N → (Fin N → α) → I
  causal : ∀ k a a', (∀ j, j < k → a j = a' j) → sel k a = sel k a'
  inj : ∀ a, Function.Injective fun k => sel k a
  meas : ∀ k i, MeasurableSet {a | sel k a = i}

variable [Inhabited α] {N : ℕ} (S : Selection I α N)

namespace Selection

/-- The first `m` rounds of reading. -/
def iter (w : I → α) : ℕ → Fin N → α
  | 0 => fun _ => default
  | m+1 => fun k => w (S.sel k (iter w m))

/-- The values read. -/
def read (w : I → α) : Fin N → α := S.iter w N

lemma iter_stable (w : I → α) (m : ℕ) : ∀ k : Fin N, (k:ℕ) < m →
    S.iter w (m+1) k = S.iter w m k := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    change w (S.sel k (S.iter w (m+1))) = w (S.sel k (S.iter w m))
    refine congrArg w (S.causal k _ _ fun j hj => ?_)
    exact ih j (lt_of_lt_of_le hj (Nat.lt_succ_iff.1 hk))

lemma read_eq (w : I → α) (k : Fin N) : S.read w k = w (S.sel k (S.read w)) :=
  (S.iter_stable w N k k.2).symm

/-- The defining equations have only one solution. -/
lemma read_unique (w : I → α) (a : Fin N → α) (ha : ∀ k, a k = w (S.sel k a)) :
    a = S.read w := by
  have : ∀ m (k : Fin N), (k:ℕ) = m → a k = S.read w k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      rw [ha k, S.read_eq w k]
      refine congrArg w (S.causal k _ _ fun j hj => ?_)
      exact ih j (hk ▸ hj) j rfl
  exact funext fun k => this k k rfl

lemma measurable_read : Measurable S.read := by
  have : ∀ m, Measurable fun w => S.iter w m := by
    intro m
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      refine measurable_pi_iff.2 fun k => ?_
      have h : (fun w => S.iter w (m+1) k) = fun w =>
          (fun p : (I → α) × I => p.1 p.2) (w, S.sel k (S.iter w m)) := rfl
      rw [h]
      have hsel : @Measurable (I → α) I _ ⊤ fun w => S.sel k (S.iter w m) := by
        letI : MeasurableSpace I := ⊤
        exact measurable_to_countable' fun i => ih (S.meas k i)
      letI : MeasurableSpace I := ⊤
      have hev : Measurable fun p : (I → α) × I => p.1 p.2 :=
        measurable_from_prod_countable_left fun i => measurable_pi_apply i
      exact hev.comp (measurable_id.prodMk hsel)
  exact this N

end Selection

/-- The values read are i.i.d. -/
theorem map_read : ∀ {N : ℕ} (S : Selection I α N),
    Measure.map S.read (Measure.pi fun _ : I => μ) = Measure.pi fun _ : Fin N => μ := by
  intro N
  induction N with
  | zero =>
    intro S
    have : S.read = fun _ => (fun k => Fin.elim0 k : Fin 0 → α) :=
      funext fun w => Subsingleton.elim _ _
    rw [this, Measure.map_const, measure_univ, one_smul]
    exact (Measure.pi_of_empty (fun _ : Fin 0 => μ) _).symm
  | succ N ih =>
    intro S
    set ν := Measure.pi fun _ : I => μ with hν
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF S.measurable_read]
    set a₀ : Fin (N+1) → α := fun _ => default
    set i₀ := S.sel 0 a₀ with hi₀
    have h0 : ∀ a, S.sel 0 a = i₀ := fun a =>
      S.causal 0 a a₀ fun j hj => absurd hj (Fin.not_lt_zero j)
    have hcons : ∀ x : α, ∀ k : Fin N, ∀ i, MeasurableSet
        {a' : Fin N → α | S.sel k.succ (Fin.cons x a') = i} := by
      intro x k i
      have hm : Measurable fun a' : Fin N → α => (Fin.cons x a' : Fin (N+1) → α) := by
        refine measurable_pi_iff.2 fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero]; exact measurable_const
        · simp only [Fin.cons_succ]; exact measurable_pi_apply j
      exact hm (S.meas k.succ i)
    let S' : α → Selection I α N := fun x =>
      { sel := fun k a' => S.sel k.succ (Fin.cons x a')
        causal := fun k a a' h => by
          refine S.causal _ _ _ fun j hj => ?_
          revert hj
          refine Fin.cases ?_ (fun j => ?_) j
          · intro _; rw [Fin.cons_zero, Fin.cons_zero]
          · intro hj
            rw [Fin.cons_succ, Fin.cons_succ]
            exact h j (Fin.succ_lt_succ_iff.1 hj)
        inj := fun a => (S.inj (Fin.cons x a)).comp (Fin.succ_injective N)
        meas := hcons x }
    have hsplit : ∀ (x : α) (w : I → α),
        S.read (Function.update w i₀ x) = Fin.cons x ((S' x).read w) := by
      intro x w
      symm
      refine S.read_unique _ _ fun k => ?_
      refine Fin.cases ?_ (fun k => ?_) k
      · rw [Fin.cons_zero, h0, Function.update_self]
      · rw [Fin.cons_succ]
        have hne : S.sel k.succ (Fin.cons x ((S' x).read w)) ≠ i₀ := by
          intro h
          have := S.inj (Fin.cons x ((S' x).read w)) (h.trans (h0 _).symm)
          exact Fin.succ_ne_zero k this
        rw [Function.update_of_ne hne]
        exact (S' x).read_eq w k
    have h1 : ∫⁻ w, F (S.read w) ∂ν
        = ∫⁻ x, ∫⁻ w, F (S.read (Function.update w i₀ x)) ∂ν ∂μ := by
      have hmp := measurePreserving_update μ i₀
      have hFr : Measurable fun w => F (S.read w) := hF.comp S.measurable_read
      have h := lintegral_prod (μ := μ) (ν := ν)
        (fun a : α × (I → α) => F (S.read (Function.update a.2 i₀ a.1)))
        ((hFr.comp hmp.measurable).aemeasurable)
      exact (hmp.lintegral_comp hFr).symm.trans h
    have hmc := measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => μ) 0
    have h2 : ∫⁻ a, F a ∂Measure.pi (fun _ : Fin (N+1) => μ)
        = ∫⁻ x, ∫⁻ a', F (Fin.cons x a') ∂Measure.pi (fun _ : Fin N => μ) ∂μ := by
      have hsym := hmc.symm _
      have hG : Measurable fun p : α × (Fin N → α) =>
          F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => α) 0).symm p) :=
        hF.comp (MeasurableEquiv.measurable _)
      rw [← hsym.lintegral_comp hF, lintegral_prod _ hG.aemeasurable]
      refine lintegral_congr fun x => lintegral_congr fun a' => congrArg F ?_
      change (Fin.insertNth (α := fun _ : Fin (N+1) => α) 0 x a' : Fin (N+1) → α)
        = (Fin.cons x a' : Fin (N+1) → α)
      exact Fin.insertNth_zero' _ _
    rw [h1, h2]
    refine lintegral_congr fun x => ?_
    have h3 : Measurable fun a' : Fin N → α => F (Fin.cons x a') := by
      refine hF.comp (measurable_pi_iff.2 fun j => ?_)
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]; exact measurable_const
      · simp only [Fin.cons_succ]; exact measurable_pi_apply j
    simp_rw [hsplit x]
    rw [← lintegral_map h3 (S' x).measurable_read, ih (S' x)]

end Tours
