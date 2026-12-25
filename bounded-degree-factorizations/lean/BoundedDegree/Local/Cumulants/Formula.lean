module

public import BoundedDegree.Local.Cumulants.Expansion

@[expose] public section

/-!
# The formula for `Strunc` as a sum over labelled shapes

`Strunc L G j a x = N log ψ(x) + ∑_{n < L} shapeSum (n+1) (μ_x) (N^z T_F) / (n+1)!`.
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory BoundedDegree.Cum
open scoped Real Classical

noncomputable section

variable {N : ℕ}

/-! ## The integral of one monomial -/

lemma continuous_xiv {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) (v : Fin N) :
    Continuous fun φ : Fin N → ℝ => xi (a / j) j (circ (φ v)) :=
  (continuous_xi hp2).comp (continuous_apply v)

lemma prod_map_count {α : Type*} [Fintype α] [DecidableEq α] (s : Multiset α) (f : α → ℂ) :
    (s.map f).prod = ∏ v, f v ^ s.count v := by
  rw [prod_multiset_map_count]
  refine prod_subset (subset_univ _) fun v _ hv => ?_
  rw [Multiset.count_eq_zero.2 (fun h => hv (Multiset.mem_toFinset.2 h)), pow_zero]

lemma integral_monomial {j a : ℕ} {x : ℂ} (hψ : psi j a x ≠ 0) (d : Fin N → ℕ) :
    ∫ φ : Fin N → ℝ, ∏ v, (dens (a / j) j a (φ v) * exp (x * xi (a / j) j (circ (φ v)))
        * xi (a / j) j (circ (φ v)) ^ d v) ∂(Measure.pi fun _ => arc)
      = psi j a x ^ N * ∏ v, mu j a x (d v) := by
  rw [integral_fintype_prod_eq_prod (fun v (y : ℝ) => dens (a / j) j a y * exp (x * xi (a / j) j (circ y))
    * xi (a / j) j (circ y) ^ d v)]
  have : ∀ v, ∫ y, dens (a / j) j a y * exp (x * xi (a / j) j (circ y))
      * xi (a / j) j (circ y) ^ d v ∂arc = psi j a x * mu j a x (d v) := by
    intro v
    rw [mu, mul_div_cancel₀ _ hψ, momx]
  rw [prod_congr rfl fun v _ => this v, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-! ## The expansion of `Ŵ` -/

variable (G : SimpleGraph (Fin N)) {j a : ℕ}

set_option maxHeartbeats 2000000 in
lemma hasSum_What (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : psi j a x ≠ 0) (t : ℂ) :
    HasSum (fun n => t ^ n / n.factorial * Ecoef (Ml j a x) (wt G j) n) (What G j a x t) := by
  set X : (Fin N → ℝ) → Fin N → ℂ := fun φ v => xi (a / j) j (circ (φ v)) with hX
  set D : (Fin N → ℝ) → ℂ := fun φ => (∏ v, dens (a / j) j a (φ v)) * exp (x * ∑ v, X φ v) with hD
  have cX : ∀ v, Continuous fun φ => X φ v := fun v => continuous_xiv hp2 v
  have cD : Continuous D := by
    refine Continuous.mul (continuous_finsetProd _ fun v _ =>
      (continuous_dens hp2).comp (continuous_apply v)) (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun v _ => cX v)))
  have cwx : ∀ l, Continuous fun φ => wx G j (X φ) l := fun l =>
    continuous_const.mul ((cX _).mul (cX _))
  have cPn : ∀ n, Continuous fun φ => Pn G j (X φ) n := by
    intro n
    refine continuous_finsetSum _ fun f _ => ?_
    by_cases hf : OK f
    · simp only [if_pos hf]
      exact continuous_finsetProd _ fun i _ => cwx _
    · simp only [if_neg hf]
      exact continuous_const
  set K : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Icc 0 (2 * π) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hae : ∀ᵐ φ ∂(Measure.pi fun _ : Fin N => arc), φ ∈ K := by
    have : ∀ᵐ y ∂arc, y ∈ Set.Icc 0 (2 * π) := by
      unfold arc
      exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy => Set.Ioc_subset_Icc_self hy
    have h := Filter.eventually_all.2 fun i : Fin N =>
      (MeasureTheory.Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => arc) (i := i)).eventually this
    exact h.mono fun φ hφ => Set.mem_univ_pi.2 hφ
  have cS : Continuous fun φ => ∑ l : Bool × Fin N × Fin N, ‖wx G j (X φ) l‖ :=
    continuous_finsetSum _ fun l _ => (cwx l).norm
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn cS.continuousOn
  obtain ⟨MD, hMD⟩ := hKc.exists_bound_of_continuousOn cD.continuousOn
  have hPn : ∀ n, ∀ φ ∈ K, ‖Pn G j (X φ) n‖ ≤ |C| ^ n := by
    intro n φ hφ
    have h1 : ‖Pn G j (X φ) n‖ ≤ ∑ f : Fin n → Bool × Fin N × Fin N, ∏ i, ‖wx G j (X φ) (f i)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
      split_ifs
      · rw [norm_prod]
      · rw [norm_zero]
        exact prod_nonneg fun _ _ => norm_nonneg _
    rw [← Fintype.sum_pow (fun l => ‖wx G j (X φ) l‖) n] at h1
    refine h1.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) ?_ n)
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC φ hφ).trans (le_abs_self _))
  have hsum : HasSum (fun n => ∫ φ, D φ * (t ^ n / n.factorial * Pn G j (X φ) n)
        ∂(Measure.pi fun _ => arc)) (Wc G j a t x) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n _ => |MD| * ((‖t‖ * |C|) ^ n / n.factorial)) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact (cD.mul (continuous_const.mul (cPn n))).aestronglyMeasurable
    · refine hae.mono fun φ hφ => ?_
      rw [norm_mul (D φ), norm_mul (t ^ n / (n.factorial : ℂ)), norm_div, norm_pow, Complex.norm_natCast]
      refine mul_le_mul ((hMD φ hφ).trans (le_abs_self _)) ?_ (by positivity) (abs_nonneg _)
      rw [mul_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPn n φ hφ) (by positivity))
        (by positivity)
    · exact Filter.Eventually.of_forall fun _ => (Real.summable_pow_div_factorial _).mul_left _
    · simp only [tsum_mul_left]
      exact integrable_const _
    · refine Filter.Eventually.of_forall fun φ => ?_
      have h := (hasSum_Pn G j (X φ) t).mul_left (D φ)
      have e : Wf G j a t x φ = D φ * (exp (-(t / (2 * N)) * (∑ v, X φ v) ^ 2)
          * ∏ e ∈ G.edgeFinset, (1 + t * edgeW (X φ) e / j)) := by
        have e2 : exp (x * (∑ v, X φ v) - t / (2 * N) * (∑ v, X φ v) ^ 2)
            = exp (x * ∑ v, X φ v) * exp (-(t / (2 * N)) * (∑ v, X φ v) ^ 2) := by
          rw [← Complex.exp_add]; congr 1; ring
        simp only [Wf, hD, hX] at e2 ⊢
        rw [e2]; ring
      rw [e]
      exact h
  have hterm : ∀ n, ∫ φ, D φ * (t ^ n / n.factorial * Pn G j (X φ) n) ∂(Measure.pi fun _ => arc)
      = psi j a x ^ N * (t ^ n / n.factorial * Ecoef (Ml j a x) (wt G j) n) := by
    intro n
    have h1 : ∫ φ, D φ * Pn G j (X φ) n ∂(Measure.pi fun _ => arc)
        = psi j a x ^ N * Ecoef (Ml j a x) (wt G j) n := by
      have hi : ∀ f : Fin n → Bool × Fin N × Fin N,
          Integrable (fun φ => D φ * if OK f then ∏ i, wx G j (X φ) (f i) else 0)
            (Measure.pi fun _ => arc) := by
        intro f
        have cf : Continuous fun φ => D φ * if OK f then ∏ i, wx G j (X φ) (f i) else 0 := by
          refine cD.mul ?_
          split_ifs
          · exact continuous_finsetProd _ fun i _ => cwx _
          · exact continuous_const
        obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn cf.continuousOn
        exact Integrable.of_bound cf.aestronglyMeasurable B (hae.mono fun φ hφ => hB φ hφ)
      simp only [Pn, mul_sum]
      rw [integral_finsetSum _ fun f _ => hi f, Ecoef, mul_sum]
      refine sum_congr rfl fun f _ => ?_
      have hMf : Mf (Ml j a x) f univ = if OK f then
          ∏ v, mu j a x ((degs (Multiset.map Sum.inl (univ.val.map f))).count v) else 0 := by
        unfold Mf Ml momS OK
        congr!
      rw [hMf]
      by_cases hf : OK f
      · simp only [if_pos hf]
        set d : Fin N → ℕ := fun v => (degs (Multiset.map Sum.inl (univ.val.map f))).count v with hd
        have hmono : ∀ φ, D φ * ∏ i, wx G j (X φ) (f i)
            = (∏ i, wt G j (f i)) * ∏ v, (dens (a / j) j a (φ v) * exp (x * X φ v) * X φ v ^ d v) := by
          intro φ
          have h2 : ∏ i, (X φ (f i).2.1 * X φ (f i).2.2) = ∏ v, X φ v ^ d v := by
            rw [hd, ← prod_map_count, degs, Multiset.map_map, Multiset.bind_map,
              Multiset.map_bind, Multiset.prod_bind, prod_eq_multiset_prod]
            congr 1
            refine Multiset.map_congr rfl fun i _ => ?_
            simp [vtx]
          simp only [wx, prod_mul_distrib (f := fun i => wt G j (f i)), h2, hD]
          rw [prod_mul_distrib, prod_mul_distrib, mul_sum, Complex.exp_sum]
          ring
        simp only [hmono]
        rw [integral_const_mul, integral_monomial hψ]
        ring
      · simp [if_neg hf]
    have e : ∀ φ, D φ * (t ^ n / n.factorial * Pn G j (X φ) n)
        = t ^ n / n.factorial * (D φ * Pn G j (X φ) n) := fun φ => by ring
    simp only [e]
    rw [integral_const_mul, h1]
    ring
  simp only [hterm] at hsum
  have h0 : psi j a x ^ N ≠ 0 := pow_ne_zero _ hψ
  have := hsum.mul_left (psi j a x ^ N)⁻¹
  simp only [inv_mul_cancel_left₀ h0] at this
  rwa [What, div_eq_inv_mul]

/-- An entire function given by its power series. -/
lemma deriv_of_hasSum (E : ℂ → ℂ) (c : ℕ → ℂ) (h : ∀ t, HasSum (fun n => t ^ n / n.factorial * c n) (E t)) :
    AnalyticAt ℂ E 0 ∧ ∀ n, iteratedDeriv n E 0 = c n := by
  set b : ℕ → ℂ := fun n => c n / n.factorial with hb
  set p := FormalMultilinearSeries.ofScalars ℂ b with hp
  have h' : ∀ t, HasSum (fun n => b n * t ^ n) (E t) := by
    intro t
    refine (h t).congr_fun fun n => ?_
    simp only [hb]; ring
  have hr : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    have hs := (h' (r : ℝ)).summable.norm
    refine hs.congr fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg]
  have hps : HasFPowerSeriesOnBall E p 0 ⊤ := by
    refine ⟨hr.ge, by simp, fun {y} _ => ?_⟩
    rw [zero_add]
    refine (h' y).congr_fun fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  refine ⟨hps.analyticAt, fun n => ?_⟩
  have h1 := hps.factorial_smul (1 : ℂ) n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h1, hp, FormalMultilinearSeries.ofScalars_apply_eq, hb]
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_pos.ne'
  simp [nsmul_eq_mul]
  field_simp

lemma Strunc_eq (L : ℕ) (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : psi j a x ≠ 0) :
    Strunc L G j a x = N * log (psi j a x)
      + ∑ n ∈ range L, Kcoef (Ml j a x) (wt G j) (n + 1) / ((n + 1).factorial : ℂ) := by
  unfold Strunc
  obtain ⟨hE, hc⟩ := deriv_of_hasSum (What G j a x) _ (hasSum_What G hp2 hψ)
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [iteratedDeriv_log (Ml_zero hψ) (wt G j) (What G j a x) hE hc]

/-! ## Grouping by shapes -/

/-- Labellings of the ends of `n` links by all of `Fin v`. -/
def shapes (n v : ℕ) : Finset (Fin n × Fin 2 → Fin v) := univ.filter Function.Surjective

/-- The `i`-th link of a shape. -/
def lk {V : Type*} {n : ℕ} (τ : Fin n → Bool) (s : Fin n × Fin 2 → V) (i : Fin n) : Bool × V × V :=
  (τ i, s (i, 0), s (i, 1))

/-- The cumulant of a family of items. -/
def kap {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] (m : ℕ → ℂ)
    (h : ι → Item V) : ℂ := cum (Mf (momS m) h) univ

/-- The number of constant links. -/
def ncst {n : ℕ} (τ : Fin n → Bool) : ℕ := (univ.filter fun i => τ i = false).card

/-- The sum over shapes with weight `U`. -/
def shapeSum (n : ℕ) (m : ℕ → ℂ) (U : (v : ℕ) → (Fin n → Bool) → (Fin n × Fin 2 → Fin v) → ℂ) : ℂ :=
  ∑ v ∈ range (2 * n + 1), (v.factorial : ℂ)⁻¹ * ∑ τ : Fin n → Bool, ∑ s ∈ shapes n v,
    kap m (fun i => Sum.inl (lk τ s i)) * ((1 / 2 : ℂ) ^ n * (-1) ^ ncst τ) * U v τ s

/-- The pattern of a shape. -/
def pat {n v : ℕ} (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : Pattern :=
  ⟨v, ((List.finRange n).filter fun i => τ i).map fun i => (s (i, 0), s (i, 1)),
    ((List.finRange n).filter fun i => !τ i).map fun i => (s (i, 0), s (i, 1))⟩

/-- `N^z T_F`. -/
def NT (j : ℕ) (n v : ℕ) (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : ℝ :=
  (N : ℝ) ^ (pat τ s).z * (pat τ s).T N j G

/-- The labellings by `V` sorted by their kernel. -/
lemma sum_kernel {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (F : (I → V) → ℂ) :
    ∑ g, F g = ∑ v ∈ range (Fintype.card I + 1), (v.factorial : ℂ)⁻¹
      * ∑ s ∈ univ.filter (fun s : I → Fin v => Function.Surjective s), ∑ f : Fin v ↪ V, F (f ∘ s) := by
  have himg : ∀ g : I → V, (univ.image g).card ∈ range (Fintype.card I + 1) := by
    intro g
    rw [mem_range]
    exact Nat.lt_succ_of_le card_image_le
  rw [← sum_fiberwise_of_maps_to (g := fun g : I → V => (univ.image g).card)
    (t := range (Fintype.card I + 1)) fun g _ => himg g]
  refine sum_congr rfl fun v _ => ?_
  have key : ∑ s ∈ univ.filter (fun s : I → Fin v => Function.Surjective s), ∑ f : Fin v ↪ V, F (f ∘ s)
      = (v.factorial : ℂ) * ∑ g ∈ univ.filter (fun g : I → V => (univ.image g).card = v), F g := by
    rw [← sum_product']
    have hmap : ∀ p ∈ (univ.filter fun s : I → Fin v => Function.Surjective s) ×ˢ
        (univ : Finset (Fin v ↪ V)), (p.2 ∘ p.1) ∈ univ.filter fun g : I → V => (univ.image g).card = v := by
      intro p hp
      rw [mem_product, mem_filter] at hp
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← image_image, image_univ_of_surjective hp.1.2, card_image_of_injective _ p.2.injective,
        card_univ, Fintype.card_fin]
    rw [← sum_fiberwise_of_maps_to (g := fun p : (I → Fin v) × (Fin v ↪ V) => p.2 ∘ p.1) hmap, mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [mem_filter] at hg
    have hcard : (((univ.filter fun s : I → Fin v => Function.Surjective s) ×ˢ
        (univ : Finset (Fin v ↪ V))).filter fun p => p.2 ∘ p.1 = g).card = v.factorial := by
      have h1 : Fintype.card (Fin v ↪ ↥(univ.image g)) = v.factorial := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, hg.2, Fintype.card_fin,
          Nat.descFactorial_self]
      rw [← h1, ← card_univ]
      have hbij : ∀ e : Fin v ↪ ↥(univ.image g), Function.Bijective e := fun e =>
        (Fintype.bijective_iff_injective_and_card e).2
          ⟨e.injective, by rw [Fintype.card_fin, Fintype.card_coe, hg.2]⟩
      set E : (e : Fin v ↪ ↥(univ.image g)) → Fin v ≃ ↥(univ.image g) := fun e =>
        Equiv.ofBijective e (hbij e) with hEd
      have hE : ∀ e k, E e k = e k := fun e k => rfl
      symm
      refine card_bij (fun e _ => (fun i => (E e).symm ⟨g i, mem_image_of_mem _ (mem_univ _)⟩,
        e.trans (Function.Embedding.subtype _))) (fun e _ => ?_) (fun e _ e' _ h => ?_) fun p hp => ?_
      · have hcomp : (e.trans (Function.Embedding.subtype _)) ∘
            (fun i => (E e).symm ⟨g i, mem_image_of_mem _ (mem_univ _)⟩) = g := by
          funext i
          change ((e ((E e).symm ⟨g i, _⟩)) : V) = g i
          rw [← hE, Equiv.apply_symm_apply]
        rw [mem_filter, mem_product, mem_filter]
        refine ⟨⟨⟨mem_univ _, fun k => ?_⟩, mem_univ _⟩, hcomp⟩
        obtain ⟨i, _, hi⟩ := mem_image.1 (e k).2
        refine ⟨i, ?_⟩
        rw [Equiv.symm_apply_eq, hE]
        exact Subtype.ext hi
      · have h2 := congrArg Prod.snd h
        refine Function.Embedding.ext fun k => Subtype.ext ?_
        exact DFunLike.congr_fun h2 k
      · rw [mem_filter, mem_product, mem_filter] at hp
        obtain ⟨⟨⟨_, hs⟩, _⟩, hpg⟩ := hp
        have hmem : ∀ k, p.2 k ∈ univ.image g := by
          intro k
          obtain ⟨i, hi⟩ := hs k
          rw [mem_image]
          exact ⟨i, mem_univ _, by rw [← hpg, Function.comp_apply, hi]⟩
        refine ⟨⟨fun k => ⟨p.2 k, hmem k⟩, fun k k' h => p.2.injective (Subtype.ext_iff.1 h)⟩,
          mem_univ _, ?_⟩
        refine Prod.ext (funext fun i => ?_) (Function.Embedding.ext fun k => rfl)
        simp only
        rw [Equiv.symm_apply_eq, hE]
        refine Subtype.ext ?_
        change g i = p.2 (p.1 i)
        rw [← hpg, Function.comp_apply]
    rw [sum_congr rfl fun p hp => show F (p.2 ∘ p.1) = F g by rw [(mem_filter.1 hp).2],
      sum_const, hcard, nsmul_eq_mul]
  rw [key, inv_mul_cancel_left₀]
  exact_mod_cast v.factorial_pos.ne'

lemma kap_imap {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
    [DecidableEq ι] {m : ℕ → ℂ} (h0 : m 0 = 1) (f : V ↪ W) (h : ι → Item V) :
    kap m (imap f ∘ h) = kap m h := by
  unfold kap
  refine congrArg (fun M => cum M univ) (funext fun B => ?_)
  unfold Mf
  rw [← Multiset.map_map]
  exact momS_imap h0 f _

/-- The weights of the placements of a shape give its normalised count. -/
lemma sum_wt {n v : ℕ} (hN : 0 < N) (hj : 0 < j) (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) :
    ∑ f : Fin v ↪ Fin N, ∏ i, wt G j (lk τ (f ∘ s) i)
      = (1 / 2 : ℂ) ^ n * (-1) ^ ncst τ * (NT G j n v τ s : ℂ) := by
  set A : (Fin v ↪ Fin N) → ℝ := fun f =>
    ∏ i ∈ univ.filter (fun i => τ i = true), if G.Adj (f (s (i, 0))) (f (s (i, 1))) then 1 else 0 with hA
  set k : ℕ := (univ.filter fun i => τ i = true).card with hk
  have hkn : k + ncst τ = n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => τ i = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
    exact h
  have h1 : ∀ f : Fin v ↪ Fin N, ∏ i, wt G j (lk τ (f ∘ s) i)
      = (1 / 2 : ℂ) ^ n * (-1) ^ ncst τ / ((j : ℂ) ^ k * (N : ℂ) ^ ncst τ) * (A f : ℂ) := by
    intro f
    rw [← prod_filter_mul_prod_filter_not univ (fun i => τ i = true)]
    have e1 : ∀ i ∈ univ.filter (fun i => τ i = true), wt G j (lk τ (f ∘ s) i)
        = (1 / (2 * (j : ℂ))) * ((if G.Adj (f (s (i, 0))) (f (s (i, 1))) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      intro i hi
      have hi' := (mem_filter.1 hi).2
      simp only [wt, lk, hi', if_true, Function.comp_apply]
      split_ifs <;> simp
    have e2 : ∀ i ∈ univ.filter (fun i => ¬τ i = true), wt G j (lk τ (f ∘ s) i)
        = -(1 / (2 * (N : ℂ))) := by
      intro i hi
      have hi' := (mem_filter.1 hi).2
      simp [wt, lk, hi']
    have hc : (univ.filter fun i => ¬τ i = true).card = ncst τ := by
      unfold ncst
      simp only [Bool.not_eq_true]
    rw [prod_congr rfl e1, prod_congr rfl e2, prod_mul_distrib, prod_const, prod_const, hc, ← hk,
      ← Complex.ofReal_prod]
    simp only [hA]
    have hp : (1 / 2 : ℂ) ^ n = (1 / 2 : ℂ) ^ k * (1 / 2 : ℂ) ^ ncst τ := by rw [← pow_add, hkn]
    simp only [hp, neg_pow (1 / (2 * (N : ℂ))), div_pow, one_pow, mul_pow]
    ring
  rw [sum_congr rfl fun f _ => h1 f, ← mul_sum, ← Complex.ofReal_sum]
  have hm : (pat τ s).m = k := by
    refine (List.length_map _).trans ?_
    rw [hk]
    simp only [card_def, filter_val, Fin.univ_val_map]
    rw [show (univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) from rfl]
    simp
  have hl : (pat τ s).l = ncst τ := by
    refine (List.length_map _).trans ?_
    unfold ncst
    rw [card_def, filter_val,
      show (univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) from rfl]
    simp [Multiset.filter_coe]
  have hprod : ∀ f : Fin v ↪ Fin N,
      ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod = A f := by
    intro f
    simp only [pat, hA, List.map_map]
    rw [prod_eq_multiset_prod, filter_val,
      show (univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) from rfl]
    simp [Multiset.filter_coe, Function.comp_def]
  have hT : ∑ f, A f = (pat τ s).T N j G * ((j : ℝ) ^ k * (N : ℝ) ^ (ncst τ + (pat τ s).z)) := by
    unfold Pattern.T
    split_ifs with hloop
    · rw [zero_mul]
      refine sum_eq_zero fun f _ => ?_
      obtain ⟨p, hp, hpp⟩ := hloop
      rw [← hprod]
      refine List.prod_eq_zero (List.mem_map.2 ⟨p, hp, ?_⟩)
      have : f p.1 = f p.2 := by rw [hpp]
      rw [if_neg]
      intro h
      exact h.ne this
    · simp only [hprod, hm, hl]
      have hb : (j : ℝ) ^ k * (N : ℝ) ^ (ncst τ + (pat τ s).z) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hb]
      exact sum_congr rfl fun f _ => (hprod f).symm
  rw [hT, NT]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  rw [pow_add]
  field_simp
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by exact_mod_cast hj.ne'))

/-- **The coefficient of `tⁿ` of `log Ŵ`, as a sum over shapes.** -/
lemma Kcoef_eq (hN : 0 < N) (hj : 0 < j) {x : ℂ} (hψ : psi j a x ≠ 0) (n : ℕ) :
    Kcoef (Ml j a x) (wt G j) n
      = shapeSum n (mu j a x) (fun v τ s => (NT G j n v τ s : ℂ)) := by
  have h0 : mu j a x 0 = 1 := mu_zero hψ
  set F : (Fin n → Bool) → (Fin n × Fin 2 → Fin N) → ℂ := fun τ g =>
    (∏ i, wt G j (lk τ g i)) * kap (mu j a x) (fun i => Sum.inl (lk τ g i)) with hF
  have h1 : Kcoef (Ml j a x) (wt G j) n = ∑ τ : Fin n → Bool, ∑ g, F τ g := by
    rw [← Fintype.sum_prod_type', Kcoef]
    symm
    refine Fintype.sum_equiv (Equiv.ofBijective (β := Fin n → Bool × Fin N × Fin N)
      (fun p : (Fin n → Bool) × (Fin n × Fin 2 → Fin N) => lk p.1 p.2) ?_) _ _ fun p => ?_
    · constructor
      · rintro ⟨τ, g⟩ ⟨τ', g'⟩ h
        have h' : ∀ i, τ i = τ' i ∧ g (i, 0) = g' (i, 0) ∧ g (i, 1) = g' (i, 1) := fun i => by
          have := congrFun h i
          simpa [lk] using this
        refine Prod.ext (funext fun i => (h' i).1) (funext fun q => ?_)
        obtain ⟨i, b⟩ := q
        fin_cases b
        · exact (h' i).2.1
        · exact (h' i).2.2
      · intro f
        refine ⟨(fun i => (f i).1, fun q => if q.2 = 0 then (f q.1).2.1 else (f q.1).2.2), ?_⟩
        funext i
        simp [lk]
    · simp only [hF, Equiv.ofBijective_apply]
      congr 1
      unfold kap
      refine congrArg (fun M => cum M univ) (funext fun B => ?_)
      unfold Mf Ml
      rw [Multiset.map_map]
      rfl
  have h2 : ∀ τ : Fin n → Bool, ∑ g, F τ g
      = ∑ v ∈ range (2 * n + 1), (v.factorial : ℂ)⁻¹ * ∑ s ∈ shapes n v,
          kap (mu j a x) (fun i => Sum.inl (lk τ s i))
            * ((1 / 2 : ℂ) ^ n * (-1) ^ ncst τ) * (NT G j n v τ s : ℂ) := by
    intro τ
    rw [sum_kernel (F τ), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n 2]
    refine sum_congr rfl fun v _ => ?_
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    have h3 : ∀ f : Fin v ↪ Fin N, F τ (f ∘ s)
        = (∏ i, wt G j (lk τ (f ∘ s) i)) * kap (mu j a x) (fun i => Sum.inl (lk τ s i)) := by
      intro f
      simp only [hF]
      congr 1
      exact kap_imap h0 f (fun i => Sum.inl (lk τ s i))
    rw [sum_congr rfl fun f _ => h3 f, ← sum_mul, sum_wt G hN hj]
    ring
  rw [h1, sum_congr rfl fun τ _ => h2 τ, shapeSum, sum_comm]
  exact sum_congr rfl fun v _ => by rw [mul_sum]

end

end BoundedDegree.Local
