module

public import OneFactorizations.Cumulants.Cumulant
public import OneFactorizations.Common.Matchings
public import OneFactorizations.Sequential.Templates

@[expose] public section

/-!
# The Taylor coefficients of `log W_G` as a sum of cumulants over all maps
-/

namespace OneFactorizations.Cumulants

open Finset Equiv Filter SF OneFactorizations
open scoped Classical Topology

noncomputable section

/-! ## The logarithmic derivative -/

/-- If `a k` and `l k` are the derivatives at `0` of `W` and `log W`, then `l |S|` is the cumulant of
`S ↦ a |S|`. -/
lemma log_deriv_cum (P : Polynomial ℝ) (hP : P.eval 0 = 1) {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) :
    iteratedDeriv S.card (fun t => Real.log (P.eval t)) 0 =
      cum (α := α) (fun T => (T.card.factorial : ℝ) * P.coeff T.card) S := by
  set f : ℝ → ℝ := fun t => Real.log (P.eval t) with hf
  set W : ℝ → ℝ := fun t => P.eval t with hW
  set a : ℕ → ℝ := fun k => (k.factorial : ℝ) * P.coeff k with ha
  set l : ℕ → ℝ := fun k => iteratedDeriv k f 0 with hl
  have hcd : ∀ m : WithTop ℕ∞, m ≠ ⊤ → ContDiff ℝ m W := fun m _ => by
    simpa [hW] using P.contDiff_aeval (𝕜 := ℝ) m
  have hak : ∀ k, iteratedDeriv k W 0 = a k := by
    intro k
    have h : ∀ (k : ℕ) (Q : Polynomial ℝ), iteratedDeriv k (fun t => Q.eval t)
        = fun t => (Polynomial.derivative^[k] Q).eval t := by
      intro k
      induction k with
      | zero => intro Q; simp
      | succ k ih =>
        intro Q
        rw [iteratedDeriv_succ', Function.iterate_succ_apply]
        have : deriv (fun t => Q.eval t) = fun t => (Polynomial.derivative Q).eval t :=
          funext fun t => Q.deriv
        rw [this, ih]
    rw [hW, h]
    simp only
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
    simp [ha, Nat.descFactorial_self]
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < W t := by
    have : Tendsto W (𝓝 0) (𝓝 (W 0)) := P.continuous.tendsto 0
    have h0 : W 0 = 1 := hP
    rw [h0] at this
    exact this.eventually_const_lt one_pos
  have hrec : ∀ n, a (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * l (k + 1) * a (n - k) := by
    intro n
    have hev : deriv W =ᶠ[𝓝 0] deriv f * W := by
      filter_upwards [hpos] with t ht
      have h1 : deriv f t = deriv W t / W t :=
        deriv.log (P.differentiable.differentiableAt) ht.ne'
      rw [Pi.mul_apply, h1, div_mul_cancel₀ _ ht.ne']
    have hfd : ContDiffAt ℝ n (deriv f) 0 := by
      have hs : IsOpen {t | 0 < W t} := isOpen_lt continuous_const P.continuous
      have h0 : (0 : ℝ) ∈ {t | 0 < W t} := by simp [hW, hP]
      have h1 : ContDiffOn ℝ (n + 1 : ℕ) f {t | 0 < W t} :=
        ((hcd _ (by exact_mod_cast WithTop.coe_ne_top)).contDiffOn).log fun t ht => ne_of_gt ht
      have h2 : ContDiffOn ℝ n (deriv f) {t | 0 < W t} :=
        h1.deriv_of_isOpen hs (by exact_mod_cast le_rfl)
      exact h2.contDiffAt (hs.mem_nhds h0)
    have hg : ContDiffAt ℝ n W 0 := (hcd _ (by exact_mod_cast WithTop.coe_ne_top)).contDiffAt
    have h2 := (hev.iteratedDeriv n).eq_of_nhds
    rw [← iteratedDeriv_succ', hak, iteratedDeriv_mul hfd hg] at h2
    rw [h2]
    refine sum_congr rfl fun k _ => ?_
    rw [hak, ← iteratedDeriv_succ']
  set F : SF α := fun T => a T.card with hF
  set K : SF α := fun T => l T.card with hK
  have hF0 : F ∅ = 1 := by
    simp only [hF, ha, card_empty, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP
  obtain ⟨c, hc⟩ := hS
  refine cum_unique (f := F) (K := K) hF0 hc ?_
  refine SF.ext fun U => ?_
  rw [mul_comm, SF.mul_apply, D_apply]
  split_ifs with hcU
  swap
  · refine sum_eq_zero fun T hT => ?_
    rw [D_apply, if_neg (fun h => hcU (mem_powerset.1 hT h)), zero_mul]
  set V := U.erase c with hV
  have hcV : c ∉ V := notMem_erase _ _
  have hUV : U = insert c V := (insert_erase hcU).symm
  have hUc : U.card = V.card + 1 := by rw [hUV, card_insert_of_notMem hcV]
  rw [hUV, sum_powerset_insert hcV]
  have h1 : ∑ T ∈ V.powerset, D c K T * F (insert c V \ T) = 0 := by
    refine sum_eq_zero fun T hT => ?_
    rw [D_apply, if_neg (fun h => hcV (mem_powerset.1 hT h)), zero_mul]
  have h2 : ∑ T ∈ V.powerset, D c K (insert c T) * F (insert c V \ insert c T)
      = ∑ T ∈ V.powerset, l (T.card + 1) * a (V.card - T.card) := by
    refine sum_congr rfl fun T hT => ?_
    have hTV := mem_powerset.1 hT
    have hcT : c ∉ T := fun h => hcV (hTV h)
    have e : insert c V \ insert c T = V \ T := by
      rw [insert_sdiff_of_mem _ (mem_insert_self _ _), sdiff_insert_of_notMem hcV]
    rw [D_apply, if_pos (mem_insert_self _ _), e]
    simp only [hK, hF]
    rw [card_insert_of_notMem hcT, card_sdiff_of_subset hTV]
  rw [h1, h2, zero_add, sum_powerset_apply_card (fun t => l (t + 1) * a (V.card - t))]
  have e3 : F (insert c V) = a (V.card + 1) := by
    simp only [hF]; rw [card_insert_of_notMem hcV]
  rw [e3, hrec]
  refine sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul, mul_assoc]

/-! ## Matchings containing prescribed edges -/

variable {N : ℕ}

lemma matchings_eq_mOn : matchings N = Common.mOn (univ : Finset (Fin N)) := by
  ext σ
  simp only [matchings, mem_filter, mem_univ, true_and, Common.mem_mOn, iff_true, IsMatching]
  exact and_comm

lemma card_mOn_edges {ε : Type*} [DecidableEq ε] (x : ε × Fin 2 → Fin N) (S : Finset ε)
    (U : Finset (Fin N)) (hU : ∀ v : ε × Fin 2, v.1 ∈ S → x v ∈ U)
    (hinj : ∀ a b : ε × Fin 2, a.1 ∈ S → b.1 ∈ S → x a = x b → a = b) :
    ((Common.mOn U).filter fun σ => ∀ e ∈ S, σ (x (e, 0)) = x (e, 1)).card
      = (Common.mOn (U \ (S ×ˢ univ).image x)).card := by
  induction S using Finset.induction generalizing U with
  | empty => simp
  | insert c S hc ih =>
    set p := x (c, 0) with hp
    set q := x (c, 1) with hq
    have hpq : p ≠ q := fun h => by
      have := hinj (c, 0) (c, 1) (mem_insert_self _ _) (mem_insert_self _ _) h
      simp at this
    have hpU : p ∈ U := hU (c, 0) (mem_insert_self _ _)
    have hqU : q ∈ U := hU (c, 1) (mem_insert_self _ _)
    have hout : ∀ v : ε × Fin 2, v.1 ∈ S → x v ≠ p ∧ x v ≠ q := by
      intro v hv
      constructor <;> intro h
      all_goals
        have := hinj v _ (mem_insert_of_mem hv) (mem_insert_self c S) h
        rw [this] at hv
        exact hc hv
    have hsw : ∀ σ : Perm (Fin N), σ p = q → σ q = p → ∀ e ∈ S,
        (swap p q * σ) (x (e, 0)) = x (e, 1) ↔ σ (x (e, 0)) = x (e, 1) := by
      intro σ h1 h2 e he
      have a0 := hout (e, 0) he
      have a1 := hout (e, 1) he
      have n1 : σ (x (e, 0)) ≠ p := fun h => a0.2 (σ.injective (h.trans h2.symm))
      have n2 : σ (x (e, 0)) ≠ q := fun h => a0.1 (σ.injective (h.trans h1.symm))
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne n1 n2]
    have hstep : ((Common.mOn U).filter fun σ => ∀ e ∈ insert c S, σ (x (e, 0)) = x (e, 1)).card
        = ((Common.mOn (U \ {p, q})).filter fun σ => ∀ e ∈ S, σ (x (e, 0)) = x (e, 1)).card := by
      refine card_bij' (fun σ _ => swap p q * σ) (fun τ _ => swap p q * τ) (fun σ hσ => ?_)
        (fun τ hτ => ?_) (fun σ _ => swap_mul_self_mul p q σ) (fun τ _ => swap_mul_self_mul p q τ)
      · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
        have hpq' : σ p = q := h2 c (mem_insert_self _ _)
        have hqp : σ q = p := (Common.mOn_eq_iff h1).1 hpq'
        exact mem_filter.2 ⟨Common.swap_mul_mem h1 hpq hpU hpq',
          fun e he => (hsw σ hpq' hqp e he).2 (h2 e (mem_insert_of_mem he))⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hτ
        have m1 := Common.swap_mul_mem' hpq hpU hqU h1
        have hpq' : (swap p q * τ) p = q := m1.2
        have hqp : (swap p q * τ) q = p := (Common.mOn_eq_iff m1.1).1 hpq'
        refine mem_filter.2 ⟨m1.1, fun e he => ?_⟩
        rcases mem_insert.1 he with rfl | he
        · exact hpq'
        · rw [← hsw _ hpq' hqp e he, swap_mul_self_mul]
          exact h2 e he
    have hU' : ∀ v : ε × Fin 2, v.1 ∈ S → x v ∈ U \ {p, q} := by
      intro v hv
      rw [Finset.mem_sdiff, mem_insert, mem_singleton, not_or]
      exact ⟨hU v (mem_insert_of_mem hv), hout v hv⟩
    rw [hstep, ih _ hU' fun a b ha hb => hinj a b (mem_insert_of_mem ha) (mem_insert_of_mem hb)]
    congr 2
    ext w
    simp only [Finset.mem_sdiff, mem_insert, mem_singleton, mem_image, mem_product, mem_univ,
      and_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      rintro ⟨⟨e, k⟩, he | he, rfl⟩
      · simp only at he
        subst he
        apply h2
        fin_cases k
        exacts [Or.inl rfl, Or.inr rfl]
      · exact h3 ⟨(e, k), he, rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · rintro (rfl | rfl)
        · exact h2 ⟨(c, 0), Or.inl rfl, rfl⟩
        · exact h2 ⟨(c, 1), Or.inl rfl, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact h2 ⟨v, Or.inr hv, rfl⟩

lemma dfact_split {n : ℕ} : ∀ k ≤ n,
    (2 * n - 1).doubleFactorial
      = (∏ a ∈ range k, (2 * n - 1 - 2 * a)) * (2 * n - 2 * k - 1).doubleFactorial := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [ih (by omega), prod_range_succ, mul_assoc]
    congr 1
    rcases Nat.lt_or_ge (k + 1) n with h | h
    · obtain ⟨m, hm⟩ : ∃ m, 2 * n - 2 * k - 1 = m + 2 := ⟨2 * n - 2 * k - 3, by omega⟩
      rw [hm, Nat.doubleFactorial_add_two,
        show 2 * n - 1 - 2 * k = m + 2 by omega, show 2 * n - 2 * (k + 1) - 1 = m by omega]
    · rw [show 2 * n - 2 * k - 1 = 1 by omega, show 2 * n - 2 * (k + 1) - 1 = 0 by omega,
        show 2 * n - 1 - 2 * k = 1 by omega]
      rfl

/-! ## Ordered choices -/

/-- Sum over injective maps into `H` versus sum over subsets of `H`. -/
lemma sum_emb_prod {ε α : Type*} [Fintype ε] [DecidableEq ε] [Fintype α] [DecidableEq α]
    (H : Finset α) (y : α → ℝ) :
    ∑ f ∈ univ.filter (fun f : ε ↪ α => ∀ e, f e ∈ H), ∏ e, y (f e)
      = (Fintype.card ε).factorial * ∑ s ∈ H.powersetCard (Fintype.card ε), ∏ v ∈ s, y v := by
  rw [mul_sum]
  have hmaps : ∀ f ∈ univ.filter (fun f : ε ↪ α => ∀ e, f e ∈ H),
      univ.image f ∈ H.powersetCard (Fintype.card ε) := by
    intro f hf
    rw [mem_powersetCard, card_image_of_injective _ f.injective, card_univ]
    refine ⟨fun v hv => ?_, rfl⟩
    obtain ⟨e, -, rfl⟩ := mem_image.1 hv
    exact (mem_filter.1 hf).2 e
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hsH, hsc⟩ := mem_powersetCard.1 hs
  have h1 : ∀ f ∈ (univ.filter fun f : ε ↪ α => ∀ e, f e ∈ H).filter (fun f : ε ↪ α => univ.image f = s),
      ∏ e, y (f e) = ∏ v ∈ s, y v := by
    intro f hf
    rw [← (mem_filter.1 hf).2, prod_image fun a _ b _ h => f.injective h]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  congr 2
  have hmem : ∀ f ∈ (univ.filter fun f : ε ↪ α => ∀ e, f e ∈ H).filter (fun f : ε ↪ α => univ.image f = s),
      ∀ e, f e ∈ s := by
    intro f hf e
    rw [← (mem_filter.1 hf).2]
    exact mem_image_of_mem _ (mem_univ _)
  have e1 : ((univ.filter fun f : ε ↪ α => ∀ e, f e ∈ H).filter (fun f : ε ↪ α => univ.image f = s)).card
      = (univ : Finset (ε ≃ s)).card := by
    have hb : ∀ g : ε ≃ s, univ.image (fun e => (g e : α)) = s := by
      intro g
      ext v
      rw [mem_image]
      constructor
      · rintro ⟨e, -, rfl⟩; exact (g e).2
      · intro hv
        exact ⟨g.symm ⟨v, hv⟩, mem_univ _, by simp⟩
    symm
    refine card_bij (fun g _ => g.toEmbedding.trans (Function.Embedding.subtype _))
      (fun g _ => ?_) (fun g _ g' _ h => ?_) (fun f hf => ?_)
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun e => hsH (g e).2⟩, hb g⟩
    · refine Equiv.ext fun e => Subtype.ext ?_
      exact DFunLike.congr_fun h e
    · have hinj : Function.Injective fun e => (⟨f e, hmem f hf e⟩ : s) :=
        fun a b h => f.injective (Subtype.ext_iff.1 h)
      have hcard : Fintype.card ε = Fintype.card s := by rw [Fintype.card_coe, hsc]
      refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩),
        mem_univ _, ?_⟩
      exact Function.Embedding.ext fun e => rfl
  rw [e1, card_univ, Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hsc]))]

/-! ## The maps attached to a set of edges -/

variable {i : ℕ}

/-- Maps which are frozen outside `S`. -/
def dom (z : Fin N) (S : Finset (Fin i)) : Finset (Fin i × Fin 2 → Fin N) :=
  univ.filter fun x => ∀ v : Fin i × Fin 2, v.1 ∉ S → x v = z

lemma mem_dom {z : Fin N} {S : Finset (Fin i)} {x} :
    x ∈ dom z S ↔ ∀ v : Fin i × Fin 2, v.1 ∉ S → x v = z := by
  simp [dom]

/-- `x` is injective on the endpoints of the edges of `S`. -/
def InjS {β : Type*} (x : Fin i × Fin 2 → β) (S : Finset (Fin i)) : Prop :=
  ∀ a b : Fin i × Fin 2, a.1 ∈ S → b.1 ∈ S → x a = x b → a = b

/-- Sum over the frozen injective maps compatible with a matching. -/
lemma sum_compatible {y : Fin N → Fin N → ℝ} (hy : ∀ u v, y u v = y v u) (z : Fin N)
    (S : Finset (Fin i)) {σ : Perm (Fin N)} (hσ : σ ∈ matchings N) :
    ∑ x ∈ (dom z S).filter (fun x => InjS x S ∧ ∀ e ∈ S, σ (x (e, 0)) = x (e, 1)),
        ∏ e ∈ S, y (x (e, 0)) (x (e, 1))
      = 2 ^ S.card * (S.card.factorial *
          ∑ s ∈ (univ.filter fun v => v < σ v).powersetCard S.card, ∏ v ∈ s, y v (σ v)) := by
  obtain ⟨hfix, hinv⟩ : (∀ v, σ v ≠ v) ∧ ∀ v, σ (σ v) = v := (mem_filter.1 hσ).2
  set H := univ.filter fun v => v < σ v with hH
  have hmemH : ∀ v, v ∈ H ↔ v < σ v := fun v => by simp [hH]
  have key := sum_emb_prod (ε := S) H (fun v => y v (σ v))
  rw [Fintype.card_coe] at key
  rw [← key]
  have e2 : (2 : ℝ) ^ S.card = ((univ : Finset (S → Fin 2)).card : ℝ) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    push_cast; rfl
  rw [e2, ← nsmul_eq_mul, ← sum_const, ← sum_product']
  set pt : Fin 2 → Fin N → Fin N := fun k v => if k = 0 then v else σ v with hpt
  have hpt2 : ∀ k v, σ (pt k v) = pt (k + 1) v := by
    intro k v
    fin_cases k <;> simp [hpt, hinv]
  have hmin : ∀ (k : Fin 2) v, v < σ v → min (pt k v) (σ (pt k v)) = v := by
    intro k v hv
    fin_cases k
    · simp [hpt, hv.le]
    · simp [hpt, hinv, hv.le]
  symm
  refine sum_bij' (fun p _ => fun v => if h : v.1 ∈ S then
        pt (p.1 ⟨v.1, h⟩ + v.2) (p.2 ⟨v.1, h⟩) else z)
    (fun x hx => (fun e => if x (e.1, 0) < x (e.1, 1) then 0 else 1,
      (⟨fun e => min (x (e.1, 0)) (x (e.1, 1)), fun a b hab => by
        have h := (mem_filter.1 hx).2
        have h1 : ∀ e : S, ∃ k : Fin 2, x (e.1, k) = min (x (e.1, 0)) (x (e.1, 1)) := by
          intro e
          rcases min_choice (x (e.1, 0)) (x (e.1, 1)) with h | h
          exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩]
        obtain ⟨k, hk⟩ := h1 a
        obtain ⟨k', hk'⟩ := h1 b
        have := h.1 (a.1, k) (b.1, k') a.2 b.2 (by rw [hk, hk']; exact hab)
        exact Subtype.ext (congrArg Prod.fst this)⟩ : S ↪ Fin N))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, f⟩ hp
    have hf : ∀ e, f e < σ (f e) := fun e =>
      (hmemH _).1 ((mem_filter.1 (mem_product.1 hp).2).2 e)
    refine mem_filter.2 ⟨mem_dom.2 fun v hv => dif_neg hv, ?_, ?_⟩
    · rintro ⟨a, k⟩ ⟨a', k'⟩ ha ha' h
      have h1 := congrArg (fun w => min w (σ w)) h
      simp only at h1
      rw [dif_pos ha, dif_pos ha', hmin _ _ (hf _), hmin _ _ (hf _)] at h1
      change dite (a ∈ S) _ _ = dite (a' ∈ S) _ _ at h
      rw [dif_pos ha, dif_pos ha'] at h
      have h2 := Subtype.ext_iff.1 (f.injective h1)
      simp only at h2
      subst h2
      have h3 : b ⟨a, ha⟩ + k = b ⟨a, ha⟩ + k' := by
        by_contra hne
        have h4 := (hf ⟨a, ha⟩).ne
        have key : ∀ m m' : Fin 2, pt m (f ⟨a, ha⟩) = pt m' (f ⟨a, ha⟩) → m = m' := by
          intro m m' hmm
          fin_cases m <;> fin_cases m'
          · rfl
          · exact absurd (show f ⟨a, ha⟩ = σ (f ⟨a, ha⟩) by simpa [hpt] using hmm) h4
          · exact absurd (show σ (f ⟨a, ha⟩) = f ⟨a, ha⟩ by simpa [hpt] using hmm).symm h4
          · rfl
        exact hne (key _ _ h)
      rw [add_left_cancel h3]
    · intro e he
      simp only [dif_pos he]
      rw [hpt2, add_zero]
  · intro x hx
    obtain ⟨-, -, h2⟩ := mem_filter.1 hx
    refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, fun e => (hmemH _).2 ?_⟩⟩
    show min (x (e.1, 0)) (x (e.1, 1)) < σ (min (x (e.1, 0)) (x (e.1, 1)))
    have h3 : x (e.1, 1) = σ (x (e.1, 0)) := (h2 e.1 e.2).symm
    rcases lt_or_gt_of_ne (hfix (x (e.1, 0))).symm with h | h
    · rw [h3, min_eq_left h.le]; exact h
    · rw [h3, min_eq_right h.le, hinv]; exact h
  · rintro ⟨b, f⟩ hp
    have hf : ∀ e, f e < σ (f e) := fun e =>
      (hmemH _).1 ((mem_filter.1 (mem_product.1 hp).2).2 e)
    refine Prod.ext (funext fun e => ?_) (Function.Embedding.ext fun e => ?_)
    · simp only [dif_pos e.2, Subtype.coe_eta, add_zero]
      have h := hf e
      generalize b e = m
      fin_cases m
      · simp [hpt, h]
      · simp [hpt, hinv, not_lt.2 h.le]
    · show min _ _ = f e
      simp only [dif_pos e.2, Subtype.coe_eta, add_zero]
      have h := hf e
      generalize b e = m
      fin_cases m
      · simp [hpt, h.le]
      · simp [hpt, hinv, h.le]
  · intro x hx
    obtain ⟨h1, -, h2⟩ := mem_filter.1 hx
    funext v
    obtain ⟨e, k⟩ := v
    by_cases he : e ∈ S
    swap
    · simp only [dif_neg he]
      exact (mem_dom.1 h1 (e, k) he).symm
    simp only [dif_pos he]
    have h3 : x (e, 1) = σ (x (e, 0)) := (h2 e he).symm
    show pt ((if x (e, 0) < x (e, 1) then 0 else 1) + k) (min (x (e, 0)) (x (e, 1))) = x (e, k)
    rcases lt_or_gt_of_ne (hfix (x (e, 0))).symm with h | h
    · rw [if_pos (by rw [h3]; exact h), h3, min_eq_left h.le, zero_add]
      fin_cases k <;> simp [hpt, h3]
    · rw [if_neg (by rw [h3]; exact not_lt.2 h.le), h3, min_eq_right h.le]
      fin_cases k <;> simp [hpt, h3, hinv]
  · rintro ⟨b, f⟩ hp
    rw [← prod_coe_sort S]
    refine prod_congr rfl fun e _ => ?_
    simp only [dif_pos e.2, Subtype.coe_eta, add_zero]
    generalize b e = m
    fin_cases m
    · simp [hpt]
    · simp [hpt, hinv, hy (f e)]

/-! ## The moments -/

/-- `β_k = 2^{-k} ∏_{a<k} (N-1-2a)^{-1}`. -/
def beta (N k : ℕ) : ℝ := (2 ^ k * ∏ a ∈ range k, ((N : ℝ) - 1 - 2 * a))⁻¹

/-- The indicator of injectivity. -/
def rho {β : Type*} (x : Fin i × Fin 2 → β) : Finset (Fin i) → ℝ := fun S => if InjS x S then 1 else 0

def Mx {β : Type*} (N : ℕ) (x : Fin i × Fin 2 → β) : SF (Fin i) := fun S => beta N S.card * rho x S

lemma Mx_empty {β : Type*} (x : Fin i × Fin 2 → β) : Mx N x ∅ = 1 := by
  have : InjS x ∅ := fun a b ha => absurd ha (notMem_empty _)
  simp [Mx, beta, rho, this]

/-- `|S|! [t^{|S|}] W_G` as a sum over all maps. -/
lemma moment_eq {n : ℕ} (G : SimpleGraph (Fin (2 * n))) (p : ℝ) (z : Fin (2 * n))
    (S : Finset (Fin i)) (hS : S.card ≤ n) :
    (S.card.factorial : ℝ) * (Wpoly G p).coeff S.card
      = ∑ x ∈ dom z S, (∏ e ∈ S, Ymat G p (x (e, 0)) (x (e, 1))) * Mx (2 * n) x S := by
  set k := S.card with hk
  set y := Ymat G p with hy
  have hysym : ∀ u v, y u v = y v u := by
    intro u v
    simp only [hy, Ymat, eq_comm (a := u), G.adj_comm u v]
  have hcoeff : (Wpoly G p).coeff k = ((matchings (2 * n)).card : ℝ)⁻¹ *
      ∑ σ ∈ matchings (2 * n), ∑ s ∈ (univ.filter fun v => v < σ v).powersetCard k,
        ∏ v ∈ s, y v (σ v) := by
    unfold Wpoly
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [prod_one_add, Polynomial.finsetSum_coeff]
    have h : ∀ s : Finset (Fin (2 * n)),
        (∏ v ∈ s, Polynomial.C (Ymat G p v (σ v)) * Polynomial.X).coeff k
          = if s.card = k then ∏ v ∈ s, y v (σ v) else 0 := by
      intro s
      rw [prod_mul_distrib, ← map_prod, prod_const, Polynomial.coeff_C_mul_X_pow]
      simp only [eq_comm (a := k), hy]
    simp only [h]
    rw [← sum_filter, powersetCard_eq_filter]
  set P := (dom z S).filter (fun x => InjS x S) with hP
  set c : ℝ := 2 ^ k * k.factorial with hc
  have hc0 : c ≠ 0 := by positivity
  have h1 : ∀ σ ∈ matchings (2 * n),
      c * ∑ s ∈ (univ.filter fun v => v < σ v).powersetCard k, ∏ v ∈ s, y v (σ v)
        = ∑ x ∈ P, if (∀ e ∈ S, σ (x (e, 0)) = x (e, 1)) then ∏ e ∈ S, y (x (e, 0)) (x (e, 1))
            else 0 := by
    intro σ hσ
    rw [← sum_filter, hP, filter_filter, hc, mul_assoc]
    exact (sum_compatible hysym z S hσ).symm
  have h2 : ∀ x ∈ P, ((matchings (2 * n)).filter fun σ => ∀ e ∈ S, σ (x (e, 0)) = x (e, 1)).card
      = (2 * n - 2 * k - 1).doubleFactorial := by
    intro x hx
    have hinj : InjS x S := (mem_filter.1 hx).2
    have himg : ((S ×ˢ (univ : Finset (Fin 2))).image x).card = 2 * k := by
      rw [card_image_of_injOn, card_product, card_univ, Fintype.card_fin, ← hk, mul_comm]
      intro a ha b hb h
      exact hinj a b (mem_product.1 ha).1 (mem_product.1 hb).1 h
    rw [matchings_eq_mOn]
    refine Eq.trans (by convert card_mOn_edges x S univ (fun _ _ => mem_univ _) hinj) ?_
    rw [Common.card_mOn,
      card_sdiff_of_subset (subset_univ _), himg, card_univ, Fintype.card_fin,
      if_pos (by rw [Nat.even_iff]; omega)]
  have hM : (matchings (2 * n)).card = (2 * n - 1).doubleFactorial := by
    rw [matchings_eq_mOn, Common.card_mOn, card_univ, Fintype.card_fin,
      if_pos (even_two_mul n)]
  have hsplit : ((2 * n - 1).doubleFactorial : ℝ)
      = (∏ a ∈ range k, (((2 * n : ℕ) : ℝ) - 1 - 2 * a)) * (2 * n - 2 * k - 1).doubleFactorial := by
    rw [dfact_split (n := n) k hS, Nat.cast_mul, Nat.cast_prod]
    congr 1
    refine prod_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hD0 : ((2 * n - 2 * k - 1).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hprod0 : (∏ a ∈ range k, (((2 * n : ℕ) : ℝ) - 1 - 2 * a)) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun a ha => ?_
    rw [mem_range] at ha
    have : ((2 * a + 2 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * a + 2 ≤ 2 * n)
    push_cast at this ⊢
    intro h
    linarith
  have h3 : c * ∑ σ ∈ matchings (2 * n), ∑ s ∈ (univ.filter fun v => v < σ v).powersetCard k,
        ∏ v ∈ s, y v (σ v)
      = (2 * n - 2 * k - 1).doubleFactorial * ∑ x ∈ P, ∏ e ∈ S, y (x (e, 0)) (x (e, 1)) := by
    rw [mul_sum, sum_congr rfl h1, sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter, sum_const, h2 x hx, nsmul_eq_mul]
  have h4 : ∑ x ∈ dom z S, (∏ e ∈ S, y (x (e, 0)) (x (e, 1))) * Mx (2 * n) x S
      = beta (2 * n) k * ∑ x ∈ P, ∏ e ∈ S, y (x (e, 0)) (x (e, 1)) := by
    rw [hP, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Mx, rho, ← hk]
    split_ifs <;> ring
  rw [h4, hcoeff, hM, hsplit]
  have h5 : ∑ σ ∈ matchings (2 * n), ∑ s ∈ (univ.filter fun v => v < σ v).powersetCard k,
        ∏ v ∈ s, y v (σ v)
      = (2 * n - 2 * k - 1).doubleFactorial * (∑ x ∈ P, ∏ e ∈ S, y (x (e, 0)) (x (e, 1))) / c := by
    rw [eq_div_iff hc0, mul_comm]; exact h3
  rw [h5]
  unfold beta
  rw [hc]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-! ## The cumulant of the moments -/

lemma cum_local {α : Type*} [DecidableEq α] {f f' : SF α} (h : f ∅ = 1) (h' : f' ∅ = 1)
    {S : Finset α} (hS : S.Nonempty) (hf : ∀ T ⊆ S, f T = f' T) : cum f S = cum f' S := by
  obtain ⟨c, hc⟩ := hS
  rw [cum_eq h hc, cum_eq h' hc, om_congr hf]

/-- The Taylor coefficient of `log W_G` as a sum over all maps. -/
theorem taylor_eq {n : ℕ} (G : SimpleGraph (Fin (2 * n))) (p : ℝ) (z : Fin (2 * n))
    (hi : 1 ≤ i) (hin : i ≤ n) :
    iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G p).eval t)) 0
      = ∑ x : Fin i × Fin 2 → Fin (2 * n),
          (∏ e, Ymat G p (x (e, 0)) (x (e, 1))) * cum (Mx (2 * n) x) univ := by
  set y := Ymat G p with hy
  set A : SF (Fin i) := fun S => (S.card.factorial : ℝ) * (Wpoly G p).coeff S.card with hA
  have hle : ∀ S : Finset (Fin i), S.card ≤ n := fun S =>
    ((card_le_univ S).trans_eq (Fintype.card_fin i)).trans hin
  have hA0 : A ∅ = 1 := by
    have h := moment_eq (i := i) G p z ∅ (Nat.zero_le _)
    have hd : dom z (∅ : Finset (Fin i)) = {fun _ => z} := by
      ext x
      rw [mem_dom, mem_singleton]
      constructor
      · intro h; funext v; exact h v (notMem_empty _)
      · rintro rfl v _; rfl
    rw [hd, sum_singleton, prod_empty, one_mul, Mx_empty] at h
    exact h
  have hP : (Wpoly G p).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simpa [hA] using hA0
  have huniv : (univ : Finset (Fin i)).Nonempty := ⟨⟨0, hi⟩, mem_univ _⟩
  have h1 := log_deriv_cum (Wpoly G p) hP huniv
  rw [card_univ, Fintype.card_fin] at h1
  rw [h1]
  set Ws : Finset (Fin i) → (Fin i × Fin 2 → Fin (2 * n)) → ℝ :=
    fun S x => ∏ e ∈ S, y (x (e, 0)) (x (e, 1)) with hWs
  set K : SF (Fin i) := fun S => ∑ x ∈ dom z S, Ws S x * cum (Mx (2 * n) x) S with hK
  obtain ⟨c, hc⟩ := huniv
  have h2 : A * D c K = D c A := by
    refine SF.ext fun S => ?_
    rw [mul_comm, SF.mul_apply, D_apply]
    split_ifs with hcS
    swap
    · refine sum_eq_zero fun T hT => ?_
      rw [D_apply, if_neg (fun h => hcS (mem_powerset.1 hT h)), zero_mul]
    have hterm : ∀ T ∈ S.powerset, D c K T * A (S \ T)
        = ∑ w ∈ dom z S, Ws S w * (D c (cum (Mx (2 * n) w)) T * Mx (2 * n) w (S \ T)) := by
      intro T hT
      have hTS := mem_powerset.1 hT
      by_cases hcT : c ∈ T
      swap
      · simp [D_apply, hcT]
      have hAm : A (S \ T) = ∑ x ∈ dom z (S \ T), Ws (S \ T) x * Mx (2 * n) x (S \ T) :=
        moment_eq G p z (S \ T) (hle _)
      simp only [D_apply, if_pos hcT]
      rw [hAm]
      simp only [hK]
      rw [sum_mul_sum, ← sum_product']
      have hmemdiff : ∀ e, e ∈ S \ T → e ∉ T := fun e h => (Finset.mem_sdiff.1 h).2
      refine sum_bij' (fun q _ => fun v => if v.1 ∈ T then q.1 v else q.2 v)
        (fun w _ => (fun v => if v.1 ∈ T then w v else z, fun v => if v.1 ∈ S \ T then w v else z))
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rw [mem_product, mem_dom, mem_dom] at hq
        refine mem_dom.2 fun v hv => ?_
        have h1 : v.1 ∉ T := fun h => hv (hTS h)
        simp only [if_neg h1]
        exact hq.2 v fun h => hv (Finset.mem_sdiff.1 h).1
      · intro w _
        rw [mem_product, mem_dom, mem_dom]
        exact ⟨fun v hv => if_neg hv, fun v hv => if_neg hv⟩
      · intro q hq
        rw [mem_product, mem_dom, mem_dom] at hq
        refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
        · dsimp only
          by_cases h : v.1 ∈ T
          · simp only [if_pos h]
          · simp only [if_neg h]; exact (hq.1 v h).symm
        · dsimp only
          by_cases h : v.1 ∈ S \ T
          · simp only [if_pos h, if_neg (hmemdiff _ h)]
          · simp only [if_neg h]; exact (hq.2 v h).symm
      · intro w hw
        funext v
        by_cases h : v.1 ∈ T
        · simp only [if_pos h]
        by_cases h' : v.1 ∈ S \ T
        · simp only [if_neg h, if_pos h']
        simp only [if_neg h, if_neg h']
        exact (mem_dom.1 hw v fun hS => h' (Finset.mem_sdiff.2 ⟨hS, h⟩)).symm
      · rintro ⟨a, b⟩ _
        simp only
        set w : Fin i × Fin 2 → Fin (2 * n) := fun v => if v.1 ∈ T then a v else b v with hw
        have wa : ∀ v : Fin i × Fin 2, v.1 ∈ T → w v = a v := fun v h => if_pos h
        have wb : ∀ v : Fin i × Fin 2, v.1 ∈ S \ T → w v = b v := fun v h => if_neg (hmemdiff _ h)
        have hW : Ws S w = Ws T a * Ws (S \ T) b := by
          simp only [hWs]
          rw [← prod_sdiff hTS, mul_comm]
          congr 1
          · refine prod_congr rfl fun e he => ?_
            rw [wa (e, 0) he, wa (e, 1) he]
          · refine prod_congr rfl fun e he => ?_
            rw [wb (e, 0) he, wb (e, 1) he]
        have hI : ∀ (x x' : Fin i × Fin 2 → Fin (2 * n)) (U : Finset (Fin i)),
            (∀ v : Fin i × Fin 2, v.1 ∈ U → x v = x' v) → Mx (2 * n) x U = Mx (2 * n) x' U := by
          intro x x' U h
          have : InjS x U ↔ InjS x' U := by
            constructor <;> intro hx p q hp hq hpq
            · exact hx p q hp hq (by rw [h p hp, h q hq]; exact hpq)
            · exact hx p q hp hq (by rw [← h p hp, ← h q hq]; exact hpq)
          simp only [Mx, rho, this]
        have hC : cum (Mx (2 * n) w) T = cum (Mx (2 * n) a) T := by
          refine cum_local (Mx_empty _) (Mx_empty _) ⟨c, hcT⟩ fun U hU => ?_
          exact hI _ _ _ fun v hv => wa v (hU hv)
        rw [hW, hC, hI w b (S \ T) wb]
        ring
    rw [sum_congr rfl hterm, sum_comm]
    have hAS : A S = ∑ w ∈ dom z S, Ws S w * Mx (2 * n) w S := moment_eq G p z S (hle _)
    rw [hAS]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum]
    congr 1
    have h := congrFun (mul_D_cum (Mx_empty (N := 2 * n) w) c) S
    rw [mul_comm, D_apply, if_pos hcS] at h
    exact h
  have h3 := cum_unique (f := A) (K := K) hA0 hc h2
  have hd : dom z (univ : Finset (Fin i)) = univ := by
    ext x
    simp [mem_dom]
  rw [← h3]
  simp only [hK, hd, hWs]

end

end OneFactorizations.Cumulants
