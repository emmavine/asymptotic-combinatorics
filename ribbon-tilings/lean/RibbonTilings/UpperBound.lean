module

public import RibbonTilings.Upper

/-!
# The upper bound: assembly

* `log_tilingCount_le` : `log (number of tilings) ≤ (|R| / n) * U n` for every finite region.
* `tau_le` : `τ_n ≤ U n / log 2`.
-/

@[expose] public section

open scoped Real Topology
open Finset

namespace RibbonTilings

/-! ## Products of operator bounds along a chain -/

section Chain

variable (V : ℕ → Type) [∀ k, Fintype (V k)] (M : ∀ k, V k → V (k + 1) → ℝ)

/-- Number of paths of length `k` ending at a given state. -/
def paths : ∀ k, V k → ℝ
  | 0, _ => 1
  | k + 1, b => ∑ a, M k a b * paths k a

lemma paths_nonneg (hM : ∀ k a b, 0 ≤ M k a b) : ∀ k b, 0 ≤ paths V M k b
  | 0, _ => zero_le_one
  | k + 1, _ => sum_nonneg fun a _ => mul_nonneg (hM k a _) (paths_nonneg hM k a)

lemma paths_norm (c : ℕ → ℝ) (hc : ∀ k, OpBound (M k) (c k)) (h0 : Fintype.card (V 0) = 1) :
    ∀ k, ∑ b, paths V M k b ^ 2 ≤ (∏ i ∈ range k, c i) ^ 2 := by
  intro k
  induction k with
  | zero => simp [paths, h0]
  | succ k ih =>
    have h := (hc k).transpose.2 (paths V M k)
    refine h.trans ?_
    rw [prod_range_succ, mul_pow, mul_comm ((∏ x ∈ range k, c x) ^ 2)]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)

/-- A finite family injectively encoded by its trajectories is at most the number of paths. -/
lemma card_le_paths {Ω : Type*} (X : Finset Ω) (w : ∀ k, Ω → V k) (hM : ∀ k a b, 0 ≤ M k a b)
    (step : ∀ k, ∀ t ∈ X, 1 ≤ M k (w k t) (w (k + 1) t)) [∀ k, DecidableEq (V k)] (k : ℕ)
    (b : V k) :
    (((X.filter fun t => w k t = b).image fun t (j : Fin (k + 1)) => w j t).card : ℝ)
      ≤ paths V M k b := by
  classical
  induction k with
  | zero =>
    have : ((X.filter fun t => w 0 t = b).image fun t (j : Fin 1) => w j t).card ≤ 1 := by
      refine card_le_one.2 fun x hx y hy => ?_
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      obtain ⟨t', ht', rfl⟩ := mem_image.1 hy
      funext j
      obtain ⟨j, hj⟩ := j
      have : j = 0 := by omega
      subst this
      exact (mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm
    simpa [paths] using this
  | succ k ih =>
    set Φ : (m : ℕ) → Ω → (∀ j : Fin (m + 1), V j) := fun m t j => w j t with hΦ
    set Y := (X.filter fun t => w (k + 1) t = b).image (Φ (k + 1)) with hY
    set Z : V k → Finset (∀ j : Fin (k + 1), V j) := fun a =>
      (X.filter fun t => w k t = a).image (Φ k) with hZ
    set G := univ.filter fun a => 1 ≤ M k a b with hG
    -- forgetting the last state is injective on `Y`
    set res : (∀ j : Fin (k + 1 + 1), V j) → (∀ j : Fin (k + 1), V j) := fun g j => g j.castSucc
      with hres
    have inj : Set.InjOn res Y := by
      intro x hx y hy h
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      obtain ⟨t', ht', rfl⟩ := mem_image.1 hy
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact (mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm
      · exact congrFun h j
    have sub : Y.image res ⊆ G.biUnion Z := by
      intro g hg
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hg
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
      obtain ⟨htX, htb⟩ := mem_filter.1 ht
      refine mem_biUnion.2 ⟨w k t, mem_filter.2 ⟨mem_univ _, htb ▸ step k t htX⟩,
        mem_image.2 ⟨t, mem_filter.2 ⟨htX, rfl⟩, rfl⟩⟩
    have card : Y.card ≤ ∑ a ∈ G, (Z a).card := by
      rw [← card_image_of_injOn inj]
      exact (card_le_card sub).trans card_biUnion_le
    calc (Y.card : ℝ) ≤ ∑ a ∈ G, ((Z a).card : ℝ) := by exact_mod_cast card
      _ ≤ ∑ a ∈ G, M k a b * paths V M k a := by
          refine sum_le_sum fun a ha => ?_
          refine (ih a).trans (le_mul_of_one_le_left (paths_nonneg V M hM k a) ?_)
          exact (mem_filter.1 ha).2
      _ ≤ ∑ a, M k a b * paths V M k a :=
          sum_le_univ_sum_of_nonneg fun a => mul_nonneg (hM _ _ _) (paths_nonneg V M hM k a)

end Chain

/-! ## Words of a region -/

variable {n : ℕ} {R : Finset Cell}

/-- Number of cells of level `ℓ` at position `i` of their ribbon. -/
def cnt (hn : 0 < n) (T : Finset (Finset Cell)) (ℓ : ℤ) (i : ℕ) : ℕ :=
  ((lev R ℓ).attach.filter fun x => (word (R := R) hn T ℓ x).val = i).card

lemma card_image_val {ℓ : ℤ} (p : {x // x ∈ lev R ℓ} → Prop) [DecidablePred p] :
    (((lev R ℓ).attach.filter p).image Subtype.val).card = ((lev R ℓ).attach.filter p).card :=
  card_image_of_injective _ Subtype.val_injective

lemma cnt_step (hn : 0 < n) {T : Finset (Finset Cell)} (hT : IsTiling n R T) (ℓ : ℤ) {i : ℕ}
    (hi : i + 1 < n) : cnt (R := R) hn T ℓ i = cnt (R := R) hn T (ℓ + 1) (i + 1) := by
  obtain ⟨f, ⟨hf, -, fw⟩, -⟩ := exists_follows hn hT ℓ
  unfold cnt
  rw [← card_image_val, ← card_image_val]
  refine card_nbij f (fun a ha => ?_) (hf.injOn.mono fun a ha => ?_) (fun b hb => ?_)
  · rw [mem_coe, mem_image] at ha ⊢
    obtain ⟨⟨x, hx⟩, h, rfl⟩ := ha
    have h' := (mem_filter.1 h).2
    have hs : x ∈ surv (word (R := R) hn T ℓ) := (mem_surv _ _).2 ⟨hx, by omega⟩
    have hb := (mem_cont _ _).1 (hf.mapsTo hs)
    obtain ⟨hbl, -⟩ := hb
    refine ⟨⟨f x, hbl⟩, mem_filter.2 ⟨mem_attach _ _, ?_⟩, rfl⟩
    rw [fw x hx hbl hs, h']
  · rw [mem_coe, mem_image] at ha
    obtain ⟨⟨x, hx⟩, h, rfl⟩ := ha
    have h' := (mem_filter.1 h).2
    change x ∈ surv _
    exact (mem_surv _ _).2 ⟨hx, by omega⟩
  · rw [mem_coe, mem_image] at hb
    obtain ⟨⟨y, hy⟩, h, rfl⟩ := hb
    have h' := (mem_filter.1 h).2
    have hc : y ∈ cont (word (R := R) hn T (ℓ + 1)) := (mem_cont _ _).2 ⟨hy, by omega⟩
    obtain ⟨a, ha, e⟩ := hf.surjOn hc
    subst e
    have ha' : a ∈ surv (word (R := R) hn T ℓ) := ha
    obtain ⟨hal, -⟩ := (mem_surv _ _).1 ha'
    refine ⟨a, ?_, rfl⟩
    rw [mem_coe, mem_image]
    refine ⟨⟨a, hal⟩, mem_filter.2 ⟨mem_attach _ _, ?_⟩, rfl⟩
    have := fw a hal hy ha'
    omega

lemma card_lev_eq_sum (hn : 0 < n) (T : Finset (Finset Cell)) (ℓ : ℤ) :
    (lev R ℓ).card = ∑ i ∈ range n, cnt (R := R) hn T ℓ i := by
  have := card_eq_sum_card_fiberwise (s := (lev R ℓ).attach) (t := range n)
    (f := fun x => (word (R := R) hn T ℓ x).val) (fun x _ => mem_range.2 (Fin.isLt _))
  rwa [card_attach] at this

lemma cnt_shift (hn : 0 < n) {T : Finset (Finset Cell)} (hT : IsTiling n R T) (ℓ : ℤ) (i : ℕ)
    (hi : i < n) : cnt (R := R) hn T ℓ i = cnt (R := R) hn T (ℓ - i) 0 := by
  induction i generalizing ℓ with
  | zero => simp
  | succ i ih =>
    have h := cnt_step hn hT (ℓ - 1) hi
    rw [sub_add_cancel] at h
    rw [← h, ih (ℓ - 1) (by omega)]
    congr 1
    push_cast; ring

/-- The number of cells at each position of each level does not depend on the tiling. -/
lemma cnt_eq (hn : 0 < n) {T T' : Finset (Finset Cell)} (hT : IsTiling n R T)
    (hT' : IsTiling n R T') (L : ℤ) (hL : ∀ c ∈ R, L ≤ level c) (ℓ : ℤ) (i : ℕ) (hi : i < n) :
    cnt (R := R) hn T ℓ i = cnt (R := R) hn T' ℓ i := by
  have empty : ∀ ℓ < L, lev R ℓ = ∅ := by
    intro ℓ hℓ
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have := hL _ ((mem_lev R).1 hx)
    rw [level_cellAt] at this
    omega
  have zero : ∀ m : ℕ, ∀ ℓ : ℤ, ℓ < L + m → cnt (R := R) hn T ℓ 0 = cnt (R := R) hn T' ℓ 0 := by
    intro m
    induction m with
    | zero =>
      intro ℓ hℓ
      unfold cnt
      have : (lev R ℓ).attach = ∅ := by
        rw [attach_eq_empty_iff]; exact empty ℓ (by simpa using hℓ)
      rw [this]; simp
    | succ m ih =>
      intro ℓ hℓ
      have h1 := card_lev_eq_sum (R := R) hn T ℓ
      have h2 := card_lev_eq_sum (R := R) hn T' ℓ
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      rw [sum_range_succ'] at h1 h2
      have : ∑ k ∈ range p, cnt (R := R) hn T ℓ (k + 1)
          = ∑ k ∈ range p, cnt (R := R) hn T' ℓ (k + 1) := by
        refine sum_congr rfl fun k hk => ?_
        have hk' : k + 1 < p + 1 := by have := mem_range.1 hk; omega
        rw [cnt_shift hn hT ℓ _ hk', cnt_shift hn hT' ℓ _ hk']
        exact ih _ (by push_cast at hℓ ⊢; omega)
      omega
  rw [cnt_shift hn hT ℓ i hi, cnt_shift hn hT' ℓ i hi]
  exact zero ((ℓ - i - L).toNat + 1) _ (by push_cast; omega)

lemma card_surv (hn : 0 < n) (T : Finset (Finset Cell)) (ℓ : ℤ) :
    (surv (word (R := R) hn T ℓ)).card + cnt (R := R) hn T ℓ (n - 1) = (lev R ℓ).card := by
  unfold surv cnt
  rw [card_image_val]
  have := card_filter_add_card_filter_not (s := (lev R ℓ).attach)
    (p := fun x => (word (R := R) hn T ℓ x).val + 1 < n)
  rw [card_attach] at this
  rw [← this]
  congr 2
  refine filter_congr fun x _ => ?_
  have := (word (R := R) hn T ℓ x).isLt
  omega

/-! ## The level matrices -/

variable (n R)

/-- Compatibility of two consecutive words, with `s` surviving cells. -/
def Compat (s : ℕ) {ℓ ℓ' : ℤ} (w : Word n R ℓ) (w' : Word n R ℓ') : Prop :=
  (surv w).card = s ∧ ∃ f, Follows w w' f

open Classical in
noncomputable def wordMatrix (s : ℕ) (ℓ ℓ' : ℤ) (w : Word n R ℓ) (w' : Word n R ℓ') : ℝ :=
  if Compat n R s w w' then 1 else 0

variable {n R}

lemma opBound_wordMatrix (s : ℕ) (ℓ : ℤ) (hA : s ≤ (lev R ℓ).card)
    (hB : s ≤ (lev R (ℓ + 1)).card) :
    OpBound (wordMatrix n R s ℓ (ℓ + 1))
      (Real.exp ((((lev R ℓ).card + (lev R (ℓ + 1)).card : ℕ) : ℝ)
        * F (s / (((lev R ℓ).card + (lev R (ℓ + 1)).card : ℕ) : ℝ)))) := by
  classical
  have facts : ∀ (w : Word n R ℓ) (w' : Word n R (ℓ + 1)), wordMatrix n R s ℓ (ℓ + 1) w w' ≠ 0 →
      (surv w).card = s ∧ (cont w').card = s ∧ ∃ f, Follows w w' f := by
    intro w w' h
    have hc : Compat n R s w w' := by
      by_contra hc
      exact h (if_neg hc)
    obtain ⟨h1, f, hf⟩ := hc
    refine ⟨h1, ?_, f, hf⟩
    rw [← h1]
    exact (card_nbij f hf.1.mapsTo hf.1.injOn hf.1.surjOn).symm
  have mem1 : ∀ w : {w : Word n R ℓ // (surv w).card = s}, surv w.1 ∈ (lev R ℓ).powersetCard s :=
    fun w => mem_powersetCard.2 ⟨surv_subset _, w.2⟩
  have mem2 : ∀ w : {w : Word n R (ℓ + 1) // (cont w).card = s},
      cont w.1 ∈ (lev R (ℓ + 1)).powersetCard s :=
    fun w => mem_powersetCard.2 ⟨cont_subset _, w.2⟩
  -- the letters of the surviving cells, read from left to right
  let u1 : {w : Word n R ℓ // (surv w).card = s} → (Fin s → ℕ → Prop) := fun w i m =>
    ∃ h : (surv w.1).orderEmbOfFin w.2 i ∈ lev R ℓ, (w.1 ⟨_, h⟩).val + 1 = m
  let u2 : {w : Word n R (ℓ + 1) // (cont w).card = s} → (Fin s → ℕ → Prop) := fun w i m =>
    ∃ h : (cont w.1).orderEmbOfFin w.2 i ∈ lev R (ℓ + 1), (w.1 ⟨_, h⟩).val = m
  let U := Fin s → Fin n
  have get1 : ∀ (w : {w : Word n R ℓ // (surv w).card = s}) (i : Fin s),
      (surv w.1).orderEmbOfFin w.2 i ∈ lev R ℓ := fun w i =>
    surv_subset _ (orderEmbOfFin_mem _ _ _)
  have get2 : ∀ (w : {w : Word n R (ℓ + 1) // (cont w).card = s}) (i : Fin s),
      (cont w.1).orderEmbOfFin w.2 i ∈ lev R (ℓ + 1) := fun w i =>
    cont_subset _ (orderEmbOfFin_mem _ _ _)
  have lt1 : ∀ (w : {w : Word n R ℓ // (surv w).card = s}) (i : Fin s),
      (w.1 ⟨_, get1 w i⟩).val + 1 < n := by
    intro w i
    obtain ⟨h, h'⟩ := (mem_surv _ _).1 (orderEmbOfFin_mem (surv w.1) w.2 i)
    exact h'
  have pos2 : ∀ (w : {w : Word n R (ℓ + 1) // (cont w).card = s}) (i : Fin s),
      0 < (w.1 ⟨_, get2 w i⟩).val := by
    intro w i
    obtain ⟨h, h'⟩ := (mem_cont _ _).1 (orderEmbOfFin_mem (cont w.1) w.2 i)
    exact h'
  set e1 : {w : Word n R ℓ // (surv w).card = s} → Sub (lev R ℓ) s × U := fun w =>
    (⟨surv w.1, mem1 w⟩, fun i => ⟨(w.1 ⟨_, get1 w i⟩).val + 1, lt1 w i⟩) with he1
  set e2 : {w : Word n R (ℓ + 1) // (cont w).card = s} → Sub (lev R (ℓ + 1)) s × U := fun w =>
    (⟨cont w.1, mem2 w⟩, fun i => ⟨(w.1 ⟨_, get2 w i⟩).val, Fin.isLt _⟩) with he2
  have inj1 : Function.Injective e1 := by
    intro w w' h
    simp only [he1, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hI, hu⟩ := h
    apply Subtype.ext
    funext x
    apply Fin.ext
    by_cases hx : x.1 ∈ surv w.1
    · have hx' : x.1 ∈ Set.range ((surv w.1).orderEmbOfFin w.2) := by
        rw [range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi⟩ := hx'
      have hi' : (surv w'.1).orderEmbOfFin w'.2 i = x.1 := by
        rw [← hi]; simp only [hI]
      have := congrArg Fin.val (congrFun hu i)
      simp only [hi, hi', Subtype.coe_eta, add_left_inj] at this
      exact this
    · have hx' : x.1 ∉ surv w'.1 := hI ▸ hx
      rw [mem_surv] at hx hx'
      have a := (w.1 x).isLt
      have b := (w'.1 x).isLt
      have c : ¬ (w.1 x).val + 1 < n := fun h => hx ⟨x.2, h⟩
      have d : ¬ (w'.1 x).val + 1 < n := fun h => hx' ⟨x.2, h⟩
      omega
  have inj2 : Function.Injective e2 := by
    intro w w' h
    simp only [he2, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hI, hu⟩ := h
    apply Subtype.ext
    funext x
    apply Fin.ext
    by_cases hx : x.1 ∈ cont w.1
    · have hx' : x.1 ∈ Set.range ((cont w.1).orderEmbOfFin w.2) := by
        rw [range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi⟩ := hx'
      have hi' : (cont w'.1).orderEmbOfFin w'.2 i = x.1 := by
        rw [← hi]; simp only [hI]
      have := congrArg Fin.val (congrFun hu i)
      simp only [hi, hi', Subtype.coe_eta] at this
      exact this
    · have hx' : x.1 ∉ cont w'.1 := hI ▸ hx
      rw [mem_cont] at hx hx'
      have c : ¬ 0 < (w.1 x).val := fun h => hx ⟨x.2, h⟩
      have d : ¬ 0 < (w'.1 x).val := fun h => hx' ⟨x.2, h⟩
      omega
  refine opBound_of_blocks _ (fun w w' => by unfold wordMatrix; split_ifs <;> norm_num)
    (levelMatrix (lev R ℓ) (lev R (ℓ + 1)) s) _ (opBound_levelMatrix _ _ s hA hB)
    (fun w => (surv w).card = s) (fun w => (cont w).card = s)
    (fun w w' h => ⟨(facts w w' h).1, (facts w w' h).2.1⟩) e1 e2 inj1 inj2
    (fun w w' h => ?_) (levelMatrix_nonneg _ _ _)
  obtain ⟨-, -, f, hf⟩ := facts _ _ h
  have matched : Matched (surv w.1) (cont w'.1) := ⟨f, hf.1, hf.2.1⟩
  have mono : StrictMonoOn f (surv w.1) := by
    intro a ha b hb hab
    have h1 := hf.2.1 a ha
    have h2 := hf.2.1 b hb
    have : f a ≠ f b := fun h => hab.ne (hf.1.injOn ha hb h)
    omega
  have idx : ∀ i, f ((surv w.1).orderEmbOfFin w.2 i) = (cont w'.1).orderEmbOfFin w'.2 i := by
    have := orderEmbOfFin_unique w'.2 (f := fun i => f ((surv w.1).orderEmbOfFin w.2 i))
      (fun i => hf.1.mapsTo (orderEmbOfFin_mem _ _ _))
      (fun i j hij => mono (orderEmbOfFin_mem _ _ _) (orderEmbOfFin_mem _ _ _)
        (((surv w.1).orderEmbOfFin w.2).strictMono hij))
    exact fun i => congrFun this i
  refine ⟨?_, ?_⟩
  · funext i
    apply Fin.ext
    have hb : f ((surv w.1).orderEmbOfFin w.2 i) ∈ lev R (ℓ + 1) := idx i ▸ get2 w' i
    have := hf.2.2 _ (get1 w i) hb (orderEmbOfFin_mem _ _ _)
    simp only [he1, he2]
    rw [← this]
    exact congrArg (fun x => (w'.1 x).val) (Subtype.ext (idx i))
  · have : levelMatrix (lev R ℓ) (lev R (ℓ + 1)) s (e1 w).1 (e2 w').1 = 1 := if_pos matched
    rw [this]
    unfold wordMatrix
    split_ifs <;> norm_num

/-! ## The upper bound -/

/-- **Upper bound.** For every finite region, the logarithm of the number of tilings by `n`-ribbons
is at most `U n` times the number of ribbons. -/
theorem log_tilingCount_le (n : ℕ) (hn : 0 < n) (R : Finset Cell) :
    Real.log (tilingCount n R) ≤ (R.card : ℝ) / n * U n := by
  classical
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rcases (tilings n R).eq_empty_or_nonempty with he | ⟨T0, hT0⟩
  · have hU : 0 ≤ U n := by
      rw [U_eq n hn.ne']
      refine mul_nonneg (by positivity) ?_
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hmem : ((n : ℝ) - 1) / (2 * n) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by positivity)]; linarith
      have hF : F (1 / 2) = 0 := by
        rw [F_eq, sub_self, intervalIntegral.integral_same, neg_zero]
      have := F_concave.min_le_of_mem_Icc (x := 0) (y := 1 / 2) (z := ((n : ℝ) - 1) / (2 * n))
        (by norm_num) (by norm_num) hmem
      rwa [F_zero, hF, min_self] at this
    unfold tilingCount
    rw [he, card_empty, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) hU
  rw [mem_tilings] at hT0
  -- a range of levels containing the region, with an empty level at both ends
  obtain ⟨L, hL⟩ : ∃ L : ℤ, ∀ c ∈ R, L < level c := by
    obtain ⟨b, hb⟩ := (R.image level).bddBelow
    exact ⟨b - 1, fun c hc => by have := hb (mem_image_of_mem level hc); omega⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ c ∈ R, level c < L + K := by
    obtain ⟨b, hb⟩ := (R.image level).bddAbove
    refine ⟨(b - L + 1).toNat, fun c hc => ?_⟩
    have := hb (mem_image_of_mem level hc)
    have := hL c hc
    omega
  set ℓ : ℕ → ℤ := fun k => L + k with hℓ
  have hsucc : ∀ k, ℓ (k + 1) = ℓ k + 1 := by intro k; simp only [hℓ]; push_cast; ring
  have empty0 : lev R (ℓ 0) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have := hL _ ((mem_lev R).1 hx)
    rw [level_cellAt] at this
    simp [hℓ] at this
  have emptyK : lev R (ℓ K) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have := hK _ ((mem_lev R).1 hx)
    rw [level_cellAt] at this
    simp [hℓ] at this
  set v : ℕ → ℕ := fun k => (lev R (ℓ k)).card with hv
  set s : ℕ → ℕ := fun k => (surv (word (R := R) hn T0 (ℓ k))).card with hs
  -- the number of survivors does not depend on the tiling
  have hsT : ∀ T, IsTiling n R T → ∀ k, (surv (word (R := R) hn T (ℓ k))).card = s k := by
    intro T hT k
    have h1 := card_surv (R := R) hn T (ℓ k)
    have h2 := card_surv (R := R) hn T0 (ℓ k)
    have h3 := cnt_eq hn hT hT0 L (fun c hc => (hL c hc).le) (ℓ k) (n - 1) (by omega)
    simp only [hs]; omega
  have sA : ∀ k, s k ≤ v k := fun k => card_le_card (surv_subset _)
  have sB : ∀ k, s k ≤ v (k + 1) := by
    intro k
    obtain ⟨f, ⟨hf, -, -⟩, -⟩ := exists_follows hn hT0 (ℓ k)
    have e : s k = (cont (word (R := R) hn T0 (ℓ k + 1))).card :=
      card_nbij f hf.mapsTo hf.injOn hf.surjOn
    rw [e]
    simp only [hv, hsucc]
    exact card_le_card (cont_subset _)
  set q : ℕ → ℕ := fun k => v k + v (k + 1) with hq
  set c : ℕ → ℝ := fun k => Real.exp ((q k : ℝ) * F (s k / (q k : ℝ))) with hc
  set M : ∀ k, Word n R (ℓ k) → Word n R (ℓ (k + 1)) → ℝ := fun k =>
    wordMatrix n R (s k) (ℓ k) (ℓ (k + 1)) with hM
  have hMb : ∀ k, OpBound (M k) (c k) := by
    intro k
    have h := opBound_wordMatrix (n := n) (R := R) (s k) (ℓ k) (sA k)
      (by rw [← hsucc]; exact sB k)
    simp only [hM, hc, hq, hv]
    rw [hsucc]
    exact h
  have hMn : ∀ k a b, 0 ≤ M k a b := by
    intro k a b
    simp only [hM, wordMatrix]
    split_ifs <;> norm_num
  have h0 : Fintype.card (Word n R (ℓ 0)) = 1 := by
    have : IsEmpty {x // x ∈ lev R (ℓ 0)} := by rw [empty0]; infer_instance
    exact Fintype.card_unique
  have hKu : Fintype.card (Word n R (ℓ K)) = 1 := by
    have : IsEmpty {x // x ∈ lev R (ℓ K)} := by rw [emptyK]; infer_instance
    exact Fintype.card_unique
  obtain ⟨b, hb⟩ := Fintype.card_eq_one_iff.1 hKu
  set w : ∀ k, Finset (Finset Cell) → Word n R (ℓ k) := fun k T => word hn T (ℓ k) with hw
  have step : ∀ k, ∀ T ∈ tilings n R, 1 ≤ M k (w k T) (w (k + 1) T) := by
    intro k T hT
    rw [mem_tilings] at hT
    have hcomp : Compat n R (s k) (w k T) (w (k + 1) T) := by
      refine ⟨hsT T hT k, ?_⟩
      obtain ⟨f, hf, -⟩ := exists_follows hn hT (ℓ k)
      refine ⟨f, ?_⟩
      simp only [hw]
      rw [hsucc]
      exact hf
    simp only [hM, wordMatrix, if_pos hcomp, le_refl]
  have paths_le := card_le_paths (fun k => Word n R (ℓ k)) M (tilings n R) w hMn step K b
  have inj : Set.InjOn (fun T (j : Fin (K + 1)) => w j T) (tilings n R) := by
    intro T hT T' hT' h
    rw [mem_coe, mem_tilings] at hT hT'
    refine word_injective hn hT hT' fun m => ?_
    by_cases hm : L ≤ m ∧ m ≤ L + K
    · obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < K + 1 ∧ m = ℓ k :=
        ⟨(m - L).toNat, by omega, by simp only [hℓ]; omega⟩
      exact congrFun h ⟨k, hk⟩
    · have : lev R m = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hm ?_
        have h1 := hL _ ((mem_lev R).1 hx)
        have h2 := hK _ ((mem_lev R).1 hx)
        rw [level_cellAt] at h1 h2
        omega
      funext x
      exact absurd x.2 (by simp [this])
  have count : (tilingCount n R : ℝ) ≤ paths (fun k => Word n R (ℓ k)) M K b := by
    have e : ((tilings n R).filter fun T => w K T = b) = tilings n R :=
      filter_true_of_mem fun T _ => hb _
    rw [e, card_image_of_injOn inj] at paths_le
    exact paths_le
  have bound : (tilingCount n R : ℝ) ≤ ∏ k ∈ range K, c k := by
    have h := paths_norm (fun k => Word n R (ℓ k)) M c hMb h0 K
    have h1 : paths (fun k => Word n R (ℓ k)) M K b ^ 2 ≤ (∏ k ∈ range K, c k) ^ 2 :=
      (single_le_sum (fun a _ => sq_nonneg _) (mem_univ b)).trans h
    exact count.trans (le_of_pow_le_pow_left₀ two_ne_zero
      (prod_nonneg fun k _ => (hMb k).1) h1)
  have pos : 0 < (tilingCount n R : ℝ) := by
    have : 0 < tilingCount n R := card_pos.2 ⟨T0, mem_tilings.2 hT0⟩
    exact_mod_cast this
  have logbound : Real.log (tilingCount n R) ≤ ∑ k ∈ range K, (q k : ℝ) * F (s k / (q k : ℝ)) := by
    refine (Real.log_le_log pos bound).trans_eq ?_
    simp only [hc]
    rw [← Real.exp_sum, Real.log_exp]
  -- total number of cells and of survivors
  have sumv : ∑ k ∈ range K, v k = R.card := by
    have h : R.card = ∑ k ∈ range K, (R.filter fun c => level c = ℓ k).card := by
      rw [← card_biUnion]
      · congr 1
        ext c
        simp only [mem_biUnion, mem_range, mem_filter]
        constructor
        · intro hcR
          have h1 := hL c hcR
          have h2 := hK c hcR
          exact ⟨(level c - L).toNat, by omega, hcR, by simp only [hℓ]; omega⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro a _ b _ hab
        rw [Function.onFun, disjoint_left]
        intro c h1 h2
        apply hab
        have := (mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2
        simp only [hℓ] at this
        omega
    rw [h]
    exact sum_congr rfl fun k _ => card_lev R (ℓ k)
  have sumv' : ∑ k ∈ range K, v (k + 1) = R.card := by
    have h1 := sum_range_succ' v K
    have h2 := sum_range_succ v K
    have e0 : v 0 = 0 := by simp only [hv, empty0, card_empty]
    have eK : v K = 0 := by simp only [hv, emptyK, card_empty]
    omega
  have sumq : ∑ k ∈ range K, q k = 2 * R.card := by
    simp only [hq]
    rw [sum_add_distrib, sumv, sumv', two_mul]
  -- number of ribbons
  have ends : ∑ k ∈ range K, cnt (R := R) hn T0 (ℓ k) (n - 1) = T0.card := by
    have each : ∀ i < n, ∑ k ∈ range K, cnt (R := R) hn T0 (ℓ k) i
        = ∑ k ∈ range K, cnt (R := R) hn T0 (ℓ k) (n - 1) := by
      intro i hi
      induction hd : n - 1 - i generalizing i with
      | zero =>
        have : i = n - 1 := by omega
        rw [this]
      | succ d ih =>
        have hi1 : i + 1 < n := by omega
        rw [← ih (i + 1) hi1 (by omega)]
        have e : ∀ k, cnt (R := R) hn T0 (ℓ k) i = cnt (R := R) hn T0 (ℓ (k + 1)) (i + 1) := by
          intro k
          rw [hsucc]; exact cnt_step hn hT0 (ℓ k) hi1
        simp only [e]
        have h1 := sum_range_succ' (fun k => cnt (R := R) hn T0 (ℓ k) (i + 1)) K
        have h2 := sum_range_succ (fun k => cnt (R := R) hn T0 (ℓ k) (i + 1)) K
        have z : ∀ k, lev R (ℓ k) = ∅ → cnt (R := R) hn T0 (ℓ k) (i + 1) = 0 := by
          intro k hk
          unfold cnt
          rw [card_eq_zero, filter_eq_empty_iff]
          intro x _
          exact absurd x.2 (by simp [hk])
        have e0 := z 0 empty0
        have eK := z K emptyK
        omega
    have total : ∑ i ∈ range n, ∑ k ∈ range K, cnt (R := R) hn T0 (ℓ k) i = R.card := by
      rw [sum_comm, ← sumv]
      exact sum_congr rfl fun k _ => (card_lev_eq_sum hn T0 (ℓ k)).symm
    rw [sum_congr rfl fun i hi => each i (mem_range.1 hi), sum_const, card_range, smul_eq_mul,
      tiling_card hT0, mul_comm T0.card] at total
    exact Nat.eq_of_mul_eq_mul_left hn total
  have sums : ∑ k ∈ range K, s k + T0.card = R.card := by
    rw [← ends, ← sum_add_distrib, ← sumv]
    exact sum_congr rfl fun k _ => card_surv hn T0 (ℓ k)
  -- concavity
  rcases Nat.eq_zero_or_pos R.card with hR | hR
  · have : ∀ k ∈ range K, (q k : ℝ) * F (s k / (q k : ℝ)) = 0 := by
      intro k hk
      have : q k = 0 := (sum_eq_zero_iff.1 (by rw [sumq, hR, mul_zero])) k hk
      rw [this, Nat.cast_zero, zero_mul]
    rw [sum_eq_zero this] at logbound
    simpa [hR] using logbound
  set Q : ℝ := 2 * R.card with hQ
  have hQpos : 0 < Q := by
    have : (0 : ℝ) < R.card := by exact_mod_cast hR
    positivity
  have hqQ : ∑ k ∈ range K, (q k : ℝ) = Q := by
    rw [← Nat.cast_sum, sumq, hQ]; push_cast; ring
  have mem : ∀ k ∈ range K, (s k : ℝ) / q k ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    intro k _
    refine ⟨by positivity, ?_⟩
    have h2 : 2 * s k ≤ q k := by
      have := sA k
      have := sB k
      simp only [hq]; omega
    rcases Nat.eq_zero_or_pos (q k) with h | h
    · simp [h]
    · rw [div_le_iff₀ (by exact_mod_cast h)]
      have : (2 : ℝ) * s k ≤ q k := by exact_mod_cast h2
      linarith
  have jensen := F_concave.le_map_sum (t := range K) (w := fun k => (q k : ℝ) / Q)
    (p := fun k => (s k : ℝ) / q k) (fun k _ => by positivity)
    (by rw [← sum_div, hqQ, div_self hQpos.ne']) mem
  simp only [smul_eq_mul] at jensen
  have cancel : ∀ k, (q k : ℝ) / Q * ((s k : ℝ) / q k) = (s k : ℝ) / Q := by
    intro k
    rcases Nat.eq_zero_or_pos (q k) with h | h
    · have : s k = 0 := by
        have := sA k
        have := sB k
        simp only [hq] at h
        omega
      simp [this]
    · have : (q k : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
  have hcard : (R.card : ℝ) = T0.card * n := by exact_mod_cast tiling_card hT0
  have mean : ∑ k ∈ range K, (q k : ℝ) / Q * ((s k : ℝ) / q k) = ((n : ℝ) - 1) / (2 * n) := by
    rw [sum_congr rfl fun k _ => cancel k, ← sum_div, ← Nat.cast_sum]
    have h : ((∑ k ∈ range K, s k : ℕ) : ℝ) = R.card - T0.card := by
      have : ((∑ k ∈ range K, s k : ℕ) : ℝ) + T0.card = R.card := by exact_mod_cast sums
      linarith
    have hT : (T0.card : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hcard
      have : (0 : ℝ) < R.card := by exact_mod_cast hR
      linarith
    rw [h, hQ, hcard]
    field_simp
  rw [mean] at jensen
  have final : ∑ k ∈ range K, (q k : ℝ) * F (s k / (q k : ℝ))
      = Q * ∑ k ∈ range K, (q k : ℝ) / Q * F (s k / (q k : ℝ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := hQpos.ne'
    field_simp
  rw [final] at logbound
  refine logbound.trans ((mul_le_mul_of_nonneg_left jensen hQpos.le).trans_eq ?_)
  rw [U_eq n hn.ne', hQ]
  field_simp

theorem U_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ U n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [U_eq n hn.ne']
  refine mul_nonneg (by positivity) ?_
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmem : ((n : ℝ) - 1) / (2 * n) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]; linarith
  have hF : F (1 / 2) = 0 := by
    rw [F_eq, sub_self, intervalIntegral.integral_same, neg_zero]
  have := F_concave.min_le_of_mem_Icc (x := 0) (y := 1 / 2) (z := ((n : ℝ) - 1) / (2 * n))
    (by norm_num) (by norm_num) hmem
  rwa [F_zero, hF, min_self] at this

lemma entropyPerTile_le (n : ℕ) (hn : 0 < n) (R : Finset Cell) (hR : R.Nonempty) :
    entropyPerTile n R ≤ U n / Real.log 2 := by
  have h := log_tilingCount_le n hn R
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN : (0 : ℝ) < (R.card : ℝ) / n := by
    have : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  unfold entropyPerTile Real.logb
  rw [div_le_iff₀ hN, div_mul_eq_mul_div, mul_comm (U n)]
  exact div_le_div_of_nonneg_right h h2.le

/-- **Upper bound for `τ_n`.** -/
theorem tau_le (n : ℕ) (hn : 0 < n) : tau n ≤ U n / Real.log 2 := by
  refine Real.sSup_le ?_ (div_nonneg (U_nonneg n hn) (Real.log_pos one_lt_two).le)
  rintro x ⟨R, hR, -, rfl⟩
  exact entropyPerTile_le n hn R hR

theorem bddAbove_regionValues (n : ℕ) (hn : 0 < n) : BddAbove (regionValues n) := by
  refine ⟨U n / Real.log 2, ?_⟩
  rintro x ⟨R, hR, -, rfl⟩
  exact entropyPerTile_le n hn R hR

/-- **Upper bound for `μ_n`.** -/
theorem mu_le (n : ℕ) (hn : 0 < n) : mu n ≤ U n / Real.log 2 := by
  refine Real.sSup_le ?_ (div_nonneg (U_nonneg n hn) (Real.log_pos one_lt_two).le)
  rintro x ⟨a, b, hR, -, rfl⟩
  exact entropyPerTile_le n hn _ hR

end RibbonTilings
