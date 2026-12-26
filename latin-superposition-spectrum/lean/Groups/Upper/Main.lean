module

public import Groups.Weights.Main

/-!
# The upper bound (`UpperCompletion`)

The cells are revealed one at a time, the next one being any hidden cell (average of all choices). `log` is bounded by its
tangent at `Y k = 1 + n (k / |E|)³`, where `k` is the number of hidden cells.
-/

@[expose] public section

namespace Groups.UpperProof

open Finset
open scoped Classical

/-! ## The one variable inequalities -/

theorem logfact (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ Icc 1 m, Real.log k ≤ m * Real.log m - m + Real.log m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    have key : (1 : ℝ) ≤ ((m : ℝ) + 1) * (Real.log (m + 1) - Real.log m) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / m by positivity)
      rw [Real.log_div (by positivity) m0.ne', inv_div] at h
      have e : ((m : ℝ) + 1) * (1 - m / (m + 1)) = 1 := by field_simp; ring
      have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
      rwa [e] at h'
    push_cast
    nlinarith

theorem harm (m : ℕ) : ∑ k ∈ Icc 1 m, (1 : ℝ) / k ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

/-! ## The recursion -/

variable (n m : ℕ)

noncomputable def Y (k : ℕ) : ℝ := 1 + n * ((k : ℝ) / m) ^ 3

theorem Y_pos (k : ℕ) : 0 < Y n m k := by unfold Y; positivity

noncomputable def Bs : ℕ → ℝ
  | 0 => 0
  | k + 1 => Bs k + (Real.log (Y n m (k + 1)) - 1 + 1 / Y n m (k + 1))

noncomputable def As : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 / (((k : ℝ) + 1) * Y n m (k + 1)) + As k * (((k : ℝ) + 1 - 4) / ((k : ℝ) + 1))

theorem Bs_eq (k : ℕ) : Bs n m k = ∑ i ∈ Icc 1 k, (Real.log (Y n m i) - 1 + 1 / Y n m i) := by
  induction k with
  | zero => simp [Bs]
  | succ k ih => rw [Bs, sum_Icc_succ_top (by omega), ih]

/-- `k (k-1) (k-2) (k-3)`. -/
def ff (x : ℝ) : ℝ := x * (x - 1) * (x - 2) * (x - 3)

theorem As_eq (k : ℕ) : As n m k * ff k = ∑ i ∈ Icc 1 k, ((i : ℝ) - 1) * (i - 2) * (i - 3) / Y n m i := by
  induction k with
  | zero => simp [As, ff]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ← ih, As]
    have Yp := (Y_pos n m (k + 1)).ne'
    have k1 : (k : ℝ) + 1 ≠ 0 := by positivity
    unfold ff
    push_cast
    field_simp
    ring

/-! ## The entropy inequality -/

section Entropy

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
variable (Φ : Finset (X → J)) (N : (X → J) → Finset X → X → ℕ) (H : (X → J) → Finset X → ℝ)

theorem entropy (bnd : ∀ T : Finset X, ∀ e ∈ T, ∀ P ⊆ Φ, (∀ f ∈ P, ∀ g ∈ P, ∀ x ∉ T, f x = g x) →
      ∀ f ∈ P, (P.image fun g => g e).card ≤ N f T e)
    (sumN : ∀ f ∈ Φ, ∀ T : Finset X, ∑ e ∈ T, (N f T e : ℝ) ≤ T.card + H f T)
    (sumH : ∀ f ∈ Φ, ∀ T : Finset X, ∑ e ∈ T, H f (T.erase e) = H f T * ((T.card : ℝ) - 4)) :
    ∀ (k : ℕ) (T : Finset X), T.card = k → ∀ P ⊆ Φ, (∀ f ∈ P, ∀ g ∈ P, ∀ x ∉ T, f x = g x) →
      (P.card : ℝ) * Real.log P.card ≤ ∑ f ∈ P, (Bs n m k + As n m k * H f T) := by
  intro k
  induction k with
  | zero =>
    intro T hT P _ ag
    have e := card_eq_zero.1 hT
    have one : P.card ≤ 1 := card_le_one.2 fun f hf g hg => funext fun x => ag f hf g hg x (by rw [e]; simp)
    have l : Real.log P.card = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 one with q | q <;> rw [q] <;> simp
    rw [l, mul_zero]
    simp [Bs, As]
  | succ k ih =>
    intro T hT P PΦ ag
    set y := Y n m (k + 1) with hy
    have y0 : 0 < y := Y_pos n m (k + 1)
    have each : ∀ e ∈ T, (P.card : ℝ) * Real.log P.card ≤
        ∑ f ∈ P, ((Real.log y - 1 + Bs n m k) + (N f T e : ℝ) / y + As n m k * H f (T.erase e)) := by
      intro e he
      rcases P.eq_empty_or_nonempty with rfl | ⟨f0, hf0⟩
      · simp
      set V := P.image fun g => g e with hV
      set Pj : J → Finset (X → J) := fun j => P.filter fun f => f e = j with hPj
      have maps : ∀ f ∈ P, f e ∈ V := fun f hf => mem_image_of_mem _ hf
      have sumP : ∀ g : (X → J) → ℝ, ∑ j ∈ V, ∑ f ∈ Pj j, g f = ∑ f ∈ P, g f := fun g =>
        sum_fiberwise_of_maps_to maps g
      have card : (P.card : ℝ) = ∑ j ∈ V, ((Pj j).card : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise maps
      have pos : ∀ j ∈ V, (0 : ℝ) < (Pj j).card := by
        intro j hj
        obtain ⟨f, hf, q⟩ := mem_image.1 hj
        exact_mod_cast card_pos.2 ⟨f, mem_filter.2 ⟨hf, q⟩⟩
      have P0 : (0 : ℝ) < P.card := by exact_mod_cast card_pos.2 ⟨f0, hf0⟩
      have IH : ∀ j ∈ V, ((Pj j).card : ℝ) * Real.log (Pj j).card ≤
          ∑ f ∈ Pj j, (Bs n m k + As n m k * H f (T.erase e)) := by
        intro j _
        refine ih (T.erase e) (by rw [card_erase_of_mem he, hT]; omega) (Pj j) ((filter_subset _ _).trans PΦ)
          fun f hf g hg x hx => ?_
        obtain ⟨fP, fe⟩ := mem_filter.1 hf
        obtain ⟨gP, ge⟩ := mem_filter.1 hg
        by_cases q : x = e
        · rw [q, fe, ge]
        · exact ag f fP g gP x fun h => hx (mem_erase.2 ⟨q, h⟩)
      have gibbs : ∀ j ∈ V, ((Pj j).card : ℝ) * Real.log P.card ≤
          (Pj j).card * Real.log (Pj j).card + ((Pj j).card * (Real.log y - 1) + P.card / y) := by
        intro j hj
        have c := pos j hj
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (P.card : ℝ) / ((Pj j).card * y) by positivity)
        rw [Real.log_div P0.ne' (by positivity), Real.log_mul c.ne' y0.ne'] at h
        have h' := mul_le_mul_of_nonneg_left h c.le
        have e1 : ((Pj j).card : ℝ) * ((P.card : ℝ) / ((Pj j).card * y) - 1) = P.card / y - (Pj j).card := by
          have := c.ne'
          have := y0.ne'
          field_simp
        rw [e1] at h'
        nlinarith
      have total := sum_le_sum gibbs
      rw [← sum_mul, ← card, sum_add_distrib, sum_add_distrib, ← sum_mul, ← card, sum_const, nsmul_eq_mul] at total
      have ih' := sum_le_sum IH
      rw [sumP] at ih'
      have J : (V.card : ℝ) * ((P.card : ℝ) / y) ≤ ∑ f ∈ P, (N f T e : ℝ) / y := by
        have c : (V.card : ℝ) * ((P.card : ℝ) / y) = ∑ _f ∈ P, (V.card : ℝ) / y := by
          rw [sum_const, nsmul_eq_mul]; ring
        rw [c]
        refine sum_le_sum fun f hf => div_le_div_of_nonneg_right ?_ y0.le
        exact_mod_cast bnd T e he P PΦ ag f hf
      have rhs : ∑ f ∈ P, ((Real.log y - 1 + Bs n m k) + (N f T e : ℝ) / y + As n m k * H f (T.erase e)) =
          ∑ f ∈ P, (Bs n m k + As n m k * H f (T.erase e)) + (P.card * (Real.log y - 1) +
            ∑ f ∈ P, (N f T e : ℝ) / y) := by
        have c : (P.card : ℝ) * (Real.log y - 1) = ∑ _f ∈ P, (Real.log y - 1) := by
          rw [sum_const, nsmul_eq_mul]
        rw [c, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun f _ => by ring
      rw [rhs]
      linarith
    have all := sum_le_sum each
    rw [sum_const, hT, nsmul_eq_mul, sum_comm] at all
    have k0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have right : ∑ f ∈ P, ∑ e ∈ T, ((Real.log y - 1 + Bs n m k) + (N f T e : ℝ) / y + As n m k * H f (T.erase e)) ≤
        ((k : ℝ) + 1) * ∑ f ∈ P, (Bs n m (k + 1) + As n m (k + 1) * H f T) := by
      rw [mul_sum]
      refine sum_le_sum fun f hf => ?_
      rw [sum_add_distrib, sum_add_distrib, sum_const, hT, nsmul_eq_mul, ← sum_div, ← mul_sum, sumH f (PΦ hf), hT]
      have a := div_le_div_of_nonneg_right (sumN f (PΦ hf) T) y0.le
      rw [hT] at a
      have e : ((k : ℝ) + 1) * (Bs n m (k + 1) + As n m (k + 1) * H f T) =
          ((k : ℝ) + 1) * (Real.log y - 1 + Bs n m k) + (((k + 1 : ℕ) : ℝ) + H f T) / y +
            As n m k * (H f T * (((k + 1 : ℕ) : ℝ) - 4)) := by
        rw [Bs, As, ← hy]
        have := y0.ne'
        have := k0.ne'
        push_cast
        field_simp
        ring
      rw [e]
      push_cast at a ⊢
      linarith
    have := all.trans right
    push_cast at this
    exact le_of_mul_le_mul_left this k0

end Entropy

/-! ## Completions -/

section Completions

variable (M : Model) {ι : Type} [Fintype ι] [DecidableEq ι] (E : Finset M.Cell) (U : ι → Finset M.Nam)

/-- The indices which are possible for the hidden cell `e`. -/
noncomputable def av (f : E → ι) (T : Finset E) (e : E) : Finset ι :=
  univ.filter fun j => (∀ k, (k, M.na e.1 k) ∉ U j) ∧ ∀ c ∉ T, f c = j → ∀ k, M.na c.1 k ≠ M.na e.1 k

/-- The four cells of `(e, j)`. -/
noncomputable def D (f : E → ι) (p : E × ι) : Finset E :=
  insert p.1 (univ.filter fun c => f c = p.2 ∧ ∃ k, M.na c.1 k = M.na p.1.1 k)

noncomputable def Q (f : E → ι) : Finset (E × ι) :=
  univ.filter fun p => p.2 ≠ f p.1 ∧ ∀ k, (k, M.na p.1.1 k) ∉ U p.2

noncomputable def HH (f : E → ι) (T : Finset E) : ℝ := ((Q M E U f).filter fun p => D M E f p ⊆ T).card

theorem card_D (f : E → ι) (hf : IsCompletion M.L E U f) (p : E × ι) (hp : p ∈ Q M E U f) : (D M E f p).card = 4 := by
  obtain ⟨ne, free⟩ := (mem_filter.1 hp).2
  have ex : ∀ k : Fin 3, ∃! c : E, f c = p.2 ∧ M.na c.1 k = M.na p.1.1 k := fun k =>
    (hf p.2 (k, M.na p.1.1 k)).1 (free k)
  choose c hc uniq using fun k => (ex k).exists.imp fun c hc => (⟨hc, fun c' h' => (ex k).unique h' hc⟩ :
    (f c = p.2 ∧ M.na c.1 k = M.na p.1.1 k) ∧ ∀ c', f c' = p.2 ∧ M.na c'.1 k = M.na p.1.1 k → c' = c)
  have notp : ∀ k, c k ≠ p.1 := by
    intro k h
    exact ne ((hc k).1.symm.trans (congrArg f h))
  have inj : Function.Injective c := by
    intro k k' h
    by_contra q
    have two : (M.na (c k).1 k, M.na (c k).1 k') = (M.na p.1.1 k, M.na p.1.1 k') := by
      rw [(hc k).2, h, (hc k').2]
    exact notp k (Subtype.ext ((WeightsProof.bij M q).injective two))
  have e : (univ.filter fun c' : E => f c' = p.2 ∧ ∃ k, M.na c'.1 k = M.na p.1.1 k) = univ.image c := by
    ext c'
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨a, k, b⟩
      exact ⟨k, (uniq k c' ⟨a, b⟩).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(hc k).1, k, (hc k).2⟩
  unfold D
  rw [e, card_insert_of_notMem, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  rw [mem_image]
  rintro ⟨k, -, h⟩
  exact notp k h

theorem sumN (card : Fintype.card ι = M.n) (f : E → ι) (hf : IsCompletion M.L E U f) (T : Finset E) :
    ∑ e ∈ T, ((av M E U f T e).card : ℝ) ≤ T.card + HH M E U f T := by
  have one : ∀ e ∈ T, (av M E U f T e).card ≤
      1 + (((Q M E U f).filter fun p => D M E f p ⊆ T).filter fun p => p.1 = e).card := by
    intro e he
    have sub : av M E U f T e ⊆ insert (f e)
        ((((Q M E U f).filter fun p => D M E f p ⊆ T).filter fun p => p.1 = e).image Prod.snd) := by
      intro j hj
      obtain ⟨free, hidden⟩ := (mem_filter.1 hj).2
      rw [mem_insert]
      by_cases q : j = f e
      · exact Or.inl q
      refine Or.inr (mem_image.2 ⟨(e, j), mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, q, free⟩, ?_⟩,
        rfl⟩, rfl⟩)
      intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact he
      obtain ⟨a, k, b⟩ := (mem_filter.1 hc).2
      by_contra out
      exact hidden c out a k b
    refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
    rw [add_comm]
    exact Nat.add_le_add_left card_image_le 1
  have s := sum_le_sum one
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at s
  have fib : ∑ e ∈ T, (((Q M E U f).filter fun p => D M E f p ⊆ T).filter fun p => p.1 = e).card ≤
      ((Q M E U f).filter fun p => D M E f p ⊆ T).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  unfold HH
  exact_mod_cast s.trans (Nat.add_le_add_left fib _)

theorem sumH (f : E → ι) (hf : IsCompletion M.L E U f) (T : Finset E) :
    ∑ e ∈ T, HH M E U f (T.erase e) = HH M E U f T * ((T.card : ℝ) - 4) := by
  unfold HH
  have e1 : ∀ e ∈ T, (((Q M E U f).filter fun p => D M E f p ⊆ T.erase e).card : ℝ) =
      ∑ p ∈ (Q M E U f).filter (fun p => D M E f p ⊆ T), if e ∉ D M E f p then (1 : ℝ) else 0 := by
    intro e _
    rw [sum_boole, filter_filter]
    congr 2
    exact filter_congr fun p _ => by rw [subset_erase]
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ p ∈ (Q M E U f).filter (fun p => D M E f p ⊆ T),
      ∑ e ∈ T, (if e ∉ D M E f p then (1 : ℝ) else 0) = (T.card : ℝ) - 4 := by
    intro p hp
    obtain ⟨pQ, sub⟩ := mem_filter.1 hp
    rw [sum_boole, filter_notMem_eq_sdiff, card_sdiff_of_subset sub, card_D M E U f hf p pQ,
      Nat.cast_sub (by rw [← card_D M E U f hf p pQ]; exact card_le_card sub)]
    norm_num
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul]

/-- The bound given by the recursion. -/
theorem log_le (card : Fintype.card ι = M.n) (pos : 0 < (univ.filter fun f : E → ι => IsCompletion M.L E U f).card) :
    Real.log (univ.filter fun f : E → ι => IsCompletion M.L E U f).card ≤
      Bs M.n E.card E.card + As M.n E.card E.card * ((E.card : ℝ) * M.n) ∨ As M.n E.card E.card < 0 := by
  rcases lt_or_ge (As M.n E.card E.card) 0 with neg | As0
  · exact Or.inr neg
  left
  set Φ := univ.filter fun f : E → ι => IsCompletion M.L E U f with hΦ
  have h := entropy M.n E.card Φ (fun f T e => (av M E U f T e).card) (HH M E U)
    (fun T e he P PΦ ag f hf => by
      refine card_le_card fun j hj => ?_
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hj
      have comp := (mem_filter.1 (PΦ hg)).2
      refine mem_filter.2 ⟨mem_univ _, fun k h => ?_, fun c hc q k h => ?_⟩
      · exact (comp (g e) (k, M.na e.1 k)).2 h e rfl rfl
      · have gc : g c = g e := (ag g hg f hf c hc).trans q
        by_cases out : (k, M.na e.1 k) ∈ U (g e)
        · exact (comp (g e) (k, M.na e.1 k)).2 out e rfl rfl
        have u := ((comp (g e) (k, M.na e.1 k)).1 out).unique (y₁ := c) (y₂ := e) ⟨gc, h⟩ ⟨rfl, rfl⟩
        exact hc (u ▸ he))
    (fun f hf T => sumN M E U card f (mem_filter.1 hf).2 T)
    (fun f hf T => sumH M E U f (mem_filter.1 hf).2 T)
    E.card univ (by rw [card_univ, Fintype.card_coe]) Φ Subset.rfl
    (fun f _ g _ x hx => absurd (mem_univ x) hx)
  have P0 : (0 : ℝ) < Φ.card := by exact_mod_cast pos
  have bound : ∀ f ∈ Φ, Bs M.n E.card E.card + As M.n E.card E.card * HH M E U f univ ≤
      Bs M.n E.card E.card + As M.n E.card E.card * ((E.card : ℝ) * M.n) := by
    intro f _
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ As0)
    unfold HH
    have a : ((Q M E U f).filter fun p => D M E f p ⊆ univ).card ≤ E.card * M.n := by
      refine (card_le_univ _).trans_eq ?_
      rw [Fintype.card_prod, Fintype.card_coe, card]
    exact_mod_cast a
  have s := h.trans (sum_le_sum bound)
  rw [sum_const, nsmul_eq_mul] at s
  exact le_of_mul_le_mul_left s P0

end Completions

/-! ## The theorem -/

/-- The upper bound; of the conditions `Setting` only the numbers of indices and of missing cells are used. -/
theorem upperNames (K : ℕ) : ∃ C : ℝ, ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] (E : Finset M.Cell)
    (U : ι → Finset M.Nam), Fintype.card ι = M.n → (∀ v, M.deg Eᶜ v ≤ K) → 0 < numCompletions M.L E U →
      Real.log (numCompletions M.L E U) ≤ (M.n : ℝ) ^ 2 * (Real.log M.n - 3) + C * (M.n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
  set n0 := max 21 (K + 20) with hn0
  set C0 : ℝ := (n0 : ℝ) ^ 2 * (Real.log n0 + 3) with hC0
  have C00 : 0 ≤ C0 := by
    have := Real.log_natCast_nonneg n0
    rw [hC0]; positivity
  refine ⟨200 + C0, fun M ι _ _ E U card few num => ?_⟩
  have eq : numCompletions M.L E U = (univ.filter fun f : E → ι => IsCompletion M.L E U f).card := by
    unfold numCompletions
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [eq] at num ⊢
  set Φ := univ.filter fun f : E → ι => IsCompletion M.L E U f with hΦ
  set n := M.n with hn
  set m := E.card with hm
  have mle : m ≤ n ^ 2 := by
    refine (card_le_univ E).trans_eq ?_
    rw [Fintype.card_prod, sq]
  have trivialb : Real.log Φ.card ≤ (m : ℝ) * Real.log n := by
    have a : Φ.card ≤ n ^ m := by
      refine (card_le_univ _).trans_eq ?_
      rw [Fintype.card_fun, Fintype.card_coe, card]
    have b : (Φ.card : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast a
    exact (Real.log_le_log (by exact_mod_cast num) b).trans_eq (Real.log_pow _ _)
  rcases Nat.eq_zero_or_pos n with nz | npos
  · have mz : m = 0 := by
      have := mle
      rw [nz] at this
      simpa using this
    rw [mz] at trivialb
    rw [nz]
    have e : (0 : ℝ) ^ (2 - 1 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    push_cast at trivialb ⊢
    rw [e]
    simpa using trivialb
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast npos
  have pow1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - 1 / 4 : ℝ) := Real.one_le_rpow nR (by norm_num)
  have ln0 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have mR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast mle
  by_cases small : n < n0
  · have a : (m : ℝ) * Real.log n ≤ (n : ℝ) ^ 2 * (Real.log n - 3) + C0 := by
      have b : (n : ℝ) ≤ n0 := by exact_mod_cast small.le
      have c : Real.log n ≤ Real.log n0 := Real.log_le_log (by linarith) b
      have d : (n : ℝ) ^ 2 ≤ (n0 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) b 2
      have h1 := mul_le_mul_of_nonneg_right mR ln0
      have h2 : (n : ℝ) ^ 2 * 3 ≤ (n0 : ℝ) ^ 2 * 3 := mul_le_mul_of_nonneg_right d (by norm_num)
      have h3 : 0 ≤ (n0 : ℝ) ^ 2 * Real.log n0 := mul_nonneg (sq_nonneg _) (ln0.trans c)
      rw [hC0]; linarith
    have b : C0 ≤ (200 + C0) * (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left pow1 (show (0 : ℝ) ≤ 200 + C0 by linarith)
      linarith
    linarith
  have n21 : 21 ≤ n := le_trans (le_max_left _ _) (not_lt.1 small)
  have nK : K + 20 ≤ n := le_trans (le_max_right _ _) (not_lt.1 small)
  have m12 : 12 ≤ m := by
    have miss : n ^ 2 ≤ m + n * K := by
      have c := card_add_card_compl E
      have cn : Fintype.card M.Cell = n ^ 2 := by rw [Fintype.card_prod, sq]
      rw [cn, ← hm] at c
      have few : Eᶜ.card ≤ n * K := by
        have e : Eᶜ.card = ∑ x : M.α, M.deg Eᶜ (0, x) := by
          unfold Model.deg
          exact card_eq_sum_card_fiberwise (f := fun e : M.Cell => M.na e 0) fun _ _ => mem_univ _
        rw [e]
        refine (sum_le_sum fun x _ => few (0, x)).trans ?_
        rw [sum_const, card_univ, smul_eq_mul]
      omega
    have : n * K + n * 20 ≤ n ^ 2 := by
      rw [sq, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ nK
    omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have m12R : (12 : ℝ) ≤ m := by exact_mod_cast m12
  have n0' : (0 : ℝ) < n := by linarith
  -- the coefficient of `H`
  have f4 : 0 < ff (m : ℝ) := by
    unfold ff
    have a : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have b : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    have c : (0 : ℝ) < (m : ℝ) - 3 := by linarith
    positivity
  have term : ∀ i ∈ Icc 1 m, 0 ≤ ((i : ℝ) - 1) * (i - 2) * (i - 3) / Y n m i ∧
      ((i : ℝ) - 1) * (i - 2) * (i - 3) / Y n m i ≤ (m : ℝ) ^ 3 / n := by
    intro i hi
    obtain ⟨i1, im⟩ := mem_Icc.1 hi
    have Yp := Y_pos n m i
    have prod : 0 ≤ ((i : ℝ) - 1) * (i - 2) * (i - 3) ∧ ((i : ℝ) - 1) * (i - 2) * (i - 3) ≤ (i : ℝ) ^ 3 := by
      rcases lt_or_ge i 4 with q | q
      · have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
      · have : (4 : ℝ) ≤ i := by exact_mod_cast q
        have a : (0 : ℝ) ≤ (i : ℝ) - 1 := by linarith
        have b : (0 : ℝ) ≤ (i : ℝ) - 2 := by linarith
        have c : (0 : ℝ) ≤ (i : ℝ) - 3 := by linarith
        refine ⟨mul_nonneg (mul_nonneg a b) c, ?_⟩
        rw [pow_succ, sq]
        exact mul_le_mul (mul_le_mul (by linarith) (by linarith) b (by linarith)) (by linarith) c (by positivity)
    refine ⟨div_nonneg prod.1 Yp.le, ?_⟩
    rw [div_le_div_iff₀ Yp n0']
    have e : (m : ℝ) ^ 3 * Y n m i = (m : ℝ) ^ 3 + n * (i : ℝ) ^ 3 := by
      unfold Y
      have := m0.ne'
      field_simp
    rw [e]
    have a := mul_le_mul_of_nonneg_right prod.2 n0'.le
    have b : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    linarith
  have S4 := As_eq n m m
  have S0 : 0 ≤ As n m m * ff m := S4 ▸ sum_nonneg fun i hi => (term i hi).1
  have As0 : 0 ≤ As n m m := nonneg_of_mul_nonneg_left S0 f4
  have Sle : As n m m * ff m ≤ (m : ℝ) ^ 4 / n := by
    rw [S4]
    refine (sum_le_sum fun i hi => (term i hi).2).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  have AH : As n m m * ((m : ℝ) * n) ≤ (m : ℝ) + 12 := by
    have a : As n m m * ((m : ℝ) * n) * ff m ≤ (m : ℝ) ^ 5 := by
      have e : As n m m * ((m : ℝ) * n) * ff m = (As n m m * ff m) * (m * n) := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_right Sle (by positivity)).trans (le_of_eq ?_)
      have := n0'.ne'
      field_simp
    have b : (m : ℝ) ^ 5 ≤ ((m : ℝ) + 12) * ff m := by
      have c : (0 : ℝ) ≤ 6 * (m : ℝ) ^ 3 - 61 * (m : ℝ) ^ 2 + 126 * m - 72 := by
        have d : 0 ≤ (m : ℝ) ^ 2 * (6 * m - 61) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
      have e : ((m : ℝ) + 12) * ff m - (m : ℝ) ^ 5 =
          (m : ℝ) * (6 * (m : ℝ) ^ 3 - 61 * (m : ℝ) ^ 2 + 126 * m - 72) := by
        unfold ff; ring
      have := mul_nonneg m0.le c
      linarith
    exact le_of_mul_le_mul_right (a.trans b) f4
  have main : Real.log Φ.card ≤ Bs n m m + As n m m * ((m : ℝ) * n) := by
    rcases log_le M E U card num with h | h
    · exact h
    · exact absurd h (not_lt.2 As0)
  -- the sum of the logarithms
  have third : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos n0' _
  set w : ℝ := (m : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) with hw
  have w0 : 0 ≤ w := by positivity
  have each : ∀ i ∈ Icc 1 m, Real.log (Y n m i) + 1 / Y n m i ≤
      Real.log n + 3 * (Real.log i - Real.log m) + 4 * w * (1 / i) := by
    intro i hi
    have i0 : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.1 hi).1
    set x : ℝ := w / i with hx
    have x0 : 0 < x := by
      have : 0 < w := div_pos m0 third
      positivity
    have x3 : x ^ 3 = (m : ℝ) ^ 3 / (n * (i : ℝ) ^ 3) := by
      have c : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul n0'.le]; norm_num
      rw [hx, hw, div_pow, div_pow, c, div_div]
    set z : ℝ := n * ((i : ℝ) / m) ^ 3 with hz
    have z0 : 0 < z := by positivity
    have zx : x ^ 3 * z = 1 := by
      rw [x3, hz]
      have := m0.ne'
      have := i0.ne'
      have := n0'.ne'
      field_simp
    have Ye : Y n m i = z * (1 + x ^ 3) := by
      have : z * (1 + x ^ 3) = z + x ^ 3 * z := by ring
      rw [this, zx, add_comm]; rfl
    have p : (0 : ℝ) < 1 + x ^ 3 := by positivity
    have lz : Real.log z = Real.log n + 3 * (Real.log i - Real.log m) := by
      rw [hz, Real.log_mul n0'.ne' (by positivity), Real.log_pow, Real.log_div i0.ne' m0.ne']
      norm_num
    have l1 : Real.log (1 + x ^ 3) ≤ 3 * x := by
      have a : (1 : ℝ) + x ^ 3 ≤ (1 + x) ^ 3 := by
        have b : (1 + x) ^ 3 = 1 + x ^ 3 + (3 * x + 3 * x ^ 2) := by ring
        have c : (0 : ℝ) ≤ 3 * x + 3 * x ^ 2 := by positivity
        linarith
      refine (Real.log_le_log p a).trans ?_
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by positivity)
      push_cast
      linarith
    have l2 : 1 / Y n m i ≤ x := by
      rw [div_le_iff₀ (Y_pos n m i), Ye]
      have e : x * (z * (1 + x ^ 3)) = x * z + x * (x ^ 3 * z) := by ring
      rw [e, zx, mul_one]
      rcases le_or_gt 1 x with q | q
      · have := mul_nonneg x0.le z0.le; linarith
      have a : x ^ 3 ≤ x ^ 1 := pow_le_pow_of_le_one x0.le q.le (by norm_num)
      rw [pow_one] at a
      have b := mul_le_mul_of_nonneg_right a z0.le
      rw [zx] at b
      linarith
    have l3 : Real.log (Y n m i) = Real.log z + Real.log (1 + x ^ 3) := by
      rw [Ye, Real.log_mul z0.ne' p.ne']
    have e : 4 * w * (1 / (i : ℝ)) = 4 * x := by rw [hx]; ring
    rw [l3, lz, e]
    linarith
  have Bm : Bs n m m ≤ (m : ℝ) * Real.log n + 3 * (Real.log m - m + 1) + 4 * w * (1 + Real.log m) - m := by
    rw [Bs_eq]
    have s := sum_le_sum each
    have l : ∑ i ∈ Icc 1 m, (Real.log (Y n m i) - 1 + 1 / Y n m i) =
        ∑ i ∈ Icc 1 m, (Real.log (Y n m i) + 1 / Y n m i) - m := by
      have c : (m : ℝ) = ∑ _i ∈ Icc 1 m, (1 : ℝ) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
      conv_rhs => arg 2; rw [c]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have r : ∑ i ∈ Icc 1 m, (Real.log n + 3 * (Real.log i - Real.log m) + 4 * w * (1 / i)) =
        m * Real.log n + 3 * (∑ i ∈ Icc 1 m, Real.log i - m * Real.log m) + 4 * w * ∑ i ∈ Icc 1 m, (1 : ℝ) / i := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, sum_const,
        Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    rw [l]
    rw [r] at s
    have a := logfact m (by omega)
    have b := mul_le_mul_of_nonneg_left (harm m) (show 0 ≤ 4 * w by positivity)
    linarith
  -- the error
  have l3 : 3 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le n0']
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have a : Real.exp 1 ^ 3 ≤ 2.72 ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 3
    have b : (21 : ℝ) ≤ n := by exact_mod_cast n21
    have c : (2.72 : ℝ) ^ 3 ≤ 21 := by norm_num
    linarith
  have lm : Real.log m ≤ 2 * Real.log n := by
    have a := Real.log_le_log m0 mR
    rw [Real.log_pow] at a
    exact_mod_cast a
  have u : Real.log n ≤ 12 * (n : ℝ) ^ (1 / 12 : ℝ) := by
    have a := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos n0' (1 / 12 : ℝ))
    rw [Real.log_rpow n0'] at a
    linarith
  set v : ℝ := (n : ℝ) ^ (1 / 12 : ℝ) with hv
  have v1 : 1 ≤ v := Real.one_le_rpow nR (by norm_num)
  have wle : w ≤ (n : ℝ) ^ (5 / 3 : ℝ) := by
    rw [hw, div_le_iff₀ third, ← Real.rpow_add n0']
    norm_num
    exact mR
  have prod : (n : ℝ) ^ (5 / 3 : ℝ) * v = (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
    rw [hv, ← Real.rpow_add n0']; norm_num
  have vP : v ≤ (n : ℝ) ^ (2 - 1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le nR (by norm_num)
  have e1 : 4 * w * (1 + Real.log m) ≤ 100 * (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
    have a : 1 + Real.log m ≤ 25 * v := by linarith
    have b := mul_le_mul wle a (by have := Real.log_natCast_nonneg m; linarith) (by positivity)
    have c : (n : ℝ) ^ (5 / 3 : ℝ) * (25 * v) = 25 * (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
      rw [← prod]; ring
    rw [c] at b
    have d : 4 * w * (1 + Real.log m) = 4 * (w * (1 + Real.log m)) := by ring
    rw [d]; linarith
  have e2 : 3 * Real.log m + 15 ≤ 87 * (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by linarith
  have mn : (m : ℝ) * (Real.log n - 3) ≤ (n : ℝ) ^ 2 * (Real.log n - 3) :=
    mul_le_mul_of_nonneg_right mR (by linarith)
  have extra : 0 ≤ C0 * (n : ℝ) ^ (2 - 1 / 4 : ℝ) := mul_nonneg C00 (by linarith)
  have e3 : (200 + C0) * (n : ℝ) ^ (2 - 1 / 4 : ℝ) =
      200 * (n : ℝ) ^ (2 - 1 / 4 : ℝ) + C0 * (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by ring
  rw [e3]
  linarith

theorem upperCompletion : UpperCompletion := by
  intro K
  obtain ⟨C, h⟩ := upperNames K
  exact ⟨C, fun M ι _ _ E U S num => h M ι E U S.card S.name_le num⟩

end Groups.UpperProof
