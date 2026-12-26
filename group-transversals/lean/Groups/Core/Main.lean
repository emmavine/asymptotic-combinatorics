module

public import Groups.Core.Family

/-!
# The lower bound for every class of models which has paths

`StepCore` (statement in `Steps.lean`): section 9 of the article.
-/

@[expose] public section

namespace Groups.Cor

open Finset Filter Inst
open scoped Classical

/-! ## Counting -/

theorem subsets_le {β : Type} (G : Finset β) (m : ℕ) : (G.powerset.filter fun B => B.card ≤ m).card ≤ (G.card + 1) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    refine card_le_one.2 fun B hB B' hB' => ?_
    rw [card_eq_zero.1 (Nat.le_zero.1 (mem_filter.1 hB).2), card_eq_zero.1 (Nat.le_zero.1 (mem_filter.1 hB').2)]
  | succ m ih =>
    have sub : (G.powerset.filter fun B => B.card ≤ m + 1) ⊆ (G.powerset.filter fun B => B.card ≤ m) ∪ powersetCard (m + 1) G := by
      intro B hB
      obtain ⟨h1, h2⟩ := mem_filter.1 hB
      rcases Nat.lt_or_ge m B.card with h | h
      · exact mem_union_right _ (mem_powersetCard.2 ⟨mem_powerset.1 h1, by omega⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_powersetCard]
    have h1 : G.card.choose (m + 1) ≤ (G.card + 1) ^ m * G.card := by
      refine (Nat.choose_le_pow _ _).trans ?_
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    calc _ ≤ (G.card + 1) ^ m + (G.card + 1) ^ m * G.card := Nat.add_le_add ih h1
      _ = _ := by ring

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Finset M.Cell} {U : ι → Finset M.Nam}

/-- A completion contains few of the sets `A`. -/
theorem count_le {𝓜 : Finset (Finset (ι × M.Cell))} {m N : ℕ}
    (comp : ∀ A ∈ 𝓜, ∃ f : E → ι, IsCompletion M.L E U f ∧ ∀ p ∈ A, ∃ h : p.2 ∈ E, f ⟨p.2, h⟩ = p.1) (hN : E.card ≤ N)
    (hm : ∀ A ∈ 𝓜, E.card ≤ A.card + m) : 𝓜.card ≤ (N + 1) ^ m * numCompletions M.L E U := by
  rcases 𝓜.eq_empty_or_nonempty with e | ⟨A₀, hA₀⟩
  · rw [e, card_empty]; exact Nat.zero_le _
  have : Nonempty (E → ι) := ⟨(comp A₀ hA₀).choose⟩
  choose! f hf using comp
  have num : numCompletions M.L E U = (univ.filter fun f : E → ι => IsCompletion M.L E U f).card := by
    unfold numCompletions
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [num]
  refine card_le_mul_card_image_of_maps_to (f := f) (fun A hA => mem_filter.2 ⟨mem_univ _, (hf A hA).1⟩) _ fun g _ => ?_
  set G : Finset (ι × M.Cell) := univ.image fun e : E => (g e, e.1) with hG
  have cG : G.card ≤ E.card := card_image_le.trans (by rw [card_univ, Fintype.card_coe])
  have sub : ∀ A ∈ 𝓜.filter (fun A => f A = g), A ⊆ G := by
    intro A hA p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hA
    obtain ⟨h, e⟩ := (hf A h1).2 p hp
    refine mem_image.2 ⟨⟨p.2, h⟩, mem_univ _, Prod.ext ?_ rfl⟩
    rw [← h2]; exact e
  calc _ ≤ (G.powerset.filter fun B => B.card ≤ m).card := by
        refine card_le_card_of_injOn (fun A => G \ A) (fun A hA => ?_) fun A hA A' hA' e => ?_
        · refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset, ?_⟩
          have h1 := hm A (mem_filter.1 hA).1
          change (G \ A).card ≤ m
          rw [card_sdiff_of_subset (sub A hA)]; omega
        · have e : G \ A = G \ A' := e
          rw [← Finset.sdiff_sdiff_eq_self (sub A hA), e, Finset.sdiff_sdiff_eq_self (sub A' hA')]
    _ ≤ (G.card + 1) ^ m := subsets_le G m
    _ ≤ (N + 1) ^ m := Nat.pow_le_pow_left (by omega) m

/-! ## What is needed about `n` -/

structure Num (a C₁ C₂ : ℝ) (K n : ℕ) : Prop where
  two : 2 ≤ n
  bt : bb a n ≤ (n : ℝ) ^ (-(a / 26))
  tq : 6 * tt a n ≤ (n : ℝ) ^ (-(a / 26))
  kn : (K : ℝ) ≤ (n : ℝ) ^ (-(a / 26)) * n
  pn : pp a n * n + (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (-(a / 26)) * n
  c1 : C₁ * (n : ℝ) ^ (-(a / 26)) ≤ 1 / 50
  xi : 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ (n : ℝ) ^ (-(a / 26))
  x4 : 11 * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4) : ℝ)
  c2 : C₂ * (n : ℝ) ^ (-(a / 26)) * Real.log n ≤ 1
  sl : (n : ℝ) ^ (-(a / 26)) * Real.log n ≤ (n : ℝ) ^ (-(a / 27))

theorem ev_num {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) (C₁ C₂ : ℝ) (K : ℕ) : ∀ᶠ n : ℕ in atTop, Num a C₁ C₂ K n := by
  filter_upwards [eventually_ge_atTop 2,
    Labels.log_pow_mul_le 6 0 (show -a < -(a / 26) by linarith),
    Labels.log_pow_mul_le K 0 (show (0 : ℝ) < 1 - a / 26 by linarith),
    Labels.log_pow_mul_le 2 0 (show 1 - 4 * a < 1 - a / 26 by linarith),
    Labels.log_pow_mul_le 2 0 (show (2 / 3 : ℝ) < 1 - a / 26 by linarith),
    Labels.log_pow_mul_le (50 * C₁) 0 (show -(a / 26) < 0 by linarith),
    Labels.log_pow_mul_le 2 0 (show (-(1 / 3) : ℝ) < -(a / 26) by linarith),
    Labels.log_pow_mul_le 22 0 (show (-(1 / 3) : ℝ) < -(1 / 4) by norm_num),
    Labels.log_pow_mul_le C₂ 1 (show -(a / 26) < 0 by linarith),
    Labels.log_pow_mul_le 1 1 (show -(a / 26) < -(a / 27) by linarith)] with n n2 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have np : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have mv : ∀ x : ℝ, (n : ℝ) ^ x * n = (n : ℝ) ^ (1 + x) := fun x => by
    rw [← Real.rpow_add_one np.ne']; congr 1; ring
  simp only [pow_zero, pow_one, mul_one, one_mul, Real.rpow_zero] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have e26 : (1 : ℝ) + -(a / 26) = 1 - a / 26 := by ring
  refine ⟨n2, ?_, h1, ?_, ?_, by linarith, h6, by linarith, by linarith, by linarith⟩
  · unfold bb tt
    rw [← Real.rpow_natCast, ← Real.rpow_mul np.le]
    refine Real.rpow_le_rpow_of_exponent_le n1 ?_
    push_cast; linarith
  · rw [mv, e26]; exact h2
  · have e : pp a n * n = (n : ℝ) ^ (1 - 4 * a) := by
      unfold pp tt
      rw [← Real.rpow_natCast, ← Real.rpow_mul np.le, mv]; congr 1; push_cast; ring
    rw [e, mv, e26]; linarith

/-! ## The theorem -/

variable {d : Draw M ι} {P : ι → Finset M.Cell} {K : ℕ} {a : ℝ}

theorem third (np : (0 : ℝ) < M.n) : 2 * (M.n : ℝ) ^ (-(1 / 3) : ℝ) * M.n = 2 * (M.n : ℝ) ^ (2 / 3 : ℝ) := by
  rw [mul_assoc, ← Real.rpow_add_one np.ne']; norm_num

/-- For each name, the numbers of remaining indices and of remaining cells almost agree. -/
theorem im1 (B : Base K E U d P) (Sz : d.Sizes a) (np : (0 : ℝ) < M.n) (v : M.Nam) :
    |((univ.filter fun i : ι => (.inr (i, v) : Res M ι) ∈ RS E U d P).card : ℝ) -
      (univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ (.inl e : Res M ι) ∈ RS E U d P).card| ≤
      2 * (M.n : ℝ) ^ (-(1 / 3) : ℝ) * M.n := by
  have h1 := count_cells B v
  have h2 := count_indices B v
  have h3 := B.set.name v
  have h4 := abs_le.1 (Sz.cells v)
  have h5 := abs_le.1 (Sz.names v)
  have h1 : ((univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ (.inl e : Res M ι) ∈ RS E U d P).card : ℝ) +
    M.deg Eᶜ v + M.deg d.E₀ v + (∑ i, M.deg (P i) v : ℕ) = M.n := by exact_mod_cast h1
  have h2 : ((univ.filter fun i : ι => (.inr (i, v) : Res M ι) ∈ RS E U d P).card : ℝ) + (univ.filter fun i => v ∈ U i).card +
    (univ.filter fun i => v ∈ d.R i).card + (∑ i, M.deg (P i) v : ℕ) = M.n + (univ.filter fun i => v ∈ d.T i).card := by
    exact_mod_cast h2
  have h3 : (M.deg Eᶜ v : ℝ) = (univ.filter fun i => v ∈ U i).card := by exact_mod_cast h3
  rw [third np, abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- For each index, the numbers of remaining names of the three kinds almost agree. -/
theorem im2 (B : Base K E U d P) (Sz : d.Sizes a) (np : (0 : ℝ) < M.n) (i : ι) (k k' : Fin 3) :
    |((univ.filter fun x : M.α => (.inr (i, (k, x)) : Res M ι) ∈ RS E U d P).card : ℝ) -
      (univ.filter fun x : M.α => (.inr (i, (k', x)) : Res M ι) ∈ RS E U d P).card| ≤
      2 * (M.n : ℝ) ^ (-(1 / 3) : ℝ) * M.n := by
  have h1 := count_names B i k
  have h2 := count_names B i k'
  rw [B.set.kind i k] at h1
  rw [B.set.kind i k'] at h2
  have h4 := abs_le.1 (Sz.classes i k)
  have h5 := abs_le.1 (Sz.classes i k')
  have h1 : ((univ.filter fun x : M.α => (.inr (i, (k, x)) : Res M ι) ∈ RS E U d P).card : ℝ) +
    ((U i).filter fun v => v.1 = 0).card + ((d.R i).filter fun v => v.1 = k).card + (P i).card =
      M.n + ((d.T i).filter fun v => v.1 = k).card := by exact_mod_cast h1
  have h2 : ((univ.filter fun x : M.α => (.inr (i, (k', x)) : Res M ι) ∈ RS E U d P).card : ℝ) +
    ((U i).filter fun v => v.1 = 0).card + ((d.R i).filter fun v => v.1 = k').card + (P i).card =
      M.n + ((d.T i).filter fun v => v.1 = k').card := by exact_mod_cast h2
  rw [third np, abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

set_option maxHeartbeats 1000000 in
theorem stepCore : StepCore := by
  intro HC HW HG HI
  have ha : Small (1 / 10 ^ 7) := ⟨by norm_num, le_rfl⟩
  obtain ⟨a, haa⟩ : ∃ a : ℝ, a = 1 / 10 ^ 7 := ⟨_, rfl⟩
  rw [← haa] at ha
  obtain ⟨CW, HW⟩ := family HW
  obtain ⟨CG, nG, HG⟩ := greedyAt HG ha
  obtain ⟨Ck, HI⟩ := HI a ha
  refine ⟨a / 27, by linarith [ha.1], Ck, fun Cp K => ?_⟩
  obtain ⟨CI₀, nI, HI⟩ := HI Cp K
  obtain ⟨nC, HC⟩ := HC a ha K
  -- the constants
  obtain ⟨CI, hCI⟩ : ∃ CI : ℝ, CI = max CI₀ 0 := ⟨_, rfl⟩
  have CI0 : 0 ≤ CI := by rw [hCI]; exact le_max_right _ _
  have CIle : CI₀ ≤ CI := by rw [hCI]; exact le_max_left _ _
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 6 + 4 * CI := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = max 1 CW * C₁ := ⟨_, rfl⟩
  obtain ⟨CG', hCG⟩ : ∃ CG' : ℝ, CG' = max CG 0 := ⟨_, rfl⟩
  have CG0 : 0 ≤ CG' := by rw [hCG]; exact le_max_right _ _
  have CGle : CG ≤ CG' := by rw [hCG]; exact le_max_left _ _
  have C₁1 : 1 ≤ C₁ := by rw [hC₁]; linarith
  have C₂1 : C₁ ≤ C₂ := by rw [hC₂]; exact le_mul_of_one_le_left (by linarith) (le_max_left _ _)
  have C₂W : CW * C₁ ≤ C₂ := by rw [hC₂]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev_num ha.1 (ha.2.trans (by norm_num)) C₁ C₂ K)
  refine ⟨4 * CG' * C₂, max (max n₀ nG) (max nI nC), ?_⟩
  intro M hn HP ι _ _ E U SE bal
  have N := hn₀ M.n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have G := HG M.n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  obtain ⟨d, V, Sz, Cl⟩ := HC M ι E U ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) SE
  obtain ⟨P, I⟩ := HI M ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) HP ι E U d SE V Sz
  have np : (0 : ℝ) < M.n := by exact_mod_cast (by have := N.two; omega : 0 < M.n)
  have n1 : (1 : ℝ) ≤ M.n := by exact_mod_cast (by have := N.two; omega : 1 ≤ M.n)
  have n2 : (2 : ℝ) ≤ M.n := by exact_mod_cast N.two
  have B : Base K E U d P := ⟨SE, V, I.cells, I.disj, I.zero, I.two, I.one⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (M.n : ℝ) ^ (-(a / 26)) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have sqr : Real.sqrt (qq a M.n) = s := by
    have : qq a M.n = s * s := by unfold qq; rw [hs, ← Real.rpow_add np]; congr 1; ring
    rw [this, Real.sqrt_mul_self s0.le]
  have Nbt := N.bt; have Ntq := N.tq; have Nkn := N.kn; have Npn := N.pn; have Nc1 := N.c1; have Nxi := N.xi
  have Nc2 := N.c2; have Nsl := N.sl
  rw [← hs] at Nbt Ntq Nkn Npn Nc1 Nxi Nc2 Nsl
  have sn0 : 0 ≤ s * M.n := by positivity
  have CIs : CI₀ * Real.sqrt (qq a M.n) * M.n ≤ CI * (s * M.n) := by
    rw [sqr, mul_assoc]; exact mul_le_mul_of_nonneg_right CIle sn0
  have tn : 6 * tt a M.n * M.n ≤ s * M.n := mul_le_mul_of_nonneg_right Ntq np.le
  have X := miss B (e₀ := ⌊s * M.n⌋₊) (r := ⌊s * M.n⌋₊) (pc := ⌊CI * (s * M.n)⌋₊) (pn := ⌊CI * (s * M.n)⌋₊)
    (fun v => Nat.le_floor (by have := (abs_le.1 (Sz.cells v)).2; linarith))
    (fun v => Nat.le_floor (((Nat.cast_le.2 (card_le_card fun i hi =>
      mem_filter.2 ⟨mem_univ _, mem_union_left _ (mem_filter.1 hi).2⟩)).trans (Sz.le_name v)).trans tn))
    (fun i => Nat.le_floor (((Nat.cast_le.2 (card_le_card subset_union_left)).trans (Sz.le_class i)).trans tn))
    (fun i => Nat.le_floor ((I.size_class i).trans CIs)) (fun v => Nat.le_floor ((I.size_name v).trans CIs))
  have f1 : (⌊s * M.n⌋₊ : ℝ) ≤ s * M.n := Nat.floor_le sn0
  have f2 : (⌊CI * (s * M.n)⌋₊ : ℝ) ≤ CI * (s * M.n) := Nat.floor_le (mul_nonneg CI0 sn0)
  have CIsn : 0 ≤ CI * (s * M.n) := mul_nonneg CI0 sn0
  have L1 : 0 < Real.log M.n := Real.log_pos (by linarith)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = C₂ * s := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; exact mul_nonneg (by linarith) s0.le
  obtain ⟨𝓜, g1, g2⟩ := HW M ι E U d P K _ _ _ a CG (C₁ * s) (2 * (M.n : ℝ) ^ (-(1 / 3) : ℝ)) θ G B X (by have := N.two; omega)
    (by positivity) (Nxi.trans (le_mul_of_one_le_left s0.le C₁1)) Nc1 (by
      push_cast
      have e : C₁ * s * M.n = 6 * (s * M.n) + 4 * (CI * (s * M.n)) := by rw [hC₁]; ring
      rw [e]; linarith) (by
      push_cast
      have e : C₁ * s * M.n = 6 * (s * M.n) + 4 * (CI * (s * M.n)) := by rw [hC₁]; ring
      rw [e]
      have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith) (im1 B Sz np) (im2 B Sz np) N.x4 (by rw [hθ]; exact mul_le_mul_of_nonneg_right C₂1 s0.le)
    (by rw [hθ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right C₂W s0.le)
    (Nbt.trans (by rw [hθ]; exact le_mul_of_one_le_left s0.le (C₁1.trans C₂1))) (by rw [hθ]; exact Nc2)
    (by unfold bb tt; positivity) N.two
  -- the counting
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊CG' * θ * (M.n : ℝ) ^ 2⌋₊ := ⟨_, rfl⟩
  have m1 : (m : ℝ) ≤ CG' * θ * (M.n : ℝ) ^ 2 := by rw [hm]; exact Nat.floor_le (by positivity)
  have cE : E.card ≤ M.n ^ 2 := by
    refine (card_le_univ E).trans (le_of_eq ?_)
    rw [Fintype.card_prod, sq]
  have cnt := count_le (E := E) (U := U) (N := M.n ^ 2) (m := m)
    (fun A hA => complete B (g2 A hA).1 bal Cl I (g2 A hA).2.2.1 (g2 A hA).2.2.2) cE (fun A hA => by
      have h1 := (g2 A hA).2.1
      have h2 : (E.card : ℝ) ≤ (M.n : ℝ) ^ 2 := by exact_mod_cast cE
      have h3 : CG * θ * (M.n : ℝ) ^ 2 ≤ CG' * θ * (M.n : ℝ) ^ 2 := by gcongr
      have h4 : E.card - A.card ≤ m := by
        rw [hm]
        refine Nat.le_floor ?_
        rcases Nat.le_total A.card E.card with q | q
        · rw [Nat.cast_sub q]; linarith
        · rw [Nat.sub_eq_zero_of_le q, Nat.cast_zero]; positivity
      omega)
  have pos𝓜 : (0 : ℝ) < 𝓜.card := (Real.exp_pos _).trans_le g1
  have cnt' : (𝓜.card : ℝ) ≤ ((M.n : ℝ) ^ 2 + 1) ^ m * numCompletions M.L E U := by exact_mod_cast cnt
  have posN : 0 < numCompletions M.L E U := by
    rcases Nat.eq_zero_or_pos (numCompletions M.L E U) with z | z
    · rw [z, Nat.cast_zero, mul_zero] at cnt'; linarith
    · exact z
  refine ⟨posN, ?_⟩
  have posN' : (0 : ℝ) < numCompletions M.L E U := by exact_mod_cast posN
  have l1 := (Real.le_log_iff_exp_le pos𝓜).2 g1
  have l2 := Real.log_le_log pos𝓜 cnt'
  rw [Real.log_mul (by positivity) posN'.ne', Real.log_pow] at l2
  have l3 : Real.log ((M.n : ℝ) ^ 2 + 1) ≤ 3 * Real.log M.n := by
    have : (M.n : ℝ) ^ 2 + 1 ≤ (M.n : ℝ) ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left n2 (sq_nonneg (M.n : ℝ))]
    refine (Real.log_le_log (by positivity) this).trans (le_of_eq ?_)
    rw [Real.log_pow]; norm_num
  have l4 : (m : ℝ) * Real.log ((M.n : ℝ) ^ 2 + 1) ≤ CG' * θ * (M.n : ℝ) ^ 2 * (3 * Real.log M.n) :=
    mul_le_mul m1 l3 (Real.log_nonneg (by nlinarith)) (by positivity)
  have l5 : CG * θ * (M.n : ℝ) ^ 2 * Real.log M.n ≤ CG' * θ * (M.n : ℝ) ^ 2 * Real.log M.n := by gcongr
  have l6 : 4 * (CG' * θ * (M.n : ℝ) ^ 2 * Real.log M.n) ≤ 4 * CG' * C₂ * (M.n : ℝ) ^ (2 - a / 27) := by
    have e1 : (M.n : ℝ) ^ (2 - a / 27) = (M.n : ℝ) ^ 2 * (M.n : ℝ) ^ (-(a / 27)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add np]; congr 1
    have e2 : 4 * (CG' * θ * (M.n : ℝ) ^ 2 * Real.log M.n) = 4 * CG' * C₂ * (M.n : ℝ) ^ 2 * (s * Real.log M.n) := by
      rw [hθ]; ring
    have C₂0 : 0 ≤ C₂ := by linarith
    have p := mul_le_mul_of_nonneg_left Nsl (show 0 ≤ 4 * CG' * C₂ * (M.n : ℝ) ^ 2 by positivity)
    rw [e1, e2]
    exact p.trans (le_of_eq (by ring))
  linarith

end Groups.Cor
