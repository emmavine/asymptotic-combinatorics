module

public import Groups.Assembly
public import Groups.General
public import Groups.Final.Group
public import Groups.Final.Chromatic
public import Groups.PathsGroup.Main
public import Groups.Final.Prescribed
public import Groups.Final.PartialMain

/-!
# All finite groups: the assembly and the main theorem

No hypothesis is left. `TheoremMain` (`StatementMain.lean`) unites the statements about groups, with one exponent `c`; the
existence and its converse are stated explicitly.
-/

@[expose] public section

namespace Groups

open Filter

theorem resultsGroup : ResultsGroup where
  paths := PG.pathsGroup
  completion := GroupProof.stepCompletionGroup
  count := GroupProof.stepCountGroup
  chromatic := ChromaticProof.stepChromatic

/-- **Completion, all finite groups.** -/
theorem completion : TheoremCompletion := completion_of results resultsGroup

/-- **Finite groups** whose elements have a trivial product in the abelianization. -/
theorem group : TheoremGroup := group_of results resultsGroup

/-- **The chromatic number** of the table of a large group. -/
theorem chromatic : TheoremChromatic := chromatic_of results resultsGroup

/-- A smaller exponent and a larger constant. -/
theorem estimateN_mono {c c' C C' : ℝ} {n N : ℕ} (hn : 1 ≤ n) (hc : c' ≤ c) (hC : C ≤ C') (h0 : 0 ≤ C')
    (h : EstimateN c C n N) : EstimateN c' C' n N := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold EstimateN at *
  calc _ ≤ C * (n : ℝ) ^ (2 - c) := h
    _ ≤ C' * (n : ℝ) ^ (2 - c) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)
    _ ≤ C' * (n : ℝ) ^ (2 - c') := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 (by linarith)) h0

/-- The estimate contains the existence, for `n` large. -/
theorem pos_of_estimateN {c : ℝ} (hc : 0 < c) (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, EstimateN c C n N → 0 < N := by
  filter_upwards [eventually_ge_atTop 1, Labels.log_ge 4,
    ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C] with n n1 l hC N h
  by_contra q
  have q : N = 0 := by omega
  have np : (0 : ℝ) < n := by exact_mod_cast n1
  unfold EstimateN at h
  rw [q, Nat.cast_zero, Real.log_zero, zero_sub, abs_neg] at h
  have h1 : (n : ℝ) ^ 2 * 1 ≤ (n : ℝ) ^ 2 * (Real.log n - 3) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have x0 : 0 < (n : ℝ) ^ (2 - c) := Real.rpow_pos_of_pos np _
  have h2 : C * (n : ℝ) ^ (2 - c) < (n : ℝ) ^ c * (n : ℝ) ^ (2 - c) := mul_lt_mul_of_pos_right hC x0
  have h3 : (n : ℝ) ^ c * (n : ℝ) ^ (2 - c) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add np, ← Real.rpow_natCast]; congr 1; push_cast; ring
  linarith [le_abs_self ((n : ℝ) ^ 2 * (Real.log n - 3))]

theorem main : TheoremMain := by
  obtain ⟨c₁, p₁, h₁⟩ := completion
  obtain ⟨c₂, p₂, C₂, n₂, h₂⟩ := group
  have l₁ : min (min c₁ c₂) (1 / 4) ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : min (min c₁ c₂) (1 / 4) ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨min (min c₁ c₂) (1 / 4), lt_min (lt_min p₁ p₂) (by norm_num), fun K => ?_, ?_, fun K => ?_, ?_⟩
  · obtain ⟨C, n₀, h⟩ := h₁ K
    obtain ⟨m, hm⟩ := eventually_atTop.1 (pos_of_estimateN p₁ C)
    refine ⟨max C 0, max n₀ m, fun G _ _ ι _ E U hn gaps => ?_⟩
    have est := h G ι E U ((le_max_left _ _).trans hn) gaps
    refine ⟨⟨fun pos i => ?_, fun b => hm _ ((le_max_right _ _).trans hn) _ (est b)⟩, fun b =>
      estimateN_mono Fintype.card_pos l₁ (le_max_left _ _) (le_max_right _ _) (est b)⟩
    obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.1 pos).1
    exact theoremBalance G ι E U f hf i
  · obtain ⟨m, hm⟩ := eventually_atTop.1 (pos_of_estimateN p₂ C₂)
    refine ⟨max C₂ 0, max n₂ m, fun G _ _ hn => ?_⟩
    have est : ∏ g : G, Abelianization.of g = 1 → EstimateN c₂ C₂ (Nat.card G) (numDecomp fun x y : G => x * y) :=
      h₂ G ((le_max_left _ _).trans hn)
    have cardG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
    refine ⟨⟨fun pos => ?_, fun b => hm _ (by rw [cardG]; exact (le_max_right _ _).trans hn) _ (est b)⟩, fun b =>
      estimateN_mono (by rw [cardG]; exact Fintype.card_pos) l₂ (le_max_left _ _) (le_max_right _ _) (est b)⟩
    by_contra q
    rw [no_decomp_of_obstruction G q] at pos
    exact absurd pos (lt_irrefl 0)
  · obtain ⟨C, n₀, h⟩ := h₁ K
    obtain ⟨m, hm⟩ := eventually_atTop.1 (pos_of_estimateN p₁ C)
    refine ⟨max C 0, max n₀ m, fun G _ _ ι _ F hn s P => ?_⟩
    obtain ⟨E, U, gaps, bal, e⟩ := PrescribedProof.to_completion s P
    have est := h G ι E U ((le_max_left _ _).trans hn) gaps bal
    rw [e]
    exact ⟨hm _ ((le_max_right _ _).trans hn) _ est,
      estimateN_mono Fintype.card_pos l₁ (le_max_left _ _) (le_max_right _ _) est⟩
  · obtain ⟨n₃, h₃⟩ := chromatic
    obtain ⟨C, n₀, h⟩ := h₁ 2
    obtain ⟨C₄, n₄, h₄⟩ := PartialProof.estimate_two p₁ fun G _ _ E U hn => h G _ E U hn
    refine ⟨max (max C₂ C₄) 0, max n₃ (max n₂ n₄), fun G _ _ hn => ⟨fun s => ⟨(h₃ G ((le_max_left _ _).trans hn)).1 s, ?_⟩,
      fun s => ⟨by exact_mod_cast (h₃ G ((le_max_left _ _).trans hn)).2 s, ?_⟩⟩⟩
    · have est : EstimateN c₂ C₂ (Nat.card G) (numDecomp fun x y : G => x * y) :=
        h₂ G ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) s
      rw [Nat.card_eq_fintype_card] at est
      rw [PartialProof.numPartial_eq (L := fun x y : G => x * y) (fun x => (Equiv.mulLeft x).bijective) fun y => (Equiv.mulRight y).bijective]
      exact estimateN_mono Fintype.card_pos l₂ ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _) est
    · exact estimateN_mono Fintype.card_pos (min_le_min_right _ (min_le_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
        (le_max_right _ _) (h₄ G ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) s)

end Groups
