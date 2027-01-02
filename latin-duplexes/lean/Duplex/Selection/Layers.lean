module

public import Duplex.Selection.Actions
public import Duplex.Selection.Resist
public import Duplex.Scales.Counting

@[expose] public section

/-!
# The final state of a layer, and the sequence of the layers

In each layer we take a valid state of maximal rank. No action is possible there, so the list is closed, the test holds, and either
the space of the small lifts has dimension at least three, or half of the centres have bounded weights. In the first case the next
layer begins. This cannot happen in the last layer.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {i : ℕ} {s : State L}

open Classical in
/-- Half of the centres have bounded weights. -/
def Half (K : Core L) (E : Exps) (h : Cell n → ℝ) (s : State L) : Prop :=
  #s.P.F ≤ 2 * #{f ∈ s.P.F | Plan.Fits L s.P.F (side K s.P) (extra K s.P) (1 / (n ^ᵣ E.l) ^ 7) ((n ^ᵣ E.l) ^ 20) (1 / n ^ᵣ E.l)
    (small K E s.P s.δ s.p) (Plan.measure (main K s.P) (direction K s.P h)) f}

/-- The two alternatives of the selection in the plane. -/
theorem Valid.half_or_drop (hv : Valid K E η i s) (H : Setting K E η Q J h) (hT : s.T.Holds (Selection.dom K s.P))
    (hd : Module.finrank ℝ (small K E s.P s.δ s.p) ≤ 2) : Half K E h s ∨
      Plan.Drop L s.P.F (side K s.P) (main K s.P) (extra K s.P) (n ^ᵣ E.l) (small K E s.P s.δ s.p) := by
  have hη := H.margin
  have hP := hv.budget.sizes
  refine Plan.selection_plane H.square (H.large.const_le (by linarith [H.Q_large]) (by expo E))
    (fun f hf x hx => hP.centre_extra H hf hx) (fun e _ => hP.prob_le_gain H e)
    (fun v hv => zero_lt_one.trans_le (hP.mass_one H hv)) hd (fun z hz v hv' => ?_) fun z hz => ?_
  · exact Frame.plane_mean_centres (hP.dense H) disj_live (fun _ he => letters_side he) (fun _ hv => hP.mass_one H hv)
      (fun e _ => hP.prob_le H e) hz hv'
  · exact hP.line H hv.chain' hv.chain s.T (E.le_s i) hv.kept hT hz

/-- **The final state of a layer.** -/
theorem Valid.exists_final (hv : Valid K E η i s) (H : Setting K E η Q J h) :
    ∃ s', Valid K E η i s' ∧ Le s s' ∧ s'.X₀ = s.X₀ ∧ Valid.Full K E i s' ∧ s'.T.Holds (Selection.dom K s'.P) ∧
      (Module.finrank ℝ (small K E s'.P s'.δ s'.p) ≤ 2 → Half K E h s') := by
  obtain ⟨s', ⟨h1, h2, h3⟩, -, h4⟩ := exists_maximal_state (valid := fun a => Valid K E η i a ∧ Le s a ∧ a.X₀ = s.X₀)
    (idx := fun a => rank n i a.p a.j a.t) (B := ⌈n ^ᵣ (7 * η)⌉₊) (start := s) ⟨hv, Le.refl s, rfl⟩ fun a ⟨ha, _, _⟩ => by
      have h5 := H.rank_le ha.layer (by linarith [ha.length H] : (a.p : ℝ) ≤ 4 * Real.log n + 1) ha.cuts ((ha.tests H).trans (Nat.le_succ _))
      have h6 := Nat.le_ceil (n ^ᵣ (7 * η))
      exact_mod_cast (by linarith : (rank n i a.p a.j a.t : ℝ) ≤ ⌈n ^ᵣ (7 * η)⌉₊)
  have no (hex : ∃ a, Valid K E η i a ∧ Le s' a ∧ a.X₀ = s'.X₀ ∧ rank n i s'.p s'.j s'.t < rank n i a.p a.j a.t) : False := by
    obtain ⟨a, h5, h6, h7, h8⟩ := hex
    exact absurd (h4 a ⟨h5, h2.trans h6, h7.trans h3⟩) (not_le.mpr h8)
  have hT : s'.T.Holds (Selection.dom K s'.P) := by
    by_contra hc
    exact no (h1.retest H hc)
  refine ⟨s', h1, h2, h3, ?_, hT, fun hd => ?_⟩
  · by_contra hc
    exact no (h1.add H hc)
  · exact (h1.half_or_drop H hT hd).resolve_right fun hD => no (h1.reduce H hT hd hD)

/-! ## The sequence of the layers -/

/-- The state of each layer; those before `i` are finished. -/
structure History (K : Core L) (E : Exps) (η : ℝ) (F₀ : Finset (Cell n)) (I : Finset (Letter n)) (i : ℕ) (q : ℕ → State L) : Prop where
  valid : ∀ k ≤ i, Valid K E η k (q k)
  holds : ∀ k < i, (q k).T.Holds (dom K (q k).P)
  three : ∀ k < i, 3 ≤ Module.finrank ℝ (small K E (q k).P (q k).δ (q k).p)
  le : ∀ k < i, Le (q k) (q (k + 1))
  zero : (q 0).X₀ = ∅
  later : ∀ k ≤ i, 0 < k → (q k).X₀ = (q 0).P.X
  centres : (q 0).P.F ⊆ F₀
  imposed : I ⊆ (q 0).P.X

namespace History

variable {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {q : ℕ → State L}

theorem le_le (hq : History K E η F₀ I i q) {k k' : ℕ} (h1 : k ≤ k') (h2 : k' ≤ i) : Le (q k) (q k') := by
  induction k' with
  | zero => rw [Nat.le_zero.mp h1]; exact Le.refl _
  | succ k' ih =>
    rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
    · exact (ih (Nat.lt_succ_iff.mp h3) (Nat.le_of_succ_le h2)).trans (hq.le k' h2)
    · exact Le.refl _

/-- The last state may be replaced by a later one. -/
theorem replace (hq : History K E η F₀ I i q) {a : State L} (ha : Valid K E η i a) (h1 : Le (q i) a) (h2 : a.X₀ = (q i).X₀)
    (h3 : i = 0 → I ⊆ a.P.X) : History K E η F₀ I i (Function.update q i a) := by
  have h4 {k : ℕ} (hk : k < i) : Function.update q i a k = q k := Function.update_of_ne hk.ne _ _
  have h5 : Function.update q i a i = a := Function.update_self _ _ _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨fun k hk => ?_, fun k hk => (Nat.not_lt_zero _ hk).elim, fun k hk => (Nat.not_lt_zero _ hk).elim,
      fun k hk => (Nat.not_lt_zero _ hk).elim, ?_, fun k hk hk' => by omega, ?_, ?_⟩
    · obtain rfl := Nat.le_zero.mp hk
      rwa [h5]
    · rw [h5, h2, hq.zero]
    · rw [h5]
      exact h1.F.trans hq.centres
    · rw [h5]
      exact h3 rfl
  · refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_, fun k hk hk' => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hk with h6 | rfl
      · rw [h4 h6]
        exact hq.valid k hk
      · rwa [h5]
    · rw [h4 hk]
      exact hq.holds k hk
    · rw [h4 hk]
      exact hq.three k hk
    · rw [h4 hk]
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with h6 | h6
      · rw [h4 h6]
        exact hq.le k hk
      · have h7 := hq.le k hk
        change Le (q k) (Function.update q i a k.succ)
        change Le (q k) (q k.succ) at h7
        rw [h6] at h7 ⊢
        rw [h5]
        exact h7.trans h1
    · rw [h4 hi]
      exact hq.zero
    · rw [h4 hi]
      rcases Nat.lt_or_eq_of_le hk with h6 | rfl
      · rw [h4 h6]
        exact hq.later k hk hk'
      · rw [h5, h2]
        exact hq.later k hk hk'
    · rw [h4 hi]
      exact hq.centres
    · rw [h4 hi]
      exact hq.imposed

/-- One more layer. -/
theorem extend (hq : History K E η F₀ I i q) (h1 : (q i).T.Holds (dom K (q i).P))
    (h2 : 3 ≤ Module.finrank ℝ (small K E (q i).P (q i).δ (q i).p)) {a : State L} (ha : Valid K E η (i + 1) a) (h3 : Le (q i) a)
    (h4 : a.X₀ = (if i = 0 then (q i).P.X else (q i).X₀)) : History K E η F₀ I (i + 1) (Function.update q (i + 1) a) := by
  have h5 {k : ℕ} (hk : k ≤ i) : Function.update q (i + 1) a k = q k := Function.update_of_ne (Nat.lt_succ_of_le hk).ne _ _
  have h6 : Function.update q (i + 1) a (i + 1) = a := Function.update_self _ _ _
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_, fun k hk hk' => ?_, ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le hk with h7 | rfl
    · rw [h5 (Nat.lt_succ_iff.mp h7)]
      exact hq.valid k (Nat.lt_succ_iff.mp h7)
    · rwa [h6]
  · rw [h5 (Nat.lt_succ_iff.mp hk)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h7 | rfl
    · exact hq.holds k h7
    · exact h1
  · rw [h5 (Nat.lt_succ_iff.mp hk)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h7 | rfl
    · exact hq.three k h7
    · exact h2
  · rw [h5 (Nat.lt_succ_iff.mp hk)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h7 | rfl
    · rw [h5 (Nat.succ_le_of_lt h7)]
      exact hq.le k h7
    · rw [h6]
      exact h3
  · rw [h5 (Nat.zero_le _)]
    exact hq.zero
  · rw [h5 (Nat.zero_le _)]
    rcases Nat.lt_or_eq_of_le hk with h7 | rfl
    · rw [h5 (Nat.lt_succ_iff.mp h7)]
      exact hq.later k (Nat.lt_succ_iff.mp h7) hk'
    · rw [h6, h4]
      split_ifs with h8
      · rw [h8]
      · exact hq.later i le_rfl (Nat.pos_of_ne_zero h8)
  · rw [h5 (Nat.zero_le _)]
    exact hq.centres
  · rw [h5 (Nat.zero_le _)]
    exact hq.imposed

end History

/-- The properties of the last state. -/
structure Ended (K : Core L) (E : Exps) (h : Cell n → ℝ) (i : ℕ) (s : State L) : Prop where
  full : Valid.Full K E i s
  holds : s.T.Holds (dom K s.P)
  two : Module.finrank ℝ (small K E s.P s.δ s.p) ≤ 2
  half : Half K E h s

/-- **The construction ends.** -/
theorem exists_end (H : Setting K E η Q J h) {F₀ : Finset (Cell n)} {I : Finset (Letter n)} (d : ℕ) :
    ∀ (i : ℕ) (q : ℕ → State L), E.top ≤ i + d → History K E η F₀ I i q →
      ∃ m q', History K E η F₀ I m q' ∧ Ended K E h m (q' m) := by
  induction d with
  | zero =>
    intro i q hi hq
    have hv := hq.valid i le_rfl
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := hv.exists_final H
    have h7 : Module.finrank ℝ (small K E a.P a.δ a.p) ≤ 2 := by
      have h8 : i = E.top := le_antisymm hv.layer hi
      exact (h1.stage H).finrank_le_two h1.chain a.T (s := E.s i) (by rw [h8, E.s_top]) h1.kept h5
    refine ⟨i, _, hq.replace h1 h2 h3 fun h0 => ?_, ?_⟩
    · subst h0
      exact hq.imposed.trans h2.X
    · rw [Function.update_self]
      exact ⟨h4, h5, h7, h6 h7⟩
  | succ d ih =>
    intro i q hi hq
    have hv := hq.valid i le_rfl
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := hv.exists_final H
    have hq' := hq.replace h1 h2 h3 fun h0 => by
      subst h0
      exact hq.imposed.trans h2.X
    by_cases h7 : Module.finrank ℝ (small K E a.P a.δ a.p) ≤ 2
    · refine ⟨i, _, hq', ?_⟩
      rw [Function.update_self]
      exact ⟨h4, h5, h7, h6 h7⟩
    have h8 : i < E.top := lt_of_le_of_ne hv.layer fun h8 => h7
      ((h1.stage H).finrank_le_two h1.chain a.T (s := E.s i) (by rw [h8, E.s_top]) h1.kept h5)
    obtain ⟨b, h9, h10, h11⟩ := h1.next H h8 fun h0 => by
      subst h0
      rw [h3, hq.zero]
    have h12 : Function.update q i a i = a := Function.update_self _ _ _
    refine ih (i + 1) _ (by omega) (hq'.extend ?_ ?_ h9 ?_ ?_)
    · rw [h12]
      exact h5
    · rw [h12]
      omega
    · rw [h12]
      exact h10
    · rw [h12]
      exact h11

/-- **The beginning.** -/
theorem exists_history (H : Setting K E η Q J h) {F₀ : Finset (Cell n)} (h0 : F₀ ⊆ K.cen) (h1 : n ^ᵣ (2 - E.p) ≤ #F₀)
    {I : Finset (Letter n)} (h2 : #I ≤ 1) : ∃ q : ℕ → State L, History K E η F₀ I 0 q := by
  obtain ⟨P, h3, h4, h5⟩ := exists_start H h0 h1 h2
  have h6 : Chain L (dom K P) (height E n) (fun _ => 0) (fun _ => 0) 0 := Chain.empty
  have h7 : Sized (dom K P) (fun _ => (0 : Cell n → ℝ)) 0 (tiny n) :=
    H.sized (by push_cast; linarith [H.large.log_nonneg]) h6
  obtain ⟨T⟩ := exists_test L h7
  let a : State L := ⟨P, ∅, fun _ => 0, fun _ => 0, 0, dom K P, T, 0, 0⟩
  have ha : Valid K E η 0 a :=
    { layer := Nat.zero_le _
      cuts := Nat.zero_le _
      budget := by
        have : rank n 0 a.p a.j a.t = 0 := by simp [rank, a]
        rw [this]
        exact h5
      chain := h6
      kept := fun e he => mem_filter.mpr ⟨he, by
        simp only [a, univ_eq_empty, sum_empty]
        exact (H.large.pos _).le⟩
      size := by
        have := T.size_ge h7
        simpa [a] using this
      spread := Spread.start L _ E }
  refine ⟨fun _ => a, fun k hk => ?_, fun k hk => (Nat.not_lt_zero _ hk).elim, fun k hk => (Nat.not_lt_zero _ hk).elim,
    fun k hk => (Nat.not_lt_zero _ hk).elim, rfl, fun k hk hk' => by omega, h4, h3⟩
  obtain rfl := Nat.le_zero.mp hk
  exact ha

end

end Duplex.Selection
