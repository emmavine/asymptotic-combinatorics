module

public import Decomp.Extract.Peel
public import Decomp.Extract.HostParity

@[expose] public section

/-!
# Removing Hamilton cycles from a graph (Corollary 5.10 of the article)

`hostPeeling : HostPeeling`. For an odd degree a perfect matching is removed first (every second edge of a thin Hamilton cycle), then Hamilton
cycles until the degree is `2 q`. All the steps are counted in the same invariant `Kept`, relatively to the initial graph.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Extract

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector Decomp.Thin

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {I J : Finset V}

lemma cycleGraph_adj {σ : Equiv.Perm V} (h : Decomp.IsCircuit σ) (h3 : 3 ≤ Nat.card V) (x y : V) : (cycleGraph σ).Adj x y ↔ σ x = y ∨ σ y = x := by
  refine and_iff_right_of_imp ?_
  rintro h' rfl
  exact h.apply_ne (by omega) x (by simpa using h')

lemma cycleGraph_le {R : SimpleGraph V} {σ : Equiv.Perm V} (h : ∀ x, R.Adj x (σ x)) : cycleGraph σ ≤ R := by
  rintro x y ⟨-, rfl | rfl⟩
  exacts [h x, (h y).symm]

/-- One step in a graph: a thin regular subgraph `H` is removed. -/
lemma Kept.host_step {u₀ u u' e : ℕ} {C : ℝ} {R H : SimpleGraph V} (hS : Shape R I J) (h : Kept (rct G.Adj I J) u₀ C (rct R.Adj I J) u) (h0 : 0 < u₀)
    (hH : H ≤ R) (he : IsRegular H e) (hu : u = u' + e) (hu' : 0 < u') (hC : 1 ≤ C) (hs : 2 * e * C ≤ u)
    (ht : ∀ f, En (ones (rct H.Adj I J)) f ≤ e * C * En (hostBlk R u I J) f) : Kept (rct G.Adj I J) u₀ C (rct (R \ H).Adj I J) u' :=
  h.step h0 (R := rct H.Adj I J) (fun _ _ h => hH h) hu hu' (fun x => by rw [row_reg (hS.mono hH), he]) (fun y => by rw [col_reg (hS.mono hH), he]) hC hs ht

lemma logic_step {E T R : Prop} (h : T → R) : (E ∨ R) ↔ ((E ∨ T) ∨ R ∧ ¬ T) := by tauto

lemma logic_cover {G E P R : Prop} (h : G ∧ ¬ P ↔ E ∨ R) (h' : P → G) : G ↔ E ∨ P ∨ R := by tauto

set_option maxHeartbeats 800000 in
/-- **Removing Hamilton cycles.** -/
theorem hostPeeling : HostPeeling := by
  intro a B D F ha hB hD hF
  obtain ⟨C₁, hC₁, h0⟩ := host_cycle (a / 2) (B + 1) D F (by linarith) (by linarith) hD hF
  set C := 2 * C₁ with hCd
  have hC : 1 ≤ C := by linarith
  set δ := peelDelta a C with hδ
  have δ1 : δ ≤ a / 2 := min_le_left _ _
  have δ2 : 2 * C * δ ≤ 1 := peelDelta_mul hC
  refine ⟨δ, peelDelta_pos ha hC, fun nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((eventually_ge_atTop (nn 0)).and (ev_ge (4 * C) (show 0 < a / 2 by linarith))))
  refine ⟨max n₁ n₂, fun n hn V _ _ _ G I J u₀ q k hS hG hY hu hq hlow => ?_⟩
  obtain ⟨n1, hnn, hbig⟩ := h2 n ((le_max_right _ _).trans hn)
  have hu0 : 0 < u₀ := by omega
  have hI : Nonempty I := by
    obtain ⟨x⟩ := ‹Nonempty V›
    rcases hS.mem x with h | h
    · exact ⟨⟨x, h⟩⟩
    · have : 0 < Fintype.card I := by rw [← hY.card_eq]; exact Fintype.card_pos_iff.2 ⟨⟨x, h⟩⟩
      exact Fintype.card_pos_iff.1 this
  -- a thin cycle in the current graph
  have cyc : ∀ (R : SimpleGraph V) (u : ℕ), R ≤ G → Kept (rct G.Adj I J) u₀ C (rct R.Adj I J) u → 2 * q ≤ u → u ≤ u₀ →
      (4 * C ≤ u) ∧ ∃ σ : Equiv.Perm V, Decomp.IsCircuit σ ∧ (∀ x, R.Adj x (σ x)) ∧ 3 ≤ Nat.card V ∧
        ∀ f, En (ones (rct (cycleGraph σ).Adj I J)) f ≤ C * En (hostBlk R u I J) f := by
    intro R u hR hK hqu huu
    have low : (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ u := hlow.trans (by exact_mod_cast hqu)
    exact ⟨hbig.trans (degree_large hY n1 hnn δ1 hu0 low), h1 n ((le_max_left _ _).trans hn) V R I J u (hS.mono hR)
      (hK.sector hY n1 (by omega) huu (by linarith) δ1 δ2 low)⟩
  have E0 : ∀ (R : SimpleGraph V) (u : ℕ) f, 0 ≤ En (hostBlk R u I J) f := fun R u f =>
    En_nonneg (fun x y => div_nonneg (ones_nonneg _ _ _) (Nat.cast_nonneg u)) f
  have init : Kept (rct G.Adj I J) u₀ C (rct G.Adj I J) u₀ := Kept.init hu0 hY.bisto
  -- the perfect matching
  obtain ⟨P, p1, p2, p3, p4⟩ : ∃ P : SimpleGraph V, P ≤ G ∧ (Odd u₀ → IsPerfectMatching P) ∧ (Even u₀ → P = ⊥) ∧
      Kept (rct G.Adj I J) u₀ C (rct (G \ P).Adj I J) (2 * q + 2 * k) := by
    rcases Nat.even_or_odd u₀ with he | ho
    · refine ⟨⊥, bot_le, fun ho => absurd he (Nat.not_even_iff_odd.2 ho), fun _ => rfl, ?_⟩
      have h3 : u₀ % 2 = 0 := Nat.even_iff.1 he
      rw [sdiff_bot, show 2 * q + 2 * k = u₀ by omega]
      exact init
    · have h3 : u₀ % 2 = 1 := Nat.odd_iff.1 ho
      obtain ⟨hb, σ, s1, s2, s3, s4⟩ := cyc G u₀ le_rfl init (by omega) le_rfl
      obtain ⟨P, q1, q2⟩ := alternate s1 s3 (even_card hG ho)
      have hP : P ≤ G := q1.trans (cycleGraph_le s2)
      refine ⟨P, hP, fun _ => q2, fun he => absurd he (Nat.not_even_iff_odd.2 ho), ?_⟩
      refine Kept.host_step hS init hu0 hP q2 (by omega) (by omega) hC (by rw [Nat.cast_one]; linarith) fun f => ?_
      rw [Nat.cast_one, one_mul]
      refine le_trans (En_mono (fun x y => ?_) f) (s4 f)
      by_cases c : P.Adj x y
      · rw [ones_of (A := rct P.Adj I J) c, ones_of (A := rct (cycleGraph σ).Adj I J) (q1 c)]
      · rw [ones_not (A := rct P.Adj I J) c]; exact ones_nonneg _ _ _
  -- the cycles
  have key : ∀ i ≤ k, ∃ (σ : Fin i → Equiv.Perm V) (R : SimpleGraph V), R ≤ G \ P ∧ (∀ j, Decomp.IsCircuit (σ j)) ∧
      (∀ x y, (G \ P).Adj x y ↔ (∃ j, σ j x = y ∨ σ j y = x) ∨ R.Adj x y) ∧
      (∀ j j' x y, (σ j x = y ∨ σ j y = x) → (σ j' x = y ∨ σ j' y = x) → j = j') ∧ (∀ j x y, (σ j x = y ∨ σ j y = x) → ¬ R.Adj x y) ∧
      Kept (rct G.Adj I J) u₀ C (rct R.Adj I J) (2 * q + 2 * (k - i)) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨Fin.elim0, G \ P, le_rfl, fun j => j.elim0, fun x y => ⟨.inr, fun h => h.elim (fun ⟨j, _⟩ => j.elim0) id⟩,
        fun j => j.elim0, fun j => j.elim0, p4⟩
    | succ i ih =>
      intro hi
      obtain ⟨σ, R, r1, r2, r3, r4, r5, r6⟩ := ih (by omega)
      have hR : R ≤ G := r1.trans sdiff_le
      obtain ⟨hb, τ, s1, s2, s3, s4⟩ := cyc R _ hR r6 (by omega) (by omega)
      have adj := cycleGraph_adj s1 s3
      have hle : cycleGraph τ ≤ R := cycleGraph_le s2
      have hτR : ∀ x y, (τ x = y ∨ τ y = x) → R.Adj x y := fun x y h => hle ((adj x y).2 h)
      refine ⟨Fin.snoc (α := fun _ => Equiv.Perm V) σ τ, R \ cycleGraph τ, sdiff_le.trans r1, ?_, fun x y => ?_, ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ fun j => ?_
        · rw [Fin.snoc_last]; exact s1
        · rw [Fin.snoc_castSucc]; exact r2 j
      · rw [r3, Fin.exists_fin_succ', SimpleGraph.sdiff_adj, adj]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact logic_step (hτR x y)
      · intro j j' x y
        induction j using Fin.lastCases with
        | last =>
          induction j' using Fin.lastCases with
          | last => exact fun _ _ => rfl
          | cast j' =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact fun h h' => absurd (hτR x y h) (r5 j' x y h')
        | cast j =>
          induction j' using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact fun h h' => absurd (hτR x y h') (r5 j x y h)
          | cast j' =>
            simp only [Fin.snoc_castSucc]
            exact fun h h' => congrArg _ (r4 j j' x y h h')
      · intro j x y
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact fun h h' => h'.2 ((adj x y).2 h)
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact fun h h' => r5 j x y h h'.1
      · refine Kept.host_step (hS.mono hR) r6 hu0 hle (isHamiltonCycle_cycleGraph s1 s3).two_neighbours (by omega) (by omega) hC
          (by push_cast at hb ⊢; linarith) fun f => ?_
        have := mul_nonneg (show 0 ≤ C by linarith) (E0 R (2 * q + 2 * (k - i)) f)
        have h5 := s4 f
        rw [Nat.cast_ofNat]
        linarith
  obtain ⟨σ, R, r1, r2, r3, r4, r5, r6⟩ := key k le_rfl
  rw [Nat.sub_self, mul_zero, add_zero] at r6
  have hR : R ≤ G := r1.trans sdiff_le
  have hσP : ∀ i x y, (σ i x = y ∨ σ i y = x) → ¬ P.Adj x y := fun i x y h => ((r3 x y).2 (.inl ⟨i, h⟩)).2
  refine ⟨σ, P, R, r2, p2, p3, regular_of_sums (hS.mono hR) r6.row r6.col, fun x y => ?_, r4, fun i x y h => ⟨hσP i x y h, r5 i x y h⟩,
    fun x y h h' => (r1 h').2 h, r6.sector hY n1 (by omega) (by omega) (by linarith) δ1 δ2 (by push_cast; exact hlow)⟩
  exact logic_cover ((SimpleGraph.sdiff_adj ..).symm.trans (r3 x y)) (@p1 x y)

end

end Decomp.Extract
