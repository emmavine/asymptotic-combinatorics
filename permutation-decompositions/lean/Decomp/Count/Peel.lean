module

public import Decomp.Count.Basic
public import Decomp.Count.Cycles

@[expose] public section

/-!
# Counting along the removal of the cycles

`peelCount`: `G₀` is a regular graph whose block is a sector, `E` the graph of the reserve, disjoint from `G₀`. If `R ⊔ E` has a decomposition for each
`2 q`-regular subgraph `R` of `G₀`, then `G₀ ⊔ E` has at least `exp (∑ (N (log u - 1 - ε) - log (u + 2 r)))` decompositions, where `u` runs over the even
numbers with `2 q < u ≤ u₀`. The invariant is `Kept`, as in `Decomp/Extract/Host.lean`; at each step all the thin cycles are used.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Count

open Finset Filter Topology Realization Realization.Slicing Decomp Decomp.Sector Decomp.Thin Decomp.Extract

noncomputable section

/-- The lower bound for the logarithm of the count, after `k` steps from the degree `2 q`. -/
def lowSum (N q r : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (N * (Real.log (2 * q + 2 * (i + 1) : ℕ) - 1 - ε) - Real.log (2 * q + 2 * (i + 1) + 2 * r : ℕ))

/-- **The count along the removals.** -/
def PeelCount : Prop :=
  ∀ a B D F : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → ∃ δ : ℝ, 0 < δ ∧ ∀ nn : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G₀ E : SimpleGraph V) (I J : Finset V) (u₀ q k r : ℕ), Shape G₀ I J → IsRegular G₀ u₀ →
      IsSector a B D F nn n (hostBlk G₀ u₀ I J) → u₀ = 2 * q + 2 * k + u₀ % 2 → 0 < q → (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ 2 * q →
      (∀ x y, G₀.Adj x y → ¬ E.Adj x y) → (∀ R ≤ G₀, IsRegular R (2 * q) → 0 < numDec (R ⊔ E) (2 * q + 2 * r)) →
      Real.exp (lowSum (Nat.card V) q r ε k) ≤ numDec (G₀ ⊔ E) (u₀ + 2 * r)

section

variable {V : Type}

lemma sup_sdiff_disj {R E H : SimpleGraph V} (hH : H ≤ R) (hE : ∀ x y, R.Adj x y → ¬ E.Adj x y) : (R ⊔ E) \ H = (R \ H) ⊔ E := by
  ext x y
  have h1 := @hH x y
  have h2 := hE x y
  simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
  tauto

end

theorem peelCount : PeelCount := by
  intro a B D F ha hB hD hF
  obtain ⟨C₁, hC₁, h0⟩ := host_cycles (a / 2) (B + 1) D F (by linarith) (by linarith) hD hF
  set C := 2 * C₁ with hCd
  have hC : 1 ≤ C := by linarith
  set δ := peelDelta a C with hδ
  have δ1 : δ ≤ a / 2 := min_le_left _ _
  have δ2 : 2 * C * δ ≤ 1 := peelDelta_mul hC
  refine ⟨δ, peelDelta_pos ha hC, fun nn ε hε => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn ε hε
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((eventually_ge_atTop (nn 0)).and (ev_ge (4 * C) (show 0 < a / 2 by linarith))))
  refine ⟨max n₁ n₂, fun n hn V _ _ _ G E I J u₀ q k r hS hG hY hu hq hlow hE hbase => ?_⟩
  obtain ⟨n1, hnn, hbig⟩ := h2 n ((le_max_right _ _).trans hn)
  have hu0 : 0 < u₀ := by omega
  have hI : Nonempty I := by
    obtain ⟨x⟩ := ‹Nonempty V›
    rcases hS.mem x with h | h
    · exact ⟨⟨x, h⟩⟩
    · have : 0 < Fintype.card I := by rw [← hY.card_eq]; exact Fintype.card_pos_iff.2 ⟨⟨x, h⟩⟩
      exact Fintype.card_pos_iff.1 this
  have hreg : ∀ (R : SimpleGraph V) (u : ℕ), R ≤ G → Kept (rct G.Adj I J) u₀ C (rct R.Adj I J) u → IsRegular R u := fun R u hR hK =>
    regular_of_sums (hS.mono hR) hK.row hK.col
  -- the thin cycles in the current graph
  have cyc : ∀ (R : SimpleGraph V) (u : ℕ), R ≤ G → Kept (rct G.Adj I J) u₀ C (rct R.Adj I J) u → 2 * q ≤ u → u ≤ u₀ →
      (4 * C ≤ u) ∧ 3 ≤ Nat.card V ∧ ∃ S : Finset (Equiv.Perm V), Real.exp (Nat.card V * (Real.log u - 1 - ε)) ≤ S.card ∧
        ∀ σ ∈ S, Decomp.IsCircuit σ ∧ (∀ x, R.Adj x (σ x)) ∧ ∀ f, En (ones (rct (cycleGraph σ).Adj I J)) f ≤ C * En (hostBlk R u I J) f := by
    intro R u hR hK hqu huu
    have low : (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ u := hlow.trans (by exact_mod_cast hqu)
    exact ⟨hbig.trans (degree_large hY n1 hnn δ1 hu0 low), h1 n ((le_max_left _ _).trans hn) V R I J u (hS.mono hR) (hreg R u hR hK) (by omega)
      (hK.sector hY n1 (by omega) huu (by linarith) δ1 δ2 low)⟩
  have E0 : ∀ (R : SimpleGraph V) (u : ℕ) f, 0 ≤ En (hostBlk R u I J) f := fun R u f =>
    En_nonneg (fun x y => div_nonneg (ones_nonneg _ _ _) (Nat.cast_nonneg u)) f
  have init : Kept (rct G.Adj I J) u₀ C (rct G.Adj I J) u₀ := Kept.init hu0 hY.bisto
  -- the cycles
  have key : ∀ j ≤ k, ∀ R ≤ G, Kept (rct G.Adj I J) u₀ C (rct R.Adj I J) (2 * q + 2 * j) →
      Real.exp (lowSum (Nat.card V) q r ε j) ≤ numDec (R ⊔ E) (2 * q + 2 * j + 2 * r) := by
    intro j
    induction j with
    | zero =>
      intro _ R hR hK
      rw [lowSum, range_zero, sum_empty, Real.exp_zero]
      exact_mod_cast hbase R hR (hreg R _ hR hK)
    | succ j ih =>
      intro hj R hR hK
      obtain ⟨hb, h3, S, hSc, hSm⟩ := cyc R _ hR hK (by omega) (by omega)
      set L := lowSum (Nat.card V) q r ε j with hL
      set m := 2 * q + 2 * j + 2 * r with hm
      have em : 2 * q + 2 * (j + 1) + 2 * r = m + 2 := by omega
      have hle : ∀ σ ∈ S, cycleGraph σ ≤ R := fun σ h => cycleGraph_le (hSm σ h).2.1
      have step := le_numDec_step (H := R ⊔ E) (m := m) (by rwa [← Nat.card_eq_fintype_card]) (K := ⌈Real.exp L⌉₊) S
        (fun σ h => ⟨(hSm σ h).1, fun x => .inl ((hSm σ h).2.1 x)⟩) fun σ h => by
          obtain ⟨s1, s2, s3⟩ := hSm σ h
          rw [sup_sdiff_disj (hle σ h) fun x y h => hE x y (hR h)]
          refine Nat.ceil_le.2 (ih (by omega) (R \ cycleGraph σ) (sdiff_le.trans hR) ?_)
          refine Kept.host_step (hS.mono hR) hK hu0 (hle σ h) (isHamiltonCycle_cycleGraph s1 h3).two_neighbours (by omega) (by omega) hC
            (by push_cast at hb ⊢; linarith) fun f => ?_
          have := mul_nonneg (show 0 ≤ C by linarith) (E0 R (2 * q + 2 * (j + 1)) f)
          have h5 := s3 f
          rw [Nat.cast_ofNat]
          linarith
      rw [em]
      have p : (0 : ℝ) < (m + 2 : ℕ) := by exact_mod_cast Nat.succ_pos _
      have h4 : Real.exp (Nat.card V * (Real.log (2 * q + 2 * (j + 1) : ℕ) - 1 - ε)) * Real.exp L ≤ (m + 2 : ℕ) * numDec (R ⊔ E) (m + 2) := by
        refine (mul_le_mul hSc (Nat.le_ceil _) (Real.exp_pos _).le (Nat.cast_nonneg _)).trans ?_
        exact_mod_cast step
      have h5 : lowSum (Nat.card V) q r ε (j + 1) = L + (Nat.card V * (Real.log (2 * q + 2 * (j + 1) : ℕ) - 1 - ε) - Real.log (m + 2 : ℕ)) := by
        rw [lowSum, sum_range_succ, ← em]; rfl
      rw [h5, add_sub_assoc', Real.exp_sub, Real.exp_log p, div_le_iff₀ p, Real.exp_add]
      linarith
  -- the perfect matching
  rcases Nat.even_or_odd u₀ with he | ho
  · have h3 : u₀ % 2 = 0 := Nat.even_iff.1 he
    have e : u₀ = 2 * q + 2 * k := by omega
    have := key k le_rfl G le_rfl (by rw [← e]; exact init)
    rwa [← e] at this
  · have h3 : u₀ % 2 = 1 := Nat.odd_iff.1 ho
    obtain ⟨hb, hc3, S, hSc, hSm⟩ := cyc G u₀ le_rfl init (by omega) le_rfl
    have hne : S.Nonempty := card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hSc)
    obtain ⟨σ, hσ⟩ := hne
    obtain ⟨s1, s2, s4⟩ := hSm σ hσ
    obtain ⟨P, q1, q2⟩ := alternate s1 hc3 (even_card hG ho)
    have hP : P ≤ G := q1.trans (cycleGraph_le s2)
    have hK : Kept (rct G.Adj I J) u₀ C (rct (G \ P).Adj I J) (2 * q + 2 * k) := by
      refine Kept.host_step hS init hu0 hP q2 (by omega) (by omega) hC (by rw [Nat.cast_one]; linarith) fun f => ?_
      rw [Nat.cast_one, one_mul]
      refine le_trans (En_mono (fun x y => ?_) f) (s4 f)
      by_cases c : P.Adj x y
      · rw [ones_of (A := rct P.Adj I J) c, ones_of (A := rct (cycleGraph σ).Adj I J) (q1 c)]
      · rw [ones_not (A := rct P.Adj I J) c]; exact ones_nonneg _ _ _
    refine (key k le_rfl (G \ P) sdiff_le hK).trans ?_
    have h5 := numDec_matching (G := G ⊔ E) (P := P) (m := 2 * q + 2 * k + 2 * r) (Nat.even_iff.2 (by omega)) q2 (hP.trans le_sup_left)
    rw [sup_sdiff_disj hP hE, show 2 * q + 2 * k + 2 * r + 1 = u₀ + 2 * r by omega] at h5
    exact_mod_cast h5

end

end Decomp.Count
