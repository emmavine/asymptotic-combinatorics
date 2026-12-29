module

public import Decomp.Large.Weighted

@[expose] public section

/-!
# Removing Hamilton cycles, with control of a weight

`weightedPeeling`: from a `u₀`-regular graph (`u₀` even) whose block is a sector, one can remove Hamilton cycles until the degree is `2 q`, such that
the weight of the rest is at most `2 q / u₀` times the initial one, for any prescribed symmetric weight. This replaces a martingale argument.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector Decomp.Thin Decomp.Extract

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The weight of a graph (every edge is counted twice). -/
def ip (Λ : V → V → ℝ) (H : SimpleGraph V) : ℝ := ∑ x, ∑ y, ones H.Adj x y * Λ x y

lemma ip_sdiff {H R : SimpleGraph V} (h : H ≤ R) (Λ : V → V → ℝ) : ip Λ (R \ H) = ip Λ R - ip Λ H := by
  unfold ip
  simp only [← sum_sub_distrib, ← sub_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← ones_diff (fun x y h' => h h')]; rfl

lemma ip_cycle {σ : Equiv.Perm V} (hσ : Decomp.IsCircuit σ) (h3 : 3 ≤ Nat.card V) {Λ : V → V → ℝ} (hΛ : ∀ x y, Λ x y = Λ y x) :
    ip Λ (cycleGraph σ) = 2 * ∑ x, Λ x (σ x) := by
  have adj := cycleGraph_adj hσ h3
  have ne : ∀ x, σ x ≠ σ.symm x := fun x h => by
    have := hσ.pow_ne (n := 2) (by norm_num) (by omega) (σ.symm x)
    refine this ?_
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, h]
  have row : ∀ x, ∑ y, ones (cycleGraph σ).Adj x y * Λ x y = Λ x (σ x) + Λ x (σ.symm x) := by
    intro x
    have e : ∀ y, ones (cycleGraph σ).Adj x y * Λ x y = (if y = σ x then Λ x y else 0) + if y = σ.symm x then Λ x y else 0 := by
      intro y
      by_cases c1 : y = σ x
      · have c2 : y ≠ σ.symm x := fun c => ne x (c1.symm.trans c)
        rw [ones_of ((adj x y).2 (.inl c1.symm)), if_pos c1, if_neg c2]; ring
      · by_cases c2 : y = σ.symm x
        · rw [ones_of ((adj x y).2 (.inr (by rw [c2, Equiv.apply_symm_apply]))), if_neg c1, if_pos c2]; ring
        · rw [ones_not (fun c => ((adj x y).1 c).elim (fun c => c1 c.symm) fun c => c2 (by rw [← c, Equiv.symm_apply_apply])), if_neg c1, if_neg c2]; ring
    rw [sum_congr rfl fun y _ => e y, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _)]
  unfold ip
  rw [sum_congr rfl fun x _ => row x, sum_add_distrib, two_mul]
  congr 1
  rw [← Equiv.sum_comp σ]
  exact sum_congr rfl fun x _ => by rw [Equiv.symm_apply_apply, hΛ]

/-- The result of removing `k` cycles from `G`; the rest is `R`. -/
structure Peeled (G : SimpleGraph V) (k q : ℕ) (σ : Fin k → Equiv.Perm V) (R : SimpleGraph V) : Prop where
  circuit : ∀ i, Decomp.IsCircuit (σ i)
  regular : IsRegular R (2 * q)
  cover : ∀ x y, G.Adj x y ↔ (∃ i, σ i x = y ∨ σ i y = x) ∨ R.Adj x y
  inj : ∀ i j x y, (σ i x = y ∨ σ i y = x) → (σ j x = y ∨ σ j y = x) → i = j
  rest : ∀ i x y, (σ i x = y ∨ σ i y = x) → ¬ R.Adj x y

set_option maxHeartbeats 800000 in
/-- **Removing Hamilton cycles, with a weight.** -/
theorem weightedPeeling (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ δ : ℝ, 0 < δ ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (I J : Finset V) (u₀ q k : ℕ), Shape G I J →
      IsSector a B D F nn n (hostBlk G u₀ I J) → u₀ = 2 * q + 2 * k → 0 < q → (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ 2 * q →
      ∀ Λ : V → V → ℝ, (∀ x y, Λ x y = Λ y x) → ∃ (σ : Fin k → Equiv.Perm V) (R : SimpleGraph V), Peeled G k q σ R ∧ u₀ * ip Λ R ≤ 2 * q * ip Λ G := by
  obtain ⟨C₁, hC₁, h0⟩ := host_cycleW (a / 2) (B + 1) D F (by linarith) (by linarith) hD hF
  set C := 2 * C₁ with hCd
  have hC : 1 ≤ C := by linarith
  set δ := peelDelta a C with hδ
  have δ1 : δ ≤ a / 2 := min_le_left _ _
  have δ2 : 2 * C * δ ≤ 1 := peelDelta_mul hC
  refine ⟨δ, peelDelta_pos ha hC, fun nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((eventually_ge_atTop (nn 0)).and (ev_ge (4 * C) (show 0 < a / 2 by linarith))))
  refine ⟨max n₁ n₂, fun n hn V _ _ _ G I J u₀ q k hS hY hu hq hlow Λ hΛ => ?_⟩
  obtain ⟨n1, hnn, hbig⟩ := h2 n ((le_max_right _ _).trans hn)
  have hu0 : 0 < u₀ := by omega
  have hI : Nonempty I := by
    obtain ⟨x⟩ := ‹Nonempty V›
    rcases hS.mem x with h | h
    · exact ⟨⟨x, h⟩⟩
    · have : 0 < Fintype.card I := by rw [← hY.card_eq]; exact Fintype.card_pos_iff.2 ⟨⟨x, h⟩⟩
      exact Fintype.card_pos_iff.1 this
  have cyc : ∀ (R : SimpleGraph V) (u : ℕ), R ≤ G → Kept (rct G.Adj I J) u₀ C (rct R.Adj I J) u → 2 * q ≤ u → u ≤ u₀ →
      (4 * C ≤ u) ∧ ∃ σ : Equiv.Perm V, Decomp.IsCircuit σ ∧ (∀ x, R.Adj x (σ x)) ∧ 3 ≤ Nat.card V ∧
        (∀ f, En (ones (rct (cycleGraph σ).Adj I J)) f ≤ C * En (hostBlk R u I J) f) ∧ ∑ x, ∑ y, scaled R.Adj u x y * Λ x y ≤ ∑ x, Λ x (σ x) := by
    intro R u hR hK hqu huu
    have low : (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ u := hlow.trans (by exact_mod_cast hqu)
    exact ⟨hbig.trans (degree_large hY n1 hnn δ1 hu0 low), h1 n ((le_max_left _ _).trans hn) V R I J u (hS.mono hR)
      (hK.sector hY n1 (by omega) huu (by linarith) δ1 δ2 low) Λ⟩
  have E0 : ∀ (R : SimpleGraph V) (u : ℕ) f, 0 ≤ En (hostBlk R u I J) f := fun R u f =>
    En_nonneg (fun x y => div_nonneg (ones_nonneg _ _ _) (Nat.cast_nonneg u)) f
  have init : Kept (rct G.Adj I J) u₀ C (rct G.Adj I J) u₀ := Kept.init hu0 hY.bisto
  have key : ∀ i ≤ k, ∃ (σ : Fin i → Equiv.Perm V) (R : SimpleGraph V), R ≤ G ∧ (∀ j, Decomp.IsCircuit (σ j)) ∧
      (∀ x y, G.Adj x y ↔ (∃ j, σ j x = y ∨ σ j y = x) ∨ R.Adj x y) ∧
      (∀ j j' x y, (σ j x = y ∨ σ j y = x) → (σ j' x = y ∨ σ j' y = x) → j = j') ∧ (∀ j x y, (σ j x = y ∨ σ j y = x) → ¬ R.Adj x y) ∧
      Kept (rct G.Adj I J) u₀ C (rct R.Adj I J) (2 * q + 2 * (k - i)) ∧ u₀ * ip Λ R ≤ (2 * q + 2 * (k - i) : ℕ) * ip Λ G := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨Fin.elim0, G, le_rfl, fun j => j.elim0, fun x y => ⟨.inr, fun h => h.elim (fun ⟨j, _⟩ => j.elim0) id⟩,
        fun j => j.elim0, fun j => j.elim0, by rw [Nat.sub_zero, ← hu]; exact init, by rw [Nat.sub_zero, ← hu]⟩
    | succ i ih =>
      intro hi
      obtain ⟨σ, R, hR, r2, r3, r4, r5, r6, r7⟩ := ih (by omega)
      obtain ⟨hb, τ, s1, s2, s3, s4, s5⟩ := cyc R _ hR r6 (by omega) (by omega)
      have adj := cycleGraph_adj s1 s3
      have hle : cycleGraph τ ≤ R := cycleGraph_le s2
      have hτR : ∀ x y, (τ x = y ∨ τ y = x) → R.Adj x y := fun x y h => hle ((adj x y).2 h)
      refine ⟨Fin.snoc (α := fun _ => Equiv.Perm V) σ τ, R \ cycleGraph τ, sdiff_le.trans hR, ?_, fun x y => ?_, ?_, ?_, ?_, ?_⟩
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
      · -- the weight
        rw [ip_sdiff hle, ip_cycle s1 s3 hΛ]
        set u := 2 * q + 2 * (k - i) with hud
        have hu2 : u = 2 * q + 2 * (k - (i + 1)) + 2 := by omega
        have hup : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
        have e1 : ∑ x, ∑ y, scaled R.Adj u x y * Λ x y = ip Λ R / u := by
          unfold ip
          rw [sum_div]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_div]
          exact sum_congr rfl fun y _ => by unfold scaled; ring
        rw [e1] at s5
        have hu3 : ((2 * q + 2 * (k - (i + 1)) : ℕ) : ℝ) = u - 2 := by rw [hu2]; push_cast; ring
        rw [hu3]
        have hu4 : (0 : ℝ) ≤ u - 2 := by rw [← hu3]; positivity
        have h6 : (u₀ : ℝ) * (ip Λ R - 2 * ∑ x, Λ x (τ x)) ≤ u₀ * (ip Λ R - 2 * (ip Λ R / u)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        refine h6.trans ?_
        have h7 : (u₀ : ℝ) * (ip Λ R - 2 * (ip Λ R / u)) = (u - 2) / u * (u₀ * ip Λ R) := by field_simp
        rw [h7]
        refine (mul_le_mul_of_nonneg_left r7 (div_nonneg hu4 hup.le)).trans (le_of_eq ?_)
        field_simp
  obtain ⟨σ, R, r1, r2, r3, r4, r5, r6, r7⟩ := key k le_rfl
  rw [Nat.sub_self, mul_zero, add_zero] at r6 r7
  exact ⟨σ, R, ⟨r2, regular_of_sums (hS.mono r1) r6.row r6.col, r3, r4, r5⟩, by push_cast at r7; exact r7⟩

end

end Decomp.Large
