module

public import Decomp.Extract.Steps

@[expose] public section

/-!
# Closing many cycles (Corollary 5.9 of the article)

`peeling : Peeling`. The constant `C` of the bridge is taken for the degraded exponents `(a / 2, B + 1, D, F)`, before the exponent `δ`. The
sector of the current step always has these exponents and the initial threshold function, so that nothing deteriorates along the steps.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Extract

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector Decomp.Thin

noncomputable section

/-- The restriction of a relation to a block. -/
def blkP {α β ι : Type} (p : α → ι) (q : β → ι) (A : α → β → Prop) (s : ι) (x : {x // p x = s}) (y : {y // q y = s}) : Prop := A x y

lemma blk_scaled {α β ι : Type} (p : α → ι) (q : β → ι) (A : α → β → Prop) (g : ℝ) (s : ι) : blk p q (scaled A g) s = scaled (blkP p q A s) g := rfl

/-- The constants of the peeling: `C`, then `δ`. -/
def peelDelta (a C : ℝ) : ℝ := min (a / 2) (1 / (2 * C))

lemma peelDelta_pos {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C) : 0 < peelDelta a C := lt_min (by linarith) (by positivity)

lemma peelDelta_mul {a C : ℝ} (hC : 1 ≤ C) : 2 * C * peelDelta a C ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (min_le_right (a / 2) (1 / (2 * C))) (show 0 ≤ 2 * C by linarith)
  refine h.trans (le_of_eq ?_)
  field_simp

section

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι] {p : α → ι} {q : β → ι}

/-- In each block, a perfect matching compatible with the blocks is regular of degree one. -/
lemma arcs_row {N : α ≃ β} (h : ∀ x, p x = q (N x)) (s : ι) (x : {x // p x = s}) : ∑ y, ones (blkP p q (arcs N) s) x y = 1 := by
  refine (sum_eq_single (⟨N x, (h x).symm.trans x.2⟩ : {y // q y = s}) (fun y _ hy => ?_) fun h => absurd (mem_univ _) h).trans ?_
  · refine ones_not fun c => hy (Subtype.ext ?_)
    exact (show N x = y from c).symm
  · exact ones_of (A := blkP p q (arcs N) s) rfl

lemma arcs_col {N : α ≃ β} (h : ∀ x, p x = q (N x)) (s : ι) (y : {y // q y = s}) : ∑ x, ones (blkP p q (arcs N) s) x y = 1 := by
  have e : p (N.symm y) = s := by rw [h, N.apply_symm_apply]; exact y.2
  refine (sum_eq_single (⟨N.symm y, e⟩ : {x // p x = s}) (fun x _ hx => ?_) fun h => absurd (mem_univ _) h).trans ?_
  · refine ones_not fun c => hx (Subtype.ext ?_)
    exact (N.eq_symm_apply).2 (show N x = y from c)
  · exact ones_of (A := blkP p q (arcs N) s) (N.apply_symm_apply (y : β))

end

/-- **Closing many cycles** (Corollary 5.9 of the article). -/
theorem peeling : Peeling := by
  intro a B D F c ha hB hD hF hc
  obtain ⟨C, hC, h0⟩ := thinCycle (a / 2) (B + 1) D F c (by linarith) (by linarith) hD hF hc
  set δ := peelDelta a C with hδ
  have δ1 : δ ≤ a / 2 := min_le_left _ _
  have δ2 : 2 * C * δ ≤ 1 := peelDelta_mul hC
  refine ⟨δ, peelDelta_pos ha hC, fun nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((eventually_ge_atTop (nn 0)).and (ev_ge (2 * C) (show 0 < a / 2 by linarith))))
  refine ⟨max n₁ n₂, fun n hn α β ι _ _ _ _ _ _ p q A u₀ u k ψ τ hι hA hs hu hlow hupos hτc hτ hloop => ?_⟩
  obtain ⟨n1, hnn, hbig⟩ := h2 n ((le_max_right _ _).trans hn)
  have hu0 : 0 < u₀ := by omega
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨fun i => (ψ i).symm, fun i x => hα.elim x, fun x => hα.elim x, fun i x => hα.elim x, fun s => ?_⟩
    have e : blk p q (scaled (fun x y => A x y ∧ ∀ i, (ψ i).symm x ≠ y) u) s = blk p q (scaled A u₀) s := funext fun x => hα.elim x.1
    rw [e]
    exact (hs s).mono n1 (by linarith) (by linarith) le_rfl le_rfl
  have key : ∀ i (hi : i ≤ k), ∃ M : Fin i → α ≃ β, (∀ j x, A x (M j x)) ∧ (∀ x, Function.Injective fun j => M j x) ∧
      (∀ j, Decomp.IsCircuit ((M j).trans (ψ (Fin.castLE hi j)))) ∧
      ∀ s, Kept (blkP p q A s) u₀ C (blkP p q (fun x y => A x y ∧ ∀ j, M j x ≠ y) s) (u₀ - i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun j => j.elim0, fun x j => j.elim0, fun j => j.elim0, fun s => ?_⟩
      have e : (fun x y => A x y ∧ ∀ j : Fin 0, (Fin.elim0 j : α ≃ β) x ≠ y) = A := by
        funext x y
        exact propext ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim0⟩⟩
      rw [e, Nat.sub_zero]
      exact Kept.init hu0 (hs s).bisto
    | succ i ih =>
      intro hi
      obtain ⟨M, m1, m2, m3, m4⟩ := ih (by omega)
      set A' : α → β → Prop := fun x y => A x y ∧ ∀ j, M j x ≠ y with hA'
      have low : (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ (u₀ - i : ℕ) := hlow.trans (by exact_mod_cast (by omega : u ≤ u₀ - i))
      have sec : ∀ s, IsSector (a / 2) (B + 1) D F nn n (blk p q (scaled A' (u₀ - i : ℕ)) s) := fun s =>
        (m4 s).sector (hs s) n1 (by omega) (Nat.sub_le _ _) (by linarith) δ1 δ2 low
      obtain ⟨N, k1, k2, k3⟩ := h1 n ((le_max_left _ _).trans hn) α β ι p q (scaled A' (u₀ - i : ℕ)) (ψ ⟨i, by omega⟩) (τ ⟨i, by omega⟩) hι
        (fun x y h => hA x y (scaled_ne h).1) sec (hτc _) (hτ _) fun x y h => hloop _ x y (scaled_ne h).1
      have hN : ∀ x, A' x (N x) := fun x => scaled_ne (k1 x)
      refine ⟨Fin.snoc (α := fun _ => α ≃ β) M N, ?_, fun x => ?_, ?_, fun s => ?_⟩
      · refine Fin.lastCases ?_ fun j => ?_
        · intro x; rw [Fin.snoc_last]; exact (hN x).1
        · intro x; rw [Fin.snoc_castSucc]; exact m1 j x
      · intro j j' h
        induction j using Fin.lastCases with
        | last =>
          induction j' using Fin.lastCases with
          | last => rfl
          | cast j' =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd h.symm ((hN x).2 j')
        | cast j =>
          induction j' using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd h ((hN x).2 j)
          | cast j' =>
            simp only [Fin.snoc_castSucc] at h
            rw [m2 x h]
      · refine Fin.lastCases ?_ fun j => ?_
        · rw [Fin.snoc_last]; exact k2
        · rw [Fin.snoc_castSucc]; exact m3 j
      · have big : (2 * C : ℝ) ≤ (u₀ - i : ℕ) := by
          obtain ⟨x⟩ := hα
          have : Nonempty {z // p z = p x} := ⟨⟨x, rfl⟩⟩
          exact hbig.trans (degree_large (hs (p x)) n1 hnn δ1 hu0 low)
        have hNb : ∀ x, p x = q (N x) := fun x => hA _ _ (hN x).1
        have st := (m4 s).step hu0 (R := blkP p q (arcs N) s) (u' := u₀ - (i + 1)) (e := 1) (fun x y h => by
            change N x = y at h
            change A' x y
            rw [← h]; exact hN x) (by omega) (by omega) (fun x => by rw [arcs_row hNb, Nat.cast_one]) (fun y => by rw [arcs_col hNb, Nat.cast_one]) hC
          (by rw [Nat.cast_one, mul_one]; exact big) fun f => by rw [Nat.cast_one, one_mul]; exact k3 s f
        have e : (fun x y => A x y ∧ ∀ j, (Fin.snoc (α := fun _ => α ≃ β) M N j : α ≃ β) x ≠ y) = fun x y => A' x y ∧ ¬ arcs N x y := by
          funext x y
          refine propext ?_
          rw [Fin.forall_fin_succ']
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (and_assoc).symm
        rw [e]
        exact st
  obtain ⟨M, m1, m2, m3, m4⟩ := key k le_rfl
  have e : u₀ - k = u := by omega
  rw [e] at m4
  exact ⟨M, m1, m2, m3, fun s => (m4 s).sector (hs s) n1 hupos (by omega) (by linarith) δ1 δ2 hlow⟩

end

end Decomp.Extract
