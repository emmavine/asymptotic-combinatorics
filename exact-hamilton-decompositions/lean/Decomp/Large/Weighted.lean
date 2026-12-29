module

public import Decomp.Extract.Host

@[expose] public section

/-!
# Thin Hamilton cycles with a prescribed weight

The realization theorem gives a law with exact marginals. So for every weight `Λ` on the arcs there is a thin circuit whose weight is at least the
mean `∑ W Λ`. The proofs are those of `Decomp/Extract/Bridge.lean` and `HostCycle.lean`, with this choice of the circuit.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Decomp.Large

open Finset Function Filter Topology Realization Realization.Slicing Realization.Reduction Decomp.Sector Decomp.Thin Decomp.Extract

noncomputable section

/-- A circuit of weight at least the mean. -/
lemma exists_weight {V : Type} [Fintype V] [DecidableEq V] {W : V → V → ℝ} {ν : Equiv.Perm V → ℝ} (h : CircuitLaw W ν) (Λ : V → V → ℝ) :
    ∃ σ, ν σ ≠ 0 ∧ ∑ x, ∑ z, marg ν x z * Λ x z ≤ ∑ x, Λ x (σ x) := by
  classical
  have e : ∑ x, ∑ z, marg ν x z * Λ x z = ∑ σ, ν σ * ∑ x, Λ x (σ x) := by
    have h1 : ∀ x, ∑ z, marg ν x z * Λ x z = ∑ σ, ν σ * Λ x (σ x) := fun x => by
      simp only [marg, prob, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_eq_single (σ x) (fun z _ hz => by rw [if_neg (Ne.symm hz), zero_mul]) (by simp), if_pos rfl]
    rw [sum_congr rfl fun x _ => h1 x, sum_comm]
    exact sum_congr rfl fun σ _ => (mul_sum _ _ _).symm
  by_contra hc
  push Not at hc
  obtain ⟨σ₀, -, h0⟩ := exists_ne_zero_of_sum_ne_zero (h.sum_one.trans_ne one_ne_zero)
  set m := ∑ x, ∑ z, marg ν x z * Λ x z
  have : ∑ σ, ν σ * ∑ x, Λ x (σ x) < ∑ σ, ν σ * m := by
    refine sum_lt_sum (fun σ _ => ?_) ⟨σ₀, mem_univ _, mul_lt_mul_of_pos_left (hc σ₀ h0) (lt_of_le_of_ne (h.nonneg _) (Ne.symm h0))⟩
    by_cases c : ν σ = 0
    · rw [c, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hc σ c).le (h.nonneg σ)
  rw [← sum_mul, h.sum_one, one_mul, ← e] at this
  exact lt_irrefl _ this

/-- `ThinCycle` with a weight. -/
def ThinCycleW : Prop :=
  ∀ a B D F c : ℝ, 0 < a → 0 ≤ B → 0 < D → 0 ≤ F → 0 ≤ c → ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β ι : Type) [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι] (p : α → ι) (q : β → ι)
      (W : α → β → ℝ) (ψ : β ≃ α) (τ : Equiv.Perm ι), (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ c → (∀ x y, W x y ≠ 0 → p x = q y) →
      (∀ s, IsSector a B D F nn n (blk p q W s)) → Decomp.IsCircuit τ → (∀ y, p (ψ y) = τ (q y)) → (∀ x y, W x y ≠ 0 → ψ y ≠ x) →
      ∀ Λ : α → β → ℝ, ∃ M : α ≃ β, (∀ x, W x (M x) ≠ 0) ∧ Decomp.IsCircuit (M.trans ψ) ∧
        (∀ s f, En (blk p q (ones (arcs M)) s) f ≤ C * En (blk p q W s) f) ∧ ∑ x, ∑ y, W x y * Λ x y ≤ ∑ x, Λ x (M x)

/-- **The bridge, with a weight**: `ThinCycle`, and the weight of the matching is at least its mean. -/
theorem thinCycleW : ThinCycleW := by
  intro a B D F c ha hB hD hF hc
  set a' := min a (1 / 2) with ha'
  set B' := max B 1 with hB'
  set D' := D + F + c + 2 with hD'
  have a0 : 0 < a' := lt_min ha (by norm_num)
  have a1 : a' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C₀, h0⟩ := realization a' B' D' a0 a1 (le_max_right _ _) (by linarith)
  refine ⟨max 1 C₀, le_max_left _ _, fun nn => ?_⟩
  obtain ⟨n₁, ε, -, h1⟩ := h0 nn
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and (ev_poly_exp c))
  refine ⟨max n₁ n₂, fun n hn α β ι _ _ _ _ _ _ p q W ψ τ hι h hb hτc hτ hloop Λ => ?_⟩
  obtain ⟨n2, hexp⟩ := h2 n ((le_max_right _ _).trans hn)
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨ψ.symm, fun x => hα.elim x, fun x => hα.elim x, fun s f => ?_, by simp⟩
    have z : ∀ M : α → β → ℝ, En (blk p q M s) f = 0 := fun M => sum_eq_zero fun x _ => hα.elim x.1
    rw [z, z, mul_zero]
  have hιn : Nonempty ι := ⟨p hα.some⟩
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨e, he⟩ := exists_index hτc
  have hsize : Real.log (Fintype.card α) ≤ (n : ℝ) ^ D' := by
    have cb : ∀ s, (Fintype.card {x // p x = s} : ℝ) ≤ Real.exp ((n : ℝ) ^ D) := fun s => by
      refine le_trans ?_ (hb s).size
      exact_mod_cast (by rw [Fintype.card_sum]; omega : Fintype.card {x // p x = s} ≤ Fintype.card ({x // p x = s} ⊕ {y // q y = s}))
    have c1 : (Fintype.card α : ℝ) = ∑ s, (Fintype.card {x // p x = s} : ℝ) := by
      have := sum_fib p fun _ => 1
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
      exact this.symm
    have c2 : (Fintype.card α : ℝ) ≤ Real.exp (n + (n : ℝ) ^ D) := by
      rw [c1, Real.exp_add]
      refine (sum_le_sum fun s _ => cb s).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hι.trans hexp) (Real.exp_pos _).le
    refine (Real.log_le_iff_le_exp (by exact_mod_cast Fintype.card_pos)).2 (c2.trans (Real.exp_le_exp.2 ?_))
    have x1 : (n : ℝ) ≤ (n : ℝ) ^ (D + 1) := by
      conv_lhs => rw [← Real.rpow_one n]
      exact rpow_mono n1 (by linarith)
    have x2 : (n : ℝ) ^ D ≤ (n : ℝ) ^ (D + 1) := rpow_mono n1 (by linarith)
    have x3 : 2 * (n : ℝ) ^ (D + 1) ≤ (n : ℝ) ^ (D + 1 + 1) := by
      rw [Real.rpow_add (by linarith) (D + 1) 1, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left r2 (rpow_pos n1 _).le
    have x4 : (n : ℝ) ^ (D + 1 + 1) ≤ (n : ℝ) ^ D' := rpow_mono n1 (by linarith)
    linarith
  have hadm := admissible_of_blocks (a := a') (B := B') (D' := D') n1 h
    (fun s => (hb s).mono n1 (min_le_left _ _) (le_max_left _ _) (by linarith) (by linarith)) hτ hloop (hι.trans (rpow_mono n1 (by linarith))) e he hsize
  obtain ⟨ν, hν⟩ := h1 n ((le_max_left _ _).trans hn) _ _ _ _ hadm
  obtain ⟨σ, hσ, hσW⟩ := exists_weight hν.law (fun x z => Λ x (ψ.symm z))
  obtain ⟨hc1, hs⟩ := hν.law.supp σ hσ
  refine ⟨σ.trans ψ.symm, hs, ?_, fun s f => ?_, ?_⟩
  · have : (σ.trans ψ.symm).trans ψ = σ := by ext x; simp
    rw [this]; exact hc1
  on_goal 2 =>
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) hσW
    rw [← Equiv.sum_comp ψ.symm]
    exact sum_congr rfl fun z _ => by rw [hν.marginal]
  have W0 := blk_nonneg h fun s => (hb s).bisto.nonneg
  have E0 : 0 ≤ En (blk p q W s) f := En_nonneg (hb s).bisto.nonneg f
  set f' : α → ℝ := fun x => if hx : p x = s then f (.inl ⟨x, hx⟩) else 0 with hf'
  set g' : β → ℝ := fun y => if hy : q y = s then f (.inr ⟨y, hy⟩) else 0 with hg'
  have f1 : ∀ x : {x // p x = s}, f' x = f (.inl x) := fun x => dif_pos x.2
  have g1 : ∀ y : {y // q y = s}, g' y = f (.inr y) := fun y => dif_pos y.2
  have ht := hν.thin σ hσ (e s) f' fun z => g' (ψ.symm z)
  have S1 : ∀ (F : α → ℝ), ∑ x ∈ classOf (fun x => e (p x)) (e s), F x = ∑ x : {x // p x = s}, F x := fun F =>
    sum_subtype _ (fun x => by simp [classOf]) F
  rw [S1, S1] at ht
  have key : ∀ (M : α → β → ℝ), (∀ x y, M x y ≠ 0 → p x = q y) →
      En (blk p q M s) f = ∑ x : {x // p x = s}, ∑ y, M x y * (f' x - g' y) ^ 2 := by
    intro M hM
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨x, rfl⟩ := x
    rw [← row_block hM x fun y => (f' x - g' y) ^ 2]
    exact sum_congr rfl fun y _ => by rw [f1 ⟨x, rfl⟩, g1]; rfl
  have k1 : En (blk p q (ones (arcs (σ.trans ψ.symm))) s) f = ∑ x : {x // p x = s}, (f' x - g' (ψ.symm (σ x))) ^ 2 := by
    rw [key _ fun x y hxy => ?_]
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single (ψ.symm (σ x)) (fun y _ hy => ?_) (fun h => absurd (mem_univ _) h)]
      · simp [ones, arcs]
      · rw [ones, if_neg (fun h => hy h.symm), zero_mul]
    · have : arcs (σ.trans ψ.symm) x y := by by_contra c; exact hxy (if_neg c)
      rw [← this]
      exact h _ _ (hs x)
  have k2 : En (blk p q W s) f = ∑ x : {x // p x = s}, ∑ z, W x (ψ.symm z) * (f' x - g' (ψ.symm z)) ^ 2 := by
    rw [key W h]
    exact sum_congr rfl fun x _ => (Equiv.sum_comp ψ.symm fun y => W x y * (f' x - g' y) ^ 2).symm
  rw [k1]
  rw [← k2] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) E0)

section Host

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The two forms of the thin cycle, for the arcs from `I` to `J` and from `J` to `I`. -/
lemma host_arcsW (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) (u : ℕ), Shape G I J → IsSector a B D F nn n (hostBlk G u I J) → ∀ Λ : V → V → ℝ,
      ∃ σ : Equiv.Perm V, Decomp.IsCircuit σ ∧ (∀ x, G.Adj x (σ x)) ∧
        (∀ f, En (ones (rct (arcs σ) I J)) f ≤ C * En (hostBlk G u I J) f) ∧ (∀ f, En (ones (rct (arcs σ) J I)) f ≤ C * En (hostBlk G u J I) f) ∧
        ∑ x, ∑ y, scaled G.Adj u x y * Λ x y ≤ ∑ x, Λ x (σ x) := by
  obtain ⟨C, hC, h0⟩ := thinCycleW a B D F 1 ha hB hD hF zero_le_one
  refine ⟨C, hC, fun nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  refine ⟨max n₁ 2, fun n hn V _ _ G I J u hS hY Λ => ?_⟩
  have n2 : 2 ≤ n := (le_max_right _ _).trans hn
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  rcases hS with ⟨rfl, rfl⟩ | ⟨hJ, hG⟩
  · let e : ∀ s : Unit, {x : V // (fun _ : V => ()) x = s} ≃ (univ : Finset V) := fun s => Equiv.subtypeEquivRight fun x => by simp
    obtain ⟨M, m1, m2, m3, m5⟩ := h1 n ((le_max_left _ _).trans hn) V V Unit (fun _ => ()) (fun _ => ()) (scaled G.Adj u) (Equiv.refl V) 1
      (by rw [Fintype.card_unit, Real.rpow_one, Nat.cast_one]; linarith) (fun _ _ _ => rfl) (fun s => hY.reindex (e s) (e s)) (fun _ _ => ⟨0, rfl⟩)
      (fun _ => rfl) (fun x y h hxy => (scaled_ne h).ne hxy.symm) Λ
    have m4 : ∀ f, En (ones (rct (arcs M) univ univ)) f ≤ C * En (hostBlk G u univ univ) f := thin_reindex (e ()) (e ()) (m3 ())
    exact ⟨M, m2, fun x => scaled_ne (m1 x), m4, m4, m5⟩
  · let p : V → Bool := fun x => decide (x ∈ I)
    let q : V → Bool := fun y => decide (y ∈ J)
    let e1 : {x : V // p x = true} ≃ I := Equiv.subtypeEquivRight fun x => by simp [p]
    let e2 : {x : V // q x = true} ≃ J := Equiv.subtypeEquivRight fun x => by simp [q]
    let e3 : {x : V // p x = false} ≃ J := Equiv.subtypeEquivRight fun x => by simp [p, hJ]
    let e4 : {x : V // q x = false} ≃ I := Equiv.subtypeEquivRight fun x => by simp [q, hJ]
    obtain ⟨M, m1, m2, m3, m5⟩ := h1 n ((le_max_left _ _).trans hn) V V Bool p q (scaled G.Adj u) (Equiv.refl V) Equiv.boolNot
      (by rw [Fintype.card_bool, Real.rpow_one]; exact r2) (fun x y h => by have := hG x y (scaled_ne h); simp only [p, q, this]) (fun s => by
        cases s
        · exact (hostBlk_symm hY).reindex e3 e4
        · exact hY.reindex e1 e2) (fun s t => by
        by_cases h : s = t
        · exact ⟨0, h⟩
        · refine ⟨1, ?_⟩
          revert h
          cases s <;> cases t <;> simp)
      (fun y => by by_cases h : y ∈ I <;> simp [p, q, hJ, h]) (fun x y h hxy => (scaled_ne h).ne hxy.symm) Λ
    exact ⟨M, m2, fun x => scaled_ne (m1 x), thin_reindex e1 e2 (m3 true), thin_reindex e3 e4 (m3 false), m5⟩

/-- **A thin Hamilton cycle.** -/
theorem host_cycleW (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (I J : Finset V) (u : ℕ), Shape G I J →
      IsSector a B D F nn n (hostBlk G u I J) → ∀ Λ : V → V → ℝ, ∃ σ : Equiv.Perm V, Decomp.IsCircuit σ ∧ (∀ x, G.Adj x (σ x)) ∧ 3 ≤ Nat.card V ∧
        (∀ f, En (ones (rct (cycleGraph σ).Adj I J)) f ≤ 2 * C * En (hostBlk G u I J) f) ∧ ∑ x, ∑ y, scaled G.Adj u x y * Λ x y ≤ ∑ x, Λ x (σ x) := by
  obtain ⟨C, hC, h0⟩ := host_arcsW a B D F ha hB hD hF
  refine ⟨C, hC, fun nn => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn
  refine ⟨max n₁ (max 3 (nn 1)), fun n hn V _ _ _ G I J u hS hY Λ => ?_⟩
  have n3 : 3 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnn : nn 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := h1 n ((le_max_left _ _).trans hn) V G I J u hS hY Λ
  refine ⟨σ, s1, s2, ?_, fun f => ?_, s5⟩
  · have hc := hY.card_eq
    have hI : Nonempty I := by
      obtain ⟨x⟩ := ‹Nonempty V›
      rcases hS.mem x with h | h
      · exact ⟨⟨x, h⟩⟩
      · have : 0 < Fintype.card I := by rw [← hc]; exact Fintype.card_pos_iff.2 ⟨⟨x, h⟩⟩
        exact Fintype.card_pos_iff.1 this
    have h2 := hY.toIsWeakSector.large ha (by omega) 1 hnn
    rw [pow_one] at h2
    have h3 : n < Fintype.card I := by exact_mod_cast h2
    have h4 : Fintype.card I ≤ Fintype.card V := Fintype.card_subtype_le _
    rw [Nat.card_eq_fintype_card]; omega
  · have h1 : En (ones (rct (cycleGraph σ).Adj I J)) f ≤ En (ones (rct (arcs σ) I J)) f + En (ones (rct (arcs σ) J I)) fun z => f z.swap := by
      have e : En (ones (rct (arcs σ) J I)) (fun z => f z.swap) = En (fun (x : I) (y : J) => ones (rct (arcs σ) J I) y x) f := by
        rw [← En_transpose]
      rw [e]
      have e' : ∀ M M' : I → J → ℝ, En M f + En M' f = En (fun x y => M x y + M' x y) f := fun M M' => by
        simp only [En, add_mul, sum_add_distrib]
      rw [e']
      refine En_mono (fun x y => ?_) f
      have a0 := ones_nonneg (rct (arcs σ) I J) x y
      have b0 := ones_nonneg (rct (arcs σ) J I) y x
      by_cases c : rct (cycleGraph σ).Adj I J x y
      · rw [ones_of c]
        rcases c.2 with c | c
        · rw [ones_of (A := rct (arcs σ) I J) c]; linarith
        · rw [ones_of (A := rct (arcs σ) J I) c]; linarith
      · rw [ones_not c]; linarith
    have h2 : En (hostBlk G u J I) (fun z => f z.swap) = En (hostBlk G u I J) f := by
      rw [← En_transpose, hostBlk_swap]
    have h3 := s4 fun z => f z.swap
    rw [h2] at h3
    linarith [s3 f]

end Host

end

end Decomp.Large
