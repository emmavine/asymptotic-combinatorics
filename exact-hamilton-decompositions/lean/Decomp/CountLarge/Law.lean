module

public import Decomp.Count.Cycles

@[expose] public section

/-!
# The law of a thin Hamilton cycle in a host

`host_law`: for a regular graph whose block is a sector, a law on the circuits of the graph, thin with a fixed constant, with exact marginals and with entropy at
least `N (log u - 1 - ε)`. The proofs are those of `Decomp/Count/Cycles.lean`, keeping the whole law of the realization theorem instead of its support.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Decomp.CountLarge

open Finset Function Filter Topology Realization Realization.Slicing Realization.Reduction Decomp Decomp.Count Decomp.Sector Decomp.Thin Decomp.Extract

noncomputable section

/-- The law of the realization theorem for a matrix whose blocks are sectors. -/
lemma thin_law (a B D F c : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) (hc : 0 ≤ c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V ι : Type) [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι] [Nonempty V] (p q : V → ι)
      (W : V → V → ℝ) (τ : Equiv.Perm ι), (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ c → (∀ x y, W x y ≠ 0 → p x = q y) →
      (∀ s, IsSector a B D F nn n (blk p q W s)) → Decomp.IsCircuit τ → (∀ y, p (Equiv.refl V y) = τ (q y)) → (∀ x y, W x y ≠ 0 → Equiv.refl V y ≠ x) →
      ∃ ν : Equiv.Perm V → ℝ, (∀ σ, 0 ≤ ν σ) ∧ ∑ σ, ν σ = 1 ∧ (∀ σ, ν σ ≠ 0 → (∀ x, W x (σ x) ≠ 0) ∧ Decomp.IsCircuit σ ∧
        ∀ s f, En (blk p q (ones (arcs σ)) s) f ≤ C * En (blk p q W s) f) ∧ (∀ x y, prob ν (fun σ => σ x = y) = W x y) ∧
        ∑ x, ∑ y, Real.negMulLog (W x y) - Fintype.card V - ε * Fintype.card V ≤ ∑ σ, Real.negMulLog (ν σ) := by
  set a' := min a (1 / 2) with ha'
  set B' := max B 1 with hB'
  set D' := D + F + c + 2 with hD'
  have a0 : 0 < a' := lt_min ha (by norm_num)
  have a1 : a' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C₀, h0⟩ := realization a' B' D' a0 a1 (le_max_right _ _) (by linarith)
  refine ⟨max 1 C₀, le_max_left _ _, fun nn η hη => ?_⟩
  obtain ⟨n₁, ε, hε, h1⟩ := h0 nn
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and ((ev_poly_exp c).and (hε.eventually_le_const hη)))
  refine ⟨max n₁ n₂, fun n hn V ι _ _ _ _ _ p q W τ hι h hb hτc hτ hloop => ?_⟩
  obtain ⟨n2, hexp, hεn⟩ := h2 n ((le_max_right _ _).trans hn)
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have hιn : Nonempty ι := ⟨p (Classical.arbitrary V)⟩
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨e, he⟩ := exists_index hτc
  have hsize : Real.log (Fintype.card V) ≤ (n : ℝ) ^ D' := by
    have cb : ∀ s, (Fintype.card {x // p x = s} : ℝ) ≤ Real.exp ((n : ℝ) ^ D) := fun s => by
      refine le_trans ?_ (hb s).size
      exact_mod_cast (by rw [Fintype.card_sum]; omega : Fintype.card {x // p x = s} ≤ Fintype.card ({x // p x = s} ⊕ {y // q y = s}))
    have c1 : (Fintype.card V : ℝ) = ∑ s, (Fintype.card {x // p x = s} : ℝ) := by
      have := sum_fib p fun _ => 1
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
      exact this.symm
    have c2 : (Fintype.card V : ℝ) ≤ Real.exp (n + (n : ℝ) ^ D) := by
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
  refine ⟨ν, hν.law.nonneg, hν.law.sum_one, fun σ hσ => ?_, hν.marginal, ?_⟩
  swap
  · refine le_trans ?_ hν.ent
    have := mul_le_mul_of_nonneg_right hεn (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    have e1 : matEntropy (fun x z => W x ((Equiv.refl V).symm z)) = ∑ x, ∑ y, Real.negMulLog (W x y) := rfl
    rw [e1]
    linarith
  obtain ⟨hc1, hs⟩ := hν.law.supp σ hσ
  refine ⟨hs, hc1, fun s f => ?_⟩
  have W0 := blk_nonneg h fun s => (hb s).bisto.nonneg
  have E0 : 0 ≤ En (blk p q W s) f := En_nonneg (hb s).bisto.nonneg f
  set f' : V → ℝ := fun x => if hx : p x = s then f (.inl ⟨x, hx⟩) else 0 with hf'
  set g' : V → ℝ := fun y => if hy : q y = s then f (.inr ⟨y, hy⟩) else 0 with hg'
  have f1 : ∀ x : {x // p x = s}, f' x = f (.inl x) := fun x => dif_pos x.2
  have g1 : ∀ y : {y // q y = s}, g' y = f (.inr y) := fun y => dif_pos y.2
  have ht := hν.thin σ hσ (e s) f' g'
  have S1 : ∀ (F : V → ℝ), ∑ x ∈ classOf (fun x => e (p x)) (e s), F x = ∑ x : {x // p x = s}, F x := fun F =>
    sum_subtype _ (fun x => by simp [classOf]) F
  rw [S1, S1] at ht
  have key : ∀ (M : V → V → ℝ), (∀ x y, M x y ≠ 0 → p x = q y) →
      En (blk p q M s) f = ∑ x : {x // p x = s}, ∑ y, M x y * (f' x - g' y) ^ 2 := by
    intro M hM
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨x, rfl⟩ := x
    rw [← row_block hM x fun y => (f' x - g' y) ^ 2]
    exact sum_congr rfl fun y _ => by rw [f1 ⟨x, rfl⟩, g1]; rfl
  have k1 : En (blk p q (ones (arcs σ)) s) f = ∑ x : {x // p x = s}, (f' x - g' (σ x)) ^ 2 := by
    rw [key _ fun x y hxy => ?_]
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single (σ x) (fun y _ hy => ?_) (fun h => absurd (mem_univ _) h)]
      · simp [ones, arcs]
      · rw [ones, if_neg (fun h => hy h.symm), zero_mul]
    · have : arcs σ x y := by by_contra c; exact hxy (if_neg c)
      rw [← this]
      exact h _ _ (hs x)
  have k2 : En (blk p q W s) f = ∑ x : {x // p x = s}, ∑ z, W x z * (f' x - g' z) ^ 2 := by
    rw [key W h]
  rw [k1]
  replace ht : ∑ x : {x // p x = s}, (f' x - g' (σ x)) ^ 2 ≤ C₀ * ∑ x : {x // p x = s}, ∑ z, W x z * (f' x - g' z) ^ 2 := ht
  rw [← k2] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) E0)

/-- The law, with the energy bounds for the arcs from `I` to `J` and from `J` to `I`. -/
lemma arcs_law (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (I J : Finset V) (u : ℕ), Shape G I J → IsRegular G u → 0 < u →
      IsSector a B D F nn n (hostBlk G u I J) → ∃ ν : Equiv.Perm V → ℝ, (∀ σ, 0 ≤ ν σ) ∧ ∑ σ, ν σ = 1 ∧ (∀ σ, ν σ ≠ 0 → Decomp.IsCircuit σ ∧ (∀ x, G.Adj x (σ x)) ∧
        (∀ f, En (ones (rct (arcs σ) I J)) f ≤ C * En (hostBlk G u I J) f) ∧ ∀ f, En (ones (rct (arcs σ) J I)) f ≤ C * En (hostBlk G u J I) f) ∧
        (∀ x y, prob ν (fun σ => σ x = y) = scaled G.Adj u x y) ∧ Nat.card V * (Real.log u - 1 - ε) ≤ ∑ σ, Real.negMulLog (ν σ) := by
  obtain ⟨C, hC, h0⟩ := thin_law a B D F 1 ha hB hD hF zero_le_one
  refine ⟨C, hC, fun nn ε hε => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn ε hε
  refine ⟨max n₁ 2, fun n hn V _ _ _ G I J u hS hG hu hY => ?_⟩
  have n2 : 2 ≤ n := (le_max_right _ _).trans hn
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have ent : Nat.card V * (Real.log u - 1 - ε) = ∑ x, ∑ y, Real.negMulLog (scaled G.Adj u x y) - Fintype.card V - ε * Fintype.card V := by
    rw [entropy_scaled hG hu, Nat.card_eq_fintype_card]; ring
  rw [ent]
  rcases hS with ⟨rfl, rfl⟩ | ⟨hJ, hGs⟩
  · let e : ∀ s : Unit, {x : V // (fun _ : V => ()) x = s} ≃ (univ : Finset V) := fun s => Equiv.subtypeEquivRight fun x => by simp
    obtain ⟨ν, m1, m2, m3, m4, m5⟩ := h1 n ((le_max_left _ _).trans hn) V Unit (fun _ => ()) (fun _ => ()) (scaled G.Adj u) 1
      (by rw [Fintype.card_unit, Real.rpow_one, Nat.cast_one]; linarith) (fun _ _ _ => rfl) (fun s => hY.reindex (e s) (e s)) (fun _ _ => ⟨0, rfl⟩)
      (fun _ => rfl) fun x y h hxy => (scaled_ne h).ne hxy.symm
    refine ⟨ν, m1, m2, fun M hM => ?_, m4, m5⟩
    obtain ⟨a1, a2, a3⟩ := m3 M hM
    have a4 : ∀ f, En (ones (rct (arcs M) univ univ)) f ≤ C * En (hostBlk G u univ univ) f := thin_reindex (e ()) (e ()) (a3 ())
    exact ⟨a2, fun x => scaled_ne (a1 x), a4, a4⟩
  · let p : V → Bool := fun x => decide (x ∈ I)
    let q : V → Bool := fun y => decide (y ∈ J)
    let e1 : {x : V // p x = true} ≃ I := Equiv.subtypeEquivRight fun x => by simp [p]
    let e2 : {x : V // q x = true} ≃ J := Equiv.subtypeEquivRight fun x => by simp [q]
    let e3 : {x : V // p x = false} ≃ J := Equiv.subtypeEquivRight fun x => by simp [p, hJ]
    let e4 : {x : V // q x = false} ≃ I := Equiv.subtypeEquivRight fun x => by simp [q, hJ]
    obtain ⟨ν, m1, m2, m3, m4, m5⟩ := h1 n ((le_max_left _ _).trans hn) V Bool p q (scaled G.Adj u) Equiv.boolNot
      (by rw [Fintype.card_bool, Real.rpow_one]; exact r2) (fun x y h => by have := hGs x y (scaled_ne h); simp only [p, q, this]) (fun s => by
        cases s
        · exact (hostBlk_symm hY).reindex e3 e4
        · exact hY.reindex e1 e2) (fun s t => by
        by_cases h : s = t
        · exact ⟨0, h⟩
        · refine ⟨1, ?_⟩
          revert h
          cases s <;> cases t <;> simp)
      (fun y => by by_cases h : y ∈ I <;> simp [p, q, hJ, h]) fun x y h hxy => (scaled_ne h).ne hxy.symm
    refine ⟨ν, m1, m2, fun M hM => ?_, m4, m5⟩
    obtain ⟨a1, a2, a3⟩ := m3 M hM
    exact ⟨a2, fun x => scaled_ne (a1 x), thin_reindex e1 e2 (a3 true), thin_reindex e3 e4 (a3 false)⟩

/-- A law on the Hamilton circuits of a `u`-regular graph: thin, with exact marginals, with large entropy. -/
structure CycleLaw {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u : ℕ) (I J : Finset V) (C ε : ℝ) (ν : Equiv.Perm V → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ ν σ
  sum_one : ∑ σ, ν σ = 1
  circuit : ∀ σ, ν σ ≠ 0 → Decomp.IsCircuit σ
  adj : ∀ σ, ν σ ≠ 0 → ∀ x, G.Adj x (σ x)
  thin : ∀ σ, ν σ ≠ 0 → ∀ f, En (ones (rct (cycleGraph σ).Adj I J)) f ≤ C * En (hostBlk G u I J) f
  marg : ∀ x y, ∑ σ, ν σ * (if σ x = y then 1 else 0) = ones G.Adj x y / u
  ent : Nat.card V * (Real.log u - 1 - ε) ≤ ∑ σ, Real.negMulLog (ν σ)

/-- **The law of a thin Hamilton cycle.** -/
theorem host_law (a B D F : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ C : ℝ, 1 ≤ C ∧ ∀ nn : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (I J : Finset V) (u : ℕ), Shape G I J → IsRegular G u → 0 < u →
      IsSector a B D F nn n (hostBlk G u I J) → ∃ ν, CycleLaw G u I J (2 * C) ε ν := by
  obtain ⟨C, hC, h0⟩ := arcs_law a B D F ha hB hD hF
  refine ⟨C, hC, fun nn ε hε => ?_⟩
  obtain ⟨n₁, h1⟩ := h0 nn ε hε
  refine ⟨n₁, fun n hn V _ _ _ G I J u hS hG hu hY => ?_⟩
  obtain ⟨ν, m1, m2, m3, m4, m5⟩ := h1 n hn V G I J u hS hG hu hY
  refine ⟨ν, m1, m2, fun σ hσ => (m3 σ hσ).1, fun σ hσ => (m3 σ hσ).2.1, fun σ hσ f => ?_, fun x y => ?_, m5⟩
  · obtain ⟨-, -, s3, s4⟩ := m3 σ hσ
    have h1 : En (ones (rct (cycleGraph σ).Adj I J)) f ≤ En (ones (rct (arcs σ) I J)) f + En (ones (rct (arcs σ) J I)) fun z => f z.swap := by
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
  · have := m4 x y
    unfold prob at this
    rw [show ones G.Adj x y / u = scaled G.Adj u x y from rfl, ← this]
    refine sum_congr rfl fun σ _ => ?_
    by_cases c : σ x = y
    · rw [if_pos c, if_pos c, mul_one]
    · rw [if_neg c, if_neg c, mul_zero]

end

end Decomp.CountLarge
