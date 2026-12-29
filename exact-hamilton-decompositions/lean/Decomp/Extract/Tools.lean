module

public import Decomp.Extract.Defs
public import Decomp.Round.Short
public import Decomp.Sector.Asymp
public import ArcMarginals.Realization.Theorem
public import ArcMarginals.Realization.Reduction.Main
public import ArcMarginals.Realization.Couplings.Corollaries

@[expose] public section

/-!
# Tools for the closures

* `exists_index`: the points of a single cycle are numbered by `ZMod r`.
* `IsSector.reindex`: a sector is transported by bijections of its rows and columns.
* `IsSector.toData`: a sector in the sense of the library ArcMarginals.
* `gap_smaller`, `sum_blocks`: small facts on energies.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Extract

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector Decomp.Thin

noncomputable section

/-! ## The numbering of a cycle -/

lemma exists_index {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {τ : Equiv.Perm ι} (h : Decomp.IsCircuit τ) :
    ∃ e : ι ≃ ZMod (Fintype.card ι), ∀ s, e (τ s) = e s + 1 := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  have hb := h.bijective_pow s₀
  let f : ZMod (Fintype.card ι) → ι := fun k => (τ ^ k.val) s₀
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun k l hkl => ?_, by rw [ZMod.card]⟩
    have := hb.1 (a₁ := ⟨k.val, k.val_lt⟩) (a₂ := ⟨l.val, l.val_lt⟩) hkl
    exact ZMod.val_injective _ (congrArg Fin.val this)
  have step : ∀ k, f (k + 1) = τ (f k) := by
    intro k
    change (τ ^ (k + 1).val) s₀ = τ ((τ ^ k.val) s₀)
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hk := k.val_lt
    rcases Nat.lt_or_ge (k.val + 1) (Fintype.card ι) with c | c
    · congr 2
      rw [← ZMod.natCast_zmod_val k]
      norm_cast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using c)]
      rw [Nat.mod_eq_of_lt hk]
    · have e : k.val + 1 = Fintype.card ι := by omega
      have e' : k + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val k]
        have : ((k.val + 1 : ℕ) : ZMod (Fintype.card ι)) = 0 := by rw [e]; exact ZMod.natCast_self _
        push_cast at this ⊢; exact this
      rw [e', e, h.pow_card_apply]
      simp
  refine ⟨(Equiv.ofBijective f hf).symm, fun s => ?_⟩
  rw [Equiv.symm_apply_eq]
  change τ s = f _
  rw [step]
  exact congrArg τ ((Equiv.ofBijective f hf).apply_symm_apply s).symm

/-! ## Transport of sectors -/

section

variable {α β α' β' : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype α'] [Fintype β'] [DecidableEq α'] [DecidableEq β']
  {Y : α → β → ℝ} {a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ}

/-- Renaming the rows and the columns. -/
lemma _root_.Decomp.Sector.IsSector.reindex (h : IsSector a B D F nn n Y) (e : α' ≃ α) (e' : β' ≃ β) : IsSector a B D F nn n fun x y => Y (e x) (e' y) := by
  refine ⟨⟨⟨fun x y => h.bisto.nonneg _ _, fun x => ?_, fun y => ?_⟩, fun f => ?_, ?_, fun C hC S T hS hT f g => ?_⟩, fun x y => h.floor _ _⟩
  · exact (Equiv.sum_comp e' fun y => Y (e x) y).trans (h.bisto.row _)
  · exact (Equiv.sum_comp e fun x => Y x (e' y)).trans (h.bisto.col _)
  · obtain ⟨m, hm⟩ := h.gap fun z => f (z.map e.symm e'.symm)
    refine ⟨m, le_trans (le_of_eq ?_) (hm.trans (le_of_eq ?_))⟩
    · congr 1
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Equiv.sum_comp e, ← Equiv.sum_comp e' fun y => (f (Sum.map e.symm e'.symm (.inr y)) - m) ^ 2]
      simp
    · unfold En
      rw [← Equiv.sum_comp e]
      refine sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp e']
      simp
  · refine le_trans (le_of_eq ?_) h.size
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_congr e, Fintype.card_congr e']
  · have h1 := h.dispersion C hC (S.map e.toEmbedding) (T.map e'.toEmbedding) (by rwa [card_map]) (by rwa [card_map])
      (fun x => f (e.symm x)) fun y => g (e'.symm y)
    simpa using h1

lemma _root_.Decomp.Sector.IsSector.card_eq (h : IsSector a B D F nn n Y) : Fintype.card β = Fintype.card α := card_eq_of_bistochastic h.bisto

/-- A row has at most `n ^ F` entries. -/
lemma card_support {ι' : Type} [Fintype ι'] {f : ι' → ℝ} (hn : 1 ≤ n) (h0 : ∀ z, 0 ≤ f z) (h1 : ∑ z, f z = 1) (hF : ∀ z, f z ≠ 0 → (n : ℝ) ^ (-F) ≤ f z) :
    (#(univ.filter fun z => f z ≠ 0) : ℝ) ≤ (n : ℝ) ^ F := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (#(univ.filter fun z => f z ≠ 0) : ℝ) * (n : ℝ) ^ (-F) ≤ 1 := by
    rw [← nsmul_eq_mul, ← h1]
    refine le_trans (card_nsmul_le_sum _ _ _ fun z hz => hF z (mem_filter.1 hz).2) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => h0 z
  rwa [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hn0 _)] at h2

lemma size_log (h : IsSector a B D F nn n Y) (hn : 1 ≤ n) {D' : ℝ} (hD : D ≤ D') : Real.log (Fintype.card α) ≤ (n : ℝ) ^ D' := by
  have h1 : (Fintype.card α : ℝ) ≤ Real.exp ((n : ℝ) ^ D') := by
    refine le_trans ?_ (h.size.trans (Real.exp_le_exp.2 (rpow_mono hn hD)))
    exact_mod_cast (by rw [Fintype.card_sum]; omega : Fintype.card α ≤ Fintype.card (α ⊕ β))
  rcases Nat.eq_zero_or_pos (Fintype.card α) with c | c
  · rw [c, Nat.cast_zero, Real.log_zero]; exact (rpow_pos hn _).le
  · exact (Real.log_le_iff_le_exp (by exact_mod_cast c)).2 h1

/-- **From the sectors of this library to those of ArcMarginals**, with exponents in the range of the realization theorem. -/
lemma _root_.Decomp.Sector.IsSector.toData (h : IsSector a B D F nn n Y) (hn : 1 ≤ n) {a' B' D' : ℝ} (ha : a' ≤ a) (hB : B ≤ B') (hD : D ≤ D') (hF : F ≤ D') :
    SectorData a' B' D' 1 nn n Y := by
  have h' := h.mono hn ha hB hD hF
  refine ⟨h.bisto, ⟨fun x => ?_, fun y => ?_, fun C hC S T hS hT => ?_⟩, block_of_gap h'.gap, size_log h hn hD⟩
  · exact card_support hn (h.bisto.nonneg x) (h.bisto.row x) (h'.floor x)
  · exact card_support hn (fun x => h.bisto.nonneg x y) (h.bisto.col y) fun x => h'.floor x y
  · rw [one_mul]; exact h'.dispersion C hC S T hS hT

end

/-! ## Laws with a support -/

lemma prob_mono_supp {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) (h0 : ∀ ω, 0 ≤ ν ω) {E E' : Ω → Prop} (h : ∀ ω, ν ω ≠ 0 → E ω → E' ω) :
    prob ν E ≤ prob ν E' := by
  unfold prob
  refine sum_le_sum fun ω _ => ?_
  by_cases c : E ω
  · by_cases z : ν ω = 0
    · simp [z]
    · rw [if_pos c, if_pos (h ω z c)]
  · rw [if_neg c]; split_ifs; exacts [h0 ω, le_rfl]

/-- An event whose complement has probability less than one happens on the support. -/
lemma exists_of_prob_lt {Ω : Type} [Fintype Ω] {ν : Ω → ℝ} (h0 : ∀ ω, 0 ≤ ν ω) (h1 : ∑ ω, ν ω = 1) {E : Ω → Prop} (h : prob ν (fun ω => ¬ E ω) < 1) :
    ∃ ω, ν ω ≠ 0 ∧ E ω := by
  classical
  by_contra c
  push Not at c
  refine absurd h (not_lt.2 (le_of_eq ?_))
  rw [← h1]
  unfold prob
  refine sum_congr rfl fun ω _ => ?_
  by_cases z : ν ω = 0
  · simp [z]
  · rw [if_pos (c ω z)]

/-- `n ^ c ≤ exp n` for large `n`. -/
lemma ev_poly_exp (c : ℝ) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ Real.exp n := by
  filter_upwards [ev_exp_pow 1 c 0 one_pos, eventually_ge_atTop 1] with n h h1
  rw [one_mul, neg_zero, Real.rpow_zero, Real.rpow_one, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
  exact h

end

end Decomp.Extract
