module

public import Decomp.Extract.Closing

@[expose] public section

/-!
# From sectors to the realization theorem

`admissible_of_blocks`: a matrix whose blocks are sectors, with columns renamed by a bijection which permutes the blocks cyclically, is admissible.
`thinCycle : ThinCycle`: it contains a thin perfect matching which this bijection closes into a single cycle. That the classes have the same
size is a consequence of the hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Decomp.Extract

open Finset Function Filter Topology Realization Realization.Slicing Realization.Reduction Decomp.Sector Decomp.Thin

noncomputable section

section Blocks

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι] {p : α → ι} {q : β → ι}

/-- A sum over the blocks of a set. -/
lemma sum_fib {γ : Type} [Fintype γ] (p : γ → ι) (F : γ → ℝ) : ∑ s, ∑ x : {x // p x = s}, F x = ∑ x, F x := Fintype.sum_fiberwise p F

/-- The sum over a block of the entries of a row. -/
lemma row_block {W : α → β → ℝ} (h : ∀ x y, W x y ≠ 0 → p x = q y) (x : α) (F : β → ℝ) :
    ∑ y : {y // q y = p x}, W x y * F y = ∑ y, W x y * F y := by
  rw [← sum_fib q fun y => W x y * F y]
  symm
  refine sum_eq_single (p x) (fun s _ hs => sum_eq_zero fun y _ => ?_) fun h => absurd (mem_univ _) h
  have : W x y = 0 := by
    by_contra c
    exact hs (by rw [h x y c, y.2])
  rw [this, zero_mul]

/-- A sum over all entries, block by block. -/
lemma sum_blocks {W : α → β → ℝ} (h : ∀ x y, W x y ≠ 0 → p x = q y) (F : α → β → ℝ) :
    ∑ x, ∑ y, W x y * F x y = ∑ s, ∑ x : {x // p x = s}, ∑ y : {y // q y = s}, W x y * F x y := by
  rw [← sum_fib p]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
  obtain ⟨x, rfl⟩ := x
  exact (row_block h x fun y => F x y).symm

lemma blk_nonneg {W : α → β → ℝ} (h : ∀ x y, W x y ≠ 0 → p x = q y) (hb : ∀ s x y, 0 ≤ blk p q W s x y) (x : α) (y : β) : 0 ≤ W x y := by
  by_cases c : W x y = 0
  · rw [c]
  · exact hb (p x) ⟨x, rfl⟩ ⟨y, (h x y c).symm⟩

lemma row_one {W : α → β → ℝ} (h : ∀ x y, W x y ≠ 0 → p x = q y) (hb : ∀ s, Bistochastic₂ (blk p q W s)) (x : α) : ∑ y, W x y = 1 := by
  have h1 := row_block h x fun _ => 1
  simp only [mul_one] at h1
  rw [← h1]
  exact (hb (p x)).row ⟨x, rfl⟩

lemma col_one {W : α → β → ℝ} (h : ∀ x y, W x y ≠ 0 → p x = q y) (hb : ∀ s, Bistochastic₂ (blk p q W s)) (y : β) : ∑ x, W x y = 1 := by
  have h1 := row_block (W := fun y x => W x y) (fun y x hyx => (h x y hyx).symm) y fun _ => 1
  simp only [mul_one] at h1
  rw [← h1]
  exact (hb (q y)).col ⟨y, rfl⟩

/-- **Admissibility.** -/
theorem admissible_of_blocks {a B D' : ℝ} {nn : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) {W : α → β → ℝ} (h : ∀ x y, W x y ≠ 0 → p x = q y)
    (hb : ∀ s, IsSector a B D' D' nn n (blk p q W s)) {ψ : β ≃ α} {τ : Equiv.Perm ι} (hτ : ∀ y, p (ψ y) = τ (q y)) (hloop : ∀ x y, W x y ≠ 0 → ψ y ≠ x)
    {r : ℕ} [NeZero r] (hr : (r : ℝ) ≤ (n : ℝ) ^ D') (e : ι ≃ ZMod r) (he : ∀ s, e (τ s) = e s + 1) (hsize : Real.log (Fintype.card α) ≤ (n : ℝ) ^ D') :
    Admissible a B D' nn n (fun x z => W x (ψ.symm z)) r fun x => e (p x) := by
  classical
  have W0 := blk_nonneg h fun s => (hb s).bisto.nonneg
  have S1 : ∀ (s : ι) (F : α → ℝ), ∑ x ∈ classOf (fun x => e (p x)) (e s), F x = ∑ x : {x // p x = s}, F x := fun s F =>
    sum_subtype _ (fun x => by simp [classOf]) F
  have S2 : ∀ (s : ι) (F : α → ℝ), ∑ x ∈ classOf (fun x => e (p x)) (e s + 1), F x = ∑ y : {y // q y = s}, F (ψ y) := fun s F => by
    rw [← he, S1]
    exact (Equiv.sum_comp (ψ.subtypeEquiv (p := fun y => q y = s) (q := fun x => p x = τ s) fun y => by rw [hτ]; exact τ.injective.eq_iff.symm)
      fun x : {x // p x = τ s} => F x).symm
  have cards : ∀ s, #(classOf (fun x => e (p x)) (e s + 1)) = #(classOf (fun x => e (p x)) (e s)) := fun s => by
    have h1 := S1 s fun _ => 1
    have h2 := S2 s fun _ => 1
    have h3 := (hb s).card_eq
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h1 h2
    have h4 : (#(classOf (fun x => e (p x)) (e s + 1)) : ℝ) = #(classOf (fun x => e (p x)) (e s)) := by rw [h1, h2, h3]
    exact_mod_cast h4
  refine
    { bisto := ⟨fun x z => W0 _ _, fun x => ?_, fun z => col_one h (fun s => (hb s).bisto) _⟩
      diag := fun x => ?_
      size := hsize
      r_pos := NeZero.one_le
      r_le := hr
      card_eq := ?_
      step := fun x z hxz => ?_
      gap := fun i f g => ?_
      floor := fun x z hxz => ?_
      localNorm := fun C hC S T hS hT f g => ?_ }
  · exact (Equiv.sum_comp ψ.symm fun y => W x y).trans (row_one h (fun s => (hb s).bisto) x)
  · by_contra c
    exact hloop _ _ c (ψ.apply_symm_apply x)
  · have key : ∀ k : ℕ, #(classOf (fun x => e (p x)) (k : ZMod r)) = #(classOf (fun x => e (p x)) (0 : ZMod r)) := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero]
      | succ k ih =>
        obtain ⟨s, hs⟩ := e.surjective (k : ZMod r)
        rw [Nat.cast_succ, ← hs, cards, hs, ih]
    intro i j
    rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, key, key]
  · have h1 := h _ _ hxz
    have h2 := hτ (ψ.symm z)
    rw [ψ.apply_symm_apply] at h2
    change e (p z) = e (p x) + 1
    rw [h2, ← h1, he]
  · obtain ⟨s, rfl⟩ := e.surjective i
    obtain ⟨m, hm⟩ := (hb s).gap (Sum.elim (fun x => f x) fun y => g (ψ y))
    refine ⟨m, ?_⟩
    rw [S1, S2, S1]
    refine le_trans (le_of_eq ?_) (hm.trans (le_of_eq (sum_congr rfl fun x _ => ?_)))
    · rw [Fintype.sum_sum_type]; rfl
    · rw [S2]; simp [blk]
  · have h1 := (hb (p x)).floor ⟨x, rfl⟩ ⟨ψ.symm z, (h _ _ hxz).symm⟩
    exact h1 hxz
  · set b := (n : ℝ) ^ (-a)
    set f' : α → ℝ := fun x => if x ∈ S then f x else 0 with hf'
    set g' : β → ℝ := fun y => if ψ y ∈ T then g (ψ y) else 0 with hg'
    have e1 : ∑ x ∈ S, ∑ z ∈ T, W x (ψ.symm z) * f x * g z = ∑ x, ∑ y, W x y * (f' x * g' y) := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter]
      rw [sum_eq_zero (s := univ.filter fun x => ¬ x ∈ S) fun x hx => sum_eq_zero fun y _ => by simp [hf', (mem_filter.1 hx).2], add_zero]
      refine sum_congr rfl fun x hx => ?_
      rw [← Equiv.sum_comp ψ.symm fun y => W x y * (f' x * g' y), ← sum_filter_add_sum_filter_not univ (· ∈ T), filter_mem_eq_inter, univ_inter]
      rw [sum_eq_zero (s := univ.filter fun x => ¬ x ∈ T) fun z hz => by simp [hg', (mem_filter.1 hz).2], add_zero]
      exact sum_congr rfl fun z hz => by simp [hf', hg', hx, hz]; ring
    have e2 : ∑ x ∈ S, f x ^ 2 = ∑ s, ∑ x : {x // p x = s}, f' x ^ 2 := by
      rw [sum_fib p fun x => f' x ^ 2]
      simp [hf', ite_pow]
    have e3 : ∑ z ∈ T, g z ^ 2 = ∑ s, ∑ y : {y // q y = s}, g' y ^ 2 := by
      rw [sum_fib q fun y => g' y ^ 2, ← Equiv.sum_comp ψ.symm]
      simp [hg', ite_pow]
    have e4 : b ^ 2 * ∑ s, ∑ x : {x // p x = s}, f' x ^ 2 = ∑ s, b ^ 2 * ∑ x : {x // p x = s}, f' x ^ 2 := mul_sum _ _ _
    rw [e1, sum_blocks h, e2, e3, e4]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun s _ => by positivity) (fun s _ => by positivity) fun s _ => ?_
    set S' : Finset {x // p x = s} := univ.filter fun x => (x : α) ∈ S with hS'
    set T' : Finset {y // q y = s} := univ.filter fun y => ψ y ∈ T with hT'
    have c1 : #S' ≤ #S := card_le_card_of_injOn (fun x => (x : α)) (fun x hx => (mem_filter.1 hx).2) Subtype.val_injective.injOn
    have c2 : #T' ≤ #T := card_le_card_of_injOn (fun y => ψ y) (fun y hy => (mem_filter.1 hy).2) (ψ.injective.comp Subtype.val_injective).injOn
    have f0 : ∀ x ∉ S', f' x = 0 := fun x hx => if_neg fun c => hx (mem_filter.2 ⟨mem_univ _, c⟩)
    have g0 : ∀ y ∉ T', g' y = 0 := fun y hy => if_neg fun c => hy (mem_filter.2 ⟨mem_univ _, c⟩)
    have h1 := (hb s).dispersion C hC S' T' (le_trans (by exact_mod_cast c1) hS) (le_trans (by exact_mod_cast c2) hT) (fun x => f' x) fun y => g' y
    have h2 : ∑ x : {x // p x = s}, ∑ y : {y // q y = s}, W x y * (f' x * g' y) = ∑ x ∈ S', ∑ y ∈ T', blk p q W s x y * f' x * g' y := by
      symm
      refine (sum_congr rfl fun x _ => ?_).trans (sum_subset (subset_univ S') fun x _ hx => sum_eq_zero fun y _ => by rw [f0 x hx]; simp)
      refine (sum_congr rfl fun y _ => ?_).trans (sum_subset (subset_univ T') fun y _ hy => by rw [g0 y hy]; simp)
      rw [mul_assoc]; rfl
    rw [h2]
    refine h1.trans ?_
    have h3 := sum_le_sum_of_subset_of_nonneg (subset_univ S') fun x _ _ => sq_nonneg (f' x)
    have h4 := sum_le_sum_of_subset_of_nonneg (subset_univ T') fun y _ _ => sq_nonneg (g' y)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) h4 (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

end Blocks

/-- **The bridge**: `ThinCycle`. -/
theorem thinCycle : ThinCycle := by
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
  refine ⟨max n₁ n₂, fun n hn α β ι _ _ _ _ _ _ p q W ψ τ hι h hb hτc hτ hloop => ?_⟩
  obtain ⟨n2, hexp⟩ := h2 n ((le_max_right _ _).trans hn)
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨ψ.symm, fun x => hα.elim x, fun x => hα.elim x, fun s f => ?_⟩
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
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero (hν.law.sum_one.trans_ne one_ne_zero)
  obtain ⟨hc1, hs⟩ := hν.law.supp σ hσ
  refine ⟨σ.trans ψ.symm, hs, ?_, fun s f => ?_⟩
  · have : (σ.trans ψ.symm).trans ψ = σ := by ext x; simp
    rw [this]; exact hc1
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

end

end Decomp.Extract
