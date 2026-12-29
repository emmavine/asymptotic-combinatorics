module

public import Decomp.Round.Regular
public import Decomp.Absorb.Rest

@[expose] public section

/-!
# Several sectors put together

`union_sector`: rows and columns are divided into boundedly many classes; if every class of rows is joined to exactly `c` classes of columns and conversely, by regular
graphs of the same degree `k` which are sectors after division by `k`, and if any two classes are joined by a chain of three steps, the union, divided by `c k`, is a sector.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector Decomp.Thin

noncomputable section

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

/-- The function on the places of a block. -/
def pull (p : α → ι) (q : β → ι) (f : α ⊕ β → ℝ) (i i' : ι) : {x // p x = i} ⊕ {y // q y = i'} → ℝ := Sum.elim (fun x => f (.inl x)) fun y => f (.inr y)

lemma sum_two (p : α → ι) (q : β → ι) (F : α → β → ℝ) : ∑ x, ∑ y, F x y = ∑ i, ∑ i', ∑ x : {x // p x = i}, ∑ y : {y // q y = i'}, F x y := by
  rw [← Fintype.sum_fiberwise p fun x => ∑ y : β, F x y]
  refine sum_congr rfl fun i _ => Eq.trans ?_ sum_comm
  exact sum_congr rfl fun x _ => (Fintype.sum_fiberwise q fun y => F x y).symm

/-- Changing the reference value. -/
lemma shift_sq {γ : Type} [Fintype γ] (f : γ → ℝ) (m m₀ : ℝ) : ∑ x, (f x - m₀) ^ 2 ≤ 2 * ∑ x, (f x - m) ^ 2 + 2 * (Fintype.card γ * (m - m₀) ^ 2) := by
  have : 2 * (Fintype.card γ * (m - m₀) ^ 2) = ∑ _x : γ, 2 * (m - m₀) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [this, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg ((f x - m) - (m - m₀))]

lemma close_refs {γ : Type} [Fintype γ] (f : γ → ℝ) (m m' : ℝ) : Fintype.card γ * (m - m') ^ 2 ≤ 2 * ∑ x, (f x - m) ^ 2 + 2 * ∑ x, (f x - m') ^ 2 := by
  have : Fintype.card γ * (m - m') ^ 2 = ∑ _x : γ, (m - m') ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [this, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg ((f x - m) + (f x - m'))]

set_option maxHeartbeats 1000000 in
theorem union_sector (a B D F : ℝ) (N₀ : ℕ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hF : 0 ≤ F) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (nn : ℕ → ℕ) (α β ι : Type) [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] (p : α → ι) (q : β → ι) (N : ι → ι → Prop) (c k : ℕ) (A : α → β → Prop), Fintype.card ι ≤ N₀ →
      (∀ i, {i' | N i i'}.ncard = c) → (∀ i', {i | N i i'}.ncard = c) → (∀ i i', ∃ i₁ i₂, N i i₁ ∧ N i₂ i₁ ∧ N i₂ i') → (∀ x y, A x y → N (p x) (q y)) →
      (∀ i i', N i i' → IsSector a B D F nn n fun (x : {x // p x = i}) (y : {y // q y = i'}) => scaled A k (x : α) (y : β)) →
      IsSector (a / 2) (B + 1) (D + 1) (F + 1) nn n (scaled A (c * k : ℕ)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 2 (148 * N₀ * N₀))).and ((ev_pow N₀ (show -a < -(a / 2) by linarith)).and
    (eventually_ge_atTop (⌈Real.log (2 * N₀ + 1)⌉₊ + 1 + ⌈((⌈Real.log (2 * N₀ + 1)⌉₊ + 1 : ℕ) : ℝ) ^ (1 / D)⌉₊))))
  refine ⟨n₀, fun n hn nn α β ι _ _ _ _ _ _ p q N c k A hι hr hc hch hA hS => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hn₀ n hn
  have n2 : 2 ≤ n := (le_max_left _ _).trans e1
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := rpow_pos n1
  have big : (148 * N₀ * N₀ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans e1
  rcases isEmpty_or_nonempty ι with hι0 | ⟨⟨i₀⟩⟩
  · have : IsEmpty α := ⟨fun x => hι0.elim (p x)⟩
    have : IsEmpty β := ⟨fun x => hι0.elim (q x)⟩
    exact Absorb.isSector_of_empty _ _ _ _ _ _ _
  have cι : (Fintype.card ι : ℝ) ≤ N₀ := by exact_mod_cast hι
  have cι1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i₀⟩ : 0 < Fintype.card ι)
  -- the degree of the classes
  have hc0 : 0 < c := by
    obtain ⟨i₁, i₂, h, -⟩ := hch i₀ i₀
    rw [← hr i₀]; exact (Set.ncard_pos (Set.toFinite _)).2 ⟨i₁, h⟩
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc0
  have cN : (c : ℝ) ≤ N₀ := by
    refine le_trans ?_ cι
    rw [← hr i₀]
    exact_mod_cast (Set.ncard_le_card _).trans_eq (Nat.card_eq_fintype_card)
  set M : α → β → ℝ := scaled A (c * k : ℕ) with hM
  have hMk : ∀ x y, M x y = scaled A k x y / c := fun x y => by
    simp only [hM, scaled]; push_cast; rw [div_div, mul_comm (k : ℝ)]
  have s0 : ∀ x y, 0 ≤ scaled A k x y := fun x y => div_nonneg (ones_nonneg _ _ _) (Nat.cast_nonneg _)
  have M0 : ∀ x y, 0 ≤ M x y := fun x y => by rw [hMk]; exact div_nonneg (s0 x y) c0.le
  have zero : ∀ i i', ¬ N i i' → ∀ (x : {x // p x = i}) (y : {y // q y = i'}), scaled A k (x : α) (y : β) = 0 := by
    intro i i' h x y
    have : ¬ A x y := fun h' => h (by have := hA _ _ h'; rwa [x.2, y.2] at this)
    unfold scaled; rw [show ones A (x : α) (y : β) = 0 from if_neg this, zero_div]
  have cntr : ∀ i, ∑ i', (if N i i' then (1 : ℝ) else 0) = c := fun i => by rw [sum_boole, ← hr i, Set.ncard_eq_toFinset_card']; congr 2; ext; simp
  have cntc : ∀ i', ∑ i, (if N i i' then (1 : ℝ) else 0) = c := fun i => by rw [sum_boole, ← hc i, Set.ncard_eq_toFinset_card']; congr 2; ext; simp
  have bis : Bistochastic₂ M := by
    refine ⟨M0, fun x => ?_, fun y => ?_⟩
    · simp only [hMk]
      rw [← sum_div, div_eq_one_iff_eq c0.ne', ← Fintype.sum_fiberwise q, ← cntr (p x)]
      refine sum_congr rfl fun i' _ => ?_
      split_ifs with h
      · exact (hS _ _ h).bisto.row ⟨x, rfl⟩
      · exact sum_eq_zero fun y _ => zero _ _ h ⟨x, rfl⟩ y
    · simp only [hMk]
      rw [← sum_div, div_eq_one_iff_eq c0.ne', ← Fintype.sum_fiberwise p, ← cntc (q y)]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact (hS _ _ h).bisto.col ⟨y, rfl⟩
      · exact sum_eq_zero fun x _ => zero _ _ h x ⟨y, rfl⟩
  -- the sizes of the classes
  have eqs : ∀ i i', N i i' → Fintype.card {y // q y = i'} = Fintype.card {x // p x = i} := fun i i' h => card_eq_of_bistochastic (hS i i' h).bisto
  set μ := Fintype.card {x // p x = i₀} with hμ
  have rowc : ∀ i, Fintype.card {x // p x = i} = μ := by
    intro i
    obtain ⟨i₁, i₂, h1, h2, h3⟩ := hch i i₀
    obtain ⟨j₁, j₂, k1, k2, k3⟩ := hch i₀ i₀
    rw [← eqs _ _ h1, eqs _ _ h2, ← eqs _ _ h3, eqs _ _ k3, ← eqs _ _ k2, eqs _ _ k1]
  have colc : ∀ i', Fintype.card {y // q y = i'} = μ := by
    intro i'
    obtain ⟨i₁, i₂, -, -, h3⟩ := hch i₀ i'
    rw [eqs _ _ h3, rowc]
  refine ⟨⟨bis, fun f => ?_, ?_, fun C hC S T' hS' hT' f g => ?_⟩, fun x y hxy => ?_⟩
  · -- the gap
    set lam := (n : ℝ) ^ (-B) with hlam
    have l0 : 0 < lam := pp _
    set E : ι → ι → ℝ := fun i i' => En (fun (x : {x // p x = i}) (y : {y // q y = i'}) => scaled A k (x : α) (y : β)) (pull p q f i i') with hE
    have E0 : ∀ i i', 0 ≤ E i i' := fun i i' => En_nonneg (fun x y => s0 _ _) _
    set Et := ∑ i, ∑ i', E i i' with hEt
    have Ele : ∀ i i', E i i' ≤ Et := fun i i' => (single_le_sum (f := fun i' => E i i') (fun j _ => E0 i j) (mem_univ i')).trans
      (single_le_sum (f := fun i => ∑ i', E i i') (fun j _ => sum_nonneg fun j' _ => E0 j j') (mem_univ i))
    have Et0 : 0 ≤ Et := (E0 i₀ i₀).trans (Ele _ _)
    have EM : En M f = Et / c := by
      have : En M f = (∑ x, ∑ y, scaled A k x y * (f (.inl x) - f (.inr y)) ^ 2) / c := by
        unfold En; simp only [hMk, sum_div, div_mul_eq_mul_div]
      rw [this, sum_two p q]; rfl
    -- the reference values of the blocks
    have ref : ∀ i i', ∃ m : ℝ, N i i' → lam * (∑ x : {x // p x = i}, (f (.inl x) - m) ^ 2 + ∑ y : {y // q y = i'}, (f (.inr y) - m) ^ 2) ≤ Et := by
      intro i i'
      by_cases h : N i i'
      · obtain ⟨m, hm⟩ := (hS i i' h).gap (pull p q f i i')
        refine ⟨m, fun _ => le_trans ?_ (hm.trans (Ele i i'))⟩
        rw [Fintype.sum_sum_type]; rfl
      · exact ⟨0, fun h' => absurd h' h⟩
    choose m hm using ref
    have R := fun i i' h => (le_div_iff₀' l0).2 (hm i i' h)
    set W := Et / lam with hW
    have sq0 : ∀ {γ : Type} [Fintype γ] (F : γ → ℝ) (m : ℝ), 0 ≤ ∑ x, (F x - m) ^ 2 := fun F m => sum_nonneg fun _ _ => sq_nonneg _
    have W0 : 0 ≤ W := div_nonneg Et0 l0.le
    have Rr := fun i i' h => (le_add_of_nonneg_right (sq0 (fun y : {y // q y = i'} => f (.inr y)) (m i i'))).trans (R i i' h)
    have Rc := fun i i' h => (le_add_of_nonneg_left (sq0 (fun x : {x // p x = i} => f (.inl x)) (m i i'))).trans (R i i' h)
    -- two blocks in the same row or in the same column
    have sr : ∀ i i' i'', N i i' → N i i'' → μ * (m i i' - m i i'') ^ 2 ≤ 4 * W := fun i i' i'' h h' => by
      have := close_refs (fun x : {x // p x = i} => f (.inl x)) (m i i') (m i i'')
      rw [rowc] at this
      linarith [Rr i i' h, Rr i i'' h']
    have sc : ∀ i i₁ i', N i i' → N i₁ i' → μ * (m i i' - m i₁ i') ^ 2 ≤ 4 * W := fun i i₁ i' h h' => by
      have := close_refs (fun y : {y // q y = i'} => f (.inr y)) (m i i') (m i₁ i')
      rw [colc] at this
      linarith [Rc i i' h, Rc i₁ i' h']
    have three : ∀ x y z w : ℝ, μ * (x - y) ^ 2 ≤ 4 * W → μ * (y - z) ^ 2 ≤ 4 * W → μ * (z - w) ^ 2 ≤ 4 * W → μ * (x - w) ^ 2 ≤ 36 * W := by
      intro x y z w h1 h2 h3
      have : (x - w) ^ 2 ≤ 3 * ((x - y) ^ 2 + (y - z) ^ 2 + (z - w) ^ 2) := by
        nlinarith [sq_nonneg ((x - y) - (y - z)), sq_nonneg ((y - z) - (z - w)), sq_nonneg ((x - y) - (z - w))]
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) μ)
      linarith
    obtain ⟨j₀, -, hj₀, -, -⟩ := hch i₀ i₀
    set m₀ := m i₀ j₀ with hm₀
    have rows : ∀ i, ∑ x : {x // p x = i}, (f (.inl x) - m₀) ^ 2 ≤ 74 * W := by
      intro i
      obtain ⟨i₁, i₂, h1, h2, h3⟩ := hch i j₀
      have a1 := three _ _ _ _ (sc i i₂ i₁ h1 h2) (sr i₂ i₁ j₀ h2 h3) (sc i₂ i₀ j₀ h3 hj₀)
      have a2 := shift_sq (fun x : {x // p x = i} => f (.inl x)) (m i i₁) m₀
      rw [rowc] at a2
      linarith [Rr i i₁ h1]
    have cols : ∀ i', ∑ y : {y // q y = i'}, (f (.inr y) - m₀) ^ 2 ≤ 74 * W := by
      intro i'
      obtain ⟨i₁, i₂, h1, h2, h3⟩ := hch i₀ i'
      have a1 := three _ _ _ _ (sr i₂ i' i₁ h3 h2) (sc i₂ i₀ i₁ h2 h1) (sr i₀ i₁ j₀ h1 hj₀)
      have a2 := shift_sq (fun y : {y // q y = i'} => f (.inr y)) (m i₂ i') m₀
      rw [colc] at a2
      linarith [Rc i₂ i' h3]
    refine ⟨m₀, ?_⟩
    have tot : ∑ x, (f x - m₀) ^ 2 ≤ 148 * N₀ * W := by
      rw [Fintype.sum_sum_type, ← Fintype.sum_fiberwise p fun x => (f (.inl x) - m₀) ^ 2, ← Fintype.sum_fiberwise q fun y => (f (.inr y) - m₀) ^ 2]
      have b1 := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => rows i
      have b2 := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => cols i
      rw [sum_const, card_univ, nsmul_eq_mul] at b1 b2
      nlinarith
    rw [EM, show -(B + 1) = -B + -1 by ring, Real.rpow_add r0, Real.rpow_neg_one, ← hlam, le_div_iff₀ c0]
    have hWl : lam * W = Et := by rw [hW]; field_simp
    calc lam * (n : ℝ)⁻¹ * (∑ x, (f x - m₀) ^ 2) * c ≤ lam * (n : ℝ)⁻¹ * (148 * N₀ * W) * N₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left tot (by positivity)) cN c0.le (by positivity)
      _ = (148 * N₀ * N₀ : ℝ) * (n : ℝ)⁻¹ * (lam * W) := by ring
      _ ≤ 1 * Et := by
          rw [hWl]
          refine mul_le_mul_of_nonneg_right ?_ Et0
          rw [← div_eq_mul_inv, div_le_one r0]; exact big
      _ = Et := one_mul _
  · -- the size
    have h1 : (Fintype.card (α ⊕ β) : ℝ) ≤ 2 * N₀ * Real.exp ((n : ℝ) ^ D) := by
      have cr : (Fintype.card α : ℝ) ≤ N₀ * Real.exp ((n : ℝ) ^ D) ∧ (Fintype.card β : ℝ) ≤ N₀ * Real.exp ((n : ℝ) ^ D) := by
        obtain ⟨j₀, -, hj₀, -, -⟩ := hch i₀ i₀
        have hμe : (μ : ℝ) ≤ Real.exp ((n : ℝ) ^ D) := by
          refine le_trans ?_ (hS i₀ j₀ hj₀).size
          rw [Fintype.card_sum]; push_cast
          have := Nat.cast_nonneg (α := ℝ) (Fintype.card {y // q y = j₀})
          linarith
        have ca : (Fintype.card α : ℝ) = Fintype.card ι * μ := by
          have := Fintype.sum_fiberwise p fun _ => (1 : ℝ)
          simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, rowc] at this
          exact this.symm
        have cb : (Fintype.card β : ℝ) = Fintype.card ι * μ := by
          have := Fintype.sum_fiberwise q fun _ => (1 : ℝ)
          simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, colc] at this
          exact this.symm
        rw [ca, cb]
        exact ⟨mul_le_mul cι hμe (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_le_mul cι hμe (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
      rw [Fintype.card_sum]; push_cast; linarith [cr.1, cr.2]
    set K₀ : ℕ := ⌈Real.log (2 * N₀ + 1)⌉₊ + 1 with hK₀
    have h2 : (2 * N₀ : ℝ) ≤ Real.exp K₀ := by
      have a1 : (0 : ℝ) < 2 * N₀ + 1 := by positivity
      have a2 : Real.log (2 * N₀ + 1) ≤ K₀ := (Nat.le_ceil _).trans (by rw [hK₀]; push_cast; linarith)
      have := (Real.log_le_iff_le_exp a1).1 a2
      linarith
    have h3 : (K₀ : ℝ) ≤ (n : ℝ) ^ D := by
      have a1 : (K₀ : ℝ) ^ (1 / D) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans e3)
      have a2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) a1 hD.le
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hD.ne', Real.rpow_one] at a2
    calc (Fintype.card (α ⊕ β) : ℝ) ≤ Real.exp K₀ * Real.exp ((n : ℝ) ^ D) := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      _ = Real.exp (K₀ + (n : ℝ) ^ D) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by rw [Real.rpow_add r0, Real.rpow_one]; nlinarith [pp D])
  · -- the dispersion
    set b := (n : ℝ) ^ (-a) with hb
    set t : ι × ι → ℝ := fun z => ∑ x ∈ S, ∑ y ∈ T', if p x = z.1 ∧ q y = z.2 then scaled A k x y * f x * g y else 0 with ht
    have e0 : ∑ x ∈ S, ∑ y ∈ T', M x y * f x * g y = (∑ z, t z) / c := by
      have h1 : ∑ z, t z = ∑ x ∈ S, ∑ z : ι × ι, ∑ y ∈ T', (if p x = z.1 ∧ q y = z.2 then scaled A k x y * f x * g y else 0) := sum_comm
      rw [h1, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type]
      rw [sum_eq_single (p x) (fun i _ hi => sum_eq_zero fun j _ => if_neg fun h => hi h.1.symm) (fun h => absurd (mem_univ _) h),
        sum_eq_single (q y) (fun i _ hi => if_neg fun h => hi h.2.symm) (fun h => absurd (mem_univ _) h), if_pos ⟨rfl, rfl⟩, hMk]
      ring
    have fib : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (r : γ → ι) (i : ι) (X : Finset γ) (φ : γ → ℝ), ∑ x ∈ X.subtype (fun x => r x = i), φ x = ∑ x ∈ X, if r x = i then φ x else 0 := by
      intro γ _ _ r i X φ
      rw [← sum_filter, ← subtype_map, sum_map]; rfl
    have cs : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (r : γ → ι) (i : ι) (X : Finset γ), #(X.subtype fun x => r x = i) ≤ #X := by
      intro γ _ _ r i X; rw [card_subtype]; exact card_filter_le _ _
    have each : ∀ z, t z ^ 2 ≤ b ^ 2 * (∑ x ∈ S, if p x = z.1 then f x ^ 2 else 0) * ∑ y ∈ T', if q y = z.2 then g y ^ 2 else 0 := by
      rintro ⟨i, i'⟩
      have e : t (i, i') = ∑ x ∈ S.subtype (fun x => p x = i), ∑ y ∈ T'.subtype (fun y => q y = i'), scaled A k (x : α) (y : β) * f x * g y := by
        rw [fib p i S fun x => ∑ y ∈ T'.subtype (fun y => q y = i'), scaled A k x (y : β) * f x * g y]
        refine sum_congr rfl fun x _ => ?_
        rw [fib q i' T' fun y => scaled A k x y * f x * g y]
        split_ifs with h
        · exact sum_congr rfl fun y _ => by simp [h]
        · exact sum_eq_zero fun y _ => if_neg fun h' => h h'.1
      rw [e, ← fib p i S fun x => f x ^ 2, ← fib q i' T' fun y => g y ^ 2]
      by_cases h : N i i'
      · exact (hS i i' h).dispersion C hC _ _ (le_trans (by exact_mod_cast cs p i S) hS') (le_trans (by exact_mod_cast cs q i' T') hT') (fun x => f x) fun y => g y
      · rw [sum_eq_zero fun x _ => sum_eq_zero fun y _ => by rw [zero _ _ h x y]; ring]
        have := mul_nonneg (mul_nonneg (sq_nonneg b) (sum_nonneg fun (x : {x // p x = i}) (_ : x ∈ S.subtype fun x => p x = i) => sq_nonneg (f x)))
          (sum_nonneg fun (y : {y // q y = i'}) (_ : y ∈ T'.subtype fun y => q y = i') => sq_nonneg (g y))
        simpa using this
    have cauchy : (∑ z, t z) ^ 2 ≤ (Fintype.card ι * Fintype.card ι : ℝ) * ∑ z, t z ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ι × ι))) (f := t)
      rw [card_univ, Fintype.card_prod] at this
      push_cast at this; exact this
    have tot : ∑ z, t z ^ 2 ≤ b ^ 2 * (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T', g y ^ 2 := by
      refine (sum_le_sum fun z _ => each z).trans (le_of_eq ?_)
      have h1 : ∑ x ∈ S, f x ^ 2 = ∑ i, ∑ x ∈ S, (if p x = i then f x ^ 2 else 0) := by rw [sum_comm]; exact sum_congr rfl fun x _ => by simp
      have h2 : ∑ y ∈ T', g y ^ 2 = ∑ i, ∑ y ∈ T', (if q y = i then g y ^ 2 else 0) := by rw [sum_comm]; exact sum_congr rfl fun x _ => by simp
      rw [h1, h2, mul_assoc, sum_mul_sum, Fintype.sum_prod_type, mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun i' _ => mul_assoc _ _ _
    set X := (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T', g y ^ 2 with hX
    have X0 : 0 ≤ X := mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    rw [e0, div_pow, div_le_iff₀ (by positivity), mul_assoc _ (∑ x ∈ S, f x ^ 2), ← hX]
    rw [mul_assoc, ← hX] at tot
    have cc : (1 : ℝ) ≤ (c : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hc0)
    have hN : N₀ * b ≤ (n : ℝ) ^ (-(a / 2)) := e2
    calc (∑ z, t z) ^ 2 ≤ (N₀ * N₀ : ℝ) * (b ^ 2 * X) := cauchy.trans (mul_le_mul (mul_le_mul cι cι (by linarith) (Nat.cast_nonneg _)) tot (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = (N₀ * b) ^ 2 * X := by ring
      _ ≤ ((n : ℝ) ^ (-(a / 2))) ^ 2 * X := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pp _).le) hN 2) X0
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) X0) cc
  · -- the lower bound
    have hs : scaled A k x y ≠ 0 := fun h => hxy (by rw [hMk, h, zero_div])
    have hN : N (p x) (q y) := hA _ _ (by by_contra h; exact hs (by unfold scaled; rw [show ones A x y = 0 from if_neg h, zero_div]))
    have h1 := (hS _ _ hN).floor ⟨x, rfl⟩ ⟨y, rfl⟩ hs
    rw [hMk, le_div_iff₀ c0, show -(F + 1) = -F + -1 by ring, Real.rpow_add r0, Real.rpow_neg_one]
    refine le_trans ?_ h1
    rw [mul_assoc]
    refine mul_le_of_le_one_right (pp _).le ?_
    rw [inv_mul_le_one₀ r0]
    have : (1 : ℝ) ≤ N₀ := cι1.trans cι
    nlinarith

end

end Decomp.Reserve
