module

public import LatinSeq.SmallBlock.Cells
public import LatinSeq.Counting.Few
public import LatinSeq.Common

@[expose] public section

/-!
# The second moment of the number of decompositions with few rows

* `twin`: the pairs of `k × n` Latin rectangles with the same union, `∑ Col² = |twin|`;
* `card_twin_le`: such a pair is given by two families of permutations of `Fin k` (on the columns and on the symbols) and
  by bijections between the cells, no two of which share an edge;
* `good_le`: for typical cells the last condition costs `exp (-k²/2 + o(1))`.
-/

namespace LatinSeq.SmallBlock

open Finset Equiv LatinSeq LatinSeq.Counting
open scoped Classical

noncomputable section

variable {n k : ℕ}

/-- Pairs of Latin rectangles with the same union. -/
def twin (n k : ℕ) : Finset ((Fin k → Perm (Fin n)) × (Fin k → Perm (Fin n))) :=
  (facts n k ×ˢ facts n k).filter fun p => colourGraph p.1 = colourGraph p.2

lemma sum_col_sq : ∑ G ∈ regs n k, Col k G ^ 2 = (twin n k).card := by
  have h : (twin n k).card = ∑ G ∈ regs n k, ((twin n k).filter fun p => colourGraph p.1 = G).card := by
    refine card_eq_sum_card_fiberwise fun p hp => ?_
    simp only [twin, mem_coe, mem_filter, mem_product] at hp
    exact colourGraph_mem_regs (mem_facts.1 hp.1.1)
  rw [h]
  refine sum_congr rfl fun G _ => ?_
  have : (twin n k).filter (fun p => colourGraph p.1 = G)
      = ((facts n k).filter fun F => colourGraph F = G) ×ˢ ((facts n k).filter fun F => colourGraph F = G) := by
    ext ⟨F, F'⟩
    simp only [twin, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
  rw [this, card_product, col_eq_fiber, sq]

/-- The vertex sets of the `k²` cells. -/
def cells (π : Fin n → Perm (Fin k)) (c : Fin k ×ₗ Fin k) : Finset (Fin n) := cell π (ofLex c).1 (ofLex c).2

lemma mem_cells {π : Fin n → Perm (Fin k)} {c : Fin k ×ₗ Fin k} {v : Fin n} :
    v ∈ cells π c ↔ π v (ofLex c).1 = (ofLex c).2 := by simp [cells, cell]

lemma card_Tup_cells (π ρ : Fin n → Perm (Fin k)) :
    (Fintype.card (Tup (cells π) (cells ρ)) : ℝ) = gaussW π ρ := by
  unfold gaussW
  rw [Fintype.card_pi, Nat.cast_prod, ← Fintype.prod_prod_type' (fun i j =>
    if (cell π i j).card = (cell ρ i j).card then ((cell π i j).card.factorial : ℝ) else 0)]
  refine Fintype.prod_equiv (ofLex : Fin k ×ₗ Fin k ≃ Fin k × Fin k) _ _ fun c => ?_
  change (Fintype.card ({x // x ∈ cells π c} ≃ {y // y ∈ cells ρ c}) : ℝ) =
    if (cells π c).card = (cells ρ c).card then ((cells π c).card.factorial : ℝ) else 0
  split_ifs with h
  · have e : {x // x ∈ cells π c} ≃ {y // y ∈ cells ρ c} := Finset.equivOfCardEq h
    rw [Fintype.card_equiv e, Fintype.card_coe]
  · have : IsEmpty ({x // x ∈ cells π c} ≃ {y // y ∈ cells ρ c}) :=
      ⟨fun e => h (by simpa using Fintype.card_congr e)⟩
    simp

lemma gaussW_nonneg (π ρ : Fin n → Perm (Fin k)) : 0 ≤ gaussW π ρ := by rw [← card_Tup_cells]; positivity

/-- Tuples of cell bijections without a common edge. -/
def GoodM (π ρ : Fin n → Perm (Fin k)) : Finset (Tup (cells π) (cells ρ)) :=
  univ.filter fun τ => ∀ a c, a < c → ∀ x y, ¬ (Has (τ a) x y ∧ Has (τ c) x y)

lemma card_twin_le (n k : ℕ) :
    (twin n k).card ≤ ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), (GoodM π ρ).card := by
  set Ψ : (Σ p : (Fin n → Perm (Fin k)) × (Fin n → Perm (Fin k)), Tup (cells p.1) (cells p.2)) →
      (Fin k → Fin n → Fin n) × (Fin k → Fin n → Fin n) := fun z =>
    (fun i v => (z.2 (toLex (i, z.1.1 v i)) ⟨v, mem_cells.2 rfl⟩ : Fin n),
      fun j v => (z.2 (toLex ((z.1.1 v).symm j, j)) ⟨v, mem_cells.2 ((z.1.1 v).apply_symm_apply j)⟩ : Fin n)) with hΨ
  set co : (Fin k → Perm (Fin n)) × (Fin k → Perm (Fin n)) →
      (Fin k → Fin n → Fin n) × (Fin k → Fin n → Fin n) := fun p => (fun i => ⇑(p.1 i), fun j => ⇑(p.2 j)) with hcodef
  have hco : Function.Injective co := by
    rintro ⟨F, F'⟩ ⟨G, G'⟩ h
    simp only [co, Prod.mk.injEq] at h ⊢
    exact ⟨funext fun i => DFunLike.coe_injective (congrFun h.1 i),
      funext fun i => DFunLike.coe_injective (congrFun h.2 i)⟩
  have hsub : (twin n k).image co ⊆ (univ.sigma fun p : (Fin n → Perm (Fin k)) × (Fin n → Perm (Fin k)) =>
      GoodM p.1 p.2).image Ψ := by
    intro q hq
    obtain ⟨⟨F, F'⟩, hp, rfl⟩ := mem_image.1 hq
    simp only [twin, mem_filter, mem_product, mem_facts] at hp
    obtain ⟨⟨hF, hF'⟩, hG⟩ := hp
    have ex : ∀ v i, ∃ j, F' j v = F i v := fun v i =>
      (colourGraph_apply F' _ _).1 (hG ▸ (colourGraph_apply F _ _).2 ⟨i, rfl⟩)
    choose g hg using ex
    have ginj : ∀ v, Function.Injective (g v) := by
      intro v i i' h
      by_contra hne
      exact hF hne v (by rw [← hg v i, ← hg v i', h])
    set π : Fin n → Perm (Fin k) := fun v => Equiv.ofBijective (g v) (Finite.injective_iff_bijective.1 (ginj v)) with hπ
    have hπa : ∀ v i, F' (π v i) v = F i v := hg
    have rinj : ∀ y, Function.Injective fun i => π ((F i).symm y) i := by
      intro y i i' h
      dsimp only at h
      have h1 := hπa ((F i).symm y) i
      have h2 := hπa ((F i').symm y) i'
      rw [apply_symm_apply] at h1 h2
      rw [h] at h1
      have h3 : (F i).symm y = (F i').symm y := (F' _).injective (h1.trans h2.symm)
      by_contra hne
      refine hF hne ((F i).symm y) ?_
      rw [apply_symm_apply, h3, apply_symm_apply]
    set ρ : Fin n → Perm (Fin k) := fun y =>
      Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (rinj y)) with hρ
    have hρa : ∀ y i, ρ y i = π ((F i).symm y) i := fun y i => rfl
    set τ : Tup (cells π) (cells ρ) := fun c =>
      { toFun := fun v => ⟨F (ofLex c).1 v.1, mem_cells.2 (by
          rw [hρa, symm_apply_apply]; exact mem_cells.1 v.2)⟩
        invFun := fun w => ⟨(F (ofLex c).1).symm w.1, mem_cells.2 (by
          have := mem_cells.1 w.2; rwa [hρa] at this)⟩
        left_inv := fun v => Subtype.ext (by simp)
        right_inv := fun w => Subtype.ext (by simp) } with hτ
    have τa : ∀ c v, (τ c v : Fin n) = F (ofLex c).1 v.1 := fun c v => rfl
    refine mem_image.2 ⟨⟨(π, ρ), τ⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩, ?_⟩
    · rintro a c hac x y ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
      rw [τa] at e1 e2
      dsimp only at h1 h2 e1 e2
      have h3 : (ofLex a).1 = (ofLex c).1 := by
        by_contra hne
        exact hF hne x (e1.trans e2.symm)
      have h4 : (ofLex a).2 = (ofLex c).2 := by
        rw [← mem_cells.1 h1, ← mem_cells.1 h2, h3]
      exact hac.ne (ofLex.injective (Prod.ext h3 h4))
    · refine Prod.ext (funext fun i => funext fun v => rfl) (funext fun j => funext fun v => ?_)
      change F ((π v).symm j) v = F' j v
      rw [← hπa, apply_symm_apply]
  have h1 := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ hco, card_sigma, univ_product_univ.symm, sum_product] at h1
  exact h1

/-! ## Typical cells -/

/-- Pairs of compatible cells, counted once per unordered pair (twice their number). -/
lemma card_compat (k : ℕ) :
    2 * (((univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      p.1 < p.2 ∧ (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2).card)
      = (k * k - k) ^ 2 := by
  convert OneFactorizations.SmallBlocks.card_compat k

lemma goodM_le (π ρ : Fin n → Perm (Fin k)) {μ : ℝ}
    (hm : ∀ c, 8 * (Fintype.card (Fin k ×ₗ Fin k) + 1) ≤ (cells π c).card)
    (hμ : 2 * (Fintype.card (Fin k ×ₗ Fin k) : ℝ) ≤ μ) (hμS : ∀ c, μ ≤ (cells π c).card) :
    ((GoodM π ρ).card : ℝ) ≤ Real.exp (-∑ p ∈ (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter
      (fun p => p.1 < p.2), ((cells π p.1 ∩ cells π p.2).card * (cells ρ p.1 ∩ cells ρ p.2).card : ℝ) *
        (lo (cells π) p.1 * lo (cells π) p.2 * (1 - 2 * Fintype.card (Fin k ×ₗ Fin k) / μ) ^ 2)) * gaussW π ρ := by
  have h := card_disjoint_le (S := cells π) (T := cells ρ) hm hμ hμS
  rw [card_Tup_cells] at h
  have e : GoodM π ρ = univ.filter fun τ : Tup (cells π) (cells ρ) =>
      ∀ a c, a < c → ∀ x y, ¬ (Has (τ a) x y ∧ Has (τ c) x y) := by unfold GoodM; congr
  rw [e]
  convert h

/-- The final elementary estimate. -/
lemma three_factors {δ η θ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : 1 - (4 * δ + 2 * η + 2 * θ) ≤ (1 - δ) ^ 2 / (1 + δ) ^ 2 * (1 - η) ^ 2 * (1 - θ) ^ 2 := by
  have b1 : 1 - 4 * δ ≤ (1 - δ) ^ 2 / (1 + δ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hδ0 hδ0) hδ0, sq_nonneg δ]
  have b2 : 1 - 2 * η ≤ (1 - η) ^ 2 := by nlinarith [sq_nonneg η]
  have b3 : 1 - 2 * θ ≤ (1 - θ) ^ 2 := by nlinarith [sq_nonneg θ]
  have prod2 : ∀ x y a b : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ x → 1 - a ≤ x → 1 - b ≤ y → 1 - (a + b) ≤ x * y := by
    intro x y a b hx hy0 hy hx0 ha hb
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]
  have r1 : (1 - δ) ^ 2 / (1 + δ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have r0 : 0 ≤ (1 - δ) ^ 2 / (1 + δ) ^ 2 := by positivity
  have s1 : (1 - η) ^ 2 ≤ 1 := by nlinarith
  have s2 : (1 - θ) ^ 2 ≤ 1 := by nlinarith
  have p2 := prod2 _ _ (4 * δ) (2 * η) r1 (sq_nonneg _) s1 r0 b1 b2
  exact prod2 _ _ _ (2 * θ) (mul_le_one₀ r1 (sq_nonneg _) s1) (sq_nonneg _) s2 (mul_nonneg r0 (sq_nonneg _)) p2 b3

/-- The number of pairs of compatible cells. -/
lemma card_compat_real (k : ℕ) :
    ((((univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      p.1 < p.2 ∧ (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2).card : ℕ) : ℝ)
      = (k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 / 2 := by
  have h := card_compat k
  have hkk : k ≤ k * k := Nat.le_mul_self k
  have := congrArg (fun m : ℕ => (m : ℝ)) h
  push_cast [Nat.cast_sub hkk] at this
  linear_combination this / 2

set_option maxHeartbeats 1600000 in
-- one long chain of elementary estimates
/-- **The second moment for typical cells.** -/
lemma good_le (π ρ : Fin n → Perm (Fin k)) {δ : ℝ} (hk : 2 ≤ k)
    (hN : 16 * (k : ℝ) * (k ^ 2 + 1) ≤ n) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (h1 : ∀ i j, |((cell π i j).card : ℝ) - n / k| ≤ δ * (n / k))
    (h2 : ∀ i i' j j', i ≠ i' → j ≠ j' →
      (n : ℝ) / (k * (k - 1)) * (1 - δ) ≤ ((cell π i j ∩ cell π i' j').card : ℝ))
    (h3 : ∀ i i' j j', i ≠ i' → j ≠ j' →
      (n : ℝ) / (k * (k - 1)) * (1 - δ) ≤ ((cell ρ i j ∩ cell ρ i' j').card : ℝ)) :
    ((GoodM π ρ).card : ℝ) ≤ Real.exp (-((k : ℝ) ^ 2 / 2) + (k : ℝ) ^ 2 *
      (2 * δ + 8 * k * (k ^ 2 + 1) / n + 4 * (k : ℝ) ^ 3 / n)) * gaussW π ρ := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hN0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hN
  have hKc : (Fintype.card (Fin k ×ₗ Fin k) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  set μ : ℝ := (n : ℝ) / (2 * k) with hμ
  set η : ℝ := 8 * k * (k ^ 2 + 1) / n with hη
  set θ : ℝ := 4 * (k : ℝ) ^ 3 / n with hθ
  set T : ℝ := (n : ℝ) / (k * (k - 1)) * (1 - δ) with hT
  have hsize : ∀ c : Fin k ×ₗ Fin k, (n : ℝ) / k * (1 - δ) ≤ (cells π c).card ∧
      ((cells π c).card : ℝ) ≤ n / k * (1 + δ) := by
    intro c
    have := abs_le.1 (h1 (ofLex c).1 (ofLex c).2)
    unfold cells
    constructor <;> linarith [this.1, this.2]
  have hμS : ∀ c : Fin k ×ₗ Fin k, μ ≤ (cells π c).card := by
    intro c
    refine le_trans ?_ (hsize c).1
    have e : μ = (n : ℝ) / k * (1 / 2) := by rw [hμ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hμ8 : 8 * ((k : ℝ) ^ 2 + 1) ≤ μ := by
    rw [hμ, le_div_iff₀ (by positivity)]
    linarith
  have hμ2 : 2 * (Fintype.card (Fin k ×ₗ Fin k) : ℝ) ≤ μ := by rw [hKc]; nlinarith
  have hm : ∀ c : Fin k ×ₗ Fin k, 8 * (Fintype.card (Fin k ×ₗ Fin k) + 1) ≤ (cells π c).card := by
    intro c
    have h := hμ8.trans (hμS c)
    rw [← hKc] at h
    exact_mod_cast h
  have hdis := goodM_le π ρ hm hμ2 hμS
  have hW : 0 ≤ gaussW π ρ := gaussW_nonneg π ρ
  refine hdis.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hW)
  have eθ : 1 - 2 * (Fintype.card (Fin k ×ₗ Fin k) : ℝ) / μ = 1 - θ := by
    rw [hKc, hμ, hθ]; field_simp; ring
  rw [eθ]
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hN0]; nlinarith
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one hN0]; nlinarith
  have hT0 : 0 ≤ T := mul_nonneg (by positivity) (by linarith)
  -- one compatible pair
  set w : ℝ := (1 - δ) ^ 2 / (1 + δ) ^ 2 * (1 - η) ^ 2 * (1 - θ) ^ 2 / ((k : ℝ) - 1) ^ 2 with hw
  have hlo : ∀ c : Fin k ×ₗ Fin k, (k : ℝ) / (n * (1 + δ)) * (1 - η) ≤ lo (cells π) c := by
    intro c
    set s : ℝ := ((cells π c).card : ℝ) with hs
    have hs0 : 0 < s := lt_of_lt_of_le (by linarith [sq_nonneg (k : ℝ)]) (hμS c)
    have e : lo (cells π) c = 1 / s * (1 - 4 * ((k : ℝ) ^ 2 + 1) / s) := by
      unfold lo; rw [← hs, hKc]; field_simp
    rw [e]
    have a1 : (k : ℝ) / (n * (1 + δ)) ≤ 1 / s := by
      have e2 : (k : ℝ) / (n * (1 + δ)) = 1 / (n / k * (1 + δ)) := by field_simp
      rw [e2]
      exact one_div_le_one_div_of_le hs0 (hsize c).2
    have a2 : 4 * ((k : ℝ) ^ 2 + 1) / s ≤ η := by
      have e2 : η = 4 * ((k : ℝ) ^ 2 + 1) / μ := by rw [hη, hμ]; field_simp; ring
      rw [e2]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hμS c)
    exact mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have hterm : ∀ a c : Fin k ×ₗ Fin k, (ofLex a).1 ≠ (ofLex c).1 → (ofLex a).2 ≠ (ofLex c).2 →
      w ≤ ((cells π a ∩ cells π c).card * (cells ρ a ∩ cells ρ c).card : ℝ) *
        (lo (cells π) a * lo (cells π) c * (1 - θ) ^ 2) := by
    intro a c hi hj
    have ht : T ≤ ((cells π a ∩ cells π c).card : ℝ) := h2 _ _ _ _ hi hj
    have ht' : T ≤ ((cells ρ a ∩ cells ρ c).card : ℝ) := h3 _ _ _ _ hi hj
    have hTT := mul_le_mul ht ht' hT0 (Nat.cast_nonneg _)
    have hl0 : 0 ≤ (k : ℝ) / (n * (1 + δ)) * (1 - η) := mul_nonneg (by positivity) (by linarith)
    have hll := mul_le_mul (hlo a) (hlo c) hl0 (hl0.trans (hlo a))
    have hprod := mul_le_mul hTT (mul_le_mul_of_nonneg_right hll (sq_nonneg (1 - θ)))
      (mul_nonneg (mul_nonneg hl0 hl0) (sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    refine le_trans (le_of_eq ?_) hprod
    have hd1 : (1 : ℝ) + δ ≠ 0 := by linarith
    rw [hw, hT]
    field_simp
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set Q := (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p =>
      p.1 < p.2 ∧ (ofLex p.1).1 ≠ (ofLex p.2).1 ∧ (ofLex p.1).2 ≠ (ofLex p.2).2 with hQ
  have hsum : (Q.card : ℝ) * w ≤ ∑ p ∈ (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter
      (fun p => p.1 < p.2), ((cells π p.1 ∩ cells π p.2).card * (cells ρ p.1 ∩ cells ρ p.2).card : ℝ) *
        (lo (cells π) p.1 * lo (cells π) p.2 * (1 - θ) ^ 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ?_)
    · have := (mem_filter.1 hp).2
      exact hterm p.1 p.2 this.2.1 this.2.2
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩
    · have l0 : ∀ c, 0 ≤ lo (cells π) c := fun c => lo_nonneg (hm c)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (l0 _) (l0 _)) (sq_nonneg _))
  have hcard : (Q.card : ℝ) = (k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 / 2 := by rw [hQ]; exact card_compat_real k
  have hfinal : (k : ℝ) ^ 2 / 2 - (k : ℝ) ^ 2 * (2 * δ + η + θ) ≤ (Q.card : ℝ) * w := by
    have e : (Q.card : ℝ) * w = (k : ℝ) ^ 2 / 2 *
        ((1 - δ) ^ 2 / (1 + δ) ^ 2 * (1 - η) ^ 2 * (1 - θ) ^ 2) := by
      rw [hcard, hw]; field_simp
    rw [e]
    have p4 := mul_le_mul_of_nonneg_left (three_factors hδ0 hδ hη0 hη1 hθ0 hθ1) (show (0 : ℝ) ≤ (k : ℝ) ^ 2 / 2 by positivity)
    refine le_trans (le_of_eq ?_) p4
    ring
  linarith

end

end LatinSeq.SmallBlock
