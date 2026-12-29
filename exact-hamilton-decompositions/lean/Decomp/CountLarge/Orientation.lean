module

public import Decomp.CountLarge.Factor
public import ArcMarginals.Realization.Permanent

@[expose] public section

/-!
# A lower bound for the number of factorizations in oriented two-factors

`le_nFac`: a `2 t`-regular graph has at least `exp (N prof (2 t))` factorizations. This is exact at this scale: the weak van der Waerden bound is used for the
balanced orientations (bijections between the edges and `V × Fin t`) and then for the successive permutations, and the factors `t!` cancel.
-/

set_option linter.unusedSectionVars false

namespace Decomp.CountLarge

open Finset Decomp Decomp.Count Decomp.Reserve Decomp.Thin Decomp.Extract

/-- **Permutations supported by a regular relation**, by the weak van der Waerden bound. -/
lemma card_rel_ge {n : Type} [Fintype n] [DecidableEq n] (A : n → n → Prop) {j : ℕ} (hj : 0 < j) (hr : ∀ x, {y | A x y}.ncard = j) (hc : ∀ y, {x | A x y}.ncard = j) :
    Real.exp (Fintype.card n * (Real.log j - 1)) ≤ Nat.card {σ : Equiv.Perm n // ∀ x, A x (σ x)} := by
  classical
  have p : (0 : ℝ) < j := by exact_mod_cast hj
  let W : n → n → ℝ := fun y x => ones A x y / j
  have hW : Realization.Bistochastic W := by
    refine ⟨fun y x => div_nonneg (ones_nonneg _ _ _) p.le, fun y => ?_, fun x => ?_⟩
    · simp only [W, ← sum_div]; rw [sum_ones_col, hc, div_self p.ne']
    · simp only [W, ← sum_div]; rw [sum_ones_row, hr, div_self p.ne']
  have h := Realization.exp_neg_card_le_permanent hW
  have e : Matrix.permanent (Matrix.of W) = Nat.card {σ : Equiv.Perm n // ∀ x, A x (σ x)} * ((j : ℝ) ^ Fintype.card n)⁻¹ := by
    have h1 : ∀ σ : Equiv.Perm n, ∏ i, Matrix.of W (σ i) i = if ∀ x, A x (σ x) then ((j : ℝ) ^ Fintype.card n)⁻¹ else 0 := by
      intro σ
      simp only [Matrix.of_apply, W]
      split_ifs with c
      · rw [prod_congr rfl fun i _ => by rw [ones_of (c i)], prod_const, card_univ, one_div, inv_pow]
      · push Not at c
        obtain ⟨x, hx⟩ := c
        exact prod_eq_zero (mem_univ x) (by rw [ones_not hx, zero_div])
    rw [Matrix.permanent, sum_congr rfl fun σ _ => h1 σ, ← sum_filter, sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  have h2 : (j : ℝ) ^ Fintype.card n = Real.exp (Fintype.card n * Real.log j) := by rw [Real.exp_nat_mul, Real.exp_log p]
  rw [h2, ← Real.exp_add]; congr 1; ring

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Factorizations of a relation in permutations. -/
structure IsDFac (Q : V → V → Prop) {j : ℕ} (Φ : Fin j → Equiv.Perm V) : Prop where
  mem : ∀ i x, Q x (Φ i x)
  inj : ∀ i i' x, Φ i x = Φ i' x → i = i'

lemma IsDFac.cover {Q : V → V → Prop} {j : ℕ} {Φ : Fin j → Equiv.Perm V} (h : IsDFac Q Φ) (hr : ∀ x, {y | Q x y}.ncard = j) (x y : V) :
    Q x y ↔ ∃ i, Φ i x = y := by
  have h1 : Set.range (fun i => Φ i x) = {y | Q x y} := by
    refine Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact h.mem i x) ?_ (Set.toFinite _)
    rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ fun i i' e => h.inj i i' x e, Set.ncard_univ, Nat.card_fin]
  exact (Set.ext_iff.1 h1 y).symm

/-- **The number of factorizations of a regular relation.** -/
lemma card_dfac_ge : ∀ (j : ℕ) (Q : V → V → Prop), (∀ x, {y | Q x y}.ncard = j) → (∀ y, {x | Q x y}.ncard = j) →
    Real.exp (Nat.card V * (Real.log j.factorial - j)) ≤ Nat.card {Φ : Fin j → Equiv.Perm V // IsDFac Q Φ}
  | 0, Q, _, _ => by
    have : Nonempty {Φ : Fin 0 → Equiv.Perm V // IsDFac Q Φ} := ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
    have h : 0 < Nat.card {Φ : Fin 0 → Equiv.Perm V // IsDFac Q Φ} := Nat.card_pos
    simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero, sub_zero, mul_zero, Real.exp_zero]
    exact_mod_cast h
  | j + 1, Q, hr, hc => by
    classical
    let A := {σ : Equiv.Perm V // ∀ x, Q x (σ x)}
    let R : A → V → V → Prop := fun σ x y => Q x y ∧ σ.1 x ≠ y
    let B : A → Type := fun σ => {Φ : Fin j → Equiv.Perm V // IsDFac (R σ) Φ}
    have rr : ∀ σ : A, ∀ x, {y | R σ x y}.ncard = j := fun σ x => by
      have e : {y | R σ x y} = {y | Q x y} \ {σ.1 x} := by
        ext y; simp only [R, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]; exact and_congr_right fun _ => ne_comm
      rw [e, Set.ncard_diff_singleton_of_mem (σ.2 x), hr, Nat.add_sub_cancel]
    have rc : ∀ σ : A, ∀ y, {x | R σ x y}.ncard = j := fun σ y => by
      have e : {x | R σ x y} = {x | Q x y} \ {σ.1.symm y} := by
        ext x; simp only [R, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff, Equiv.eq_symm_apply]
      have m : σ.1.symm y ∈ {x | Q x y} := by have := σ.2 (σ.1.symm y); rwa [Equiv.apply_symm_apply] at this
      rw [e, Set.ncard_diff_singleton_of_mem m, hc, Nat.add_sub_cancel]
    let φ : (Σ σ : A, B σ) → {Φ : Fin (j + 1) → Equiv.Perm V // IsDFac Q Φ} := fun z =>
      ⟨Fin.cons z.1.1 z.2.1, Fin.cases z.1.2 fun i x => (z.2.2.mem i x).1, fun i i' x h => by
        induction i using Fin.cases <;> induction i' using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] at h
        · rfl
        · exact absurd h (z.2.2.mem _ x).2
        · exact absurd h.symm (z.2.2.mem _ x).2
        · exact congrArg _ (z.2.2.inj _ _ x h)⟩
    have hφ : Function.Injective φ := by
      rintro ⟨σ, Φ⟩ ⟨σ', Φ'⟩ h
      have h1 : (Fin.cons σ.1 Φ.1 : Fin (j + 1) → Equiv.Perm V) = Fin.cons σ'.1 Φ'.1 := congrArg Subtype.val h
      obtain ⟨h2, h3⟩ := Fin.cons_inj.1 h1
      obtain rfl := Subtype.ext h2
      obtain rfl := Subtype.ext h3
      rfl
    have h1 : (Nat.card A : ℝ) * Real.exp (Nat.card V * (Real.log j.factorial - j)) ≤ Nat.card {Φ : Fin (j + 1) → Equiv.Perm V // IsDFac Q Φ} := by
      refine le_trans ?_ (Nat.cast_le.2 (Nat.card_sigma.symm.trans_le (Nat.card_le_card_of_injective φ hφ)))
      rw [Nat.cast_sum, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun σ _ => card_dfac_ge j (R σ) (rr σ) (rc σ)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (card_rel_ge Q (Nat.succ_pos j) hr hc) (Real.exp_pos _).le).trans h1)
    rw [← Real.exp_add, Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.card_eq_fintype_card]
    push_cast; congr 1; ring

/-! ## Balanced orientations -/

lemma balanced_or {G : SimpleGraph V} {t : ℕ} {Q : V → V → Prop} (hG : IsRegular G (2 * t)) (hQ : Balanced G t Q) {x y : V} (h : G.Adj x y) : Q x y ∨ Q y x := by
  have hu : G.neighborSet x = {y | Q x y} ∪ {y | Q y x} := by
    refine (Set.eq_of_subset_of_ncard_le (s := {y | Q x y} ∪ {y | Q y x}) (fun z hz => ?_) ?_ (Set.toFinite _)).symm
    · exact hz.elim (fun h => hQ.sub _ _ h) fun h => (hQ.sub _ _ h).symm
    · rw [Set.ncard_union_eq (Set.disjoint_left.2 fun z h h' => hQ.anti _ _ h h') (Set.toFinite _) (Set.toFinite _), hQ.out, hQ.inn, hG x]; omega
  have : y ∈ G.neighborSet x := h
  rwa [hu] at this

/-- A factorization of a balanced orientation is a factorization in oriented two-factors. -/
lemma isFac_of_dfac {G : SimpleGraph V} {t : ℕ} {Q : V → V → Prop} (hG : IsRegular G (2 * t)) (hQ : Balanced G t Q) {Φ : Fin t → Equiv.Perm V} (h : IsDFac Q Φ) :
    IsFac G Φ := by
  refine ⟨fun i => two_iff.2 fun x => ⟨fun c => ?_, fun c => ?_⟩, ?_, fun x y => ?_⟩
  · have := hQ.sub _ _ (h.mem i x); rw [c] at this; exact G.loopless.irrefl x this
  · have := h.mem i (Φ i x); rw [c] at this; exact hQ.anti _ _ this (h.mem i x)
  · rintro i j x y ⟨-, h1 | h1⟩ ⟨-, h2 | h2⟩
    · exact h.inj i j x (h1.trans h2.symm)
    · exact absurd (h2 ▸ h.mem j y) (hQ.anti _ _ (h1 ▸ h.mem i x))
    · exact absurd (h2 ▸ h.mem j x) (hQ.anti _ _ (h1 ▸ h.mem i y))
    · exact h.inj i j y (h1.trans h2.symm)
  · constructor
    · intro hxy
      rcases balanced_or hG hQ hxy with c | c
      · obtain ⟨i, hi⟩ := (h.cover hQ.out x y).1 c
        exact ⟨i, hxy.ne, .inl hi⟩
      · obtain ⟨i, hi⟩ := (h.cover hQ.out y x).1 c
        exact ⟨i, hxy.ne, .inr hi⟩
    · rintro ⟨i, -, h1 | h1⟩
      · exact h1 ▸ hQ.sub _ _ (h.mem i x)
      · exact (h1 ▸ hQ.sub _ _ (h.mem i y)).symm

lemma card_edges {G : SimpleGraph V} {t : ℕ} (hG : IsRegular G (2 * t)) : Nat.card {e // e ∈ G.edgeSet} = Nat.card V * t := by
  classical
  have h := G.sum_degrees_eq_twice_card_edges
  have d : ∀ x, G.degree x = 2 * t := fun x => by
    rw [← hG x, ← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  rw [sum_congr rfl fun x _ => d x, sum_const, card_univ, smul_eq_mul] at h
  have e : Nat.card {e // e ∈ G.edgeSet} = #G.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, ← Set.ncard_coe_finset]; rfl
  rw [e, Nat.card_eq_fintype_card]
  linarith

/-- **The number of balanced orientations**, times `(t!) ^ N`. -/
lemma card_balanced_ge {G : SimpleGraph V} {t : ℕ} (ht : 0 < t) (hG : IsRegular G (2 * t)) :
    Real.exp (Nat.card V * t * (Real.log (2 * t : ℕ) - 1)) ≤ Nat.card {Q : V → V → Prop // Balanced G t Q} * (t.factorial : ℝ) ^ Nat.card V := by
  classical
  have cE : Nat.card (V × Fin t) = Nat.card {e // e ∈ G.edgeSet} := by rw [card_edges hG, Nat.card_prod, Nat.card_fin]
  have e0 : V × Fin t ≃ {e // e ∈ G.edgeSet} := Classical.choice (Finite.card_eq.1 cE)
  have h1 := card_rel_ge (fun z z' : V × Fin t => z'.1 ∈ (e0 z).1) (j := 2 * t) (by omega) (fun z => by
    obtain ⟨⟨x, y⟩, h⟩ := e0 z
    have hne : x ≠ y := G.ne_of_adj h
    have e : {z' : V × Fin t | z'.1 ∈ (⟨s(x, y), h⟩ : {e // e ∈ G.edgeSet}).1} = ({x, y} : Set V) ×ˢ Set.univ := by ext z'; simp
    refine (congrArg Set.ncard e).trans ?_
    rw [Set.ncard_prod, Set.ncard_pair hne, Set.ncard_univ, Nat.card_fin]) (fun z' => by
    have e : (fun z => (e0 z).1) '' {z | z'.1 ∈ (e0 z).1} = G.incidenceSet z'.1 := by
      ext a
      simp only [Set.mem_image, Set.mem_setOf_eq, SimpleGraph.incidenceSet]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨(e0 z).2, hz⟩
      · rintro ⟨h, h'⟩; exact ⟨e0.symm ⟨a, h⟩, by simpa using h', by simp⟩
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective.comp e0.injective)]
    refine (congrArg Set.ncard e).trans ?_
    rw [← hG z'.1]
    exact Nat.card_congr (G.incidenceSetEquivNeighborSet z'.1))
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← Nat.card_eq_fintype_card] at h1
  refine h1.trans ?_
  -- an enumeration of the out-neighbours
  have enum : ∀ (Q : V → V → Prop) (x : V), ∃ E : Fin t → V, Balanced G t Q → Function.Injective E ∧ ∀ y, Q x y ↔ ∃ i, E i = y := by
    intro Q x
    by_cases h : Balanced G t Q
    · have h2 : Nat.card {y // Q x y} = t := h.out x
      have e : Fin t ≃ {y // Q x y} := (Finite.equivFinOfCardEq h2).symm
      exact ⟨fun i => (e i).1, fun _ => ⟨Subtype.val_injective.comp e.injective, fun y => ⟨fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e i).2⟩⟩⟩
    · exact ⟨fun _ => x, fun h' => absurd h' h⟩
  choose E hE using enum
  let P := {π : Equiv.Perm (V × Fin t) // ∀ z, (π z).1 ∈ (e0 z).1}
  let Or : P → V → V → Prop := fun π x y => ∃ h : G.Adj x y, (π.1 (e0.symm ⟨s(x, y), h⟩)).1 = x
  have mem : ∀ (π : P) x y (h : G.Adj x y), (π.1 (e0.symm ⟨s(x, y), h⟩)).1 = x ∨ (π.1 (e0.symm ⟨s(x, y), h⟩)).1 = y := fun π x y h => by
    have := π.2 (e0.symm ⟨s(x, y), h⟩)
    rw [Equiv.apply_symm_apply] at this
    exact Sym2.mem_iff.1 this
  have swap : ∀ x y (h : G.Adj x y), (⟨s(y, x), h.symm⟩ : {e // e ∈ G.edgeSet}) = ⟨s(x, y), h⟩ := fun x y h => Subtype.ext Sym2.eq_swap
  have anti : ∀ (π : P) x y, Or π x y → ¬ Or π y x := by
    rintro π x y ⟨h, h1⟩ ⟨h', h2⟩
    rw [swap x y h] at h2
    exact h.ne (h1.symm.trans h2)
  have tot : ∀ (π : P) x y, G.Adj x y → Or π x y ∨ Or π y x := by
    intro π x y h
    rcases mem π x y h with c | c
    · exact .inl ⟨h, c⟩
    · exact .inr ⟨h.symm, by rw [swap x y h]; exact c⟩
  have out : ∀ (π : P) x, {y | Or π x y}.ncard = t := by
    intro π x
    have i1 : Function.Injective fun y => s(x, y) := fun y y' h => Sym2.congr_right.1 h
    have i2 : Function.Injective fun j : Fin t => (e0 (π.1.symm (x, j))).1 := fun j j' h =>
      (Prod.ext_iff.1 (π.1.symm.injective (e0.injective (Subtype.val_injective h)))).2
    have e : (fun y => s(x, y)) '' {y | Or π x y} = Set.range fun j : Fin t => (e0 (π.1.symm (x, j))).1 := by
      ext a
      constructor
      · rintro ⟨y, ⟨h, hy⟩, rfl⟩
        refine ⟨(π.1 (e0.symm ⟨s(x, y), h⟩)).2, ?_⟩
        have : (x, (π.1 (e0.symm ⟨s(x, y), h⟩)).2) = π.1 (e0.symm ⟨s(x, y), h⟩) := Prod.ext hy.symm rfl
        simp only [this, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      · rintro ⟨j, rfl⟩
        have h3 := π.2 (π.1.symm (x, j))
        rw [Equiv.apply_symm_apply] at h3
        obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 h3
        have h4 : G.Adj x y := by have := (e0 (π.1.symm (x, j))).2; rw [hy] at this; exact this
        refine ⟨y, ⟨h4, ?_⟩, hy.symm⟩
        have : (⟨s(x, y), h4⟩ : {e // e ∈ G.edgeSet}) = e0 (π.1.symm (x, j)) := Subtype.ext hy.symm
        rw [this, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [← Set.ncard_image_of_injective _ i1, e, ← Set.image_univ, Set.ncard_image_of_injective _ i2, Set.ncard_univ, Nat.card_fin]
  have bal : ∀ π : P, Balanced G t (Or π) := fun π => by
    refine ⟨fun x y h => h.1, anti π, out π, fun y => ?_⟩
    have e : G.neighborSet y = {x | Or π y x} ∪ {x | Or π x y} := by
      ext x
      refine ⟨fun h => tot π y x h, fun h => h.elim (fun h => h.1) fun h => h.1.symm⟩
    have := hG y
    rw [e, Set.ncard_union_eq (Set.disjoint_left.2 fun x h h' => anti π _ _ h h') (Set.toFinite _) (Set.toFinite _), out π y] at this
    omega
  have adj : ∀ (π : P) x i, Or π x (E (Or π) x i) := fun π x i => ((hE _ x (bal π)).2 _).2 ⟨i, rfl⟩
  let g : P → V → Fin t → Fin t := fun π x i => (π.1 (e0.symm ⟨s(x, E (Or π) x i), (adj π x i).1⟩)).2
  have gval : ∀ (π : P) x i, π.1 (e0.symm ⟨s(x, E (Or π) x i), (adj π x i).1⟩) = (x, g π x i) := fun π x i => Prod.ext (adj π x i).2 rfl
  have ginj : ∀ π x, Function.Injective (g π x) := by
    intro π x i i' h
    have h2 := (gval π x i).trans ((congrArg (Prod.mk x) h).trans (gval π x i').symm)
    have h3 := congrArg Subtype.val (e0.symm.injective (π.1.injective h2))
    exact (hE _ x (bal π)).1 (Sym2.congr_right.1 h3)
  let φ : P → {Q : V → V → Prop // Balanced G t Q} × (V → Equiv.Perm (Fin t)) := fun π =>
    (⟨Or π, bal π⟩, fun x => Equiv.ofBijective (g π x) (Finite.injective_iff_bijective.1 (ginj π x)))
  have hφ : Function.Injective φ := by
    intro π π' h
    have q1 : Or π = Or π' := congrArg (fun z => z.1.1) h
    have q2 : ∀ x i, g π x i = g π' x i := fun x i => congrArg (fun z : {Q : V → V → Prop // Balanced G t Q} × (V → Equiv.Perm (Fin t)) => z.2 x i) h
    -- the two bijections agree on the edges from `x`
    have key : ∀ x y (hxy : G.Adj x y), Or π x y → π.1 (e0.symm ⟨s(x, y), hxy⟩) = π'.1 (e0.symm ⟨s(x, y), hxy⟩) := by
      intro x y hxy hO
      obtain ⟨i, hi⟩ := ((hE _ x (bal π)).2 y).1 hO
      have a := gval π x i
      have b := gval π' x i
      have hi' : E (Or π') x i = y := by rw [← q1]; exact hi
      simp only [hi] at a
      simp only [hi'] at b
      rw [a, b, q2]
    refine Subtype.ext (Equiv.ext fun z => ?_)
    obtain ⟨⟨⟨x, y⟩, hxy⟩, hz⟩ : ∃ e, e0.symm e = z := ⟨e0 z, by simp⟩
    subst hz
    rcases tot π x y hxy with c | c
    · exact key x y hxy c
    · have := key y x (SimpleGraph.Adj.symm hxy) c
      rw [swap x y hxy] at this
      exact this
  have h2 := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_prod, Nat.card_fun, Nat.card_perm, Nat.card_fin] at h2
  exact_mod_cast h2

/-- **The lower bound**: at least `exp (N prof (2 t))` factorizations in oriented two-factors. -/
theorem nFac_fin_ge {G : SimpleGraph V} {t : ℕ} (hG : IsRegular G (2 * t)) : Real.exp (Nat.card V * prof (2 * t : ℕ)) ≤ nFac (Fin t) G := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hb : ∀ x y, ¬ G.Adj x y := fun x y h => by
      have h1 := hG x
      rw [mul_zero, Set.ncard_eq_zero (Set.toFinite _)] at h1
      have : y ∈ G.neighborSet x := h
      rw [h1] at this; exact this
    have : Nonempty {Φ : Fin 0 → Equiv.Perm V // IsFac G Φ} := ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x y => ⟨fun h => absurd h (hb x y), fun ⟨i, _⟩ => i.elim0⟩⟩⟩
    have h : 0 < Nat.card {Φ : Fin 0 → Equiv.Perm V // IsFac G Φ} := Nat.card_pos
    simp only [prof, mul_zero, Nat.cast_zero, zero_div, zero_mul, Real.exp_zero]
    exact_mod_cast h
  let O := {Q : V → V → Prop // Balanced G t Q}
  let φ : (Σ Q : O, {Φ : Fin t → Equiv.Perm V // IsDFac Q.1 Φ}) → {Φ : Fin t → Equiv.Perm V // IsFac G Φ} := fun z => ⟨z.2.1, isFac_of_dfac hG z.1.2 z.2.2⟩
  have hφ : Function.Injective φ := by
    rintro ⟨Q, Φ⟩ ⟨Q', Φ'⟩ h
    have h1 : Φ.1 = Φ'.1 := congrArg Subtype.val h
    have h2 : Q = Q' := Subtype.ext (funext fun x => funext fun y => propext (by
      rw [Φ.2.cover Q.2.out, Φ'.2.cover Q'.2.out, h1]))
    subst h2
    obtain rfl := Subtype.ext h1
    rfl
  have h1 : (Nat.card O : ℝ) * Real.exp (Nat.card V * (Real.log t.factorial - t)) ≤ nFac (Fin t) G := by
    refine le_trans ?_ (Nat.cast_le.2 (Nat.card_sigma.symm.trans_le (Nat.card_le_card_of_injective φ hφ)))
    rw [Nat.cast_sum, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun Q _ => card_dfac_ge t Q.1 Q.2.out Q.2.inn
  have h2 := card_balanced_ge ht hG
  have f0 : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
  have e1 : Real.exp (Nat.card V * (Real.log t.factorial - t)) = (t.factorial : ℝ) ^ Nat.card V * Real.exp (-(Nat.card V * t)) := by
    rw [mul_sub, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log f0]
  rw [e1, ← mul_assoc] at h1
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans h1)
  rw [← Real.exp_add, prof]
  push_cast; congr 1; ring

/-- The same bound for any index type. -/
theorem le_nFac {ι : Type} [Fintype ι] {G : SimpleGraph V} {t : ℕ} (hG : IsRegular G (2 * t)) (ht : Fintype.card ι = t) :
    Real.exp (Nat.card V * prof (2 * t : ℕ)) ≤ nFac ι G := by
  rw [nFac_congr (Fintype.equivFinOfCardEq ht)]; exact nFac_fin_ge hG

end Decomp.CountLarge
