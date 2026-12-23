module

public import RuskeySavage.Tools.DispersionOfProducts
public import RuskeySavage.Merging.Squares.Access
public import RuskeySavage.Merging.Squares.AfterRemoval

@[expose] public section

/-!
# The walk on the pieces: row sums and dispersion

For a system of levels, the matrix `passM inn out W` is bistochastic, a step raises the level by one and joins two
pieces at distance at most one. `spread`: every product of at least `j(a, p)` steps of the walk or of its
transpose has entries at most `n^{-p}` (the dispersion lemma (ii)); `j` does not depend on `k`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined Filter Topology

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι] [DecidableEq ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W Ws : Sym2 (Place n) → ℝ} {l : ℕ}

lemma sum_row (hi : Function.Injective inn) (hs : ∀ x q, Ws s(out x, q) ≠ 0 → ∃ y, q = inn y) (x : ι) :
    ∑ y, passM inn out Ws x y = wdeg Ws (out x) := by
  classical
  unfold passM wdeg
  rw [← sum_image (s := univ) (g := inn) (f := fun q => Ws s(out x, q)) fun _ _ _ _ h => hi h]
  refine sum_subset (subset_univ _) fun q _ hq => ?_
  by_contra h0
  obtain ⟨y, rfl⟩ := hs x q h0
  exact hq (mem_image_of_mem _ (mem_univ y))

lemma sum_col (ho : Function.Injective out) (hs : ∀ y p, Ws s(p, inn y) ≠ 0 → ∃ x, p = out x) (y : ι) :
    ∑ x, passM inn out Ws x y = wdeg Ws (inn y) := by
  classical
  unfold passM wdeg
  rw [← sum_image (s := univ) (g := out) (f := fun p => Ws s(p, inn y)) fun _ _ _ _ h => ho h]
  refine (sum_subset (subset_univ _) fun p _ hp => ?_).trans
    (sum_congr rfl fun p _ => by rw [Sym2.eq_swap])
  by_contra h0
  obtain ⟨x, rfl⟩ := hs y p h0
  exact hp (mem_image_of_mem _ (mem_univ x))

section Level

variable (hD : LevelData a B C k M o P Lk inn out lev W l)
include hD

lemma pass_nonneg (x y : ι) : 0 ≤ passM inn out W x y := hD.nonneg _

lemma pass_row (x : ι) : ∑ y, passM inn out W x y = 1 := by
  rw [sum_row hD.pieces.inn_inj (fun x q h => let ⟨y, h1, _⟩ := supp_form hD h; ⟨y, h1⟩) x]
  exact hD.deg_one _ (hD.pieces.same x).2.1

lemma pass_col (y : ι) : ∑ x, passM inn out W x y = 1 := by
  rw [sum_col hD.pieces.out_inj (fun y p h => let ⟨x, h1, _⟩ := supp_form' hD h; ⟨x, h1⟩) y]
  exact hD.deg_one _ (hD.pieces.same y).1

lemma pass_ne {x y : ι} (h : passM inn out W x y ≠ 0) :
    s(out x, inn y) ∈ Lk ∧ lev y = lev x + 1 := by
  obtain ⟨y', h1, h2, h3⟩ := supp_form hD h
  rw [← hD.pieces.inn_inj h1] at h2 h3
  exact ⟨h3, h2⟩

lemma link_adj {p q : Place n} (h : s(p, q) ∈ Lk) : (Q n).Adj p.1 q.1 :=
  (mem_freeE.1 (ptype_link.freeHor_mem (hD.pieces.link _ _ h).2.2.1)).1

lemma pass_adj {x y : ι} (h : passM inn out W x y ≠ 0) : (Q n).Adj (out x).1 (inn y).1 :=
  link_adj hD (pass_ne hD h).1

end Level

/-! ## Distance in the graph of the pieces -/

lemma near_refl (r : ℕ) (x : ι) : Near inn out r x x := ⟨SimpleGraph.Walk.nil, by simp⟩

lemma near_symm {r : ℕ} {x y : ι} (h : Near inn out r x y) : Near inn out r y x := by
  obtain ⟨w, hw⟩ := h; exact ⟨w.reverse, by simpa using hw⟩

lemma near_trans {r s : ℕ} {x y z : ι} (h : Near inn out r x y) (h' : Near inn out s y z) :
    Near inn out (r + s) x z := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact ⟨w.append w', by rw [SimpleGraph.Walk.length_append]; omega⟩

lemma near_mono {r s : ℕ} (hrs : r ≤ s) {x y : ι} (h : Near inn out r x y) : Near inn out s x y := by
  obtain ⟨w, hw⟩ := h; exact ⟨w, hw.trans hrs⟩

lemma near_link (hD : LevelData a B C k M o P Lk inn out lev W l) {x y : ι}
    (h : s(out x, inn y) ∈ Lk) : Near inn out 1 x y := by
  rcases near_of_link hD.pieces (Or.inr rfl) (Or.inl rfl) (link_adj hD h) with rfl | h1
  · exact near_refl _ _
  · exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil, by simp⟩

/-- A nonzero iterate comes from a walk. `E x y s`: `y` is reached from `x` in `s` steps. -/
lemma it_ne {U : ι → ι → ℝ} {f : ι → ℝ} {E : ℕ → ι → ι → Prop} (h0 : ∀ x, E 0 x x)
    (h1 : ∀ s x y z, U x y ≠ 0 → E s y z → E (s + 1) x z) :
    ∀ (s : ℕ) (x : ι), iterP U s f x ≠ 0 → ∃ z, f z ≠ 0 ∧ E s x z := by
  intro s
  induction s with
  | zero => exact fun x hx => ⟨x, hx, h0 x⟩
  | succ s ih =>
    intro x hx
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ y, U x y * iterP U s f y ≠ 0 from hx)
    obtain ⟨z, hz, hE⟩ := ih y (right_ne_zero_of_mul hy)
    exact ⟨z, hz, h1 s x y z (left_ne_zero_of_mul hy) hE⟩

lemma indS_ne {A : Finset ι} {z : ι} (h : indS A z ≠ 0) : z ∈ A := by
  by_contra h1; exact h (if_neg h1)

/-- Walk forwards: the level increases. -/
lemma walk_fwd (hD : LevelData a B C k M o P Lk inn out lev W l) {A : Finset ι} {s : ℕ} {x : ι}
    (h : iterP (passM inn out W) s (indS A) x ≠ 0) :
    ∃ z ∈ A, Near inn out s x z ∧ lev z = lev x + s := by
  obtain ⟨z, hz, h1, h2⟩ := it_ne (E := fun s x z => Near inn out s x z ∧ lev z = lev x + s)
    (fun x => ⟨near_refl _ _, by simp⟩) (fun s x y z hU ⟨h1, h2⟩ => by
      obtain ⟨h3, h4⟩ := pass_ne hD hU
      refine ⟨?_, by rw [h2, h4]; push_cast; ring⟩
      have := near_trans (near_link hD h3) h1
      rwa [Nat.add_comm] at this) s x h
  exact ⟨z, indS_ne hz, h1, h2⟩

/-- Walk backwards: the level decreases. -/
lemma walk_bwd (hD : LevelData a B C k M o P Lk inn out lev W l) {Z : Finset ι} {s : ℕ} {x : ι}
    (h : iterP (fun x y => passM inn out W y x) s (indS Z) x ≠ 0) :
    ∃ z ∈ Z, Near inn out s x z ∧ lev x = lev z + s := by
  obtain ⟨z, hz, h1, h2⟩ := it_ne (E := fun s x z => Near inn out s x z ∧ lev x = lev z + s)
    (fun x => ⟨near_refl _ _, by simp⟩) (fun s x y z hU ⟨h1, h2⟩ => by
      obtain ⟨h3, h4⟩ := pass_ne hD hU
      refine ⟨?_, by rw [h4, h2]; push_cast; ring⟩
      have := near_trans (near_symm (near_link hD h3)) h1
      rwa [Nat.add_comm] at this) s x h
  exact ⟨z, indS_ne hz, h1, h2⟩

/-! ## Dispersion -/

lemma seqP_split {α : Type} [Fintype α] (U U' : α → α → ℝ) (f : α → ℝ) : ∀ (i i' : ℕ) (x : α),
    seqP (fun s => if s < i then U else U') (i + i') f x = iterP U i (iterP U' i' f) x := by
  intro i
  induction i with
  | zero =>
    intro i' x
    rw [Nat.zero_add]
    simp only [Nat.not_lt_zero, if_false]
    show seqP (fun _ => U') i' f x = iterP U' i' f x
    induction i' generalizing x with
    | zero => rfl
    | succ i' ih => exact sum_congr rfl fun v _ => by rw [ih v]
  | succ i ih =>
    intro i' x
    rw [show i + 1 + i' = (i + i') + 1 by omega]
    show ∑ v, (if 0 < i + 1 then U else U') x v *
      seqP (fun s => if s + 1 < i + 1 then U else U') (i + i') f v = ∑ v, U x v * iterP U i (iterP U' i' f) v
    rw [if_pos (Nat.succ_pos i)]
    refine sum_congr rfl fun v _ => ?_
    simp only [Nat.add_lt_add_iff_right]
    rw [ih i' v]

/-- At most two injective places per position. -/
lemma mult_two {f : ι → Place n} (hf : Function.Injective f) (x : V n) :
    (univ.filter fun u => (f u).1 = x).card ≤ 2 := by
  calc (univ.filter fun u => (f u).1 = x).card ≤ (univ : Finset Bool).card := by
        refine card_le_card_of_injOn (fun u => (f u).2) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro p hp q hq h
        exact hf (Prod.ext ((mem_filter.1 (mem_coe.1 hp)).2.trans
          (mem_filter.1 (mem_coe.1 hq)).2.symm) h)
    _ = 2 := by simp

/-- At most `2 n` places at a neighbour of a given position. -/
lemma nbr_two {f : ι → Place n} (hf : Function.Injective f) (x : V n) :
    (univ.filter fun u => (Q n).Adj x (f u).1).card ≤ 2 * n := by
  classical
  have h1 : (univ.filter fun u => (Q n).Adj x (f u).1) ⊆
      (univ : Finset (Fin n)).biUnion fun j => univ.filter fun u => (f u).1 = fl j x := by
    intro u hu
    obtain ⟨j, hj⟩ := adj_iff_flip.1 (mem_filter.1 hu).2
    exact mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨mem_univ u, hj⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun j _ => mult_two hf _).trans ?_
  simp [mul_comm]

/-- **Dispersion of the walk on the pieces.** -/
theorem spread (a p : ℝ) (ha : 0 < a) (hp : 0 < p) : ∃ j : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (B C : ℝ) (k : ℕ)
    (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (P : Finset (Sym2 (V n)))
    (Lk : Finset (Sym2 (Place n))) (ι : Type) (_ : Fintype ι) (inn out : ι → Place n)
    (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l : ℕ), LevelData a B C k M o P Lk inn out lev W l →
    ∀ j' ≥ j, SpreadAfter n (passM inn out W) j' p := by
  classical
  obtain ⟨j, hj⟩ := toolDispersionSeq a p ha hp
  obtain ⟨n₀, hn₀⟩ := hj 2 (by norm_num)
  refine ⟨j, n₀, fun n hn B C k M o P Lk ι _ inn out lev W l hD j' hj' i i' hi U hU U' hU' x y => ?_⟩
  -- properties shared by the matrix and its transpose
  let T : ι → ι → ℝ := passM inn out W
  have key : ∀ U ∈ [passM inn out W, fun x y => passM inn out W y x],
      ∃ pd pa : ι → V n, (∀ u v, 0 ≤ U u v ∧ U u v ≤ 2 * (n : ℝ) ^ (-a)) ∧ (∀ u, ∑ v, U u v ≤ 1) ∧
        (∀ v, ∑ u, U u v ≤ 1) ∧ (∀ u v, U u v ≠ 0 → (Q n).Adj (pd u) (pa v)) ∧
        (∀ x, (univ.filter fun u => pd u = x).card ≤ 2 ∧ (univ.filter fun u => pa u = x).card ≤ 2) ∧
        ∀ u, (univ.filter fun v => U u v ≠ 0).card ≤ 2 * n ∧
          (univ.filter fun v => U v u ≠ 0).card ≤ 2 * n := by
    have hmax : ∀ u v, 0 ≤ passM inn out W u v ∧ passM inn out W u v ≤ 2 * (n : ℝ) ^ (-a) := fun u v =>
      ⟨hD.nonneg _, (hD.max_le _).trans (by have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-a)
                                            linarith)⟩
    have h1 : ∀ u, (univ.filter fun v => passM inn out W u v ≠ 0).card ≤ 2 * n := fun u =>
      (card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, pass_adj hD (mem_filter.1 hv).2⟩).trans
        (nbr_two hD.pieces.inn_inj (out u).1)
    have h2 : ∀ u, (univ.filter fun v => passM inn out W v u ≠ 0).card ≤ 2 * n := fun u =>
      (card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, (pass_adj hD (mem_filter.1 hv).2).symm⟩).trans
        (nbr_two hD.pieces.out_inj (inn u).1)
    intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact ⟨fun u => (out u).1, fun u => (inn u).1, hmax, fun u => (pass_row hD u).le,
        fun v => (pass_col hD v).le, fun u v h => pass_adj hD h,
        fun x => ⟨mult_two hD.pieces.out_inj x, mult_two hD.pieces.inn_inj x⟩, fun u => ⟨h1 u, h2 u⟩⟩
    · exact ⟨fun u => (inn u).1, fun u => (out u).1, fun u v => hmax v u, fun u => (pass_col hD u).le,
        fun v => (pass_row hD v).le, fun u v h => (pass_adj hD h).symm,
        fun x => ⟨mult_two hD.pieces.inn_inj x, mult_two hD.pieces.out_inj x⟩, fun u => ⟨h2 u, h1 u⟩⟩
  obtain ⟨pd, pa, a1, a2, a3, a4, a5, a6⟩ := key U hU
  obtain ⟨pd', pa', b1, b2, b3, b4, b5, b6⟩ := key U' hU'
  have h := hn₀ n hn ι inferInstance (fun s => if s < i then pd else pd') (fun s => if s < i then pa else pa')
    (fun s => if s < i then U else U') (fun s u v => by split_ifs; exacts [a1 u v, b1 u v])
    (fun s u => by split_ifs; exacts [a2 u, b2 u])
    (fun s u => by split_ifs; exacts [a3 u, b3 u])
    (fun s u v => by split_ifs; exacts [a4 u v, b4 u v])
    (fun s x => by
      split_ifs
      · exact ⟨by exact_mod_cast (a5 x).1, by exact_mod_cast (a5 x).2⟩
      · exact ⟨by exact_mod_cast (b5 x).1, by exact_mod_cast (b5 x).2⟩)
    (fun s u => by
      split_ifs
      · exact ⟨by exact_mod_cast (a6 u).1, by exact_mod_cast (a6 u).2⟩
      · exact ⟨by exact_mod_cast (b6 u).1, by exact_mod_cast (b6 u).2⟩)
    (i + i') (hj'.le.trans hi) x y
  rw [seqP_split] at h
  have e : (fun w : ι => if w = y then (1 : ℝ) else 0) = indS {y} := by
    funext w; unfold indS; simp only [mem_singleton]
  rw [e] at h
  exact h

end Combined.Skel
