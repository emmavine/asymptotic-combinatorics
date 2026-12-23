module

public import RuskeySavage.Merging.Squares.Marking
public import RuskeySavage.Merging.Squares.CandidateBalls
public import RuskeySavage.Merging.Squares.Thresholds
public import RuskeySavage.Merging.Squares.Demands

@[expose] public section

/-!
# The lemma on distant squares

`stepCandidates`: the statement `StepCandidates` holds. The indices are the pairs (piece, list), the three lists
being the squares with a given source, with a given target, and the main squares. Two indices are neighbours if
their pieces are at distance at most `2 H + 4`. The article takes `2 H`, which is enough for `H ≥ 4`; the statement in
Lean allows every `H`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined Filter Topology
open Classical

/-! ## Linear algebra of the iterates -/

section It

variable {ι : Type} [Fintype ι] {U : ι → ι → ℝ}

lemma it_sum {κ : Type} (T : Finset κ) (g : κ → ι → ℝ) (j : ℕ) (v : ι) :
    iterP U j (fun u => ∑ c ∈ T, g c u) v = ∑ c ∈ T, iterP U j (g c) v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    show ∑ u, U v u * iterP U j (fun u => ∑ c ∈ T, g c u) u = ∑ c ∈ T, ∑ u, U v u * iterP U j (g c) u
    rw [sum_comm]
    exact sum_congr rfl fun u _ => by rw [ih u, mul_sum]

lemma it_one (h : ∀ x, ∑ y, U x y = 1) (j : ℕ) (v : ι) : iterP U j (fun _ => (1 : ℝ)) v = 1 := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    show ∑ u, U v u * iterP U j (fun _ => (1 : ℝ)) u = 1
    rw [sum_congr rfl fun u _ => by rw [ih u, mul_one]]; exact h v

lemma ind_sum (S : Finset ι) : indS S = fun u => ∑ y ∈ S, indS {y} u := by
  funext u
  unfold indS
  simp only [mem_singleton]
  rw [sum_ite_eq]

lemma indS_nonneg (S : Finset ι) (v : ι) : 0 ≤ indS S v := by unfold indS; split_ifs <;> norm_num

/-- Mass of a set after two powers. -/
lemma two_sum (U U' : ι → ι → ℝ) (S : Finset ι) (j i : ℕ) (v : ι) :
    iterP U j (iterP U' i (indS S)) v = ∑ y ∈ S, iterP U j (iterP U' i (indS {y})) v := by
  have h : iterP U' i (indS S) = fun u => ∑ y ∈ S, iterP U' i (indS {y}) u := by
    funext u; rw [ind_sum S]; exact it_sum S (fun y => indS {y}) i u
  rw [h]; exact it_sum S (fun y => iterP U' i (indS {y})) j v

lemma two_total {U U' : ι → ι → ℝ} (h : ∀ x, ∑ y, U x y = 1) (h' : ∀ x, ∑ y, U' x y = 1) (j i : ℕ) (v : ι) :
    ∑ y, iterP U j (iterP U' i (indS {y})) v = 1 := by
  rw [← two_sum]
  have h1 : indS (univ : Finset ι) = fun _ => (1 : ℝ) := by funext u; exact if_pos (mem_univ u)
  rw [h1, funext (it_one h' i)]
  exact it_one h j v

end It

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ}

/-- Number of pieces. -/
lemma card_pieces (hk : 0 < k) (hD : LevelData a B C k M o P Lk inn out lev W l) :
    Fintype.card ι = 2 * k * l := by
  have : NeZero k := ⟨hk.ne'⟩
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun x => (lev x, (ptype o (out x)).2))
    (t := (univ : Finset (ZMod k × Bool))) (fun x _ => mem_coe.2 (mem_univ _))]
  have h1 : ∀ c : ZMod k × Bool, (univ.filter fun x => (lev x, (ptype o (out x)).2) = c).card = l := by
    rintro ⟨i, e⟩
    refine Eq.trans (congrArg Finset.card ?_) (hD.count_out i e)
    ext x
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  rw [sum_congr rfl fun c _ => h1 c, sum_const, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool,
    smul_eq_mul]
  ring

/-- The matrix of the walk or its transpose. -/
def UU (inn out : ι → Place n) (W : Sym2 (Place n) → ℝ) (e : Bool) : ι → ι → ℝ :=
  if e then passM inn out W else fun x y => passM inn out W y x

lemma UU_mem (e : Bool) :
    UU inn out W e ∈ [passM inn out W, fun x y => passM inn out W y x] := by
  cases e <;> simp [UU]

lemma mem_UU {U : ι → ι → ℝ} (h : U ∈ [passM inn out W, fun x y => passM inn out W y x]) :
    ∃ e, U = UU inn out W e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

section Main

variable (hD : LevelData a B C k M o P Lk inn out lev W l)
include hD

lemma UU_row (e : Bool) (x : ι) : ∑ y, UU inn out W e x y = 1 := by
  cases e
  · exact pass_col hD x
  · exact pass_row hD x

lemma UU_nonneg (e : Bool) (x y : ι) : 0 ≤ UU inn out W e x y := by
  cases e
  · exact hD.nonneg _
  · exact hD.nonneg _

/-- The test weights of the lemma on distant squares. -/
noncomputable def tw (inn out : ι → Place n) (W : Sym2 (Place n) → ℝ) (l t : ℕ) (sq : ι × Fin 3 → SkelSquare ι) :
    (Bool × ι × Fin (t + 1)) ⊕ (ι × Fin (t + 1) × Fin (t + 1) × Bool × Bool) ⊕ Bool → ι × Fin 3 → ℝ
  | Sum.inl (e, v, j), x => if t ≤ 2 * j.1 ∧ x.2 = (if e then 0 else 1) then
      iterP (UU inn out W e) j.1 (iterP (UU inn out W e) 0 (indS {x.1})) v else 0
  | Sum.inr (Sum.inl (v, j, i, e, e')), x => if t ≤ 2 * j.1 then
      ∑ y ∈ (sq x).pieces, iterP (UU inn out W e) j.1 (iterP (UU inn out W e') i.1 (indS {y})) v else 0
  | Sum.inr (Sum.inr e), x => if (e = true ↔ x.2 = 2) then 1 / (l : ℝ) else 0

omit hD in
lemma sum_fst (f : ι → ℝ) (c : Fin 3) : ∑ x : ι × Fin 3, (if x.2 = c then f x.1 else 0) = ∑ x, f x := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => by simp

omit hD in
lemma tw_one (t : ℕ) (sq : ι × Fin 3 → SkelSquare ι) (e : Bool) (v : ι) (j : Fin (t + 1)) (x : ι × Fin 3) :
    tw inn out W l t sq (Sum.inl (e, v, j)) x = if t ≤ 2 * j.1 ∧ x.2 = (if e then 0 else 1) then
      iterP (UU inn out W e) j.1 (iterP (UU inn out W e) 0 (indS {x.1})) v else 0 := rfl

omit hD in
lemma tw_two (t : ℕ) (sq : ι × Fin 3 → SkelSquare ι) (v : ι) (j i : Fin (t + 1)) (e e' : Bool)
    (x : ι × Fin 3) : tw inn out W l t sq (Sum.inr (Sum.inl (v, j, i, e, e'))) x = if t ≤ 2 * j.1 then
      ∑ y ∈ (sq x).pieces, iterP (UU inn out W e) j.1 (iterP (UU inn out W e') i.1 (indS {y})) v else 0 := rfl

omit hD in
lemma tw_three (t : ℕ) (sq : ι × Fin 3 → SkelSquare ι) (e : Bool) (x : ι × Fin 3) :
    tw inn out W l t sq (Sum.inr (Sum.inr e)) x = if (e = true ↔ x.2 = 2) then 1 / (l : ℝ) else 0 := rfl

omit hD in
lemma ite_nn {A : Prop} [Decidable A] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ if A then x else 0 := by
  split_ifs <;> [exact hx; exact le_rfl]

omit hD in
lemma ite_le' {A : Prop} [Decidable A] {x c : ℝ} (h1 : A → x ≤ c) (h2 : 0 ≤ c) :
    (if A then x else 0) ≤ c := by
  split_ifs with h <;> [exact h1 h; exact h2]

/-- Every piece belongs to few squares. -/
lemma few_squares (sq : ι × Fin 3 → SkelSquare ι) (hsq : ∀ x, IsCand Lk inn out lev (sq x) ∧ x.1 ∈ (sq x).pieces)
    (y : ι) : (univ.filter fun x : ι × Fin 3 => y ∈ (sq x).pieces).card ≤ 3 * (8 * n + 9) ^ 2 := by
  have h1 : (univ.filter fun x : ι × Fin 3 => y ∈ (sq x).pieces) ⊆
      (univ.filter fun x : ι => Near inn out 2 y x) ×ˢ (univ : Finset (Fin 3)) := by
    intro x hx
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _,
      cand_near hD (hsq x).1 (mem_filter.1 hx).2 (hsq x).2⟩, mem_univ _⟩
  refine (card_le_card h1).trans ?_
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left 3 (ball_card hD.pieces.inn_inj hD.pieces.out_inj 2 y)

/-- Bounds for the test weights. -/
lemma tw_bounds (hk : 0 < k) (hl : (0 : ℝ) < l) {t : ℕ} {sq : ι × Fin 3 → SkelSquare ι}
    (hsq : ∀ x, IsCand Lk inn out lev (sq x) ∧ x.1 ∈ (sq x).pieces) {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hlm : 1 / (l : ℝ) ≤ 4 * m₀)
    (hdisp : ∀ j i, t ≤ 2 * (j + i) → ∀ e e' x y,
      iterP (UU inn out W e) j (iterP (UU inn out W e') i (indS {y})) x ≤ m₀) (θ) :
    (∀ x, 0 ≤ tw inn out W l t sq θ x) ∧ (∀ x, tw inn out W l t sq θ x ≤ 4 * m₀) ∧
      ∑ x, tw inn out W l t sq θ x ≤ 3 * (8 * (n : ℝ) + 9) ^ 2 + 6 * k := by
  have hK0 : ∀ e e' j i v y, 0 ≤ iterP (UU inn out W e) j (iterP (UU inn out W e') i (indS {y})) v :=
    fun e e' j i v y => it_nonneg (UU_nonneg hD e) (it_nonneg (UU_nonneg hD e') (indS_nonneg _) i) j v
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hbase : 1 ≤ 3 * (8 * (n : ℝ) + 9) ^ 2 := by
    have : (1 : ℝ) ≤ (8 * (n : ℝ) + 9) ^ 2 := one_le_pow₀ (by linarith)
    linarith
  rcases θ with ⟨e, v, j⟩ | ⟨v, j, i, e, e'⟩ | e
  · refine ⟨fun x => ?_, fun x => ?_, ?_⟩
    · rw [tw_one]; exact ite_nn (hK0 _ _ _ _ _ _)
    · rw [tw_one]
      exact ite_le' (fun h => (hdisp _ _ (h.1.trans (by omega)) _ _ _ _).trans (by linarith)) (by linarith)
    · have h1 : ∀ x : ι × Fin 3, tw inn out W l t sq (Sum.inl (e, v, j)) x ≤
          if x.2 = (if e then 0 else 1) then
            iterP (UU inn out W e) j.1 (iterP (UU inn out W e) 0 (indS {x.1})) v else 0 := by
        intro x
        rw [tw_one]
        by_cases h2 : x.2 = (if e then 0 else 1)
        · by_cases h3 : t ≤ 2 * j.1
          · rw [if_pos ⟨h3, h2⟩, if_pos h2]
          · rw [if_neg fun h => h3 h.1, if_pos h2]; exact hK0 _ _ _ _ _ _
        · rw [if_neg fun h => h2 h.2, if_neg h2]
      refine (sum_le_sum fun x _ => h1 x).trans ?_
      rw [sum_fst (fun x => iterP (UU inn out W e) j.1 (iterP (UU inn out W e) 0 (indS {x})) v),
        two_total (UU_row hD e) (UU_row hD e)]
      linarith
  · refine ⟨fun x => ?_, fun x => ?_, ?_⟩
    · rw [tw_two]
      split_ifs <;> [exact sum_nonneg fun y _ => hK0 _ _ _ _ _ _; exact le_rfl]
    · rw [tw_two]
      split_ifs with h
      · refine (sum_le_card_nsmul _ _ m₀ fun y _ => hdisp _ _ (h.trans (by omega)) _ _ _ _).trans ?_
        have h4 : (sq x).pieces.card = 4 := (hsq x).1.four
        rw [h4, nsmul_eq_mul]; norm_num
      · linarith
    · have h1 : ∀ x : ι × Fin 3, tw inn out W l t sq (Sum.inr (Sum.inl (v, j, i, e, e'))) x ≤
          ∑ y, if y ∈ (sq x).pieces then
            iterP (UU inn out W e) j.1 (iterP (UU inn out W e') i.1 (indS {y})) v else 0 := by
        intro x
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, tw_two]
        split_ifs <;> [exact le_rfl; exact sum_nonneg fun y _ => hK0 _ _ _ _ _ _]
      refine (sum_le_sum fun x _ => h1 x).trans ?_
      rw [sum_comm]
      have h2 : ∀ y : ι, (∑ x : ι × Fin 3, if y ∈ (sq x).pieces then
          iterP (UU inn out W e) j.1 (iterP (UU inn out W e') i.1 (indS {y})) v else 0) ≤
          3 * (8 * (n : ℝ) + 9) ^ 2 *
            iterP (UU inn out W e) j.1 (iterP (UU inn out W e') i.1 (indS {y})) v := by
        intro y
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hK0 _ _ _ _ _ _)
        exact_mod_cast few_squares hD sq hsq y
      refine (sum_le_sum fun y _ => h2 y).trans ?_
      rw [← mul_sum, two_total (UU_row hD e) (UU_row hD e')]
      linarith
  · have h0 : (0 : ℝ) ≤ 1 / l := by positivity
    refine ⟨fun x => ?_, fun x => ?_, ?_⟩
    · rw [tw_three]; split_ifs <;> [exact h0; exact le_rfl]
    · rw [tw_three]; split_ifs <;> [exact hlm; linarith]
    · have h1 : ∀ x : ι × Fin 3, tw inn out W l t sq (Sum.inr (Sum.inr e)) x ≤ 1 / l := fun x => by
        rw [tw_three]; split_ifs <;> [exact le_rfl; exact h0]
      refine (sum_le_card_nsmul _ _ _ fun x _ => h1 x).trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, card_pieces hk hD, nsmul_eq_mul]
      have h2 : ((2 * k * l * 3 : ℕ) : ℝ) * (1 / l) = 6 * k := by
        push_cast; field_simp; ring
      rw [h2]; linarith

/-- Indices of the main list. -/
def GM (o : Option (Fin n)) (out : ι → Place n) (lev : ι → ZMod k) (Typ : Finset ι) (sA : ι → SkelSquare ι)
    (u : ι) : Prop := lev u = 0 ∧ (ptype o (out u)).2 = true ∧ (sA u).pieces ⊆ Typ

/-- At least half of the pieces of level zero with even exit are indices of the main list. -/
lemma half_main {Typ : Finset ι} {sA : ι → SkelSquare ι}
    (hsA : ∀ u, IsCand Lk inn out lev (sA u) ∧ (sA u).s₁ = u)
    (hTyp : ((univ \ Typ).card : ℝ) ≤ 2 * l * ((n : ℝ) ^ 16)⁻¹)
    (hnum : 2 * ((n : ℝ) ^ 16)⁻¹ * (8 * (n : ℝ) + 9) ^ 2 ≤ 1 / 2) :
    (l : ℝ) / 2 ≤ (univ.filter fun u => GM o out lev Typ sA u).card := by
  have h1 : (univ.filter fun x => lev x = 0 ∧ (ptype o (out x)).2 = true) ⊆
      (univ.filter fun u => GM o out lev Typ sA u) ∪
        (univ \ Typ).biUnion fun w => univ.filter fun u => Near inn out 2 w u := by
    intro u hu
    obtain ⟨-, h2, h3⟩ := mem_filter.1 hu
    rw [mem_union, mem_biUnion]
    by_cases h4 : (sA u).pieces ⊆ Typ
    · exact Or.inl (mem_filter.2 ⟨mem_univ u, h2, h3, h4⟩)
    · right
      obtain ⟨w, hw, hw'⟩ := not_subset.1 h4
      refine ⟨w, mem_sdiff.2 ⟨mem_univ w, hw'⟩, mem_filter.2 ⟨mem_univ u, ?_⟩⟩
      refine cand_near hD (hsA u).1 hw ?_
      have : (sA u).s₁ ∈ (sA u).pieces := src_mem (sA u) false
      rwa [(hsA u).2] at this
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [hD.count_out 0 true] at h2
  have h3 : ((univ \ Typ).biUnion fun w => univ.filter fun u => Near inn out 2 w u).card ≤
      (univ \ Typ).card * (8 * n + 9) ^ 2 :=
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun w _ =>
      ball_card hD.pieces.inn_inj hD.pieces.out_inj 2 w).trans (by rw [smul_eq_mul]))
  have h4 : (l : ℝ) ≤ (univ.filter fun u => GM o out lev Typ sA u).card +
      ((univ \ Typ).card : ℝ) * (8 * (n : ℝ) + 9) ^ 2 := by exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
  have h5 : ((univ \ Typ).card : ℝ) * (8 * (n : ℝ) + 9) ^ 2 ≤ l * (1 / 2) := by
    calc ((univ \ Typ).card : ℝ) * (8 * (n : ℝ) + 9) ^ 2
        ≤ 2 * l * ((n : ℝ) ^ 16)⁻¹ * (8 * (n : ℝ) + 9) ^ 2 := mul_le_mul_of_nonneg_right hTyp (by positivity)
      _ = l * (2 * ((n : ℝ) ^ 16)⁻¹ * (8 * (n : ℝ) + 9) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg l)
  linarith

end Main

/-- A sum over a union is at most the sum of the sums. -/
lemma sum_biUnion_le_sum_sum {κ ι : Type} (S : Finset κ) (T : κ → Finset ι) {f : ι → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ S.biUnion T, f y ≤ ∑ x ∈ S, ∑ y ∈ T x, f y := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [biUnion_insert, sum_insert hx]
    have h1 := sum_union_inter (s₁ := T x) (s₂ := S.biUnion T) (f := f)
    have h2 : 0 ≤ ∑ y ∈ T x ∩ S.biUnion T, f y := sum_nonneg fun y _ => hf y
    linarith

lemma sum_filter_mem_univ {κ : Type} [Fintype κ] (S : Finset κ) {f : κ → ℝ} :
    ∑ x, (if x ∈ S then f x else 0) = ∑ x ∈ S, f x := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-! ## The statement -/

set_option maxHeartbeats 1000000 in
/-- **The lemma on distant squares.** -/
theorem _root_.Combined.stepCandidates : StepCandidates := by
  intro a B C H t k _ _ _ hk3 _
  obtain ⟨D, hDd⟩ : ∃ D, D = 10 * H + 100 := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = 50 * H + 700 := ⟨_, rfl⟩
  obtain ⟨n₀, hnum⟩ := cand_num H k t D E C hDd hEd
  refine ⟨n₀, fun n hn M o P Lk ι _ inn out lev W l Typ hD hTyp hdisp => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hnum n hn
  have hk : 0 < k := by omega
  have hx : (50 : ℝ) ≤ n := by exact_mod_cast c1
  have hx0 : (0 : ℝ) < n := by linarith
  -- integer exponents
  have eχ : (n : ℝ) ^ (-(10 * (H : ℝ) + 100)) = ((n : ℝ) ^ D)⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast, hDd]; push_cast; rfl
  have em : (n : ℝ) ^ (-(5 * (10 * (H : ℝ) + 100) + 200)) = ((n : ℝ) ^ E)⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast, hEd]; push_cast; congr 2; ring
  have e16 : (n : ℝ) ^ (-16 : ℝ) = ((n : ℝ) ^ 16)⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast]; norm_num
  rw [eχ]
  rw [em] at hdisp
  rw [e16] at hTyp
  obtain ⟨χ, hχd⟩ : ∃ χ : ℝ, χ = ((n : ℝ) ^ D)⁻¹ := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀d⟩ : ∃ m₀ : ℝ, m₀ = ((n : ℝ) ^ E)⁻¹ := ⟨_, rfl⟩
  rw [← hχd] at c3 c5 ⊢
  rw [← hm₀d] at c4 c5 hdisp
  have hχ : 0 < χ := by rw [hχd]; exact inv_pos.2 (pow_pos hx0 _)
  have hm₀ : 0 < m₀ := by rw [hm₀d]; exact inv_pos.2 (pow_pos hx0 _)
  have hl : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hD.l_low
  -- candidates
  choose sA hsA using exists_candA hD
  choose sZ hsZ using exists_candZ hD
  let sq : ι × Fin 3 → SkelSquare ι := fun x => if x.2 = 1 then sZ x.1 else sA x.1
  have sq0 : ∀ u, sq (u, 0) = sA u := fun u => if_neg (show ¬ (0 : Fin 3) = 1 by decide)
  have sq1 : ∀ u, sq (u, 1) = sZ u := fun u => if_pos rfl
  have sq2 : ∀ u, sq (u, 2) = sA u := fun u => if_neg (show ¬ (2 : Fin 3) = 1 by decide)
  have mA : ∀ u, u ∈ (sA u).pieces := fun u => by
    have : (sA u).s₁ ∈ (sA u).pieces := src_mem (sA u) false
    rwa [(hsA u).2] at this
  have mZ : ∀ u, u ∈ (sZ u).pieces := fun u => by
    have : (sZ u).t₁ ∈ (sZ u).pieces := tgt_mem (sZ u) false
    rwa [(hsZ u).2] at this
  have hsq : ∀ x, IsCand Lk inn out lev (sq x) ∧ x.1 ∈ (sq x).pieces := by
    rintro ⟨u, i⟩
    by_cases h : i = 1
    · have : sq (u, i) = sZ u := if_pos h
      rw [this]; exact ⟨(hsZ u).1, mZ u⟩
    · have : sq (u, i) = sA u := if_neg h
      rw [this]; exact ⟨(hsA u).1, mA u⟩
  -- probabilities
  let p : ι × Fin 3 → ℝ := fun x =>
    if x.2 = 2 then (if GM o out lev Typ sA x.1 then (n : ℝ) ^ 2 * χ else 0) else χ
  have hχ2 : χ ≤ (n : ℝ) ^ 2 * χ := by nlinarith
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    show 0 ≤ if x.2 = 2 then _ else _
    split_ifs <;> positivity
  have hpm : ∀ x, p x ≤ (n : ℝ) ^ 2 * χ := fun x => by
    show (if x.2 = 2 then _ else _) ≤ _
    split_ifs <;> [exact le_rfl; positivity; exact hχ2]
  -- neighbours
  let N : ι × Fin 3 → ι × Fin 3 → Prop := fun x y => Near inn out (2 * H + 4) x.1 y.1
  have hball : ∀ x, (univ.filter fun y => N x y).card ≤ bb H n := by
    intro x
    have h1 : (univ.filter fun y : ι × Fin 3 => N x y) ⊆
        (univ.filter fun y : ι => Near inn out (2 * H + 4) x.1 y) ×ˢ (univ : Finset (Fin 3)) := fun y hy =>
      mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩, mem_univ _⟩
    refine (card_le_card h1).trans ?_
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left 3 (ball_card hD.pieces.inn_inj hD.pieces.out_inj _ _)
  -- tests
  have hdisp' : ∀ j i, t ≤ 2 * (j + i) → ∀ e e' x y,
      iterP (UU inn out W e) j (iterP (UU inn out W e') i (indS {y})) x ≤ m₀ := fun j i h e e' x y =>
    hdisp j i h _ (UU_mem e) _ (UU_mem e') x y
  have hb := tw_bounds hD hk hl hsq hm₀.le (c4 l hD.l_low) hdisp' (t := t)
  have hcard : (Fintype.card ((Bool × ι × Fin (t + 1)) ⊕ (ι × Fin (t + 1) × Fin (t + 1) × Bool × Bool) ⊕
      Bool) : ℝ) ≤ 2 * k * 2 ^ n * (6 * (t + 1) ^ 2 + 2) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      card_pieces hk hD]
    have h1 : (l : ℝ) ≤ 2 ^ n := by exact_mod_cast hD.l_high
    have h2 : (1 : ℝ) ≤ l := by
      have : 0 < l := by exact_mod_cast hl
      exact_mod_cast this
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : (1 : ℝ) ≤ t + 1 := by have := Nat.cast_nonneg (α := ℝ) t; linarith
    have h5 : (1 : ℝ) ≤ k * l := one_le_mul_of_one_le_of_one_le h3 h2
    push_cast
    calc _ = 2 * ((k : ℝ) * l) * (2 * (t + 1) + 4 * (t + 1) ^ 2) + 2 := by ring
      _ ≤ 2 * ((k : ℝ) * l) * (2 * (t + 1) ^ 2 + 4 * (t + 1) ^ 2) + 2 * (k * l) * 2 := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by linarith)
          nlinarith
      _ = 2 * k * l * (6 * (t + 1) ^ 2 + 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
  have : Nonempty ι := by
    have h1 : 0 < Fintype.card ι := by
      rw [card_pieces hk hD]
      have : 0 < l := by exact_mod_cast hl
      positivity
    exact Fintype.card_pos_iff.1 h1
  obtain ⟨S, hS1, hS2, hS3⟩ := marking (I := ι × Fin 3) (p := p) N (fun x y h => near_symm h)
    (fun x => near_refl _ _) hball hp0 hpm c3 (tw inn out W l t sq) (m := 4 * m₀) (s := (n : ℝ) ^ 4)
    (z := χ / 5) (by linarith) (by linarith) (fun θ => (hb θ).1) (fun θ => (hb θ).2.1)
    (fun θ => (hb θ).2.2.trans c6) (c5 _ hcard)
  -- the three lists
  let L : Fin 3 → Finset ι := fun i => univ.filter fun u => (u, i) ∈ S
  have memL : ∀ i u, u ∈ L i ↔ (u, i) ∈ S := fun i u => by simp [L]
  -- a square determines its index, up to distance
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ x' ∈ (sq x).pieces, ∀ y' ∈ (sq y).pieces,
      ¬ Near inn out H x' y' := by
    intro x hx y hy hxy x' hx' y' hy' hn'
    have h1 := near_trans (near_trans (cand_near hD (hsq x).1 (hsq x).2 hx') hn')
      (cand_near hD (hsq y).1 hy' (hsq y).2)
    exact hS1 x hx y hy hxy (near_mono (by omega) h1)
  have hne : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → sq x ≠ sq y := fun x hx y hy hxy e =>
    hsep x hx y hy hxy x.1 (hsq x).2 x.1 (e ▸ (hsq x).2) (near_refl _ _)
  have hidx : ∀ q, (∃ u, (u ∈ L 0 ∧ q = sA u) ∨ (u ∈ L 1 ∧ q = sZ u) ∨ (u ∈ L 2 ∧ q = sA u)) →
      ∃ x ∈ S, q = sq x := by
    rintro q ⟨u, ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩⟩
    · exact ⟨_, (memL 0 u).1 h, by rw [e, sq0]⟩
    · exact ⟨_, (memL 1 u).1 h, by rw [e, sq1]⟩
    · exact ⟨_, (memL 2 u).1 h, by rw [e, sq2]⟩
  -- sums over one list
  have hlist : ∀ (i : Fin 3) (f : ι → ℝ), ∑ x ∈ S, (if x.2 = i then f x.1 else 0) = ∑ u ∈ L i, f u := by
    intro i f
    have h1 : ∑ x ∈ S, (if x.2 = i then f x.1 else 0) = ∑ x : ι × Fin 3, if x.2 = i then
        (if (x.1, i) ∈ S then f x.1 else 0) else 0 := by
      rw [← sum_filter_mem_univ S]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x.2 = i
      · subst h; simp
      · simp [h]
    rw [h1, sum_fst (fun u => if (u, i) ∈ S then f u else 0), ← sum_filter]
  -- access to the first two lists
  have hacc : ∀ (e : Bool) (j : ℕ), t ≤ 2 * j → j ≤ t → ∀ v, χ / 2 ≤
      iterP (UU inn out W e) j (indS (L (if e then 0 else 1))) v ∧
      iterP (UU inn out W e) j (indS (L (if e then 0 else 1))) v ≤ 2 * χ := by
    intro e j h1 h2 v
    have h3 := hS3 (Sum.inl (e, v, ⟨j, by omega⟩))
    have hc2 : (if e then (0 : Fin 3) else 1) ≠ 2 := by cases e <;> decide
    have h4 : ∑ x ∈ S, tw inn out W l t sq (Sum.inl (e, v, ⟨j, by omega⟩)) x =
        iterP (UU inn out W e) j (indS (L (if e then 0 else 1))) v := by
      have h5 := two_sum (UU inn out W e) (UU inn out W e) (L (if e then 0 else 1)) j 0 v
      refine Eq.trans ?_ h5.symm
      rw [← hlist (if e then 0 else 1)
        (fun y => iterP (UU inn out W e) j (iterP (UU inn out W e) 0 (indS {y})) v)]
      refine sum_congr rfl fun x _ => ?_
      rw [tw_one]
      by_cases h6 : x.2 = (if e then 0 else 1)
      · rw [if_pos ⟨h1, h6⟩, if_pos h6]
      · rw [if_neg fun h => h6 h.2, if_neg h6]
    have h5 : ∑ x, tw inn out W l t sq (Sum.inl (e, v, ⟨j, by omega⟩)) x * p x = χ := by
      have h6 : ∀ x : ι × Fin 3, tw inn out W l t sq (Sum.inl (e, v, ⟨j, by omega⟩)) x * p x =
          if x.2 = (if e then 0 else 1) then
            iterP (UU inn out W e) j (iterP (UU inn out W e) 0 (indS {x.1})) v * χ else 0 := by
        intro x
        rw [tw_one]
        by_cases h6 : x.2 = (if e then 0 else 1)
        · have h7 : p x = χ := if_neg (by rw [h6]; exact hc2)
          rw [if_pos ⟨h1, h6⟩, if_pos h6, h7]
        · rw [if_neg fun h => h6 h.2, if_neg h6, zero_mul]
      rw [sum_congr rfl fun x _ => h6 x, sum_fst (fun y =>
        iterP (UU inn out W e) j (iterP (UU inn out W e) 0 (indS {y})) v * χ), ← sum_mul,
        two_total (UU_row hD e) (UU_row hD e), one_mul]
    rw [h4, h5] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  refine ⟨L 0, L 1, L 2, sA, sZ, sA, ?_, ?_, ?_, fun j h1 h2 => ⟨fun v => ?_, fun i hi U hU U' hU' v => ?_⟩⟩
  · refine
      { candA := fun u _ => hsA u, candZ := fun v _ => hsZ v
        candM := fun u hu => ?_, far := fun q q' hq hq' hqq => ?_
        injA := fun u hu v hv => ?_, injM := fun u hu => ⟨fun v hv => ?_, fun v hv => ?_⟩ }
    · have h1 := hS2 _ ((memL 2 u).1 hu)
      have h2 : GM o out lev Typ sA u := by
        by_contra h3
        have h4 : p (u, (2 : Fin 3)) = (if GM o out lev Typ sA u then (n : ℝ) ^ 2 * χ else (0 : ℝ)) :=
          if_pos rfl
        exact h1 (h4.trans (if_neg h3))
      exact ⟨(hsA u).1, (hsA u).2, h2.1, h2.2.2⟩
    · obtain ⟨x, hx, rfl⟩ := hidx q hq
      obtain ⟨y, hy, rfl⟩ := hidx q' hq'
      exact hsep x hx y hy fun e => hqq (congrArg sq e)
    · rw [← sq0 u, ← sq1 v]
      exact hne _ ((memL 0 u).1 hu) _ ((memL 1 v).1 hv) (by simp [Prod.ext_iff])
    · rw [← sq2 u, ← sq0 v]
      exact hne _ ((memL 2 u).1 hu) _ ((memL 0 v).1 hv) (by simp [Prod.ext_iff])
    · rw [← sq2 u, ← sq1 v]
      exact hne _ ((memL 2 u).1 hu) _ ((memL 1 v).1 hv) (by simp [Prod.ext_iff])
  · -- number of squares of the first two lists
    have h3 := (hS3 (Sum.inr (Sum.inr false))).2
    have h4 : ∑ x ∈ S, tw inn out W l t sq (Sum.inr (Sum.inr false)) x = ((L 0).card + (L 1).card) * (1 / l) := by
      have h5 : ∀ x : ι × Fin 3, tw inn out W l t sq (Sum.inr (Sum.inr false)) x =
          (if x.2 = 0 then 1 / (l : ℝ) else 0) + if x.2 = 1 then 1 / (l : ℝ) else 0 := by
        rintro ⟨u, i⟩
        rw [tw_three]
        fin_cases i <;> simp
      rw [sum_congr rfl fun x _ => h5 x, sum_add_distrib, hlist 0 (fun _ => 1 / (l : ℝ)),
        hlist 1 (fun _ => 1 / (l : ℝ)), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    have h5 : ∑ x, tw inn out W l t sq (Sum.inr (Sum.inr false)) x * p x = 4 * k * χ := by
      have h6 : ∀ x : ι × Fin 3, tw inn out W l t sq (Sum.inr (Sum.inr false)) x * p x =
          (if x.2 = 0 then 1 / (l : ℝ) * χ else 0) + if x.2 = 1 then 1 / (l : ℝ) * χ else 0 := by
        rintro ⟨u, i⟩
        rw [tw_three]
        fin_cases i <;> simp [p]
      rw [sum_congr rfl fun x _ => h6 x, sum_add_distrib, sum_fst (fun _ => 1 / (l : ℝ) * χ) 0,
        sum_fst (fun _ => 1 / (l : ℝ) * χ) 1, sum_const, card_univ, card_pieces hk hD, nsmul_eq_mul]
      push_cast; field_simp; ring
    rw [h4, h5, mul_one_div, div_le_iff₀ hl] at h3
    have h6 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    refine h3.trans ?_
    have h7 : χ / 5 ≤ 4 * k * χ := by nlinarith
    calc (4 * k * χ + χ / 5) * (l : ℝ) ≤ (4 * k * χ + 4 * k * χ) * l :=
          mul_le_mul_of_nonneg_right (by linarith) hl.le
      _ = 8 * k * l * χ := by ring
  · -- number of main squares
    have h3 := (hS3 (Sum.inr (Sum.inr true))).1
    have h4 : ∑ x ∈ S, tw inn out W l t sq (Sum.inr (Sum.inr true)) x = (L 2).card * (1 / l) := by
      have h5 : ∀ x : ι × Fin 3, tw inn out W l t sq (Sum.inr (Sum.inr true)) x =
          if x.2 = 2 then 1 / (l : ℝ) else 0 := by
        intro x; rw [tw_three]; simp
      rw [sum_congr rfl fun x _ => h5 x, hlist 2 (fun _ => 1 / (l : ℝ)), sum_const, nsmul_eq_mul]
    have h5 : ∑ x, tw inn out W l t sq (Sum.inr (Sum.inr true)) x * p x =
        (univ.filter fun u => GM o out lev Typ sA u).card * (1 / l * ((n : ℝ) ^ 2 * χ)) := by
      have h6 : ∀ x : ι × Fin 3, tw inn out W l t sq (Sum.inr (Sum.inr true)) x * p x =
          if x.2 = 2 then (if GM o out lev Typ sA x.1 then 1 / (l : ℝ) * ((n : ℝ) ^ 2 * χ) else 0) else 0 := by
        intro x
        rw [tw_three]
        by_cases h7 : x.2 = 2
        · have h8 : p x = if GM o out lev Typ sA x.1 then (n : ℝ) ^ 2 * χ else 0 := if_pos h7
          rw [if_pos h7, h8, if_pos (by simp [h7])]
          split_ifs <;> simp
        · rw [if_neg h7, if_neg (by simp [h7]), zero_mul]
      rw [sum_congr rfl fun x _ => h6 x,
        sum_fst (fun u => if GM o out lev Typ sA u then 1 / (l : ℝ) * ((n : ℝ) ^ 2 * χ) else 0) 2,
        ← sum_filter, sum_const, nsmul_eq_mul]
    have h6 := half_main hD hsA hTyp c7
    rw [h4, h5] at h3
    have h7 : (1 : ℝ) / 2 * ((n : ℝ) ^ 2 * χ) ≤
        (univ.filter fun u => GM o out lev Typ sA u).card * (1 / l * ((n : ℝ) ^ 2 * χ)) := by
      have h8 : (1 : ℝ) / 2 ≤ (univ.filter fun u => GM o out lev Typ sA u).card * (1 / l) := by
        rw [mul_one_div, le_div_iff₀ hl]; linarith
      have h9 : 0 ≤ (n : ℝ) ^ 2 * χ := by positivity
      exact (mul_le_mul_of_nonneg_right h8 h9).trans (le_of_eq (mul_assoc _ _ _))
    have h8 : (n : ℝ) ^ 2 * χ / 4 ≤ (L 2).card * (1 / l) := by
      have h9 : 50 * χ ≤ (n : ℝ) ^ 2 * χ := mul_le_mul_of_nonneg_right (by nlinarith) hχ.le
      linarith
    rw [mul_one_div, le_div_iff₀ hl] at h8
    calc (l : ℝ) * (n : ℝ) ^ 2 * χ / 4 = (n : ℝ) ^ 2 * χ / 4 * l := by ring
      _ ≤ _ := h8
  · -- the initial access
    have h3 := hacc true j h1 h2 v
    have h4 := hacc false j h1 h2 v
    exact ⟨h3.1, h3.2, h4.1, h4.2⟩
  · -- the mass near the target
    obtain ⟨e, rfl⟩ := mem_UU hU
    obtain ⟨e', rfl⟩ := mem_UU hU'
    have h3 := (hS3 (Sum.inr (Sum.inl (v, ⟨j, by omega⟩, ⟨i, by omega⟩, e, e')))).2
    have h4 : iterP (UU inn out W e) j (iterP (UU inn out W e') i
        (indS (Retained.all (L 0) (L 1) (L 2) sA sZ sA))) v ≤
          ∑ x ∈ S, tw inn out W l t sq (Sum.inr (Sum.inl (v, ⟨j, by omega⟩, ⟨i, by omega⟩, e, e'))) x := by
      have h5 : Retained.all (L 0) (L 1) (L 2) sA sZ sA ⊆ S.biUnion fun x => (sq x).pieces := by
        intro y hy
        unfold Retained.all at hy
        simp only [mem_union, mem_biUnion] at hy
        rw [mem_biUnion]
        rcases hy with (⟨u, hu, hy⟩ | ⟨u, hu, hy⟩) | ⟨u, hu, hy⟩
        · exact ⟨_, (memL 0 u).1 hu, by rw [sq0]; exact hy⟩
        · exact ⟨_, (memL 1 u).1 hu, by rw [sq1]; exact hy⟩
        · exact ⟨_, (memL 2 u).1 hu, by rw [sq2]; exact hy⟩
      have hK0 : ∀ y, 0 ≤ iterP (UU inn out W e) j (iterP (UU inn out W e') i (indS {y})) v :=
        fun y => it_nonneg (UU_nonneg hD e) (it_nonneg (UU_nonneg hD e') (indS_nonneg _) i) j v
      rw [two_sum]
      refine (sum_le_sum_of_subset_of_nonneg h5 fun y _ _ => hK0 y).trans ?_
      refine (sum_biUnion_le_sum_sum S (fun x => (sq x).pieces) hK0).trans (le_of_eq ?_)
      refine sum_congr rfl fun x _ => ?_
      rw [tw_two]
      exact (if_pos h1).symm
    refine h4.trans (h3.trans ?_)
    have h5 : ∑ x, tw inn out W l t sq (Sum.inr (Sum.inl (v, ⟨j, by omega⟩, ⟨i, by omega⟩, e, e'))) x * p x ≤
        (n : ℝ) ^ 4 * ((n : ℝ) ^ 2 * χ) := by
      calc _ ≤ ∑ x, tw inn out W l t sq (Sum.inr (Sum.inl (v, ⟨j, by omega⟩, ⟨i, by omega⟩, e, e'))) x *
            ((n : ℝ) ^ 2 * χ) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpm x) ((hb _).1 x)
        _ = (∑ x, tw inn out W l t sq (Sum.inr (Sum.inl (v, ⟨j, by omega⟩, ⟨i, by omega⟩, e, e'))) x) *
            ((n : ℝ) ^ 2 * χ) := (sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right ((hb _).2.2.trans c6) (by positivity)
    have h6 : (n : ℝ) ^ 4 * ((n : ℝ) ^ 2 * χ) = (n : ℝ) ^ 6 * χ := by ring
    have h7 : (n : ℝ) ^ 8 * χ = (n : ℝ) ^ 2 * ((n : ℝ) ^ 6 * χ) := by ring
    have h8 : 1 * χ ≤ (n : ℝ) ^ 6 * χ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith)) hχ.le
    have h9 : 2 * ((n : ℝ) ^ 6 * χ) ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 6 * χ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    rw [h6] at h5
    rw [h7]; linarith

end Combined.Skel
