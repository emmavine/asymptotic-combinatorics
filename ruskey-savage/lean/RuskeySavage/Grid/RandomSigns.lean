module

public import RuskeySavage.Grid.PathDecomposition
public import RuskeySavage.Tools.Choice.Main

@[expose] public section

/-!
# The grid theorem: random signs on the paths

`x` has values in `h ℕ` on a forest. The edges with an odd multiple form a union of edge-disjoint paths;
one fair coin per path decides the sign of the alternating change `± h`. The new values are multiples
of `2h` (`newX_grid`), a degree changes by `± h` at the ends of the paths only (`wdeg_newX`), and degree
caps that are multiples of `2h` are respected in every state (`newX_cap`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Sign `± 1` given by the coin `i`. -/
noncomputable def coinSgn {I : Type} [Fintype I] [DecidableEq I] (i : I) (ω : (coins I).Outcome) : ℝ :=
  coinEl false i ω - 1

section Coin

variable {I : Type} [Fintype I] [DecidableEq I]

lemma coinSgn_eq (i : I) (ω : (coins I).Outcome) : coinSgn i ω = 1 ∨ coinSgn i ω = -1 := by
  unfold coinSgn coinEl; split_ifs <;> norm_num

lemma coinSgn_sq (i : I) (ω : (coins I).Outcome) : coinSgn i ω * coinSgn i ω = 1 := by
  rcases coinSgn_eq i ω with h | h <;> rw [h] <;> norm_num

lemma expect_coinSgn (i : I) : (coins I).expect (coinSgn i) = 0 := by
  unfold coinSgn
  rw [expect_sub, expect_coinEl, (coins I).expect_const, sub_self]

lemma coinSgn_dep {i : I} {ω η : (coins I).Outcome} (h : ω i = η i) :
    coinSgn i ω = coinSgn i η := by unfold coinSgn coinEl coinVal; rw [h]

/-- Every constant sign is the value of a state. -/
lemma exists_coinSgn (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ ω : (coins I).Outcome, ∀ i, coinSgn i ω = s := by
  rcases hs with rfl | rfl
  · exact ⟨fun _ => (true : Bool), fun i => by
      unfold coinSgn coinEl
      rw [if_neg (show ¬ coinVal (fun _ => (true : Bool)) i = false from by simp [coinVal])]
      norm_num⟩
  · exact ⟨fun _ => (false : Bool), fun i => by
      unfold coinSgn coinEl
      rw [if_pos (show coinVal (fun _ => (false : Bool)) i = false from rfl)]
      norm_num⟩

end Coin

/-! ## Odd edges and new values -/

open Classical in
/-- Edges on which `x / h` is odd. -/
noncomputable def oddEdges (x : Sym2 α → ℝ) (h : ℝ) : Finset (Sym2 α) :=
  univ.filter fun e => ∃ k : ℕ, Odd k ∧ x e = k * h

section New

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι → α} {A : ι → Sym2 α → ℝ} {τ : ι → ℝ}
  {x : Sym2 α → ℝ} {h : ℝ}

/-- New values: `x + h ∑_i ε_i A_i`. The variables are indexed by `ι ⊕ α`: the paths, and one dummy
variable per vertex. -/
noncomputable def newX (x : Sym2 α → ℝ) (h : ℝ) (A : ι → Sym2 α → ℝ) (ω : (coins (ι ⊕ α)).Outcome)
    (e : Sym2 α) : ℝ := x e + h * ∑ i, coinSgn (Sum.inl i : ι ⊕ α) ω * A i e

/-- Sum of the signed functions on one edge: `± 1` on the odd edges, `0` elsewhere. -/
lemma signed_sum_val {O : Finset (Sym2 α)} (hF : PathFamily O ι a b A τ) (s : ι → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (e : Sym2 α) :
    (e ∈ O → ∑ i, s i * A i e = 1 ∨ ∑ i, s i * A i e = -1) ∧ (e ∉ O → ∑ i, s i * A i e = 0) := by
  have hc := hF.cover e
  have habs : ∀ i, |A i e| = 0 ∨ |A i e| = 1 := fun i => by
    rcases hF.val i e with h | h | h <;> rw [h] <;> norm_num
  constructor
  · intro he
    rw [if_pos he] at hc
    obtain ⟨i, hi⟩ : ∃ i, |A i e| = 1 := by
      by_contra hcon
      push Not at hcon
      rw [sum_eq_zero fun i _ => (habs i).resolve_right (hcon i)] at hc
      norm_num at hc
    have hz : ∀ j, j ≠ i → A j e = 0 := fun j hj => by
      by_contra hne
      have h1 : |A j e| = 1 := (habs j).resolve_left (by simpa using hne)
      have h2 : |A i e| + |A j e| ≤ ∑ k, |A k e| := by
        rw [← sum_pair (f := fun k => |A k e|) (Ne.symm hj)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
      rw [hc, hi, h1] at h2; norm_num at h2
    rw [sum_eq_single i (fun j _ hj => by rw [hz j hj, mul_zero]) fun h => absurd (mem_univ i) h]
    rcases hF.val i e with h | h | h
    · rw [h] at hi; norm_num at hi
    · rw [h, mul_one]; exact hs i
    · rw [h]; rcases hs i with h' | h' <;> rw [h'] <;> norm_num
  · intro he
    rw [if_neg he] at hc
    refine sum_eq_zero fun i _ => ?_
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 hc i (mem_univ i)
    rw [abs_eq_zero.1 h1, mul_zero]

variable (hF : PathFamily (oddEdges x h) ι a b A τ) (hh : 0 < h) (hgrid : ∀ e, ∃ k : ℕ, x e = k * h)

include hF hh hgrid

/-- The new values are nonnegative multiples of `2h`. -/
lemma newX_grid (ω : (coins (ι ⊕ α)).Outcome) (e : Sym2 α) :
    ∃ k : ℕ, newX x h A ω e = k * (2 * h) := by
  classical
  obtain ⟨k, hk⟩ := hgrid e
  have hv := signed_sum_val hF (fun i => coinSgn (Sum.inl i : ι ⊕ α) ω) (fun i => coinSgn_eq _ ω) e
  unfold newX
  by_cases he : e ∈ oddEdges x h
  · obtain ⟨k', hodd, hk'⟩ := (mem_filter.1 he).2
    obtain ⟨m, rfl⟩ := hodd
    rcases hv.1 he with h1 | h1
    · exact ⟨m + 1, by rw [h1, hk']; push_cast; ring⟩
    · exact ⟨m, by rw [h1, hk']; push_cast; ring⟩
  · have heven : Even k := by
      by_contra hne
      exact he (mem_filter.2 ⟨mem_univ _, k, Nat.not_even_iff_odd.1 hne, hk⟩)
    obtain ⟨m, rfl⟩ := heven
    exact ⟨m, by rw [hv.2 he, hk]; push_cast; ring⟩

/-- The support does not grow. -/
lemma newX_supp (ω : (coins (ι ⊕ α)).Outcome) {e : Sym2 α} (he : x e = 0) : newX x h A ω e = 0 := by
  classical
  have h1 : e ∉ oddEdges x h := fun h2 => by
    obtain ⟨k, hodd, hk⟩ := (mem_filter.1 h2).2
    rw [he] at hk
    rcases mul_eq_zero.1 hk.symm with h3 | h3
    · have : k = 0 := by exact_mod_cast h3
      rw [this] at hodd; simp at hodd
    · exact hh.ne' h3
  unfold newX
  rw [(signed_sum_val hF (fun i => coinSgn (Sum.inl i : ι ⊕ α) ω) (fun i => coinSgn_eq _ ω) e).2 h1,
    he]; ring

omit hF hh hgrid in
/-- Total direction of the paths ending at `v`, for given signs. -/
lemma wdeg_newX (ω : (coins (ι ⊕ α)).Outcome) (v : α) :
    wdeg (newX x h A ω) v =
      wdeg x v + h * ∑ i, coinSgn (Sum.inl i : ι ⊕ α) ω * wdeg (A i) v := by
  unfold wdeg newX
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  simp only [mul_sum]

/-- Degree caps that are multiples of `2h` are respected in every state. -/
lemma newX_cap {cap : α → ℝ} (hcap : ∀ v, wdeg x v ≤ cap v) (hcg : ∀ v, ∃ k : ℕ, cap v = k * (2 * h))
    (hch : ∀ (ω : (coins (ι ⊕ α)).Outcome) v,
      |∑ i, coinSgn (Sum.inl i : ι ⊕ α) ω * wdeg (A i) v| ≤ 1)
    (ω : (coins (ι ⊕ α)).Outcome) (v : α) : wdeg (newX x h A ω) v ≤ cap v := by
  choose k hk using newX_grid hF hh hgrid ω
  obtain ⟨m, hm⟩ := hcg v
  have h1 : wdeg (newX x h A ω) v = ((∑ u, k s(v, u) : ℕ) : ℝ) * (2 * h) := by
    unfold wdeg; push_cast; rw [sum_mul]; exact sum_congr rfl fun u _ => hk _
  have h2 : wdeg (newX x h A ω) v ≤ cap v + h := by
    rw [wdeg_newX]
    have := (abs_le.1 (hch ω v)).2
    nlinarith [hcap v]
  rw [h1, hm] at h2 ⊢
  have h3 : ((∑ u, k s(v, u) : ℕ) : ℝ) < m + 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (show 0 ≤ 2 * h by linarith)
    linarith
  have h4 : (∑ u, k s(v, u)) ≤ m := by
    have : (∑ u, k s(v, u)) < m + 1 := by exact_mod_cast h3
    omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (by linarith)

end New

/-! ## The variable and the direction of a vertex -/

section Ends

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι → α} {A : ι → Sym2 α → ℝ} {τ : ι → ℝ}
  {O : Finset (Sym2 α)}

open Classical in
/-- Main variable of `v`: its path if `v` is an end, a dummy variable otherwise. -/
noncomputable def endIx (a b : ι → α) (v : α) : ι ⊕ α :=
  if h : ∃ i, v = a i ∨ v = b i then Sum.inl h.choose else Sum.inr v

open Classical in
/-- Direction `κ_v` of the change of degree at `v`: `1` at `a i`, `τ i` at `b i`, `0` elsewhere. -/
noncomputable def endDir (A : ι → Sym2 α → ℝ) (v : α) : ℝ := ∑ i, wdeg (A i) v

variable (hF : PathFamily O ι a b A τ)

include hF

lemma end_unique {i j : ι} {v : α} (hi : v = a i ∨ v = b i) (hj : v = a j ∨ v = b j) : i = j := by
  rcases hi with h | h <;> rcases hj with h' | h'
  · exact hF.aa i j (h.symm.trans h')
  · exact absurd (h.symm.trans h') (hF.ab' i j)
  · exact absurd (h'.symm.trans h) (hF.ab' j i)
  · exact hF.bb i j (h.symm.trans h')

lemma endIx_eq {i : ι} {v : α} (hi : v = a i ∨ v = b i) : endIx a b v = Sum.inl i := by
  classical
  have h : ∃ i, v = a i ∨ v = b i := ⟨i, hi⟩
  unfold endIx
  rw [dif_pos h]
  exact congrArg _ (end_unique hF h.choose_spec hi)

lemma wdeg_A_of_not {i : ι} {v : α} (hi : ¬ (v = a i ∨ v = b i)) : wdeg (A i) v = 0 := by
  rw [not_or] at hi
  rw [hF.deg_eq, if_neg hi.1, if_neg hi.2]; ring

lemma wdeg_A_a (i : ι) : wdeg (A i) (a i) = 1 := by
  rw [hF.deg_eq, if_pos rfl, if_neg (hF.ab i)]; ring

lemma wdeg_A_b (i : ι) : wdeg (A i) (b i) = τ i := by
  rw [hF.deg_eq, if_neg (Ne.symm (hF.ab i)), if_pos rfl]; ring

lemma endDir_eq {i : ι} {v : α} (hi : v = a i ∨ v = b i) : endDir A v = wdeg (A i) v := by
  unfold endDir
  exact sum_eq_single i (fun j _ hj => wdeg_A_of_not hF fun h => hj (end_unique hF h hi))
    fun h => absurd (mem_univ i) h

lemma endDir_val (v : α) : endDir A v = 0 ∨ endDir A v = 1 ∨ endDir A v = -1 := by
  by_cases h : ∃ i, v = a i ∨ v = b i
  · obtain ⟨i, hi⟩ := h
    rw [endDir_eq hF hi]
    rcases hi with rfl | rfl
    · right; left; exact wdeg_A_a hF i
    · right; rw [wdeg_A_b hF i]; exact hF.sign i
  · left
    push Not at h
    exact sum_eq_zero fun i _ => wdeg_A_of_not hF fun hc => hc.elim (h i).1 (h i).2

/-- The random part of the degree of `v` reads the variable of `v` only. -/
lemma signed_deg (ω : (coins (ι ⊕ α)).Outcome) (v : α) :
    ∑ i, coinSgn (Sum.inl i : ι ⊕ α) ω * wdeg (A i) v = coinSgn (endIx a b v) ω * endDir A v := by
  by_cases h : ∃ i, v = a i ∨ v = b i
  · obtain ⟨i, hi⟩ := h
    rw [endDir_eq hF hi, endIx_eq hF hi]
    exact sum_eq_single i (fun j _ hj => by
      rw [wdeg_A_of_not hF fun h => hj (end_unique hF h hi), mul_zero])
      fun h => absurd (mem_univ i) h
  · push Not at h
    have h1 : ∀ i, wdeg (A i) v = 0 := fun i =>
      wdeg_A_of_not hF fun hc => hc.elim (h i).1 (h i).2
    have h2 : endDir A v = 0 := sum_eq_zero fun i _ => h1 i
    rw [h2, mul_zero]
    exact sum_eq_zero fun i _ => by rw [h1, mul_zero]

lemma abs_signed_deg_le (ω : (coins (ι ⊕ α)).Outcome) (v : α) :
    |∑ i, coinSgn (Sum.inl i : ι ⊕ α) ω * wdeg (A i) v| ≤ 1 := by
  rw [signed_deg hF]
  rcases coinSgn_eq (endIx a b v) ω with h | h <;> rcases endDir_val hF v with h' | h' | h' <;>
    rw [h, h'] <;> norm_num

/-- A variable is the main variable of at most two vertices. -/
lemma card_endIx_le (i : ι ⊕ α) : (univ.filter fun v => endIx a b v = i).card ≤ 2 := by
  classical
  rcases i with i | u
  · refine (card_le_card (t := {a i, b i}) fun v hv => ?_).trans card_le_two
    have h1 := (mem_filter.1 hv).2
    by_cases h : ∃ j, v = a j ∨ v = b j
    · obtain ⟨j, hj⟩ := h
      rw [endIx_eq hF hj] at h1
      obtain rfl := Sum.inl_injective h1
      simpa using hj
    · unfold endIx at h1; rw [dif_neg h] at h1; simp at h1
  · refine (card_le_card (t := {u}) fun v hv => ?_).trans (by simp)
    have h1 := (mem_filter.1 hv).2
    unfold endIx at h1
    split_ifs at h1
    exact mem_singleton.2 (Sum.inr_injective h1)

/-- Two distinct vertices with the same variable are the two ends of a path. -/
lemma same_ix {u v : α} (huv : u ≠ v) (h : endIx a b u = endIx a b v) :
    ∃ i, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i) := by
  by_cases hu : ∃ i, u = a i ∨ u = b i
  · obtain ⟨i, hi⟩ := hu
    by_cases hv : ∃ j, v = a j ∨ v = b j
    · obtain ⟨j, hj⟩ := hv
      rw [endIx_eq hF hi, endIx_eq hF hj] at h
      obtain rfl := Sum.inl_injective h
      refine ⟨i, ?_⟩
      rcases hi with h1 | h1 <;> rcases hj with h2 | h2
      · exact absurd (h1.trans h2.symm) huv
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) huv
    · rw [endIx_eq hF hi] at h
      unfold endIx at h; rw [dif_neg hv] at h; simp at h
  · unfold endIx at h
    rw [dif_neg hu] at h
    split_ifs at h
    exact absurd (Sum.inr_injective h) huv

/-- Ends of a path with opposite signs change in the same direction. `σ` changes sign along the edges
of `O`. -/
lemma endDir_mul {σ : α → ℝ} (hσ1 : ∀ v, σ v = 1 ∨ σ v = -1)
    (hσ : ∀ u v, s(u, v) ∈ O → σ u = -σ v) {u v : α} (huv : σ u = -σ v)
    (h : endIx a b u = endIx a b v) : 0 ≤ endDir A u * endDir A v := by
  have hne : u ≠ v := fun h' => by
    rw [h'] at huv
    rcases hσ1 v with h1 | h1 <;> rw [h1] at huv <;> norm_num at huv
  obtain ⟨i, hi⟩ := same_ix hF hne h
  -- the signed degrees of `A i` add up to zero, hence `τ i = 1`
  have hoff : ∀ e ∉ O, A i e = 0 := fun e he => by
    have h1 := hF.cover e
    rw [if_neg he] at h1
    exact abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h1 i (mem_univ i))
  have hbal : ∑ x, σ x * wdeg (A i) x = 0 := by
    have := sum_signed_inner hoff hσ univ
    exact this
  have h2 : σ (a i) + τ i * σ (b i) = 0 := by
    rw [← hbal]
    simp only [hF.deg_eq, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ _), sum_ite_eq', if_pos (mem_univ _)]; ring
  have hσab : σ (a i) = -σ (b i) := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · linarith
  have hτ : τ i = 1 := by
    rcases hσ1 (b i) with h3 | h3 <;> rw [hσab, h3] at h2 <;> linarith
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [endDir_eq hF (Or.inl rfl), endDir_eq hF (Or.inr rfl), wdeg_A_a hF, wdeg_A_b hF, hτ]; norm_num
  · rw [endDir_eq hF (Or.inl rfl), endDir_eq hF (Or.inr rfl), wdeg_A_a hF, wdeg_A_b hF, hτ]; norm_num

end Ends

end Combined.Proofs
