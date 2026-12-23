module

public import RuskeySavage.Merging.Connections.Draw

@[expose] public section

/-!
# The lemma on disjoint connections: the walk near the retained squares

`Sqs`: the squares are far from each other and `S` is the set of their pieces. `small_of`: the smallness
hypotheses of `draw` follow from the dispersion after `J₂` steps and from the maximum of the weights.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Paths

open Finset SimpleGraph RuskeySavage Combined Combined.Skel Combined.Mix
open Classical

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ}

/-- A family of squares far from each other; `S` is the set of their pieces. -/
structure Sqs (inn out : ι → Place n) (H : ℕ) (Fam : SkelSquare ι → Prop) (S : Finset ι) : Prop where
  mem : ∀ x, x ∈ S ↔ ∃ q, Fam q ∧ x ∈ q.pieces
  far : ∀ q q', Fam q → Fam q' → q ≠ q' → ∀ x ∈ q.pieces, ∀ y ∈ q'.pieces, ¬ Near inn out H x y

lemma pieces_card (q : SkelSquare ι) : q.pieces.card ≤ 4 := by
  unfold SkelSquare.pieces
  exact card_le_four

/-- At most four pieces of `S` are close to a given piece. -/
lemma Sqs.card_near {H : ℕ} {Fam : SkelSquare ι → Prop} {S : Finset ι} (hq : Sqs inn out H Fam S) {r : ℕ}
    (hr : 2 * r ≤ H) (x : ι) : (S.filter fun y => Near inn out r x y).card ≤ 4 := by
  by_cases h : (S.filter fun y => Near inn out r x y).Nonempty
  · obtain ⟨y₀, h0⟩ := h
    obtain ⟨h1, h2⟩ := mem_filter.1 h0
    obtain ⟨q, hq1, hq2⟩ := (hq.mem y₀).1 h1
    refine (card_le_card fun y hy => ?_).trans (pieces_card q)
    obtain ⟨h3, h4⟩ := mem_filter.1 hy
    obtain ⟨q', hq3, hq4⟩ := (hq.mem y).1 h3
    by_cases hne : q = q'
    · rw [hne]; exact hq4
    · exact absurd (near_mono (by omega) (near_trans (near_symm h2) h4)) (hq.far q q' hq1 hq3 hne y₀ hq2 y hq4)
  · rw [not_nonempty_iff_eq_empty.1 h]; simp

section Level

variable (hD : LevelData a B C k M o P Lk inn out lev W l)
include hD

lemma dir_nonneg (e : Bool) (x y : ι) : 0 ≤ dir (passM inn out W) e x y := by
  cases e
  · exact hD.nonneg _
  · exact hD.nonneg _

lemma dir_row (e : Bool) (x : ι) : ∑ y, dir (passM inn out W) e x y = 1 := by
  cases e
  · exact pass_col hD x
  · exact pass_row hD x

lemma dir_max (e : Bool) (x y : ι) : dir (passM inn out W) e x y ≤ (n : ℝ) ^ (-a) := by
  cases e
  · exact hD.max_le _
  · exact hD.max_le _

lemma dir_near (e : Bool) {x y : ι} (h : dir (passM inn out W) e x y ≠ 0) : Near inn out 1 x y := by
  cases e
  · exact near_symm (near_link hD (pass_ne hD h).1)
  · exact near_link hD (pass_ne hD h).1

omit hD in
lemma dir_mem (e : Bool) : dir (passM inn out W) e ∈ [passM inn out W, fun x y => passM inn out W y x] := by
  cases e <;> simp [dir]

omit hD in
lemma mem_dir {U : ι → ι → ℝ} (h : U ∈ [passM inn out W, fun x y => passM inn out W y x]) :
    ∃ e, U = dir (passM inn out W) e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- A nonzero iterate comes from a piece at distance at most the number of steps. -/
lemma dir_ne (e : Bool) {f : ι → ℝ} (s : ℕ) (x : ι) (h : iterP (dir (passM inn out W) e) s f x ≠ 0) :
    ∃ z, f z ≠ 0 ∧ Near inn out s x z :=
  it_ne (E := fun s x z => Near inn out s x z) (fun x => near_refl _ _) (fun s x y z hU h => by
    have := near_trans (dir_near hD e hU) h
    rwa [Nat.add_comm] at this) s x h

lemma two_ne (e e' : Bool) (τ τ' : ℕ) (x y : ι)
    (h : iterP (dir (passM inn out W) e) τ (iterP (dir (passM inn out W) e') τ' (indS {y})) x ≠ 0) :
    Near inn out (τ + τ') x y := by
  obtain ⟨z, hz, h1⟩ := dir_ne hD e τ x h
  obtain ⟨y', hy', h2⟩ := dir_ne hD e' τ' z hz
  have h3 := indS_ne hy'
  rw [mem_singleton] at h3
  rw [← h3]; exact near_trans h1 h2

/-- Mass of a set `R`, when few of its elements are reachable. -/
lemma mass_le (e e' : Bool) (τ τ' : ℕ) (x : ι) (R : Finset ι) {c : ℝ} (hc : 0 ≤ c) {m : ℕ}
    (h1 : ∀ y, iterP (dir (passM inn out W) e) τ (iterP (dir (passM inn out W) e') τ' (indS {y})) x ≤ c)
    (h2 : (R.filter fun y => Near inn out (τ + τ') x y).card ≤ m) :
    iterP (dir (passM inn out W) e) τ (iterP (dir (passM inn out W) e') τ' (indS R)) x ≤ m * c := by
  rw [two_sum]
  have h3 : ∑ y ∈ R, iterP (dir (passM inn out W) e) τ (iterP (dir (passM inn out W) e') τ' (indS {y})) x =
      ∑ y ∈ R.filter (fun y => Near inn out (τ + τ') x y),
        iterP (dir (passM inn out W) e) τ (iterP (dir (passM inn out W) e') τ' (indS {y})) x := by
    symm
    refine sum_subset (filter_subset _ _) fun y hy hy' => ?_
    by_contra h0
    exact hy' (mem_filter.2 ⟨hy, two_ne hD e e' τ τ' x y h0⟩)
  rw [h3]
  refine (sum_le_sum fun y _ => h1 y).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hc

/-- After at least one step every entry is at most the maximum of the weights. -/
lemma entry_one (e e' : Bool) (τ τ' : ℕ) (h : 1 ≤ τ + τ') (x y : ι) :
    iterP (dir (passM inn out W) e) τ (iterP (dir (passM inn out W) e') τ' (indS {y})) x ≤ (n : ℝ) ^ (-a) := by
  have hn : 0 ≤ (n : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  -- at least one step of the same matrix
  have key : ∀ (e : Bool) (s : ℕ), 1 ≤ s → ∀ x, iterP (dir (passM inn out W) e) s (indS {y}) x ≤ (n : ℝ) ^ (-a) := by
    intro e s hs x
    obtain ⟨s, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    rw [it_add]
    refine it_le (dir_nonneg hD e) (fun x => (dir_row hD e x).le) hn (fun v => ?_) s x
    show ∑ u, dir (passM inn out W) e v u * indS {y} u ≤ _
    unfold indS
    simp only [mem_singleton, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' univ y, if_pos (mem_univ y)]
    exact dir_max hD e v y
  by_cases h' : 1 ≤ τ'
  · exact it_le (dir_nonneg hD e) (fun x => (dir_row hD e x).le) hn (key e' τ' h') τ x
  · obtain rfl : τ' = 0 := by omega
    exact key e τ (by omega) x

variable {H H₀ J₁ J₂ : ℕ} {Fam : SkelSquare ι → Prop} {S : Finset ι} {q₀ : ℝ}

/-- **Smallness.** `BS` is the neighbourhood of radius `J₁` of `S`; `N` is "at distance at most `2 H₀`". -/
theorem small_of (hq : Sqs inn out H Fam S) (hH : 2 * (J₁ + J₂) ≤ H) (hHJ : H₀ ≤ J₁)
    (hsp : SpreadAfter n (passM inn out W) J₂ q₀) :
    Small (passM inn out W) S (univ.filter fun z => ∃ s ∈ S, Near inn out J₁ z s)
      (fun x y => Near inn out (2 * H₀) x y) J₂ ((8 * n + 9) ^ (2 * H₀)) (4 * (n : ℝ) ^ (-a))
      (4 * (8 * n + 9 : ℝ) ^ (2 * J₁) * (n : ℝ) ^ (-q₀)) := by
  have hnq : 0 ≤ (n : ℝ) ^ (-q₀) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hna : 0 ≤ (n : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h9 : (1 : ℝ) ≤ 8 * n + 9 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hent : ∀ e e' τ τ' x y, J₂ ≤ τ + τ' → iterP (dir (passM inn out W) e) τ
      (iterP (dir (passM inn out W) e') τ' (indS {y})) x ≤ (n : ℝ) ^ (-q₀) := fun e e' τ τ' x y h =>
    hsp τ τ' h _ (dir_mem e) _ (dir_mem e') x y
  have hpow1 : (1 : ℝ) ≤ (8 * n + 9 : ℝ) ^ (2 * J₁) := one_le_pow₀ h9
  -- exactly `J₂` steps, for the products on `S`
  have hS2 : ∀ e e' τ τ' x, τ + τ' = J₂ → iterP (dir (passM inn out W) e) τ
      (iterP (dir (passM inn out W) e') τ' (indS S)) x ≤ 4 * (n : ℝ) ^ (-q₀) := by
    intro e e' τ τ' x h
    have := mass_le hD e e' τ τ' x S hnq (m := 4) (fun y => hent e e' τ τ' x y h.ge)
      (hq.card_near (by omega) x)
    exact_mod_cast this
  have hle : 4 * (n : ℝ) ^ (-q₀) ≤ 4 * (8 * n + 9 : ℝ) ^ (2 * J₁) * (n : ℝ) ^ (-q₀) := by
    refine mul_le_mul_of_nonneg_right ?_ hnq; linarith
  refine ⟨by positivity, by positivity, fun x y h => near_symm h, fun e e' τ τ' x h1 h2 => ?_,
    fun e e' τ τ' x h => ?_, fun e τ x h => ?_, fun e τ x h => ?_, fun z => ?_⟩
  · have := mass_le hD e e' τ τ' x S hna (m := 4) (fun y => entry_one hD e e' τ τ' h1 x y)
      (hq.card_near (by omega) x)
    exact_mod_cast this
  · refine le_trans ?_ hle
    have h4 : 0 ≤ 4 * (n : ℝ) ^ (-q₀) := by positivity
    by_cases h' : J₂ ≤ τ'
    · refine it_le (dir_nonneg hD e) (fun x => (dir_row hD e x).le) h4 (fun v => ?_) τ x
      obtain ⟨r, rfl⟩ : ∃ r, τ' = r + J₂ := ⟨τ' - J₂, by omega⟩
      rw [it_add]
      exact it_le (dir_nonneg hD e') (fun x => (dir_row hD e' x).le) h4
        (fun v => hS2 e' e' 0 J₂ v (by omega)) r v
    · obtain ⟨r, rfl⟩ : ∃ r, τ = r + (J₂ - τ') := ⟨τ - (J₂ - τ'), by omega⟩
      rw [it_add]
      exact it_le (dir_nonneg hD e) (fun x => (dir_row hD e x).le) h4
        (fun v => hS2 e e' (J₂ - τ') τ' v (by omega)) r x
  · -- the neighbourhood of `S`
    set BS := univ.filter fun z => ∃ s ∈ S, Near inn out J₁ z s with hBS
    have h4 : 0 ≤ 4 * (8 * n + 9 : ℝ) ^ (2 * J₁) * (n : ℝ) ^ (-q₀) := by positivity
    obtain ⟨r, rfl⟩ : ∃ r, τ = r + J₂ := ⟨τ - J₂, by omega⟩
    rw [it_add]
    refine it_le (dir_nonneg hD e) (fun x => (dir_row hD e x).le) h4 (fun v => ?_) r x
    have h5 : (BS.filter fun y => Near inn out (J₂ + 0) v y).card ≤ 4 * (8 * n + 9) ^ J₁ := by
      have h6 : (BS.filter fun y => Near inn out (J₂ + 0) v y) ⊆
          (S.filter fun s => Near inn out (J₁ + J₂) v s).biUnion fun s =>
            univ.filter fun y => Near inn out J₁ s y := by
        intro y hy
        obtain ⟨h7, h8⟩ := mem_filter.1 hy
        obtain ⟨-, s, hs, h9⟩ := mem_filter.1 h7
        refine mem_biUnion.2 ⟨s, mem_filter.2 ⟨hs, ?_⟩, mem_filter.2 ⟨mem_univ y, near_symm h9⟩⟩
        exact near_mono (by omega) (near_trans h8 h9)
      refine (card_le_card h6).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun s _ =>
        ball_card hD.pieces.inn_inj hD.pieces.out_inj J₁ s).trans ?_))
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hq.card_near hH v)
    have h6 := mass_le hD e true J₂ 0 v BS hnq (fun y => hent e true J₂ 0 v y (by omega)) h5
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ hnq)
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h9 (by omega)) (by norm_num)
  · -- coming back
    have h5 : (univ.filter fun w => Near inn out (2 * H₀) x w).card ≤ (8 * n + 9) ^ (2 * H₀) :=
      ball_card hD.pieces.inn_inj hD.pieces.out_inj _ _
    have h6 : (fun w => if Near inn out (2 * H₀) x w then (1 : ℝ) else 0) =
        indS (univ.filter fun w => Near inn out (2 * H₀) x w) := by
      funext w; unfold indS; simp only [mem_filter, mem_univ, true_and]
    rw [h6]
    have h7 := mass_le hD e true τ 0 x (univ.filter fun w => Near inn out (2 * H₀) x w) hnq
      (fun y => hent e true τ 0 x y (by omega)) ((card_le_card (filter_subset _ _)).trans h5)
    refine h7.trans (mul_le_mul_of_nonneg_right ?_ hnq)
    push_cast
    have h8 : (8 * n + 9 : ℝ) ^ (2 * H₀) ≤ (8 * n + 9 : ℝ) ^ (2 * J₁) := pow_le_pow_right₀ h9 (by omega)
    linarith
  · exact ball_card hD.pieces.inn_inj hD.pieces.out_inj _ _

end Level

end Combined.Paths
