module

public import GrayFine.Completion.Fields

/-!
# Taking `R` into account, § 6.1

`U` stands for `A ∪ B`. The weight `σ` is taken away from the sides `u u^j` of an edge `u v` of `R` with `u^j, v^j ∉ U`, and
put on the opposite edge `u^j v^j` if it is not in `R`; two parallel edges of `R` are treated once.
-/

@[expose] public section

open Finset SimpleGraph
open RuskeySavage (V)
open RuskeySavage renaming flip → fl
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}

namespace Excess

variable (R : SimpleGraph (V d)) (U : Finset (V d))

/-- The direction `i` can be used by the edge of `R` at `v`. -/
def ok (v : V d) (i : Fin d) : Prop := ∃ m, R.Adj v (fl m v) ∧ i ≠ m ∧ fl i v ∉ U ∧ fl i (fl m v) ∉ U

/-- The edges of `R` at `v` and at `v^i` are parallel. -/
def par (v : V d) (i : Fin d) : Prop := ∃ m, R.Adj v (fl m v) ∧ R.Adj (fl i v) (fl m (fl i v))

def sub (v : V d) (i : Fin d) : ℝ :=
  if par R v i ∧ ok R U v i then 1 else (if ok R U v i then 1 else 0) + (if ok R U (fl i v) i then 1 else 0)

def adds (v : V d) (i : Fin d) : Finset (Fin d) :=
  univ.filter fun j => j ≠ i ∧ R.Adj (fl j v) (fl j (fl i v)) ∧ v ∉ U ∧ fl i v ∉ U ∧ ¬ R.Adj v (fl i v)

/-- The change of the weights, divided by `σ`. -/
def D : Field d := fun v i => (adds R U v i).card - sub R U v i

/-- The number of usable directions at `v`. -/
def nok (v : V d) : ℕ := (univ.filter fun i => ok R U v i).card

variable {R U} (hm : ∀ v i j, R.Adj v (fl i v) → R.Adj v (fl j v) → i = j) (hRU : ∀ u v, R.Adj u v → u ∉ U)

include hm

lemma ok_iff {v : V d} {m i : Fin d} (h : R.Adj v (fl m v)) : ok R U v i ↔ i ≠ m ∧ fl i v ∉ U ∧ fl i (fl m v) ∉ U := by
  constructor
  · rintro ⟨n, hn, h'⟩
    obtain rfl := hm v n m hn h
    exact h'
  · exact fun h' => ⟨m, h, h'⟩

lemma nok_partner {v : V d} {m : Fin d} (h : R.Adj v (fl m v)) : nok R U (fl m v) = nok R U v := by
  unfold nok
  congr 1
  ext i
  have h' : R.Adj (fl m v) (fl m (fl m v)) := by rw [flip2]; exact h.symm
  simp only [mem_filter, mem_univ, true_and, ok_iff hm h, ok_iff hm h', flip2]
  tauto

include hRU

lemma par_ok {v : V d} {i : Fin d} (hp : par R v i) (h : ok R U v i) : ok R U (fl i v) i := by
  obtain ⟨m, h1, h2⟩ := hp
  have hi := ((ok_iff hm h1).mp h).1
  refine (ok_iff hm h2).mpr ⟨hi, ?_, ?_⟩
  · rw [flip2]
    exact hRU _ _ h1
  · rw [flip_comm m i, flip2]
    exact hRU _ _ h1.symm

omit hm hRU in
lemma par_symm (v : V d) (i : Fin d) : par R (fl i v) i ↔ par R v i := by
  simp only [par, flip2]
  exact exists_congr fun m => and_comm

lemma sub_symm (v : V d) (i : Fin d) : sub R U (fl i v) i = sub R U v i := by
  unfold sub
  have e : (par R (fl i v) i ∧ ok R U (fl i v) i) ↔ (par R v i ∧ ok R U v i) := by
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨(par_symm v i).mp hp, ?_⟩
      have := par_ok hm hRU hp h
      rwa [flip2] at this
    · rintro ⟨hp, h⟩
      exact ⟨(par_symm v i).mpr hp, par_ok hm hRU hp h⟩
  simp only [e, flip2]
  split_ifs <;> ring

omit hm hRU in
lemma adds_symm (v : V d) (i : Fin d) : adds R U (fl i v) i = adds R U v i := by
  ext j
  simp only [adds, mem_filter, mem_univ, true_and, flip2]
  rw [flip_comm j i, R.adj_comm (fl i (fl j v)), R.adj_comm (fl i v) v]
  tauto

lemma D_symm : Symm (D R U) := fun v i => by
  simp only [D, adds_symm, sub_symm hm hRU]

omit hm hRU in
lemma sub_nonneg' (v : V d) (i : Fin d) : 0 ≤ sub R U v i := by
  unfold sub
  split_ifs <;> norm_num

lemma sub_le (v : V d) (i : Fin d) : sub R U v i ≤ ind (ends R) v + ind (ends R) (fl i v) := by
  have h : ∀ w, ok R U w i → ind (ends R) w = 1 := by
    rintro w ⟨m, hw, -⟩
    exact if_pos (mem_filter.mpr ⟨mem_univ _, _, hw⟩)
  have h0 : ∀ w, (0 : ℝ) ≤ ind (ends R) w := fun w => by unfold ind; split_ifs <;> norm_num
  unfold sub
  split_ifs with hp h1 h2 h2
  · rw [h v hp.2]
    linarith [h0 (fl i v)]
  · rw [h v h1, h _ h2]
  · rw [h v h1]
    linarith [h0 (fl i v)]
  · rw [h _ h2]
    linarith [h0 v]
  · linarith [h0 v, h0 (fl i v)]

omit hm hRU in
lemma adds_le_nu (v : V d) (i : Fin d) : (adds R U v i).card ≤ nu R v i :=
  card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2.1⟩

/-- The changed edges have no end in `U` and are not in `R`. -/
lemma D_supp {v : V d} {i : Fin d} (h : D R U v i ≠ 0) : v ∉ U ∧ fl i v ∉ U ∧ ¬ R.Adj v (fl i v) := by
  have hok : ∀ w, ok R U w i → w ∉ U ∧ fl i w ∉ U ∧ ¬ R.Adj w (fl i w) := by
    rintro w ⟨m, h1, h2, h3, -⟩
    exact ⟨hRU _ _ h1, h3, fun h => h2 (hm w i m h h1)⟩
  by_contra hc
  apply h
  have h1 : adds R U v i = ∅ := by
    refine filter_eq_empty_iff.mpr fun j _ h => hc ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have h2 : ¬ ok R U v i := fun h => hc (hok v h)
  have h3 : ¬ ok R U (fl i v) i := fun h => by
    have := hok _ h
    rw [flip2] at this
    exact hc ⟨this.2.1, this.1, fun e => this.2.2 e.symm⟩
  simp [D, h1, sub, h2, h3]

/-- The changes at a vertex: it loses `σ` for every usable direction. -/
lemma bd_D (v : V d) : bd (D R U) v = -(nok R U v : ℝ) := by
  -- the additions, counted from the direction of the translation
  let t : Fin d → ℝ := fun i => if ok R U (fl i v) i ∧ ¬ par R v i then 1 else 0
  have hreindex : ∑ i, ((adds R U v i).card : ℝ) = ∑ j, t j := by
    have e : ∀ i, ((adds R U v i).card : ℝ) = ∑ j, if j ∈ adds R U v i then (1 : ℝ) else 0 := fun i => by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have hmem : ∀ i, j ∈ adds R U v i ↔ j ≠ i ∧ R.Adj (fl j v) (fl i (fl j v)) ∧ v ∉ U ∧ fl i v ∉ U ∧
        ¬ R.Adj v (fl i v) := fun i => by
      simp only [adds, mem_filter, mem_univ, true_and, flip_comm j i]
    have htj : (ok R U (fl j v) j ∧ ¬ par R v j) ↔ ∃ i, j ∈ adds R U v i := by
      constructor
      · rintro ⟨⟨m, h1, h2, h3, h4⟩, hp⟩
        rw [flip2] at h3
        rw [flip_comm j m, flip2] at h4
        exact ⟨m, (hmem m).mpr ⟨h2, h1, h3, h4, fun h => hp ⟨m, h, h1⟩⟩⟩
      · rintro ⟨i, hi⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := (hmem i).mp hi
        refine ⟨⟨i, h2, h1, by rwa [flip2], by rwa [flip_comm j i, flip2]⟩, ?_⟩
        rintro ⟨m, h6, h7⟩
        obtain rfl := hm _ i m h2 h7
        exact h5 h6
    have huni : ∀ i i', j ∈ adds R U v i → j ∈ adds R U v i' → i = i' := fun i i' h h' =>
      hm _ i i' ((hmem i).mp h).2.1 ((hmem i').mp h').2.1
    simp only [t, htj]
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      rw [sum_eq_single i (fun i' _ hne => if_neg fun h' => hne (huni _ _ h' hi)) (fun h => absurd (mem_univ i) h),
        if_pos hi]
    · exact sum_eq_zero fun i _ => if_neg fun hi => h ⟨i, hi⟩
  have hi : ∀ i, t i - sub R U v i = -(if ok R U v i then 1 else 0) := by
    intro i
    simp only [t, sub]
    by_cases hp : par R v i
    · by_cases h : ok R U v i
      · simp [hp, h]
      · have h' : ¬ ok R U (fl i v) i := fun h' => h (by
          have := par_ok hm hRU ((par_symm v i).mpr hp) h'
          rwa [flip2] at this)
        simp [hp, h, h']
    · simp [hp]
  have hsum : bd (D R U) v = ∑ i, (t i - sub R U v i) := by
    simp only [bd, D, sum_sub_distrib, hreindex]
  rw [hsum]
  simp only [hi]
  rw [sum_neg_distrib, sum_boole]
  rfl

end Excess

end GrayFine
