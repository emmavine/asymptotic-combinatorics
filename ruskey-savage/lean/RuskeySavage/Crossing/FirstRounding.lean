module

public import RuskeySavage.Crossing.InitialStage
public import RuskeySavage.Crossing.UnitSegments
public import RuskeySavage.Foundations.ProductExpectations

@[expose] public section

/-!
# The crossing proposition: the grid step (first call)

The vertical weights, divided by `h`, are intervals laid end to end, one line per parity. One point is drawn
in each unit segment, and on the two remainders together.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- The positions of region `false` of parity `b`. -/
def lineA (s : Fin n) (b : Bool) : Finset (V n) :=
  (region (some s) false).filter fun y => decide (IsEvenV y) = b

def par (y : V n) : Bool := decide (IsEvenV y)

lemma mem_lineA {s : Fin n} {b : Bool} {y : V n} : y ∈ lineA s b ↔ y s = false ∧ par y = b := by
  rw [lineA, mem_filter, mem_reg]; rfl

lemma sum_lines (s : Fin n) (f : V n → ℝ) :
    ∑ x ∈ region (some s) false, sgn x * f x = ∑ x ∈ lineA s true, f x - ∑ x ∈ lineA s false, f x := by
  rw [← sum_filter_add_sum_filter_not (region (some s) false) (fun y => IsEvenV y)]
  have e1 : (region (some s) false).filter (fun y => IsEvenV y) = lineA s true :=
    filter_congr fun x _ => by simp
  have e2 : (region (some s) false).filter (fun y => ¬ IsEvenV y) = lineA s false :=
    filter_congr fun x _ => by simp
  rw [e1, e2, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    have : IsEvenV x := of_decide_eq_true (mem_lineA.1 hx).2
    simp [sgn, this]
  · refine sum_congr rfl fun x hx => ?_
    have : ¬ IsEvenV x := of_decide_eq_false (mem_lineA.1 hx).2
    simp [sgn, this]

section Law

variable (s : Fin n) (v : V n → ℝ)

/-- Number of full segments of a line. -/
noncomputable def nseg (b : Bool) : ℕ := ⌊tot (lineA s b) v⌋₊

noncomputable def pc (b : Bool) (k : ℕ) (y : V n) : ℝ := piece (lineA s b) v k y

/-- The common length of the two remainders. -/
noncomputable def zet : ℝ := tot (lineA s true) v - nseg s v true

abbrev Var := Option (Σ b : Bool, Fin (nseg s v b))

open Classical in
noncomputable def law : Var s v → Option (V n × V n) → ℝ
  | some q, some p => if p.1 = p.2 ∧ p.1 ∈ lineA s q.1 then pc s v q.1 q.2 p.1 else 0
  | some _, none => 0
  | none, none => 1 - zet s v
  | none, some p => if p.1 ∈ lineA s true ∧ p.2 ∈ lineA s false then
      pc s v true (nseg s v true) p.1 * pc s v false (nseg s v false) p.2 / zet s v else 0

variable (hv : ∀ y, 0 ≤ v y) (hfr : zet s v = tot (lineA s false) v - nseg s v false)

include hv

lemma zet_nonneg : 0 ≤ zet s v := by
  have := Nat.floor_le (tot_nonneg (A := lineA s true) fun y _ => hv y)
  unfold zet nseg; linarith

lemma zet_lt : zet s v < 1 := by
  have := Nat.lt_floor_add_one (tot (lineA s true) v)
  unfold zet nseg; linarith

lemma pc_nonneg (b : Bool) (k : ℕ) {y : V n} (hy : y ∈ lineA s b) : 0 ≤ pc s v b k y :=
  piece_nonneg (fun z _ => hv z) k hy

include hfr

/-- The pieces of the two remainders add up to `ζ`. -/
lemma sum_rest (b : Bool) : ∑ y ∈ lineA s b, pc s v b (nseg s v b) y = zet s v := by
  unfold pc nseg
  rw [sum_piece_x (fun z _ => hv z) le_rfl, if_neg (lt_irrefl _)]
  cases b
  · exact hfr.symm
  · rfl

lemma law_nonneg (i : Var s v) (o : Option (V n × V n)) : 0 ≤ law s v i o := by
  rcases i with _ | q <;> rcases o with _ | p <;> simp only [law]
  · linarith [zet_lt s v hv]
  · split_ifs with h
    · exact div_nonneg (mul_nonneg (pc_nonneg s v hv _ _ h.1) (pc_nonneg s v hv _ _ h.2))
        (zet_nonneg s v hv)
    · exact le_rfl
  · exact le_rfl
  · split_ifs with h
    · exact pc_nonneg s v hv _ _ h.2
    · exact le_rfl

/-- The law of the rest variable, summed over the other side. -/
lemma rest_marg {y : V n} (b : Bool) (hy : y ∈ lineA s b) :
    ∑ z ∈ lineA s (!b), pc s v b (nseg s v b) y * pc s v (!b) (nseg s v (!b)) z / zet s v =
      pc s v b (nseg s v b) y := by
  rw [← sum_div, ← mul_sum, sum_rest s v hv hfr]
  by_cases hz : zet s v = 0
  · have h1 : pc s v b (nseg s v b) y ≤ zet s v := by
      rw [← sum_rest s v hv hfr b]
      exact single_le_sum (f := fun w => pc s v b (nseg s v b) w)
        (fun w hw => pc_nonneg s v hv _ _ hw) hy
    have h2 := pc_nonneg s v hv b (nseg s v b) hy
    have : pc s v b (nseg s v b) y = 0 := by linarith
    rw [this, zero_mul, zero_div]
  · rw [mul_div_assoc, div_self hz, mul_one]

lemma law_sum (i : Var s v) : ∑ o, law s v i o = 1 := by
  classical
  rw [Fintype.sum_option]
  rcases i with _ | q
  · simp only [law]
    have : ∑ p : V n × V n, (if p.1 ∈ lineA s true ∧ p.2 ∈ lineA s false then
        pc s v true (nseg s v true) p.1 * pc s v false (nseg s v false) p.2 / zet s v else 0) =
        zet s v := by
      rw [Fintype.sum_prod_type]
      have e : ∀ x : V n, ∑ y : V n, (if x ∈ lineA s true ∧ y ∈ lineA s false then
          pc s v true (nseg s v true) x * pc s v false (nseg s v false) y / zet s v else 0) =
          if x ∈ lineA s true then pc s v true (nseg s v true) x else 0 := by
        intro x
        by_cases hx : x ∈ lineA s true
        · simp only [hx, true_and, if_true]
          rw [sum_ite_mem, univ_inter]
          exact rest_marg s v hv hfr true hx
        · simp [hx]
      rw [sum_congr rfl fun x _ => e x, sum_ite_mem, univ_inter, sum_rest s v hv hfr]
    rw [this]; ring
  · simp only [law, zero_add]
    rw [Fintype.sum_prod_type]
    have e : ∀ x : V n, ∑ y : V n, (if x = y ∧ x ∈ lineA s q.1 then pc s v q.1 q.2 x else 0) =
        if x ∈ lineA s q.1 then pc s v q.1 q.2 x else 0 := by
      intro x
      simp only [ite_and]
      rw [sum_ite_eq, if_pos (mem_univ _)]
    rw [sum_congr rfl fun x _ => e x, sum_ite_mem, univ_inter]
    have h1 : (q.2 : ℕ) < ⌊tot (lineA s q.1) v⌋₊ := q.2.2
    unfold pc
    rw [sum_piece_x (fun z _ => hv z) h1.le, if_pos h1]

/-- The product law: each variable takes only values of positive probability. -/
noncomputable def gridP : FinProd := by
  classical
  exact
    { ι := Var s v
      Ω := fun i => {o : Option (V n × V n) // 0 < law s v i o}
      p := fun i o => law s v i o.1
      p_nonneg := fun i o => o.2.le
      p_sum := fun i => by
        have h := law_sum s v hv hfr i
        rw [← h, ← sum_subtype (univ.filter fun o => 0 < law s v i o) (by simp) (law s v i)]
        refine sum_filter_of_ne fun o _ hne => ?_
        exact lt_of_le_of_ne (law_nonneg s v hv hfr i o) hne.symm }

lemma gridP_pos (i : (gridP s v hv hfr).ι) (o : (gridP s v hv hfr).Ω i) :
    0 < (gridP s v hv hfr).p i o := o.2

/-- The value of the variable `i`. -/
def gval (ω : (gridP s v hv hfr).Outcome) (i : Var s v) : Option (V n × V n) := (ω i).1

lemma gval_pos (ω : (gridP s v hv hfr).Outcome) (i : Var s v) : 0 < law s v i (gval s v hv hfr ω i) :=
  (ω i).2

open Classical in
lemma expect_gval (i : Var s v) (φ : Option (V n × V n) → ℝ) :
    (gridP s v hv hfr).expect (fun ω => φ (gval s v hv hfr ω i)) = ∑ o, law s v i o * φ o := by
  refine (ProductExpectations.expect_coord1 (gridP s v hv hfr) (fun _ o => φ o.1) i).trans ?_
  change ∑ o : {o : Option (V n × V n) // 0 < law s v i o}, law s v i o.1 * φ o.1 = _
  rw [← sum_subtype (univ.filter fun o => 0 < law s v i o) (by simp) fun o => law s v i o * φ o]
  refine sum_filter_of_ne fun o _ hne => ?_
  exact lt_of_le_of_ne (law_nonneg s v hv hfr i o) fun h => hne (by rw [← h, zero_mul])

/-- The point of segment `k` falls in the interval of `y`. -/
def seg (b : Bool) (k : Fin (nseg s v b)) (y : V n) (ω : (gridP s v hv hfr).Outcome) : ℕ :=
  if gval s v hv hfr ω (some ⟨b, k⟩) = some (y, y) then 1 else 0

/-- The side `b` of a pair. -/
def side (b : Bool) (p : V n × V n) : V n := if b then p.1 else p.2

/-- The point of the remainder falls in the interval of `y`. -/
def rst (y : V n) (ω : (gridP s v hv hfr).Outcome) : ℕ :=
  if (gval s v hv hfr ω none).map (side (par y)) = some y then 1 else 0

/-- Number of points in the interval of `y`. -/
noncomputable def cnt (y : V n) (ω : (gridP s v hv hfr).Outcome) : ℕ :=
  ∑ k : Fin (nseg s v (par y)), seg s v hv hfr (par y) k y ω + rst s v hv hfr y ω

lemma seg_pos {b : Bool} {k : Fin (nseg s v b)} {y : V n} {ω : (gridP s v hv hfr).Outcome}
    (h : seg s v hv hfr b k y ω ≠ 0) : 0 < pc s v b k y := by
  unfold seg at h
  split_ifs at h with h1
  · have h2 := gval_pos s v hv hfr ω (some ⟨b, k⟩)
    rw [h1] at h2
    simp only [law] at h2
    split_ifs at h2
    · exact h2
    · exact absurd h2 (lt_irrefl _)
  · exact absurd rfl h

lemma rst_pos {y : V n} (hy : y s = false) {ω : (gridP s v hv hfr).Outcome}
    (h : rst s v hv hfr y ω ≠ 0) : 0 < pc s v (par y) (nseg s v (par y)) y := by
  have hyA : y ∈ lineA s (par y) := mem_lineA.2 ⟨hy, rfl⟩
  unfold rst at h
  split_ifs at h with h1
  · have h2 := gval_pos s v hv hfr ω none
    obtain ⟨p, hp, hpy⟩ := Option.map_eq_some_iff.1 h1
    rw [hp] at h2
    simp only [law] at h2
    split_ifs at h2 with h3
    swap
    · exact absurd h2 (lt_irrefl _)
    refine lt_of_le_of_ne (pc_nonneg s v hv _ _ hyA) fun h0 => h2.ne' ?_
    unfold side at hpy
    cases hb : par y <;> rw [hb] at hpy h0 <;> simp only [Bool.false_eq_true, if_false, if_true] at hpy
    · rw [hpy, ← h0, mul_zero, zero_div]
    · rw [hpy, ← h0, zero_mul, zero_div]
  · exact absurd rfl h

lemma expect_seg {b : Bool} (k : Fin (nseg s v b)) {y : V n} (hy : y ∈ lineA s b) :
    (gridP s v hv hfr).expect (fun ω => (seg s v hv hfr b k y ω : ℝ)) = pc s v b k y := by
  have h := expect_gval s v hv hfr (some ⟨b, k⟩) fun o => if o = some (y, y) then 1 else 0
  have e : (fun ω => (seg s v hv hfr b k y ω : ℝ)) =
      fun ω => if gval s v hv hfr ω (some ⟨b, k⟩) = some (y, y) then (1 : ℝ) else 0 := by
    funext ω; unfold seg; split_ifs <;> simp
  rw [e, h]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ (some (y, y)), if_pos (mem_univ _)]
  simp only [law]
  rw [if_pos ⟨trivial, hy⟩]

lemma expect_rst {y : V n} (hy : y s = false) :
    (gridP s v hv hfr).expect (fun ω => (rst s v hv hfr y ω : ℝ)) =
      pc s v (par y) (nseg s v (par y)) y := by
  classical
  have hyA : y ∈ lineA s (par y) := mem_lineA.2 ⟨hy, rfl⟩
  have h := expect_gval s v hv hfr none fun o => if o.map (side (par y)) = some y then 1 else 0
  have e : (fun ω => (rst s v hv hfr y ω : ℝ)) =
      fun ω => if (gval s v hv hfr ω none).map (side (par y)) = some y then (1 : ℝ) else 0 := by
    funext ω; unfold rst; split_ifs <;> simp
  rw [e, h, Fintype.sum_option]
  simp only [Option.map_none, reduceCtorEq, if_false, mul_zero, zero_add, Option.map_some,
    Option.some.injEq]
  rw [Fintype.sum_prod_type]
  rw [← rest_marg s v hv hfr (par y) hyA]
  cases hb : par y
  · rw [sum_comm, sum_eq_single y]
    · simp only [law, side, Bool.false_eq_true, if_false, if_true, mul_one, Bool.not_false]
      rw [hb] at hyA
      simp only [hyA, and_true]
      rw [sum_ite_mem, univ_inter]
      exact sum_congr rfl fun z _ => by rw [mul_comm (pc s v true _ z)]
    · intro w _ hw
      exact sum_eq_zero fun z _ => by simp [side, hw]
    · exact fun h => absurd (mem_univ _) h
  · rw [sum_eq_single y]
    · simp only [law, side, if_true, mul_one, Bool.not_true]
      rw [hb] at hyA
      simp only [hyA, true_and]
      rw [sum_ite_mem, univ_inter]
    · intro w _ hw
      exact sum_eq_zero fun z _ => by simp [side, hw]
    · exact fun h => absurd (mem_univ _) h

lemma expect_cnt {y : V n} (hy : y s = false) :
    (gridP s v hv hfr).expect (fun ω => (cnt s v hv hfr y ω : ℝ)) = v y := by
  have hyA : y ∈ lineA s (par y) := mem_lineA.2 ⟨hy, rfl⟩
  have e : (fun ω => (cnt s v hv hfr y ω : ℝ)) = fun ω =>
      ∑ k : Fin (nseg s v (par y)), (seg s v hv hfr (par y) k y ω : ℝ) +
        (rst s v hv hfr y ω : ℝ) := by
    funext ω; unfold cnt; push_cast; rfl
  have hadd : ∀ f g : (gridP s v hv hfr).Outcome → ℝ,
      (gridP s v hv hfr).expect (fun ω => f ω + g ω) =
        (gridP s v hv hfr).expect f + (gridP s v hv hfr).expect g := fun f g => by
    unfold FinProd.expect; rw [← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring
  have hsum : ∀ f : Fin (nseg s v (par y)) → (gridP s v hv hfr).Outcome → ℝ,
      (gridP s v hv hfr).expect (fun ω => ∑ k, f k ω) = ∑ k, (gridP s v hv hfr).expect (f k) :=
    fun f => by
      unfold FinProd.expect; simp only [mul_sum]; exact sum_comm
  rw [e, hadd, hsum, expect_rst s v hv hfr hy, sum_congr rfl fun k _ => expect_seg s v hv hfr k hyA]
  have h := sum_piece_k (A := lineA s (par y)) (v := v) (fun z _ => hv z) hyA
  rw [sum_range_succ] at h
  rw [Fin.sum_univ_eq_sum_range fun k => pc s v (par y) k y]
  exact h

/-- At most two points fall in an interval of length less than one. -/
lemma cnt_le {y : V n} (hy : y s = false) (h1 : v y < 1) (ω : (gridP s v hv hfr).Outcome) :
    cnt s v hv hfr y ω ≤ 2 := by
  classical
  have hyA : y ∈ lineA s (par y) := mem_lineA.2 ⟨hy, rfl⟩
  set N := nseg s v (par y) with hN
  set R1 := (univ.filter fun k : Fin N => seg s v hv hfr (par y) k y ω ≠ 0).image Fin.val with hR1
  set R := if rst s v hv hfr y ω ≠ 0 then insert N R1 else R1 with hR
  have hNR : N ∉ R1 := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h
    have := k.2; omega
  have hsum : ∑ k : Fin N, seg s v hv hfr (par y) k y ω = R1.card := by
    rw [hR1, card_image_of_injective _ Fin.val_injective, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    unfold seg; split_ifs <;> simp_all
  have hcard : cnt s v hv hfr y ω = R.card := by
    unfold cnt
    rw [hsum, hR]
    have h2 : rst s v hv hfr y ω ≤ 1 := by unfold rst; split_ifs <;> omega
    split_ifs with h
    · rw [card_insert_of_notMem hNR]; omega
    · push Not at h; omega
  rw [hcard]
  refine card_segments_le (A := lineA s (par y)) (v := v) (fun z _ => hv z) hyA h1 R fun k hk => ?_
  have hR1p : ∀ k ∈ R1, 0 < pc s v (par y) k y := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    exact seg_pos s v hv hfr (mem_filter.1 hj).2
  rw [hR] at hk
  split_ifs at hk with h
  · rcases mem_insert.1 hk with rfl | hk
    · exact rst_pos s v hv hfr hy h
    · exact hR1p k hk
  · exact hR1p k hk

/-- The signed number of points is deterministic. -/
lemma cnt_balance (ω : (gridP s v hv hfr).Outcome) :
    ∑ x ∈ region (some s) false, sgn x * (cnt s v hv hfr x ω : ℝ) =
      (nseg s v true : ℝ) - nseg s v false := by
  classical
  have key : ∀ b, ∑ y ∈ lineA s b, cnt s v hv hfr y ω =
      nseg s v b + (if gval s v hv hfr ω none = none then 0 else 1) := by
    intro b
    have e : ∀ y ∈ lineA s b, cnt s v hv hfr y ω =
        ∑ k : Fin (nseg s v b), seg s v hv hfr b k y ω +
          (if (gval s v hv hfr ω none).map (side b) = some y then 1 else 0) := by
      intro y hy
      obtain ⟨-, rfl⟩ := mem_lineA.1 hy
      rfl
    rw [sum_congr rfl e, sum_add_distrib, sum_comm]
    congr 1
    · have h1 : ∀ k : Fin (nseg s v b), ∑ y ∈ lineA s b, seg s v hv hfr b k y ω = 1 := by
        intro k
        have h2 := gval_pos s v hv hfr ω (some ⟨b, k⟩)
        rcases h3 : gval s v hv hfr ω (some ⟨b, k⟩) with _ | p
        · rw [h3] at h2
          exact absurd h2 (lt_irrefl _)
        rw [h3] at h2
        simp only [law] at h2
        split_ifs at h2 with h4
        swap
        · exact absurd h2 (lt_irrefl _)
        obtain ⟨h5, h6⟩ := h4
        rw [sum_eq_single_of_mem p.1 h6]
        · unfold seg
          rw [if_pos (by rw [h3]; exact congrArg some (Prod.ext rfl h5.symm))]
        · intro y _ hy
          unfold seg
          rw [if_neg]
          rw [h3]
          exact fun h => hy (congrArg Prod.fst (Option.some.inj h)).symm
      rw [sum_congr rfl fun k _ => h1 k, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    · have h2 := gval_pos s v hv hfr ω none
      rcases h3 : gval s v hv hfr ω none with _ | p
      · simp
      rw [h3] at h2
      simp only [law] at h2
      split_ifs at h2 with h4
      swap
      · exact absurd h2 (lt_irrefl _)
      have h5 : side b p ∈ lineA s b := by
        unfold side; cases b
        · exact h4.2
        · exact h4.1
      simp only [Option.map_some, Option.some.injEq, reduceCtorEq, if_false]
      rw [sum_ite_eq, if_pos h5]
  rw [sum_lines]
  have e : ∀ b, ∑ y ∈ lineA s b, (cnt s v hv hfr y ω : ℝ) =
      (nseg s v b : ℝ) + (if gval s v hv hfr ω none = none then 0 else 1) := by
    intro b
    have := congrArg (fun m : ℕ => (m : ℝ)) (key b)
    push_cast at this
    exact this
  rw [e true, e false]; ring

/-- The segments of the interval of `y`. -/
noncomputable def reads (y : V n) : Finset (Var s v) := by
  classical
  exact ((univ.filter fun k : Fin (nseg s v (par y)) => 0 < pc s v (par y) k y).image
      fun k => (some ⟨par y, k⟩ : Var s v)) ∪
    (if 0 < pc s v (par y) (nseg s v (par y)) y then {none} else ∅)

lemma card_reads_le {y : V n} (hy : y s = false) (h1 : v y < 1) : (reads s v y).card ≤ 3 := by
  classical
  have hyA : y ∈ lineA s (par y) := mem_lineA.2 ⟨hy, rfl⟩
  unfold reads
  refine (card_union_le _ _).trans ?_
  have h2 : ((univ.filter fun k : Fin (nseg s v (par y)) => 0 < pc s v (par y) k y).image
      fun k => (some ⟨par y, k⟩ : Var s v)).card ≤ 2 := by
    refine card_image_le.trans ?_
    rw [← card_image_of_injective _ Fin.val_injective]
    refine card_segments_le (A := lineA s (par y)) (v := v) (fun z _ => hv z) hyA h1 _ fun k hk => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    exact (mem_filter.1 hj).2
  have h3 : (if 0 < pc s v (par y) (nseg s v (par y)) y then ({none} : Finset (Var s v))
      else ∅).card ≤ 1 := by split_ifs <;> simp
  omega

lemma cnt_dep {y : V n} (hy : y s = false) (ω η : (gridP s v hv hfr).Outcome)
    (h : ∀ i ∈ reads s v y, ω i = η i) : cnt s v hv hfr y ω = cnt s v hv hfr y η := by
  classical
  unfold cnt
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    by_cases hk : 0 < pc s v (par y) k y
    · have h1 : ω (some ⟨par y, k⟩) = η (some ⟨par y, k⟩) := h _ (by
        unfold reads
        exact mem_union_left _ (mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩, rfl⟩))
      unfold seg gval; rw [h1]
    · have h0 : ∀ ξ : (gridP s v hv hfr).Outcome, seg s v hv hfr (par y) k y ξ = 0 := fun ξ => by
        by_contra h'; exact hk (seg_pos s v hv hfr h')
      rw [h0, h0]
  · by_cases hk : 0 < pc s v (par y) (nseg s v (par y)) y
    · have h1 : ω none = η none := h _ (by
        unfold reads
        rw [if_pos hk]
        exact mem_union_right _ (mem_singleton_self _))
      unfold rst gval; rw [h1]
    · have h0 : ∀ ξ : (gridP s v hv hfr).Outcome, rst s v hv hfr y ξ = 0 := fun ξ => by
        by_contra h'; exact hk (rst_pos s v hv hfr hy h')
      rw [h0, h0]

/-- A variable is read by few positions. -/
lemma card_readers {δ : ℝ} (hδ : 0 < δ) (hδv : ∀ y, v y ≠ 0 → δ ≤ v y) (hv1 : ∀ y, v y ≤ 1)
    (i : Var s v) : ((univ.filter fun x => i ∈ reads s v (base s x)).card : ℝ) ≤ 12 / δ := by
  classical
  set S : Bool → ℕ → Finset (V n) := fun b k => (lineA s b).filter fun y => 0 < pc s v b k y
    with hS
  have hSc : ∀ b k, ((S b k).card : ℝ) ≤ 3 / δ := by
    intro b k
    rw [le_div_iff₀ hδ]
    refine card_meet_le (A := lineA s b) (v := v) (fun z _ => hv z) (fun z _ => hv1 z) k (S b k)
      (filter_subset _ _) (fun y hy => (mem_filter.1 hy).2) fun y hy => hδv y fun h0 => ?_
    obtain ⟨hyA, hp⟩ := mem_filter.1 hy
    unfold pc piece at hp
    rw [hi_eq hyA, h0, add_zero, sub_self] at hp
    exact lt_irrefl _ hp
  have hpos : ∀ T : Finset (V n), (univ.filter fun x => base s x ∈ T).card ≤ 2 * T.card := by
    intro T
    have h1 : (univ.filter fun x => base s x ∈ T) ⊆ T ∪ T.image (fl s) := by
      intro x hx
      have h2 := (mem_filter.1 hx).2
      rcases base_or s x with h | h
      · rw [h] at h2; exact mem_union_left _ h2
      · exact mem_union_right _ (mem_image.2 ⟨_, h2, by rw [h, fl_fl']⟩)
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 := card_image_le (s := T) (f := fl s)
    omega
  obtain ⟨T, hT, hTc⟩ : ∃ T : Finset (V n), (∀ x, i ∈ reads s v (base s x) → base s x ∈ T) ∧
      (T.card : ℝ) ≤ 6 / δ := by
    have h36 : 3 / δ ≤ 6 / δ := div_le_div_of_nonneg_right (by norm_num) hδ.le
    have key : ∀ x, i ∈ reads s v (base s x) →
        (∃ k : Fin (nseg s v (par (base s x))), i = some ⟨par (base s x), k⟩ ∧
          base s x ∈ S (par (base s x)) k) ∨
        (i = none ∧ base s x ∈ S (par (base s x)) (nseg s v (par (base s x)))) := by
      intro x hx
      have hyA : base s x ∈ lineA s (par (base s x)) := mem_lineA.2 ⟨base_at s x, rfl⟩
      unfold reads at hx
      rcases mem_union.1 hx with h | h
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 h
        exact Or.inl ⟨k, rfl, mem_filter.2 ⟨hyA, (mem_filter.1 hk).2⟩⟩
      · split_ifs at h with h1
        · exact Or.inr ⟨mem_singleton.1 h, mem_filter.2 ⟨hyA, h1⟩⟩
        · exact absurd h (notMem_empty _)
    rcases i with _ | ⟨b, k⟩
    · refine ⟨S true (nseg s v true) ∪ S false (nseg s v false), fun x hx => ?_, ?_⟩
      · rcases key x hx with ⟨k, h, -⟩ | ⟨-, h⟩
        · exact absurd h.symm (Option.some_ne_none _)
        · cases hb : par (base s x) <;> rw [hb] at h
          · exact mem_union_right _ h
          · exact mem_union_left _ h
      · have h1 := (Nat.cast_le (α := ℝ)).2 (card_union_le (S true (nseg s v true))
          (S false (nseg s v false)))
        push_cast at h1
        have h2 := hSc true (nseg s v true)
        have h3 := hSc false (nseg s v false)
        have : (3 : ℝ) / δ + 3 / δ = 6 / δ := by ring
        linarith
    · refine ⟨S b k, fun x hx => ?_, (hSc b k).trans h36⟩
      rcases key x hx with ⟨j, h, h'⟩ | ⟨h, -⟩
      · obtain ⟨hb, hk⟩ := Sigma.mk.inj_iff.1 (Option.some.inj h)
        subst hb
        cases eq_of_heq hk
        exact h'
      · exact absurd h (Option.some_ne_none _)
  have h1 : (univ.filter fun x => i ∈ reads s v (base s x)) ⊆ univ.filter fun x => base s x ∈ T :=
    fun x hx => mem_filter.2 ⟨mem_univ _, hT x (mem_filter.1 hx).2⟩
  have h2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h1).trans (hpos T))
  push_cast at h2
  have : 2 * (6 / δ) = 12 / δ := by ring
  linarith

end Law

/-! ## The call -/

variable {a B : ℝ} {M F P : Finset (Sym2 (V n))} {Z : Sym2 (V n) → ℝ} {s : Fin n}

theorem grid_call (c : Ctx a B M F P Z s) {e e' Bg : ℝ} {n₁ : ℕ} {K : ℝ} (hB : 0 ≤ B)
    (hcall : ∀ n ≥ n₁, ∀ h : ℝ, 0 < h → h ≤ 1 / (2 * K) → ∀ (o : Option (Fin n)) (act : Finset (V n))
      (W : Sym2 (V n) → ℝ) (Pr : FinProd) (I : V n → Finset Pr.ι) (z : V n → Pr.Outcome → ℝ),
      SmallHyp e Bg (B + 3) 2 h o act W Pr I z →
      ∃ (ω : Pr.Outcome) (W' : Sym2 (V n) → ℝ), IsWeight (cubeHor o) W' ∧
        (∀ d, W' d = 0 ↔ W d = 0) ∧ (∀ v ∈ act, wdeg W' v = wdeg W v + z v ω) ∧
        (∀ d, |W' d - W d| ≤ K * h * W d) ∧
        (∀ u v, W' s(u, v) ≤ 3 * (n : ℝ) ^ (-e) * wdeg W' u) ∧
        ∀ j, ∀ c : ℝ, 0 ≤ c → HasGap (restrictTo W (region o j)) c →
          HasGap (restrictTo W' (region o j)) (c / 3))
    (hn : n₁ ≤ n) (hn8 : 8 ≤ n) {h : ℝ} {q : ℕ} (hq : h * q = 1)
    (h16 : h ≤ 1 / 16) (hK : h ≤ 1 / (2 * K)) (hKh : K * h ≤ 1 / 2)
    (hsmall : 4 * (n : ℝ) ^ (-a) < h)
    {W : Sym2 (V n) → ℝ} {gp θ : ℝ} (hSt : Stage P Z s (vp Z s) W e gp θ)
    (hgp : (n : ℝ) ^ (-Bg) ≤ gp) (hgp0 : 0 ≤ gp) (hθ : 0 ≤ θ)
    (hee : 3 * (n : ℝ) ^ (-e) ≤ (n : ℝ) ^ (-e')) :
    ∃ (m : V n → ℕ) (W' : Sym2 (V n) → ℝ), Stage P Z s (vw h m) W' e' (gp / 3) (θ / 2) ∧
      (∀ x, m x ≤ 2) ∧ (∀ x, m (fl s x) = m x) ∧ ∃ N : ℤ, scount s m = q * N := by
  classical
  have h0 : 0 < h := by
    have h1 : (0 : ℝ) < h * q := by rw [hq]; exact one_pos
    exact pos_of_mul_pos_left h1 (Nat.cast_nonneg _)
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set v : V n → ℝ := fun y => vp Z s y / h with hvdef
  have hv : ∀ y, 0 ≤ v y := fun y => div_nonneg (c.vp_nonneg y) h0.le
  have hvh : ∀ y, h * v y = vp Z s y := fun y => by
    simp only [hvdef]; rw [mul_div_cancel₀ _ h0.ne']
  have hv1 : ∀ y, v y < 1 := fun y => by
    simp only [hvdef]; rw [div_lt_one h0]
    exact (c.vp_le hn1 y).trans_lt hsmall
  -- the signed total length is an even integer
  set N : ℤ := ∑ x ∈ region (some s) false, isgn x * (2 - (deg P x : ℤ)) with hN
  have htot : h * (tot (lineA s true) v - tot (lineA s false) v) = N := by
    have h1 : ∑ x ∈ region (some s) false, sgn x * vp Z s x = N := by
      have h2 : ∑ x ∈ region (some s) false, sgn x * wdeg (hz s Z) x = 0 := by
        have h3 : ∀ x ∈ region (some s) false, sgn x * wdeg (hz s Z) x =
            sgn x * wdeg (restrictTo (hz s Z) (region (some s) false)) x := by
          intro x hx
          congr 1
          refine sum_congr rfl fun u _ => ?_
          rw [restrictTo_mk]
          split_ifs with h4
          · rfl
          by_contra hne
          have hmem := c.hz_weight.mem_of_ne hne
          unfold cubeHor at hmem
          obtain ⟨-, hadj, hdir⟩ := mem_filter.1 hmem
          obtain ⟨i, hi⟩ := adj_iff_flip.1 hadj
          have hi' : u = fl i x := hi
          have his : i ≠ s := fun e => hdir s rfl (by rw [hi', e, isDir_mk_iff])
          refine h4 ⟨hx, mem_reg.2 ?_⟩
          rw [hi', show fl i x s = x s from by
            unfold fl RuskeySavage.flip; rw [Function.update_of_ne his.symm]]
          exact mem_reg.1 hx
        rw [sum_congr rfl h3]
        set X := restrictTo (hz s Z) (region (some s) false) with hX
        have hXw : IsWeight (cubeHor (some s)) X := by
          refine ⟨fun d => ?_, fun d hd => ?_⟩
          · induction d using Sym2.ind with
            | h x y => rw [hX, restrictTo_mk]; split_ifs <;> [exact c.hz_weight.nonneg _; exact le_rfl]
          · induction d using Sym2.ind with
            | h x y => rw [hX, restrictTo_mk, c.hz_weight.off _ hd]; simp
        have h5 := signed_sum_wdeg hXw (σ := sgn) fun x y hxy => by
          unfold cubeHor at hxy
          exact sgn_adj (mem_filter.1 hxy).2.1
        rw [← h5]
        refine sum_subset (subset_univ _) fun x _ hx => ?_
        have h6 : wdeg X x = 0 := sum_eq_zero fun u _ => by
          rw [hX, restrictTo_mk, if_neg fun h => hx h.1]
        rw [h6, mul_zero]
      have h7 : ∀ x, sgn x * vp Z s x = sgn x * bet P x - sgn x * wdeg (hz s Z) x := fun x => by
        rw [c.wdeg_hz]; ring
      rw [sum_congr rfl fun x _ => h7 x, sum_sub_distrib, h2, sub_zero, hN]
      push_cast
      refine sum_congr rfl fun x _ => ?_
      rw [sgn_isgn]; unfold bet; ring
    rw [mul_sub]
    unfold tot
    rw [mul_sum, mul_sum, sum_congr rfl fun y _ => hvh y, sum_congr rfl fun y _ => hvh y,
      ← sum_lines, h1]
  have htot' : tot (lineA s true) v = tot (lineA s false) v + ((q * N : ℤ) : ℝ) := by
    have h1 : (q : ℝ) * (h * (tot (lineA s true) v - tot (lineA s false) v)) = q * N := by
      rw [htot]
    rw [← mul_assoc, mul_comm (q : ℝ) h, hq, one_mul] at h1
    push_cast; linarith
  have hfloor : (nseg s v true : ℤ) = nseg s v false + q * N := by
    unfold nseg
    have h1 := tot_nonneg (A := lineA s true) (v := v) fun y _ => hv y
    have h2 := tot_nonneg (A := lineA s false) (v := v) fun y _ => hv y
    rw [Int.natCast_floor_eq_floor h1, Int.natCast_floor_eq_floor h2, htot', Int.floor_add_intCast]
  have hfloorR : (nseg s v true : ℝ) - nseg s v false = ((q * N : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hfloor
    push_cast at this ⊢
    linarith
  have hfr : zet s v = tot (lineA s false) v - nseg s v false := by
    unfold zet
    linarith
  set Pr := gridP s v hv hfr with hPr
  set t : Pr.Outcome → V n → ℕ := fun ω x => cnt s v hv hfr (base s x) ω with ht
  have htsym : ∀ ω x, t ω (fl s x) = t ω x := fun ω x => by simp only [ht, base_fl]
  have htle : ∀ ω x, t ω x ≤ 2 := fun ω x => cnt_le s v hv hfr (base_at s x) (hv1 _) ω
  have hvb : ∀ x, v (base s x) = v x := fun x => sym_base (fun y => by simp only [hvdef, vp_fl]) x
  have htv : ∀ ω x, t ω x ≠ 0 → vp Z s x ≠ 0 := by
    intro ω x hne h'
    refine hne ?_
    have hv0 : v (base s x) = 0 := by rw [hvb]; simp [hvdef, h']
    have h1 : ∀ b k, pc s v b k (base s x) = 0 ∨ base s x ∉ lineA s b := by
      intro b k
      by_cases hm : base s x ∈ lineA s b
      · left
        unfold pc piece
        rw [hi_eq hm, hv0, add_zero, sub_self]
      · exact Or.inr hm
    have hyA : base s x ∈ lineA s (par (base s x)) := mem_lineA.2 ⟨base_at s x, rfl⟩
    have h2 : ∀ k, pc s v (par (base s x)) k (base s x) = 0 := fun k =>
      (h1 _ k).resolve_right fun h => h hyA
    simp only [ht, cnt]
    rw [sum_eq_zero fun k _ => ?_, zero_add]
    · by_contra h3
      exact (rst_pos s v hv hfr (base_at s x) h3).ne' (h2 _)
    · by_contra h3
      exact (seg_pos s v hv hfr h3).ne' (h2 _)
  have hpow : ∀ r : ℕ, (n : ℝ) ^ (r : ℝ) = (n : ℝ) ^ r := fun r => Real.rpow_natCast _ _
  have hnB : (1 : ℝ) ≤ (n : ℝ) ^ B := Real.one_le_rpow (by exact_mod_cast hn1) hB
  have hC : (n : ℝ) ^ (B + 3) = (n : ℝ) ^ B * (n : ℝ) ^ 3 := by
    rw [Real.rpow_add hn0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hpow]
  have h83 : (8 : ℝ) ≤ (n : ℝ) ^ 3 :=
    (show (8 : ℝ) ≤ n by exact_mod_cast hn8).trans (le_self_pow₀ (by exact_mod_cast hn1) (by norm_num))
  have hC3 : (3 : ℝ) ≤ (n : ℝ) ^ (B + 3) := by
    rw [hC]
    have := mul_le_mul hnB h83 (by norm_num) (by positivity)
    linarith
  have hCB : (n : ℝ) ^ B ≤ (n : ℝ) ^ (B + 3) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  obtain ⟨ω, W', hSt'⟩ := vertical_call c hcall hn h0 hK hKh hSt hgp hgp0 hθ hee Pr
    (gridP_pos s v hv hfr)
    (fun x ω => vw h (t ω) x)
    (fun x ω => by simp only [vw, htsym])
    (fun x ω => mul_nonneg h0.le (Nat.cast_nonneg _))
    (fun x ω => by
      have : (t ω x : ℝ) ≤ 2 := by exact_mod_cast htle ω x
      have h1 := mul_le_mul_of_nonneg_left this h0.le
      unfold vw; linarith)
    (fun x ω h' => by
      refine htv ω x fun e => h' ?_
      simp [vw, e])
    (fun x ω => by
      have h1 : (t ω x : ℝ) ≤ 2 := by exact_mod_cast htle ω x
      have h2 := mul_le_mul_of_nonneg_left h1 h0.le
      have h3 := mul_nonneg h0.le (show (0 : ℝ) ≤ t ω x from Nat.cast_nonneg _)
      have h4 := c.vp_nonneg (s := s) x
      have h5 := (c.vp_le (s := s) hn1 x).trans hsmall.le
      unfold vw
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩)
    (fun ω => by
      have h1 := cnt_balance s v hv hfr ω
      have h2 : ∀ x ∈ region (some s) false, sgn x * (vw h (t ω) x - vp Z s x) =
          h * (sgn x * (cnt s v hv hfr x ω : ℝ)) - sgn x * vp Z s x := by
        intro x hx
        simp only [vw, ht, base_self (mem_reg.1 hx)]; ring
      have h3 : ∑ x ∈ region (some s) false, sgn x * vp Z s x = N := by
        rw [sum_lines, ← htot]
        unfold tot
        rw [mul_sub, mul_sum, mul_sum, sum_congr rfl fun y _ => hvh y,
          sum_congr rfl fun y _ => hvh y]
      rw [sum_congr rfl h2, sum_sub_distrib, ← mul_sum, h1, h3, hfloorR]
      push_cast
      rw [← mul_assoc, hq, one_mul, sub_self])
    (fun x => reads s v (base s x))
    (fun x ω η he => by
      simp only [vw, ht]
      rw [cnt_dep s v hv hfr (base_at s x) ω η he])
    (fun x => by
      have h1 : ((reads s v (base s x)).card : ℝ) ≤ 3 := by
        exact_mod_cast card_reads_le s v hv hfr (base_at s x) (hv1 _)
      exact h1.trans hC3)
    (fun i => by
      have hδ : 0 < (n : ℝ) ^ (-B) / h := div_pos (Real.rpow_pos_of_pos hn0 _) h0
      have h1 := card_readers s v hv hfr (δ := (n : ℝ) ^ (-B) / h) hδ
        (fun y hy => by
          simp only [hvdef] at hy ⊢
          refine div_le_div_of_nonneg_right (c.vp_floor fun e => hy ?_) h0.le
          rw [e, zero_div])
        (fun y => (hv1 y).le) i
      have h2 : 12 / ((n : ℝ) ^ (-B) / h) = 12 * h * (n : ℝ) ^ B := by
        rw [Real.rpow_neg hn0.le]; field_simp
      have h3 : 12 * h * (n : ℝ) ^ B ≤ 1 * (n : ℝ) ^ B :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : 12 / ((n : ℝ) ^ (-B) / h) ≤ (n : ℝ) ^ (B + 3) := by
        rw [h2]; exact h3.trans (by rw [one_mul]; exact hCB)
      refine le_trans ?_ (h1.trans h4)
      exact le_of_eq (by congr!))
    ∅ (by rw [card_empty, Nat.cast_zero]; positivity)
    (fun x _ => by
      have h1 : (fun ω => vw h (t ω) x) = fun ω => h * (cnt s v hv hfr (base s x) ω : ℝ) := rfl
      have h2 : ∀ f : Pr.Outcome → ℝ, Pr.expect (fun ω => h * f ω) = h * Pr.expect f := fun f => by
        unfold FinProd.expect; rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
      rw [h1, h2, expect_cnt s v hv hfr (base_at s x), hvb, hvh])
  refine ⟨t ω, W', hSt', htle ω, htsym ω, ?_⟩
  have h1 : scount s (t ω) = q * N := by
    have h2 := cnt_balance s v hv hfr ω
    rw [hfloorR] at h2
    have h3 : ∑ x ∈ region (some s) false, sgn x * (cnt s v hv hfr x ω : ℝ) =
        (scount s (t ω) : ℝ) := by
      unfold scount
      push_cast
      refine sum_congr rfl fun x hx => ?_
      simp only [ht, base_self (mem_reg.1 hx)]
      unfold sgn; split_ifs <;> ring
    rw [h3] at h2
    exact_mod_cast h2
  exact ⟨N, h1⟩

end Combined.Proofs.Cr
