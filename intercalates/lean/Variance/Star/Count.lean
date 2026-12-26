module

public import Variance.Star.Petals

@[expose] public section

/-!
# Counting the extraction sequences

`CA q r w H`: the sum of the weights `w` of the sets obtained from `H` by `r` steps; a step adds an entry `e` and then `q`
petals of `e`, one at a time, none of which is contained in the current set.

* `CA_good`: with weights `≤ (3/n)^|H|` on the compatible sets, a step costs a factor at most `4 n² 63^q`;
* `CA_lower`: if every small `H ⊆ R` leaves an entry with `q` petals outside `H`, there are at least `(q!)^r` sequences
  inside `R`.
-/

namespace Variance.Star

open Finset Equiv Intercalates
open Schedules (Kern)

variable {n T : ℕ} {D : Finset (Fin n)} {H R : Finset (Ent n)}

/-- `m` petals of `e`. -/
noncomputable def CB (T : ℕ) (D : Finset (Fin n)) (e : Ent n) : ℕ → (Finset (Ent n) → ℝ) → Finset (Ent n) → ℝ
  | 0, w, H => w H
  | m + 1, w, H => ∑ x ∈ (Un T D).filter (fun x => Vld e x ∧ ¬pet e x ⊆ H), CB T D e m w (H ∪ pet e x)

/-- `r` entries with `q` petals each. -/
noncomputable def CA (T : ℕ) (D : Finset (Fin n)) (q : ℕ) : ℕ → (Finset (Ent n) → ℝ) → Finset (Ent n) → ℝ
  | 0, w, H => w H
  | r + 1, w, H => ∑ e ∈ Un T D, CB T D e q (CA T D q r w) (insert e H)

/-! ## The weight of one petal -/

theorem count_le {S : Finset (Ent n)} {ι : Type*} [DecidableEq ι] (B : Finset ι) (f : Ent n → ι) (hf : ∀ x ∈ S, f x ∈ B)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) : S.card ≤ B.card :=
  card_le_card_of_injOn f hf inj

set_option maxHeartbeats 800000 in
/-- The total weight of the petals of `e` with a new entry is at most `63`. -/
theorem petal_sum (L : Lat T D H) (n0 : 0 < n) (hT : T ≤ n) (e : Ent n) :
    ∑ x ∈ (Un T D).filter (fun x => Vld e x ∧ ¬pet e x ⊆ H), (3 / (n : ℝ)) ^ (pet e x \ H).card ≤ 63 := by
  classical
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨k, c', s'⟩ := e
  set p : ℝ := 3 / (n : ℝ) with hp
  have p0 : 0 ≤ p := by positivity
  set a1 : Ent n → Prop := fun x => ((k, x.2.1, x.2.2) : Ent n) ∈ H with ha1
  set a2 : Ent n → Prop := fun x => ((x.1, c', x.2.2) : Ent n) ∈ H with ha2
  set a3 : Ent n → Prop := fun x => ((x.1, x.2.1, s') : Ent n) ∈ H with ha3
  have inT : ∀ x : Ent n, x ∈ Un T D → x.1 ∈ range T := fun x hx => mem_range.2 (mem_Un.1 hx).1
  -- the seven counts
  have rows : (range T).card ≤ n := by rw [card_range]; exact hT
  have two : (range T ×ˢ (univ : Finset (Fin n))).card ≤ n ^ 2 := by
    rw [card_product, card_range, card_univ, Fintype.card_fin, sq]; exact Nat.mul_le_mul_right _ hT
  have N0 : ((Un T D).card : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : (Un T D).card ≤ n ^ 3 := by
      unfold Un
      rw [card_product, card_product, card_range, card_univ, Fintype.card_fin]
      have : D.card ≤ n := (card_le_univ D).trans (Fintype.card_fin n).le
      calc T * (D.card * n) ≤ n * (n * n) := Nat.mul_le_mul hT (Nat.mul_le_mul_right _ this)
        _ = n ^ 3 := by ring
    exact_mod_cast this
  have N1 : (((Un T D).filter a1).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (count_le _ (fun x : Ent n => (x.1, x.2.1)) (fun x hx => mem_product.2
      ⟨inT x (mem_filter.1 hx).1, mem_univ _⟩) fun x hx y hy q => by
        obtain ⟨i, c, s⟩ := x; obtain ⟨j, d, r⟩ := y
        simp only [Prod.mk.injEq] at q
        obtain ⟨rfl, rfl⟩ := q
        exact congrArg (fun z => ((i, c, z) : Ent n)) (L.cell _ _ _ _ (mem_filter.1 hx).2 (mem_filter.1 hy).2)).trans two
  have N2 : (((Un T D).filter a2).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (count_le _ (fun x : Ent n => (x.1, x.2.1)) (fun x hx => mem_product.2
      ⟨inT x (mem_filter.1 hx).1, mem_univ _⟩) fun x hx y hy q => by
        obtain ⟨i, c, s⟩ := x; obtain ⟨j, d, r⟩ := y
        simp only [Prod.mk.injEq] at q
        obtain ⟨rfl, rfl⟩ := q
        exact congrArg (fun z => ((i, c, z) : Ent n)) (L.cell _ _ _ _ (mem_filter.1 hx).2 (mem_filter.1 hy).2)).trans two
  have N3 : (((Un T D).filter a3).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (count_le _ (fun x : Ent n => (x.1, x.2.2)) (fun x hx => mem_product.2
      ⟨inT x (mem_filter.1 hx).1, mem_univ _⟩) fun x hx y hy q => by
        obtain ⟨i, c, s⟩ := x; obtain ⟨j, d, r⟩ := y
        simp only [Prod.mk.injEq] at q
        obtain ⟨rfl, rfl⟩ := q
        exact congrArg (fun z => ((i, z, s) : Ent n)) (L.rsym _ _ _ _ (mem_filter.1 hx).2 (mem_filter.1 hy).2)).trans two
  have un : (univ : Finset (Fin n)).card ≤ n := (card_univ.trans (Fintype.card_fin n)).le
  have N12 : (((Un T D).filter fun x => a1 x ∧ a2 x).card : ℝ) ≤ n := by
    exact_mod_cast (count_le univ (fun x : Ent n => x.2.2) (fun x _ => mem_univ _) fun x hx y hy q => by
        obtain ⟨i, c, s⟩ := x; obtain ⟨j, d, r⟩ := y
        obtain ⟨-, x1, x2⟩ := mem_filter.1 hx
        obtain ⟨-, y1, y2⟩ := mem_filter.1 hy
        simp only [ha1, ha2] at q x1 x2 y1 y2
        subst q
        rw [L.rsym _ _ _ _ x1 y1, L.csym _ _ _ _ x2 y2]).trans un
  have N13 : (((Un T D).filter fun x => a1 x ∧ a3 x).card : ℝ) ≤ n := by
    exact_mod_cast (count_le univ (fun x : Ent n => x.2.1) (fun x _ => mem_univ _) fun x hx y hy q => by
        obtain ⟨i, c, s⟩ := x; obtain ⟨j, d, r⟩ := y
        obtain ⟨-, x1, x2⟩ := mem_filter.1 hx
        obtain ⟨-, y1, y2⟩ := mem_filter.1 hy
        simp only [ha1, ha3] at q x1 x2 y1 y2
        subst q
        rw [L.cell _ _ _ _ x1 y1, L.csym _ _ _ _ x2 y2]).trans un
  have N23 : (((Un T D).filter fun x => a2 x ∧ a3 x).card : ℝ) ≤ n := by
    exact_mod_cast (count_le (range T) (fun x : Ent n => x.1) (fun x hx => inT x (mem_filter.1 hx).1)
      fun x hx y hy q => by
        obtain ⟨i, c, s⟩ := x; obtain ⟨j, d, r⟩ := y
        obtain ⟨-, x1, x2⟩ := mem_filter.1 hx
        obtain ⟨-, y1, y2⟩ := mem_filter.1 hy
        simp only [ha2, ha3] at q x1 x2 y1 y2
        subst q
        rw [L.cell _ _ _ _ x1 y1, L.rsym _ _ _ _ x2 y2]).trans rows
  -- one petal
  have each : ∀ x ∈ (Un T D).filter (fun x => Vld (k, c', s') x ∧ ¬pet (k, c', s') x ⊆ H),
      p ^ (pet (k, c', s') x \ H).card ≤ p ^ 3 + (p ^ 2 * (if a1 x then 1 else 0) + p ^ 2 * (if a2 x then 1 else 0) +
        p ^ 2 * (if a3 x then 1 else 0)) + (p * (if a1 x ∧ a2 x then 1 else 0) + p * (if a1 x ∧ a3 x then 1 else 0) +
        p * (if a2 x ∧ a3 x then 1 else 0)) := by
    intro x hx
    obtain ⟨-, v, ns⟩ := mem_filter.1 hx
    rw [card_pet_sdiff v]
    rw [pet_subset] at ns
    have b1 : (((k, c', s') : Ent n).1, x.2.1, x.2.2) ∈ H ↔ a1 x := Iff.rfl
    have b2 : (x.1, ((k, c', s') : Ent n).2.1, x.2.2) ∈ H ↔ a2 x := Iff.rfl
    have b3 : (x.1, x.2.1, ((k, c', s') : Ent n).2.2) ∈ H ↔ a3 x := Iff.rfl
    simp only [b1, b2, b3] at ns ⊢
    have p2 : 0 ≤ p ^ 2 := by positivity
    have p3 : 0 ≤ p ^ 3 := by positivity
    by_cases h1 : a1 x <;> by_cases h2 : a2 x <;> by_cases h3 : a3 x <;>
      simp only [h1, h2, h3, and_self, not_true_eq_false, if_true, if_false, and_true, true_and, and_false, false_and,
        mul_one, mul_zero, add_zero, zero_add, pow_one, pow_zero, not_false_eq_true] at ns ⊢ <;>
      norm_num <;> linarith
  refine (sum_le_sum each).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => by positivity).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul]
  have m0 := mul_le_mul_of_nonneg_right N0 (show 0 ≤ p ^ 3 by positivity)
  have m1 := mul_le_mul_of_nonneg_left N1 (show 0 ≤ p ^ 2 by positivity)
  have m2 := mul_le_mul_of_nonneg_left N2 (show 0 ≤ p ^ 2 by positivity)
  have m3 := mul_le_mul_of_nonneg_left N3 (show 0 ≤ p ^ 2 by positivity)
  have m12 := mul_le_mul_of_nonneg_left N12 p0
  have m13 := mul_le_mul_of_nonneg_left N13 p0
  have m23 := mul_le_mul_of_nonneg_left N23 p0
  have e3 : (n : ℝ) ^ 3 * p ^ 3 = 27 := by rw [hp]; field_simp; norm_num
  have e2 : p ^ 2 * (n : ℝ) ^ 2 = 9 := by rw [hp]; field_simp; norm_num
  have e1 : p * (n : ℝ) = 3 := by rw [hp]; field_simp
  rw [e3] at m0
  rw [e2] at m1 m2 m3
  rw [e1] at m12 m13 m23
  linarith

/-! ## The upper bound -/

/-- Weights carried by the compatible sets. -/
structure Gd (T : ℕ) (D : Finset (Fin n)) (K : ℝ) (w : Finset (Ent n) → ℝ) : Prop where
  nn : ∀ H, 0 ≤ w H
  bad : ∀ H, ¬Lat T D H → w H = 0
  le : ∀ H, Lat T D H → w H ≤ K * (3 / (n : ℝ)) ^ H.card

theorem CB_good (n0 : 0 < n) (hT : T ≤ n) (e : Ent n) {w : Finset (Ent n) → ℝ} {K : ℝ} (K0 : 0 ≤ K) (g : Gd T D K w) :
    ∀ m, Gd T D (63 ^ m * K) (CB T D e m w) := by
  intro m
  induction m with
  | zero => rw [pow_zero, one_mul]; exact g
  | succ m ih =>
    refine ⟨fun H => sum_nonneg fun x _ => ih.nn _, fun H L => sum_eq_zero fun x _ => ih.bad _ fun L' =>
      L (L'.mono subset_union_left), fun H L => ?_⟩
    have p0 : 0 ≤ 3 / (n : ℝ) := by positivity
    have each : ∀ x ∈ (Un T D).filter (fun x => Vld e x ∧ ¬pet e x ⊆ H), CB T D e m w (H ∪ pet e x) ≤
        63 ^ m * K * (3 / (n : ℝ)) ^ H.card * (3 / (n : ℝ)) ^ (pet e x \ H).card := by
      intro x _
      by_cases L' : Lat T D (H ∪ pet e x)
      · refine (ih.le _ L').trans (le_of_eq ?_)
        have c : (H ∪ pet e x).card = H.card + (pet e x \ H).card := by
          rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
        rw [c, pow_add]; ring
      · rw [ih.bad _ L']; positivity
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (petal_sum L n0 hT e) (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ]; ring

theorem CA_good (n0 : 0 < n) (hT : T ≤ n) (q : ℕ) {w : Finset (Ent n) → ℝ} (g : Gd T D 1 w) :
    ∀ r, Gd T D ((4 * (n : ℝ) ^ 2 * 63 ^ q) ^ r) (CA T D q r w) := by
  intro r
  induction r with
  | zero => rw [pow_zero]; exact g
  | succ r ih =>
    set Λ : ℝ := 4 * (n : ℝ) ^ 2 * 63 ^ q with hΛ
    have nR : (0 : ℝ) < n := by exact_mod_cast n0
    have step := fun e : Ent n => CB_good (D := D) n0 hT e (by positivity) ih q
    refine ⟨fun H => sum_nonneg fun e _ => (step e).nn _, fun H L => sum_eq_zero fun e _ => (step e).bad _ fun L' =>
      L (L'.mono (subset_insert _ _)), fun H L => ?_⟩
    set p : ℝ := 3 / (n : ℝ) with hp
    have p0 : 0 ≤ p := by positivity
    set X : ℝ := 63 ^ q * Λ ^ r * p ^ H.card with hX
    have X0 : 0 ≤ X := by positivity
    have each : ∀ e ∈ Un T D, CB T D e q (CA T D q r w) (insert e H) ≤ X * (if e ∈ H then 1 else 0) + X * p := by
      intro e _
      by_cases L' : Lat T D (insert e H)
      swap
      · rw [(step e).bad _ L']; positivity
      refine ((step e).le _ L').trans ?_
      by_cases eH : e ∈ H
      · rw [insert_eq_of_mem eH, if_pos eH, mul_one]
        exact le_add_of_nonneg_right (by positivity)
      · rw [card_insert_of_notMem eH, if_neg eH, mul_zero, zero_add, pow_succ, hX]
        exact le_of_eq (by ring)
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul]
    have c1 : (((Un T D).filter fun e => e ∈ H).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : ((Un T D).filter fun e => e ∈ H).card ≤ H.card := card_le_card fun x hx => (mem_filter.1 hx).2
      exact_mod_cast this.trans (L.card_le hT)
    have c2 : ((Un T D).card : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : (Un T D).card ≤ n ^ 3 := by
        unfold Un
        rw [card_product, card_product, card_range, card_univ, Fintype.card_fin]
        have : D.card ≤ n := (card_le_univ D).trans (Fintype.card_fin n).le
        calc T * (D.card * n) ≤ n * (n * n) := Nat.mul_le_mul hT (Nat.mul_le_mul_right _ this)
          _ = n ^ 3 := by ring
      exact_mod_cast this
    have m1 := mul_le_mul_of_nonneg_left c1 X0
    have m2 := mul_le_mul_of_nonneg_right c2 (show 0 ≤ X * p by positivity)
    have e2 : (n : ℝ) ^ 3 * (X * p) = 3 * (X * (n : ℝ) ^ 2) := by rw [hp]; field_simp
    have e3 : Λ ^ (r + 1) * p ^ H.card = 4 * (X * (n : ℝ) ^ 2) := by rw [hX, pow_succ, hΛ]; ring
    rw [e2] at m2
    rw [e3]
    linarith

/-! ## The lower bound -/

theorem CB_nonneg (e : Ent n) {w : Finset (Ent n) → ℝ} (hw : ∀ H, 0 ≤ w H) : ∀ m H, 0 ≤ CB T D e m w H := by
  intro m
  induction m with
  | zero => exact hw
  | succ m ih => exact fun H => sum_nonneg fun x _ => ih _

theorem CA_nonneg (q : ℕ) {w : Finset (Ent n) → ℝ} (hw : ∀ H, 0 ≤ w H) : ∀ r H, 0 ≤ CA T D q r w H := by
  intro r
  induction r with
  | zero => exact hw
  | succ r ih => exact fun H => sum_nonneg fun e _ => CB_nonneg e ih _ _

theorem CB_lower (L : Lat T D R) (e : Ent n) {w : Finset (Ent n) → ℝ} (hw : ∀ H, 0 ≤ w H) {v : ℝ} (v0 : 0 ≤ v) :
    ∀ (m : ℕ) (H P : Finset (Ent n)), P ⊆ Un T D → (∀ x ∈ P, Vld e x ∧ pet e x ⊆ R ∧ ¬pet e x ⊆ H) → m ≤ P.card →
      H ⊆ R → (∀ H', H ⊆ H' → H' ⊆ R → H'.card ≤ H.card + 3 * m → v ≤ w H') →
        (m.factorial : ℝ) * v ≤ CB T D e m w H := by
  intro m
  induction m with
  | zero =>
    intro H P _ _ _ HR hv
    rw [Nat.factorial_zero, Nat.cast_one, one_mul]
    exact hv H Subset.rfl HR (by omega)
  | succ m ih =>
    intro H P PU hP hm HR hv
    have sub : P ⊆ (Un T D).filter (fun x => Vld e x ∧ ¬pet e x ⊆ H) := fun x hx =>
      mem_filter.2 ⟨PU hx, (hP x hx).1, (hP x hx).2.2⟩
    have each : ∀ x ∈ P, (m.factorial : ℝ) * v ≤ CB T D e m w (H ∪ pet e x) := by
      intro x hx
      obtain ⟨vx, xR, nx⟩ := hP x hx
      refine ih (H ∪ pet e x) (P.erase x) ((erase_subset _ _).trans PU) (fun y hy => ?_) ?_ (union_subset HR xR) ?_
      · obtain ⟨yx, yP⟩ := mem_erase.1 hy
        obtain ⟨vy, yR, ny⟩ := hP y yP
        refine ⟨vy, yR, fun q => ny fun z hz => ?_⟩
        rcases mem_union.1 (q hz) with h | h
        · exact h
        · exact absurd h (disjoint_left.1 (pet_disjoint L vy vx yR xR yx) hz)
      · rw [card_erase_of_mem hx]; omega
      · intro H' h1 h2 h3
        refine hv H' (subset_union_left.trans h1) h2 (h3.trans ?_)
        have := card_union_le H (pet e x)
        have := card_pet_le e x
        omega
    have s : ((P.card : ℝ)) * ((m.factorial : ℝ) * v) ≤ CB T D e (m + 1) w H := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ each).trans ?_
      exact sum_le_sum_of_subset_of_nonneg sub fun x _ _ => CB_nonneg e hw _ _
    refine le_trans ?_ s
    rw [Nat.factorial_succ]
    push_cast
    have : ((m : ℝ) + 1) ≤ P.card := by exact_mod_cast hm
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right this (by positivity)

/-- `h0`: as long as `|H| < h0`, some entry of `R` has `q` petals in `R` which are not contained in `H`. -/
theorem CA_lower (L : Lat T D R) (q : ℕ) {h0 : ℝ}
    (star : ∀ H ⊆ R, (H.card : ℝ) < h0 → ∃ e ∈ R, ∃ P ⊆ Un T D, q ≤ P.card ∧
      ∀ x ∈ P, Vld e x ∧ pet e x ⊆ R ∧ ¬pet e x ⊆ H) :
    ∀ (r : ℕ) (H : Finset (Ent n)), H ⊆ R → (∀ j < r, (H.card : ℝ) + j * (3 * q + 1) < h0) →
      (q.factorial : ℝ) ^ r ≤ CA T D q r (fun H => if H ⊆ R then 1 else 0) H := by
  intro r
  have w0 : ∀ H : Finset (Ent n), (0 : ℝ) ≤ if H ⊆ R then 1 else 0 := fun H => by split_ifs <;> norm_num
  induction r with
  | zero =>
    intro H HR _
    rw [pow_zero]
    exact le_of_eq (if_pos HR).symm
  | succ r ih =>
    intro H HR small
    obtain ⟨e, eR, P, PU, Pq, hP⟩ := star H HR (by have := small 0 (by omega); simpa using this)
    have main : (q.factorial : ℝ) * (q.factorial : ℝ) ^ r ≤
        CB T D e q (CA T D q r fun H => if H ⊆ R then 1 else 0) (insert e H) := by
      refine CB_lower L e (CA_nonneg q w0 r) (by positivity) q (insert e H) P PU (fun x hx => ?_) Pq
        (insert_subset eR HR) fun H' h1 h2 h3 => ih H' h2 fun j hj => ?_
      · obtain ⟨v, xR, nx⟩ := hP x hx
        refine ⟨v, xR, fun s => nx fun z hz => ?_⟩
        rcases mem_insert.1 (s hz) with rfl | h
        · exact absurd hz (notMem_pet v)
        · exact h
      · have c := small (j + 1) (by omega)
        have c1 : (H'.card : ℝ) ≤ H.card + 1 + 3 * q := by
          have := card_insert_le e H
          exact_mod_cast (show H'.card ≤ H.card + 1 + 3 * q by omega)
        push_cast at c
        nlinarith
    rw [pow_succ']
    refine main.trans ?_
    exact single_le_sum (f := fun e => CB T D e q (CA T D q r fun H => if H ⊆ R then 1 else 0) (insert e H))
      (fun e _ => CB_nonneg e (CA_nonneg q w0 r) _ _) (L.sub eR)

/-! ## The expectation -/

theorem E_CB (K : Kern (Perm (Fin n))) (e : Ent n) (N : ℕ) (w : List (Perm (Fin n)) → Finset (Ent n) → ℝ) :
    ∀ (m : ℕ) (H : Finset (Ent n)),
      K.E N (fun h => CB T D e m (w h) H) [] = CB T D e m (fun H => K.E N (fun h => w h H) []) H := by
  intro m
  induction m with
  | zero => exact fun H => rfl
  | succ m ih =>
    intro H
    unfold CB
    rw [K.E_sum]
    exact sum_congr rfl fun x _ => ih _

theorem E_CA (K : Kern (Perm (Fin n))) (q N : ℕ) (w : List (Perm (Fin n)) → Finset (Ent n) → ℝ) :
    ∀ (r : ℕ) (H : Finset (Ent n)),
      K.E N (fun h => CA T D q r (w h) H) [] = CA T D q r (fun H => K.E N (fun h => w h H) []) H := by
  intro r
  induction r with
  | zero => exact fun H => rfl
  | succ r ih =>
    intro H
    unfold CA
    rw [K.E_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [E_CB K e N (fun h => CA T D q r (w h)) q (insert e H)]
    congr 1
    funext H'
    exact ih H'

/-- **The first moment** of the number of extraction sequences. -/
theorem E_CA_le (hn : 1000 ≤ n) (hT : 1000 * T ≤ n) (hD : 2 * D.card ≤ n) (q r : ℕ) :
    (qKern n).E T (fun h => CA T D q r (fun H => if H ⊆ gr T D h then 1 else 0) ∅) [] ≤
      (4 * (n : ℝ) ^ 2 * 63 ^ q) ^ r := by
  rw [E_CA (qKern n) q T fun h H => if H ⊆ gr T D h then 1 else 0]
  have g : Gd T D 1 (fun H => (qKern n).E T (fun h => if H ⊆ gr T D h then (1 : ℝ) else 0) []) := by
    refine ⟨fun H => (qKern n).E_nonneg fun h => by split_ifs <;> norm_num, fun H L => ?_, fun H L => ?_⟩
    · refine (E_congr_rect (T := T) (by omega) (g := fun _ => (0 : ℝ)) T [] rect_nil (by simp) fun l hl sl => ?_).trans
        ((qKern n).E_const T (0 : ℝ) _)
      rw [List.nil_append] at sl ⊢
      exact if_neg fun q => L ((lat_gr sl hl).mono q)
    · rw [one_mul]; exact spread_gr hn hT hD L
  have c := (CA_good (by omega) (by omega) q g r).le ∅
    ⟨empty_subset _, by simp, by simp, by simp⟩
  rwa [card_empty, pow_zero, mul_one] at c

end Variance.Star
