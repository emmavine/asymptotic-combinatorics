module

public import GrayFine.Completion.Fields

/-!
# Rerouting along paths of seven edges, (2.5)

The entry `θ` of an edge `u v`, `v = u^i`, is replaced by `θ, -θ, …, θ` on the edges of the path
`u, u^j, u^jk, u^jkl, v^jkl, v^kl, v^l, v`, averaged over the triples `(j,k,l)` for which all edges are allowed.
-/

@[expose] public section

open Finset SimpleGraph
open RuskeySavage (V)
open RuskeySavage renaming flip → fl
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}

/-- The seven edges of the path from `u` to `u^i` with the directions `j, k, l`. -/
def SevenPath (E : V d → Fin d → Prop) (u : V d) (i j k l : Fin d) : Prop :=
  E u j ∧ E (fl j u) k ∧ E (fl k (fl j u)) l ∧ E (fl l (fl k (fl j u))) i ∧
    E (fl l (fl k (fl i u))) j ∧ E (fl l (fl i u)) k ∧ E (fl i u) l

/-- The allowed triples. -/
def goodT (E : V d → Fin d → Prop) (u : V d) (i : Fin d) : Finset (Fin d × Fin d × Fin d) :=
  univ.filter fun t => SevenPath E u i t.1 t.2.1 t.2.2

namespace Seven

variable (a : V d → Fin d → Fin d → Fin d → Fin d → ℝ)

def g1 (y : V d) (m : Fin d) : ℝ := ∑ i, ∑ k, ∑ l, a y i m k l
def g2 (y : V d) (m : Fin d) : ℝ := ∑ i, ∑ j, ∑ l, a (fl j y) i j m l
def g3 (y : V d) (m : Fin d) : ℝ := ∑ i, ∑ j, ∑ k, a (fl j (fl k y)) i j k m
def g4 (y : V d) (m : Fin d) : ℝ := ∑ j, ∑ k, ∑ l, a (fl j (fl k (fl l y))) m j k l
def g5 (y : V d) (m : Fin d) : ℝ := ∑ i, ∑ k, ∑ l, a (fl i (fl k (fl l y))) i m k l
def g6 (y : V d) (m : Fin d) : ℝ := ∑ i, ∑ j, ∑ l, a (fl i (fl l y)) i j m l
def g7 (y : V d) (m : Fin d) : ℝ := ∑ i, ∑ j, ∑ k, a (fl i y) i j k m

def both (g : V d → Fin d → ℝ) : Field d := fun y m => g y m + g (fl m y) m

lemma both_symm (g : V d → Fin d → ℝ) : Symm (both g) := fun y m => by simp [both, add_comm]

/-- The six edges other than the middle one. -/
def side : Field d := both (g1 a) - both (g2 a) + both (g3 a) + both (g5 a) - both (g6 a) + both (g7 a)

lemma side_symm : Symm (side a) :=
  ((((both_symm _).sub (both_symm _)).add (both_symm _)).add (both_symm _)).sub (both_symm _) |>.add (both_symm _)

section sums

variable {α M : Type*} [Fintype α] [AddCommMonoid M]

lemma rot2 (f : α → α → α → α → M) : ∑ m, ∑ i, ∑ k, ∑ l, f i m k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := sum_comm

lemma rot3 (f : α → α → α → α → M) : ∑ m, ∑ i, ∑ j, ∑ l, f i j m l = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma rot4 (f : α → α → α → α → M) : ∑ m, ∑ i, ∑ j, ∑ k, f i j k m = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

end sums

lemma bd_both (g : V d → Fin d → ℝ) (y : V d) : bd (both g) y = ∑ m, g y m + ∑ m, g (fl m y) m := by
  simp [bd, both, sum_add_distrib]

/-- The sums at the inner vertices of the paths cancel. -/
theorem bd_total (y : V d) :
    bd (side a) y - bd (both (g4 a)) y = ∑ i, ∑ j, ∑ k, ∑ l, a y i j k l + ∑ i, ∑ j, ∑ k, ∑ l, a (fl i y) i j k l := by
  simp only [side, bd_add, bd_sub, bd_both]
  have e1 : ∑ m, g1 a y m = ∑ i, ∑ j, ∑ k, ∑ l, a y i j k l := rot2 fun i j k l => a y i j k l
  have e1' : ∑ m, g1 a (fl m y) m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl j y) i j k l := rot2 fun i j k l => a (fl j y) i j k l
  have e2 : ∑ m, g2 a y m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl j y) i j k l := rot3 fun i j k l => a (fl j y) i j k l
  have e2' : ∑ m, g2 a (fl m y) m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl j (fl k y)) i j k l :=
    rot3 fun i j k l => a (fl j (fl k y)) i j k l
  have e3 : ∑ m, g3 a y m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl j (fl k y)) i j k l := rot4 fun i j k l => a (fl j (fl k y)) i j k l
  have e3' : ∑ m, g3 a (fl m y) m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl j (fl k (fl l y))) i j k l :=
    rot4 fun i j k l => a (fl j (fl k (fl l y))) i j k l
  have e4 : ∑ m, g4 a y m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl j (fl k (fl l y))) i j k l := rfl
  have e4' : ∑ m, g4 a (fl m y) m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl j (fl k (fl l (fl i y)))) i j k l := rfl
  have e5 : ∑ m, g5 a y m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl i (fl k (fl l y))) i j k l :=
    rot2 fun i j k l => a (fl i (fl k (fl l y))) i j k l
  have e5' : ∑ m, g5 a (fl m y) m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl j (fl k (fl l (fl i y)))) i j k l := by
    refine (rot2 fun i j k l => a (fl i (fl k (fl l (fl j y)))) i j k l).trans ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    congr 1
    rw [flip_comm l j, flip_comm k j, flip_comm i j, flip_comm l i, flip_comm k i]
  have e6 : ∑ m, g6 a y m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl i (fl l y)) i j k l := rot3 fun i j k l => a (fl i (fl l y)) i j k l
  have e6' : ∑ m, g6 a (fl m y) m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl i (fl k (fl l y))) i j k l := by
    refine (rot3 fun i j k l => a (fl i (fl l (fl k y))) i j k l).trans ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [flip_comm l k]
  have e7 : ∑ m, g7 a y m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl i y) i j k l := rot4 fun i j k l => a (fl i y) i j k l
  have e7' : ∑ m, g7 a (fl m y) m = ∑ i, ∑ j, ∑ k, ∑ l, a (fl i (fl l y)) i j k l :=
    rot4 fun i j k l => a (fl i (fl l y)) i j k l
  rw [e1, e1', e2, e2', e3, e3', e4, e4', e5, e5', e6, e6', e7, e7']
  ring

variable {a}

/-- All amounts are controlled by the incident sums of `θ`. -/
theorem side_bound {θ : Field d} (hθ : Symm θ) {M b : ℝ} (hM : IncLe θ M) (hb : 0 ≤ b)
    (ha : ∀ u i j k l, |a u i j k l| ≤ b * |θ u i|) (y : V d) (m : Fin d) : |side a y m| ≤ 12 * (b * d ^ 2 * M) := by
  -- a sum over a direction `i` and two free directions
  have key : ∀ f : Fin d → Fin d → Fin d → ℝ, (∀ p q, ∃ w, ∀ i, |f i p q| ≤ b * |θ w i|) →
      |∑ i, ∑ p, ∑ q, f i p q| ≤ b * d ^ 2 * M := by
    intro f hf
    calc |∑ i, ∑ p, ∑ q, f i p q| ≤ ∑ i, ∑ p, ∑ q, |f i p q| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun p _ => abs_sum_le_sum_abs _ _))
      _ = ∑ p, ∑ q, ∑ i, |f i p q| := by
          rw [sum_comm]
          exact sum_congr rfl fun p _ => sum_comm
      _ ≤ ∑ _p : Fin d, ∑ _q : Fin d, b * M := by
          refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
          obtain ⟨w, hw⟩ := hf p q
          refine (sum_le_sum fun i _ => hw i).trans ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hM w) hb
      _ = b * d ^ 2 * M := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hs : ∀ (w : V d) i, |θ (fl i w) i| = |θ w i| := fun w i => by rw [hθ]
  have k1 : ∀ y, |g1 a y m| ≤ b * d ^ 2 * M := fun y => key _ fun k l => ⟨y, fun i => ha _ _ _ _ _⟩
  have k2 : ∀ y, |g2 a y m| ≤ b * d ^ 2 * M := fun y => key _ fun j l => ⟨fl j y, fun i => ha _ _ _ _ _⟩
  have k3 : ∀ y, |g3 a y m| ≤ b * d ^ 2 * M := fun y => key _ fun j k => ⟨fl j (fl k y), fun i => ha _ _ _ _ _⟩
  have k5 : ∀ y, |g5 a y m| ≤ b * d ^ 2 * M := fun y => key _ fun k l => ⟨fl k (fl l y), fun i => hs (fl k (fl l y)) i ▸ ha _ _ _ _ _⟩
  have k6 : ∀ y, |g6 a y m| ≤ b * d ^ 2 * M := fun y => key _ fun j l => ⟨fl l y, fun i => hs (fl l y) i ▸ ha _ _ _ _ _⟩
  have k7 : ∀ y, |g7 a y m| ≤ b * d ^ 2 * M := fun y => key _ fun j k => ⟨y, fun i => hs y i ▸ ha _ _ _ _ _⟩
  simp only [side, both, Pi.add_apply, Pi.sub_apply]
  have h := fun y => And.intro (abs_le.mp (k1 y)) (And.intro (abs_le.mp (k2 y)) (And.intro (abs_le.mp (k3 y))
    (And.intro (abs_le.mp (k5 y)) (And.intro (abs_le.mp (k6 y)) (abs_le.mp (k7 y))))))
  obtain ⟨p1, p2, p3, p5, p6, p7⟩ := h y
  obtain ⟨q1, q2, q3, q5, q6, q7⟩ := h (fl m y)
  rw [abs_le]
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2,
    q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2]

/-- The new field lives on the allowed edges. -/
theorem support {E : V d → Fin d → Prop} (hE : ∀ v i, E (fl i v) i ↔ E v i)
    (ha : ∀ u i j k l, a u i j k l ≠ 0 → SevenPath E u i j k l) {y : V d} {m : Fin d} (h : ¬ E y m) :
    side a y m = 0 ∧ both (g4 a) y m = 0 := by
  have h' : ¬ E (fl m y) m := fun e => h ((hE y m).mp e)
  have hz : ∀ u i j k l, ¬ SevenPath E u i j k l → a u i j k l = 0 := fun u i j k l hn => by_contra fun e => hn (ha _ _ _ _ _ e)
  have key : ∀ y, ¬ E y m → g1 a y m = 0 ∧ g2 a y m = 0 ∧ g3 a y m = 0 ∧ g4 a y m = 0 ∧ g5 a y m = 0 ∧ g6 a y m = 0 ∧
      g7 a y m = 0 := by
    intro y hy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => hz _ _ _ _ _ fun hp => hy ?_
    · exact hp.1
    · simpa using hp.2.1
    · simpa using hp.2.2.1
    · simpa using hp.2.2.2.1
    · simpa using hp.2.2.2.2.1
    · simpa using hp.2.2.2.2.2.1
    · simpa using hp.2.2.2.2.2.2
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := key y h
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := key (fl m y) h'
  simp [side, both, p1, p2, p3, p4, p5, p6, p7, q1, q2, q3, q4, q5, q6, q7]

end Seven

/-- **Rerouting.** The entries of `θ` are moved to the allowed edges. The field `o` has small entries, and `p` collects the
middle edges, with explicit nonnegative weights and the opposite sign. -/
theorem reroute {E : V d → Fin d → Prop} (hE : ∀ v i, E (fl i v) i ↔ E v i) {θ : Field d} (hθ : Symm θ) {M c : ℝ}
    (hM : IncLe θ M) (hc : 0 < c) (hΩ : ∀ u i, θ u i ≠ 0 → c ≤ (goodT E u i).card) :
    ∃ (o p : Field d) (K : V d → Fin d → Fin d → Fin d → Fin d → ℝ), Symm o ∧ Symm p ∧
      (∀ v i, ¬ E v i → o v i = 0 ∧ p v i = 0) ∧ (∀ v, bd o v + bd p v = bd θ v) ∧
      (∀ v i, |o v i| ≤ 6 * (d ^ 2 * M / c)) ∧ (∀ v i j k l, 0 ≤ K v i j k l ∧ K v i j k l ≤ 1 / c) ∧
      ∀ v i, p v i = -∑ j, ∑ k, ∑ l, K v i j k l * θ (fl j (fl k (fl l v))) i := by
  -- half of the weight for each of the two orientations
  let κ : V d → Fin d → Fin d → Fin d → Fin d → ℝ := fun u i j k l =>
    if θ u i ≠ 0 ∧ (j, k, l) ∈ goodT E u i then 1 / (2 * (goodT E u i).card) else 0
  have hκ : ∀ u i j k l, 0 ≤ κ u i j k l ∧ κ u i j k l ≤ 1 / (2 * c) := by
    intro u i j k l
    simp only [κ]
    split_ifs with h
    · have := hΩ u i h.1
      exact ⟨by positivity, by gcongr⟩
    · exact ⟨le_rfl, by positivity⟩
  let a : V d → Fin d → Fin d → Fin d → Fin d → ℝ := fun u i j k l => κ u i j k l * θ u i
  have hab : ∀ u i j k l, |a u i j k l| ≤ 1 / (2 * c) * |θ u i| := fun u i j k l => by
    simp only [a]
    rw [abs_mul, abs_of_nonneg (hκ u i j k l).1]
    exact mul_le_mul_of_nonneg_right (hκ u i j k l).2 (abs_nonneg _)
  have hsum : ∀ u i, ∑ j, ∑ k, ∑ l, a u i j k l = θ u i / 2 := by
    intro u i
    by_cases h : θ u i = 0
    · simp [a, h]
    have hpos : (0 : ℝ) < (goodT E u i).card := hc.trans_le (hΩ u i h)
    have e : ∑ j, ∑ k, ∑ l, a u i j k l =
        ∑ t : Fin d × Fin d × Fin d, if t ∈ goodT E u i then 1 / (2 * ((goodT E u i).card : ℝ)) * θ u i else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      simp only [a, κ, h, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp
    rw [e, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  have hsupp : ∀ u i j k l, a u i j k l ≠ 0 → SevenPath E u i j k l := by
    intro u i j k l h
    by_contra hn
    apply h
    have : (j, k, l) ∉ goodT E u i := fun hm => hn (mem_filter.mp hm).2
    simp [a, κ, this]
  refine ⟨Seven.side a, -(Seven.both (Seven.g4 a)), fun y m j k l =>
    κ (fl j (fl k (fl l y))) m j k l + κ (fl j (fl k (fl l (fl m y)))) m j k l, Seven.side_symm a, fun v i => ?_,
    fun v i h => ?_, fun v => ?_, fun v i => ?_, fun v i j k l => ⟨?_, ?_⟩, fun v i => ?_⟩
  · simp only [Pi.neg_apply, Seven.both_symm _ v i]
  · have := Seven.support hE hsupp h
    exact ⟨this.1, by simp [this.2]⟩
  · have h := Seven.bd_total a v
    have e : bd (-(Seven.both (Seven.g4 a))) v = -bd (Seven.both (Seven.g4 a)) v := by simp [bd]
    rw [e, ← sub_eq_add_neg, h]
    simp_rw [hsum, hθ _ _]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  · refine (Seven.side_bound hθ hM (by positivity) hab v i).trans (le_of_eq ?_)
    field_simp
    ring
  · exact add_nonneg (hκ _ _ _ _ _).1 (hκ _ _ _ _ _).1
  · refine (add_le_add (hκ _ _ _ _ _).2 (hκ _ _ _ _ _).2).trans (le_of_eq ?_)
    field_simp
    norm_num
  · simp only [Pi.neg_apply, Seven.both, Seven.g4]
    rw [← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [a]
    have : θ (fl j (fl k (fl l (fl i v)))) i = θ (fl j (fl k (fl l v))) i := by
      rw [flip_comm l i, flip_comm k i, flip_comm j i, hθ]
    rw [this]
    ring

end GrayFine
