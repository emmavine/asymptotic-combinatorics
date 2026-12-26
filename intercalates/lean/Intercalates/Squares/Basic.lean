module

public import Intercalates.Process

@[expose] public section

/-!
# Identities for the 4-cycles of `F`

`fr` is the indicator of `F` (the used cells), `c2` the codegree of two columns, `p3` the number of paths with three edges
from a column to a symbol, `tr4 = ∑ c2²`. Everything here is exact:

* `four_squares`: `4 K = tr4 - 2 n t² + n t`;
* `squares_snoc`: `K' = K + ∑_c p3 (c, a c) + V*`;
* `sum_p3`: `∑_{e ∈ G} p3 e = n t³ - tr4`;
* `card_quads`: the number of ordered configurations of `V*` is `n² t² - 2 n t³ + tr4` (identity (4)).
-/

namespace Intercalates.Squares

open Finset Equiv

variable {n t : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]

/-- The indicator of `F`. -/
noncomputable def fr (G : Fin n → Fin n → Prop) [DecidableRel G] (c s : Fin n) : ℝ := if G c s then 0 else 1

/-- The codegree of two columns. -/
noncomputable def c2 (G : Fin n → Fin n → Prop) [DecidableRel G] (c d : Fin n) : ℝ := ∑ s, fr G c s * fr G d s

/-- Paths `c - s' - d - s` of `F`. -/
noncomputable def p3 (G : Fin n → Fin n → Prop) [DecidableRel G] (c s : Fin n) : ℝ := ∑ d, c2 G c d * fr G d s

noncomputable def tr4 (G : Fin n → Fin n → Prop) [DecidableRel G] : ℝ := ∑ c, ∑ d, c2 G c d ^ 2

/-- `∑_{e ∈ M} p3 e`. -/
noncomputable def Pst (G : Fin n → Fin n → Prop) [DecidableRel G] (σ : Perm (Fin n)) : ℝ := ∑ c, p3 G c (σ c)

theorem fr_nonneg (c s : Fin n) : 0 ≤ fr G c s := by unfold fr; split_ifs <;> norm_num

theorem fr_le_one (c s : Fin n) : fr G c s ≤ 1 := by unfold fr; split_ifs <;> norm_num

theorem fr_sq (c s : Fin n) : fr G c s * fr G c s = fr G c s := by unfold fr; split_ifs <;> norm_num

theorem fr_of (c s : Fin n) (g : G c s) : fr G c s = 0 := if_pos g

theorem sum_row (h : IsHost G n t) (c : Fin n) : ∑ s, fr G c s = t := by
  have e : ∀ s, fr G c s = if ¬G c s then (1 : ℝ) else 0 := fun s => by unfold fr; split_ifs <;> simp_all
  simp only [e]
  rw [sum_boole, ← h.col c]; rfl

theorem sum_col (h : IsHost G n t) (s : Fin n) : ∑ c, fr G c s = t := by
  have e : ∀ c, fr G c s = if ¬G c s then (1 : ℝ) else 0 := fun c => by unfold fr; split_ifs <;> simp_all
  simp only [e]
  rw [sum_boole, ← h.sym s]; rfl

theorem c2_eq (c d : Fin n) : c2 G c d = ((fC G c ∩ fC G d).card : ℝ) := by
  have e : fC G c ∩ fC G d = univ.filter fun s => ¬G c s ∧ ¬G d s := by
    ext s; rw [mem_inter, mem_fC, mem_fC]; simp
  rw [e, ← sum_boole]
  refine sum_congr rfl fun s _ => ?_
  unfold fr
  by_cases a : G c s <;> by_cases b : G d s <;> simp [a, b]

theorem c2_comm (c d : Fin n) : c2 G c d = c2 G d c := sum_congr rfl fun _ _ => mul_comm _ _

theorem c2_nonneg (c d : Fin n) : 0 ≤ c2 G c d := sum_nonneg fun _ _ => mul_nonneg (fr_nonneg _ _) (fr_nonneg _ _)

theorem p3_nonneg (c s : Fin n) : 0 ≤ p3 G c s := sum_nonneg fun _ _ => mul_nonneg (c2_nonneg _ _) (fr_nonneg _ _)

theorem c2_self (h : IsHost G n t) (c : Fin n) : c2 G c c = t := by
  unfold c2; simp only [fr_sq]; exact sum_row h c

theorem sum_c2 (h : IsHost G n t) : ∑ c, ∑ d, c2 G c d = n * (t : ℝ) ^ 2 := by
  have e : ∀ c, ∑ d, c2 G c d = (t : ℝ) ^ 2 := by
    intro c
    unfold c2
    rw [sum_comm]
    simp only [← mul_sum, sum_col h]
    rw [← sum_mul, sum_row h, sq]
  simp only [e]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Unordered pairs -/

theorem sum_lt (g : Fin n → Fin n → ℝ) (sym : ∀ c d, g c d = g d c) :
    2 * ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g p.1 p.2 = (∑ c, ∑ d, g c d) - ∑ c, g c c := by
  rw [sum_filter, Fintype.sum_prod_type]
  have sw : ∑ c, ∑ d, (if c < d then g c d else 0) = ∑ c, ∑ d, if d < c then g c d else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [sym d c]
  have di : ∑ c, g c c = ∑ c, ∑ d, if c = d then g c d else 0 := by
    refine sum_congr rfl fun c _ => ?_
    rw [sum_ite_eq]; simp
  have e : (∑ c, ∑ d, g c d) - ∑ c, g c c =
      (∑ c, ∑ d, if c < d then g c d else 0) + ∑ c, ∑ d, if d < c then g c d else 0 := by
    rw [di, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rcases lt_trichotomy c d with q | q | q
    · simp [q, q.ne, q.not_gt]
    · simp [q]
    · simp [q, q.ne', q.not_gt]
  rw [e, ← sw]
  simp only
  ring

/-- `4 K = tr4 - 2 n t² + n t`. -/
theorem four_squares (h : IsHost G n t) : 4 * (squares G : ℝ) = tr4 G - 2 * n * (t : ℝ) ^ 2 + n * t := by
  set A : Fin n → Fin n → ℝ := fun c d => ∑ q ∈ univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
    (fr G c q.1 * fr G d q.1) * (fr G c q.2 * fr G d q.2) with hA
  have inner : ∀ c d, 2 * A c d = c2 G c d ^ 2 - c2 G c d := by
    intro c d
    rw [hA]
    simp only
    rw [sum_lt (fun s s' => (fr G c s * fr G d s) * (fr G c s' * fr G d s')) fun s s' => mul_comm _ _]
    congr 1
    · unfold c2; rw [sq, sum_mul_sum]
    · unfold c2
      refine sum_congr rfl fun s _ => ?_
      rw [show fr G c s * fr G d s * (fr G c s * fr G d s) = (fr G c s * fr G c s) * (fr G d s * fr G d s) by ring,
        fr_sq, fr_sq]
  have outer : (squares G : ℝ) = ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), A p.1 p.2 := by
    unfold squares
    rw [← sum_boole, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [hA]
    simp only [sum_filter]
    by_cases q : p.1 < p.2
    swap
    · rw [if_neg q]
      exact sum_eq_zero fun s _ => if_neg fun a => q a.1
    rw [if_pos q]
    refine sum_congr rfl fun s _ => ?_
    unfold fr
    by_cases a0 : s.1 < s.2 <;> by_cases a1 : G p.1 s.1 <;> by_cases a2 : G p.1 s.2 <;> by_cases a3 : G p.2 s.1 <;>
      by_cases a4 : G p.2 s.2 <;> simp [q, a0, a1, a2, a3, a4]
  have sym : ∀ c d, A c d = A d c := fun c d => by
    rw [hA]; exact sum_congr rfl fun q _ => by ring
  have two := sum_lt A sym
  rw [← outer] at two
  have e1 : 2 * ∑ c, ∑ d, A c d = tr4 G - n * (t : ℝ) ^ 2 := by
    rw [← sum_c2 h, mul_sum]
    unfold tr4
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => inner c d
  have e2 : 2 * ∑ c, A c c = n * ((t : ℝ) ^ 2 - t) := by
    rw [mul_sum]
    simp only [inner, c2_self h]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-! ## The configurations of `V*` -/

/-- `2 V*` as a sum over ordered pairs of columns. -/
theorem two_coll {σ : Perm (Fin n)} (hσ : σ ∈ matchings G) :
    2 * (coll G σ : ℝ) = ∑ c, ∑ d, fr G c (σ d) * fr G d (σ c) := by
  have e : (coll G σ : ℝ) = ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      fr G p.1 (σ p.2) * fr G p.2 (σ p.1) := by
    unfold coll
    rw [← sum_boole, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold fr
    by_cases a0 : p.1 < p.2 <;> by_cases a1 : G p.1 (σ p.2) <;> by_cases a2 : G p.2 (σ p.1) <;> simp [a0, a1, a2]
  rw [e, sum_lt (fun c d => fr G c (σ d) * fr G d (σ c)) fun c d => mul_comm _ _]
  have z : ∑ c, fr G c (σ c) * fr G c (σ c) = 0 :=
    sum_eq_zero fun c _ => by rw [fr_of c _ (mem_matchings.1 hσ c), zero_mul]
  rw [z, sub_zero]

/-- The ordered configurations: two disjoint edges of `G` whose transverse edges are in `F`. -/
def quads (G : Fin n → Fin n → Prop) [DecidableRel G] : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  univ.filter fun x => G x.1.1 x.1.2 ∧ G x.2.1 x.2.2 ∧ ¬G x.1.1 x.2.2 ∧ ¬G x.2.1 x.1.2

theorem mem_quads {x : (Fin n × Fin n) × (Fin n × Fin n)} :
    x ∈ quads G ↔ G x.1.1 x.1.2 ∧ G x.2.1 x.2.2 ∧ ¬G x.1.1 x.2.2 ∧ ¬G x.2.1 x.1.2 := by simp [quads]

theorem quads_apart {x : (Fin n × Fin n) × (Fin n × Fin n)} (hx : x ∈ quads G) : Apart x.1 x.2 := by
  obtain ⟨a, b, c, d⟩ := mem_quads.1 hx
  exact ⟨fun q => c (by rw [q]; exact b), fun q => c (by rw [← q]; exact a)⟩

theorem sum_quads (φ : (Fin n × Fin n) × (Fin n × Fin n) → ℝ) : ∑ x ∈ quads G, φ x =
    ∑ c, ∑ s, ∑ d, ∑ s', ((1 - fr G c s) * fr G d s) * ((1 - fr G d s') * fr G c s') * φ ((c, s), (d, s')) := by
  unfold quads
  rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => sum_congr rfl fun s' _ => ?_
  unfold fr
  by_cases a1 : G c s <;> by_cases a2 : G d s' <;> by_cases a3 : G c s' <;> by_cases a4 : G d s <;>
    simp [a1, a2, a3, a4]

theorem sum_gf (h : IsHost G n t) (c d : Fin n) : ∑ s, (1 - fr G c s) * fr G d s = t - c2 G c d := by
  simp only [sub_mul, one_mul, sum_sub_distrib]
  rw [sum_row h]; rfl

/-- Identity (4). -/
theorem card_quads (h : IsHost G n t) :
    ((quads G).card : ℝ) = (n : ℝ) ^ 2 * (t : ℝ) ^ 2 - 2 * n * (t : ℝ) ^ 3 + tr4 G := by
  have e : ((quads G).card : ℝ) = ∑ x ∈ quads G, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  rw [e, sum_quads]
  have e2 : ∀ c, ∑ s, ∑ d, ∑ s', ((1 - fr G c s) * fr G d s) * ((1 - fr G d s') * fr G c s') * (1 : ℝ) =
      ∑ d, (t - c2 G c d) ^ 2 := by
    intro c
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    simp only [mul_one]
    rw [← sum_mul_sum, sum_gf h, sum_gf h, c2_comm d c, sq]
  simp only [e2]
  have e3 : ∀ c d, ((t : ℝ) - c2 G c d) ^ 2 = (t : ℝ) ^ 2 - 2 * t * c2 G c d + c2 G c d ^ 2 := fun c d => by ring
  simp only [e3, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_c2 h]
  unfold tr4
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `2 V*` as a sum over the configurations. -/
theorem two_coll_quads {σ : Perm (Fin n)} (hσ : σ ∈ matchings G) : 2 * (coll G σ : ℝ) =
    ∑ x ∈ quads G, (if σ x.1.1 = x.1.2 then 1 else 0) * (if σ x.2.1 = x.2.2 then 1 else 0) := by
  rw [two_coll hσ, sum_quads]
  refine sum_congr rfl fun c _ => Eq.symm ?_
  rw [sum_eq_single (σ c)]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_eq_single (σ d)]
    · simp [fr_of c _ (mem_matchings.1 hσ c), fr_of d _ (mem_matchings.1 hσ d), mul_comm]
    · intro s' _ q
      simp [Ne.symm q]
    · exact fun q => absurd (mem_univ _) q
  · intro s _ q
    refine sum_eq_zero fun d _ => sum_eq_zero fun s' _ => ?_
    simp [Ne.symm q]
  · exact fun q => absurd (mem_univ _) q

/-- The linear part of `V*`. -/
theorem lin_quads (h : IsHost G n t) {σ : Perm (Fin n)} (hσ : σ ∈ matchings G) :
    ∑ x ∈ quads G, (if σ x.1.1 = x.1.2 then (1 : ℝ) else 0) = n * (t : ℝ) ^ 2 - Pst G σ := by
  rw [sum_quads]
  have e : ∀ c, ∑ s, ∑ d, ∑ s', ((1 - fr G c s) * fr G d s) * ((1 - fr G d s') * fr G c s') *
      (if σ c = s then (1 : ℝ) else 0) = (t : ℝ) ^ 2 - p3 G c (σ c) := by
    intro c
    rw [sum_eq_single (σ c)]
    · have e1 : ∀ d, ∑ s', ((1 - fr G c (σ c)) * fr G d (σ c)) * ((1 - fr G d s') * fr G c s') *
          (if σ c = σ c then (1 : ℝ) else 0) = fr G d (σ c) * (t - c2 G d c) := by
        intro d
        rw [← sum_gf h d c, mul_sum]
        refine sum_congr rfl fun s' _ => ?_
        rw [if_pos rfl, fr_of c _ (mem_matchings.1 hσ c)]; ring
      rw [sum_congr rfl fun d _ => e1 d]
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, sum_col h, sq]
      congr 1
      unfold p3
      exact sum_congr rfl fun d _ => by rw [c2_comm d c, mul_comm]
    · intro s _ q
      exact sum_eq_zero fun d _ => sum_eq_zero fun s' _ => by rw [if_neg (Ne.symm q), mul_zero]
    · exact fun q => absurd (mem_univ _) q
  simp only [e]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem lin_quads' (h : IsHost G n t) {σ : Perm (Fin n)} (hσ : σ ∈ matchings G) :
    ∑ x ∈ quads G, (if σ x.2.1 = x.2.2 then (1 : ℝ) else 0) = n * (t : ℝ) ^ 2 - Pst G σ := by
  rw [← lin_quads h hσ]
  refine sum_nbij' (fun x => (x.2, x.1)) (fun x => (x.2, x.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro x hx
    obtain ⟨a, b, c, d⟩ := mem_quads.1 hx
    exact mem_quads.2 ⟨b, a, d, c⟩
  · intro x hx
    obtain ⟨a, b, c, d⟩ := mem_quads.1 hx
    exact mem_quads.2 ⟨b, a, d, c⟩

/-! ## Paths with three edges -/

theorem sum_p3 (h : IsHost G n t) :
    ∑ e ∈ edges G, p3 G e.1 e.2 = n * (t : ℝ) ^ 3 - tr4 G := by
  have e : ∑ e ∈ edges G, p3 G e.1 e.2 = ∑ c, ∑ s, (1 - fr G c s) * p3 G c s := by
    unfold edges
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => sum_congr rfl fun s _ => ?_
    unfold fr
    by_cases a : G c s <;> simp [a]
  rw [e]
  simp only [sub_mul, one_mul, sum_sub_distrib]
  congr 1
  · have r : ∀ c, ∑ s, p3 G c s = t * ∑ d, c2 G c d := by
      intro c
      unfold p3
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_sum, sum_row h, mul_comm]
    simp only [r]
    rw [← mul_sum, sum_c2 h]; ring
  · unfold tr4 p3
    refine sum_congr rfl fun c _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    have : c2 G c d ^ 2 = c2 G c d * ∑ s, fr G c s * fr G d s := by rw [sq]; rfl
    rw [this, mul_sum]
    exact sum_congr rfl fun s _ => by ring

/-- Under `Reg`, `p3 = t³ / n + O(t R)` on the unused cells. -/
theorem abs_p3_sub_le (h : IsHost G n t) {R : ℝ} (hR : Reg G n t R) {c s : Fin n} (g : G c s) :
    |p3 G c s - (t : ℝ) ^ 3 / n| ≤ t * R := by
  have e : p3 G c s - (t : ℝ) ^ 3 / n = ∑ d, (c2 G c d - (t : ℝ) ^ 2 / n) * fr G d s := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [sum_col h]; unfold p3; ring
  have e' : (t : ℝ) * R = ∑ d, fr G d s * R := by rw [← sum_mul, sum_col h]
  rw [e, e']
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_of_nonneg (fr_nonneg d s), mul_comm |_| _]
  by_cases q : c = d
  · rw [← q, fr_of c s g, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (fr_nonneg _ _)
    rw [c2_eq]; exact hR.col2 c d q

/-! ## The increment -/

theorem tr4_add (h : IsHost G n t) {G' : Fin n → Fin n → Prop} [DecidableRel G'] {a : Perm (Fin n)}
    (ha : a ∈ matchings G) (hG : ∀ c s, G' c s ↔ G c s ∧ a c ≠ s) :
    tr4 G' = tr4 G + 4 * Pst G a + 4 * coll G a + 4 * n * t + n := by
  have ga := mem_matchings.1 ha
  have f' : ∀ c s, fr G' c s = fr G c s + if a c = s then 1 else 0 := by
    intro c s
    unfold fr
    by_cases q : a c = s
    · have : G c s := q ▸ ga c
      rw [if_neg fun m => ((hG c s).1 m).2 q, if_pos this, if_pos q, zero_add]
    · by_cases m : G c s
      · rw [if_pos ((hG c s).2 ⟨m, q⟩), if_pos m, if_neg q, zero_add]
      · rw [if_neg fun m' => m ((hG c s).1 m').1, if_neg m, if_neg q, add_zero]
  have c' : ∀ c d, c2 G' c d = c2 G c d + fr G d (a c) + fr G c (a d) + if c = d then 1 else 0 := by
    intro c d
    unfold c2
    simp only [f', add_mul, mul_add, sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul,
      sum_ite_eq, mem_univ, if_true, a.injective.eq_iff]
    ring
  have sq' : ∀ c d, c2 G' c d ^ 2 = c2 G c d ^ 2 + fr G d (a c) + fr G c (a d) + 2 * (c2 G c d * fr G d (a c)) +
      2 * (c2 G c d * fr G c (a d)) + 2 * (fr G c (a d) * fr G d (a c)) + if c = d then 2 * c2 G c c + 1 else 0 := by
    intro c d
    rw [c' c d]
    have u := fr_sq (G := G) d (a c)
    have v := fr_sq (G := G) c (a d)
    by_cases q : c = d
    · subst q
      rw [if_pos rfl, if_pos rfl, fr_of c _ (ga c)]; ring
    · rw [if_neg q, if_neg q]
      linear_combination u + v
  unfold tr4
  simp only [sq', sum_add_distrib, ← mul_sum]
  have s1 : ∑ c, ∑ d, fr G d (a c) = (n : ℝ) * t := by
    simp only [sum_col h]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s2 : ∑ c, ∑ d, fr G c (a d) = (n : ℝ) * t := by
    have : ∀ c, ∑ d, fr G c (a d) = (t : ℝ) := fun c => by
      rw [_root_.Equiv.sum_comp a fun s => fr G c s, sum_row h]
    simp only [this]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s3 : ∑ c, ∑ d, c2 G c d * fr G d (a c) = Pst G a := rfl
  have s4 : ∑ c, ∑ d, c2 G c d * fr G c (a d) = Pst G a := by
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun c _ => by rw [c2_comm c d]
  have s5 : ∑ c, ∑ d, fr G c (a d) * fr G d (a c) = 2 * (coll G a : ℝ) := (two_coll ha).symm
  have s6 : ∑ c : Fin n, ∑ d, (if c = d then 2 * c2 G c c + 1 else 0) = 2 * ((n : ℝ) * t) + n := by
    simp only [sum_ite_eq, mem_univ, if_true, c2_self h]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [s1, s2, s3, s4, s5, s6]
  ring

/-- **The increment of the number of 4-cycles.** -/
theorem squares_snoc {h : List (Perm (Fin n))} (hh : Rect h) {a : Perm (Fin n)} (ha : a ∈ nextSet h) :
    (squares (hostG (h ++ [a])) : ℝ) = squares (hostG h) + (Pst (hostG h) a + coll (hostG h) a) := by
  have e1 := four_squares (isHost_of_rect hh)
  have e2 := four_squares (isHost_of_rect (rect_snoc hh ha))
  have e3 := tr4_add (isHost_of_rect hh) (G' := hostG (h ++ [a])) ha fun c s => hostG_snoc h a c s
  rw [List.length_append, List.length_singleton] at e2
  push_cast at e2
  linarith

end Intercalates.Squares
