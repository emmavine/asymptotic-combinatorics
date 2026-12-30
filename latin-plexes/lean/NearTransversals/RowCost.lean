module

public import NearTransversals.PacketBound

@[expose] public section

/-!
# The cost of a row after a fixed history

The history records the earlier supports, with no restriction on
repetitions between them. The original size distinguishes a free
letter from a row with an internal coincidence.
-/

namespace NearTransversals.Reveal

open Finset
open scoped Classical

noncomputable section

variable {L I : Type*} [DecidableEq L] [Fintype I] [DecidableEq I]

def Repeated (k : ℕ) (S : Finset L) := 1 < k ∧ S.card = 1

def Shape (k : ℕ) (S : Finset L) :=
  1 ≤ k ∧ k ≤ 3 ∧ (S.card = k ∨ Repeated k S)

def history (A : I → Finset L) (σ : Ranking I) (i : I) := (before σ i).image A

def visited (H : Finset (Finset L)) := H.biUnion id

def repeatCost (β R : ℝ) (E : Finset L) (S : Finset L) :=
  R * (β⁻¹)^2 * (1 + (β⁻¹)^2 * ∑ x ∈ S, flag (x ∈ E))

def rowCost (β R : ℝ) (D : L → ℝ) (k : ℕ) (H : Finset (Finset L)) (S : Finset L) :=
  packet (cost β R D (visited H)) S +
    flag (S.card = 2) * R +
    flag (S.card = 3 ∧ S ∈ H) * (R * (β⁻¹)^4) +
    flag (Repeated k S) * repeatCost β R (visited H) S

def earn (k : ℕ) (A : I → Finset L) (σ : Ranking I) (i : I) :=
  if Repeated k (A i) then 2 + 2*(old A σ i).card else gain A σ i

def Extra (k : ℕ) (A : I → Finset L) (σ : Ranking I) (i : I) :=
  Repeated k (A i) ∨ bonus A σ i

def isolated (k : ℕ) (A : I → Finset L) (i : I) :=
  if Repeated k (A i) then ∅ else lone A i

theorem visited_eq (A : I → Finset L) (σ : Ranking I) (i : I) :
    visited (history A σ i) = seen A σ i := by
  ext x
  simp [visited, history, seen]

theorem history_card (A : I → Finset L) (σ : Ranking I) (i : I) :
    (history A σ i).card ≤ Fintype.card I := card_image_le.trans (card_le_univ _)

theorem visited_card {A : I → Finset L} (ha : Short A) (σ : Ranking I) (i : I) :
    (visited (history A σ i)).card ≤ 3 * Fintype.card I := by
  rw [visited_eq, seen]
  refine card_biUnion_le.trans ((sum_le_sum (s := before σ i) (fun j _ => ha j)).trans ?_)
  rw [sum_const, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_univ _)

variable {β R : ℝ} {D : L → ℝ}

theorem Charge.repeat_pos (h : Charge β R D) (E S : Finset L) :
    0 ≤ repeatCost β R E S :=
  mul_nonneg (mul_nonneg h.rpos.le (sq_nonneg _))
    (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => flag_nonneg _)))

theorem Charge.cost_parts (h : Charge β R D) (k : ℕ) (H : Finset (Finset L)) (S : Finset L) :
    let Q := rowCost β R D k H S
    packet (cost β R D (visited H)) S ≤ Q ∧
    packet (cost β R D (visited H)) S + flag (S.card=2)*R ≤ Q ∧
    flag (S.card=3 ∧ S ∈ H)*(R*(β⁻¹)^4) ≤ Q ∧
    flag (Repeated k S)*repeatCost β R (visited H) S ≤ Q := by
  have hp := packet_nonneg (h.pos_cost (visited H)) S
  have h1 := mul_nonneg (flag_nonneg (S.card=2)) h.rpos.le
  have h2 := mul_nonneg (flag_nonneg (S.card=3 ∧ S ∈ H))
    (mul_nonneg h.rpos.le (show 0 ≤ (β⁻¹)^4 by positivity))
  have h3 := mul_nonneg (flag_nonneg (Repeated k S)) (h.repeat_pos (visited H) S)
  simp only [rowCost]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem Charge.row_pos (h : Charge β R D) (k : ℕ) (H : Finset (Finset L)) (S : Finset L) :
    0 ≤ rowCost β R D k H S :=
  (packet_nonneg (h.pos_cost _) S).trans (h.cost_parts k H S).1

theorem Charge.repetition (h : Charge β R D) {k : ℕ} {S : Finset L} (H : Finset (Finset L))
    (hr : Repeated k S) :
    R * (β⁻¹)^(2+2*(S ∩ visited H).card) ≤ rowCost β R D k H S := by
  refine le_trans ?_ (h.cost_parts k H S).2.2.2
  obtain ⟨x,rfl⟩ := card_eq_one.mp hr.2
  rw [flag_pos hr, one_mul, repeatCost, sum_singleton, pow_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.rpos.le (sq_nonneg _))
  by_cases hx : x ∈ visited H
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hx), card_singleton,
      flag_pos hx, mul_one, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  · simp [hx, flag]

variable {A : I → Finset L} {i : I} {σ : Ranking I}

theorem copied_history : A i ∈ history A σ i ↔ Copied A σ i := mem_image

theorem copied_old (hh : Copied A σ i) : old A σ i = A i := by
  obtain ⟨j,hj,hij⟩ := hh
  exact inter_eq_left.mpr fun x hx => mem_biUnion.mpr ⟨j,hj,hij.symm ▸ hx⟩

theorem Charge.bonus_row (h : Charge β R D) (k : ℕ) (hb : bonus A σ i) :
    R * ((β⁻¹)^(gain A σ i) * isolatedWeight β D (lone A i)) ≤
      10 * rowCost β R D k (history A σ i) (A i) := by
  have hh := h.cost_parts k (history A σ i) (A i)
  have he := le_mul_of_one_le_left (h.row_pos k (history A σ i) (A i))
    (by norm_num : (1:ℝ) ≤ 10)
  have hl := old_lone_le A σ i
  rcases hb with ⟨h2,h0⟩ | ⟨h3,hs|hc⟩
  · have hs : (lone A i).card ≤ 2 := by omega
    rw [gain, credit_short (by omega), h0, mul_zero, zero_add]
    refine (h.pair_empty (E := visited (history A σ i)) (lone_subset _ _) hs).trans ?_
    have ht := hh.2.1
    rw [flag_pos h2, one_mul] at ht
    exact ht.trans he
  · have h0 : (Reveal.old A σ i).card = 0 := by omega
    rw [gain, h0, hs, show credit 0 3 = 2 by decide]
    exact (h.triple_singles (lone_subset _ _) hs).trans
      (mul_le_mul_of_nonneg_left hh.1 (by norm_num))
  · have h0 : (lone A i).card = 0 := by rw [copied_old hc] at hl; omega
    rw [gain, copied_old hc, h3, h0, show credit 3 0 = 4 by decide, card_eq_zero.mp h0,
      isolatedWeight, prod_empty, mul_one]
    have ht := hh.2.2.1
    rw [flag_pos (And.intro h3 (copied_history.mpr hc)), one_mul] at ht
    exact ht.trans he

theorem Charge.local_bound (h : Charge β R D) {k : ℕ} (hs : Shape k (A i)) (σ : Ranking I) :
    (if Extra k A σ i then R else 1) *
      ((β⁻¹)^(earn k A σ i) * isolatedWeight β D (isolated k A i)) ≤
      16 * rowCost β R D k (history A σ i) (A i) := by
  have ht := h.row_pos k (history A σ i) (A i)
  by_cases hr : Repeated k (A i)
  · rw [if_pos (show Extra k A σ i from .inl hr), earn, if_pos hr, isolated, if_pos hr,
      isolatedWeight, prod_empty, mul_one, Reveal.old, ← visited_eq]
    exact (h.repetition _ hr).trans (le_mul_of_one_le_left ht (by norm_num))
  rw [earn, if_neg hr, isolated, if_neg hr]
  by_cases hb : bonus A σ i
  · rw [if_pos (show Extra k A σ i from .inr hb)]
    exact (h.bonus_row k hb).trans (mul_le_mul_of_nonneg_right (by norm_num) ht)
  rw [if_neg (show ¬Extra k A σ i from not_or.mpr ⟨hr,hb⟩), one_mul]
  have hc : (A i).card ≤ 3 := (hs.2.2.resolve_right hr).le.trans hs.2.1
  have hp := (h.cost_parts k (history A σ i) (A i)).1
  rw [visited_eq] at hp
  exact (h.payment inter_subset_left (lone_subset _ _) inter_subset_right
    (old_disjoint _ _ _) ((old_lone_le _ _ _).trans hc)).trans
    (mul_le_mul (by norm_num) hp (packet_nonneg (h.pos_cost _) _) (by norm_num))

end

end NearTransversals.Reveal
