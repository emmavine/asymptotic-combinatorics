module

public import SteinerMatchings.Saturation.Collision

@[expose] public section

/-! A lower bound on the contribution of the repeated words. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Laws Directions
open scoped Real

variable {d n k r : ℕ} {w : Table d n} {v : Vec (Fin n)} {ε : ℝ}
variable {E : System n} {η γ δ : ℝ}

open Function

/-- Average under independent draws with replacement. -/
def iid (F : Word d n → ℝ) : ℝ := (∑ x, F x) / (n : ℝ)^d

theorem iid_mono {F G : Word d n → ℝ} (h : ∀ x, F x ≤ G x) : iid F ≤ iid G :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

theorem iid_mul (a : ℝ) (F : Word d n → ℝ) : iid (fun x => a * F x) = a * iid F := by
  rw [iid, ← mul_sum, mul_div_assoc, iid]

theorem iid_add (F G : Word d n → ℝ) : iid (fun x => F x + G x) = iid F + iid G := by
  simp only [iid, sum_add_distrib, add_div]

theorem iid_sub (F G : Word d n → ℝ) : iid (fun x => F x - G x) = iid F - iid G := by
  simp only [iid, sum_sub_distrib, sub_div]

theorem iid_sum {ι : Type*} (s : Finset ι) (F : Word d n → ι → ℝ) :
    iid (fun x => ∑ i ∈ s, F x i) = ∑ i ∈ s, iid (fun x => F x i) := by
  unfold iid
  rw [sum_comm, sum_div]

/-- Number of colliding pairs of slots. -/
def ties (x : Word d n) : ℝ := ∑ P ∈ pairs d, hit P x

/-- Number of ordered pairs of different colliding pairs. -/
def doubles (x : Word d n) : ℝ :=
  ∑ P ∈ pairs d, ∑ Q ∈ (pairs d).erase P, hit P x * hit Q x

def repeated (x : Word d n) : ℝ := if Injective x then 0 else 1

def gap (v : Vec (Fin n)) (x : Word d n) : ℝ := 1 - (rowValue v x).re

theorem hit_event {x : Word d n} (hx : ¬ Injective x) : ∃ P ∈ pairs d, hit P x = 1 := by
  unfold Injective at hx
  push Not at hx
  obtain ⟨i, j, he, hne⟩ := hx
  exact ⟨{i, j}, by simp [hne], by rw [hit_pair, if_pos he]⟩

theorem no_hit {x : Word d n} (hx : Injective x) {P : Finset (Fin d)} (hP : P ∈ pairs d) :
    hit P x = 0 := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_pairs.mp hP)
  rw [hit_pair, if_neg (fun h => hij (hx h))]

theorem double_nonneg (x : Word d n) : 0 ≤ doubles x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)

theorem repeated_le (x : Word d n) : repeated x ≤ ties x := by
  unfold repeated ties
  split_ifs with h
  · exact sum_nonneg fun _ _ => hit_nonneg _ _
  · obtain ⟨P, hP, he⟩ := hit_event h
    rw [← he]
    exact single_le_sum (f := fun Q => hit Q x) (fun _ _ => hit_nonneg _ _) hP

theorem ties_sub_le (x : Word d n) : ties x - repeated x ≤ doubles x := by
  unfold repeated ties
  split_ifs with h
  · rw [sum_eq_zero (fun _ hP => no_hit h hP), sub_zero]
    exact double_nonneg x
  · obtain ⟨P, hP, he⟩ := hit_event h
    have hh := single_le_sum (s := pairs d)
      (f := fun A => ∑ B ∈ (pairs d).erase A, hit A x * hit B x)
      (fun A _ => sum_nonneg fun B _ => mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)) hP
    change (∑ Q ∈ (pairs d).erase P, hit P x * hit Q x) ≤ doubles x at hh
    simp only [he, one_mul] at hh
    rw [← sum_erase_add _ (fun Q => hit Q x) hP, he, add_sub_cancel_right]
    exact hh

theorem iid_ties (hn : 0 < n) (d : ℕ) :
    (n : ℝ) * iid (ties (d := d) (n := n)) = pairCount d := by
  have he (P) (hP : P ∈ pairs d) : (n : ℝ) * iid (hit (n := n) P) = 1 := by
    rw [iid, ← mul_div_assoc, single_sum hP, div_self (by positivity)]
  unfold ties
  rw [iid_sum, mul_sum, sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one, pairs_card]

theorem iid_doubles (hn : 0 < n) (d : ℕ) :
    (n : ℝ)^2 * iid (doubles (d := d) (n := n)) ≤ (pairCount d)^2 := by
  unfold doubles
  rw [iid_sum, mul_sum, sq (pairCount d), ← pairs_card d]
  calc
    _ ≤ ∑ _ ∈ pairs d, ((pairs d).card : ℝ) := by
      apply sum_le_sum
      intro P hP
      rw [iid_sum, mul_sum]
      have he (Q) (hQ : Q ∈ (pairs d).erase P) :
          (n : ℝ)^2 * iid (fun x : Word d n => hit P x * hit Q x) = 1 := by
        obtain ⟨hne, hQ'⟩ := mem_erase.mp hQ
        rw [iid, ← mul_div_assoc, double_sum hP hQ' hne.symm, div_self (by positivity)]
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (show ((pairs d).erase P).card ≤ (pairs d).card from card_erase_le)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem iid_ties_gap (hd : 4 ≤ d) (hn : 0 < n) (hv : Laws.linear v = 0) :
    (n : ℝ) * iid (fun x : Word d n => ties x * gap v x) = pairCount d := by
  have hz : iid (fun x : Word d n => ties x * (rowValue v x).re) = 0 := by
    unfold iid ties
    simp only [sum_mul]
    rw [sum_comm, sum_eq_zero (fun P hP => zero_on_pair hd hn hv hP), zero_div]
  simp only [gap, mul_sub, mul_one, iid_sub, hz, sub_zero, iid_ties hn]

theorem gap_le (ha : ∀ z, amplitude v z ≤ 2) (x : Word d n) :
    gap v x ≤ 1 + (2 : ℝ)^d := by
  have he : ‖rowValue v x‖ ≤ (2 : ℝ)^d := by
    rw [rowValue, norm_prod]
    exact (prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg _) (fun i _ => ha (x i))).trans_eq (by simp)
  have hh := (Complex.abs_re_le_norm (rowValue v x)).trans he
  unfold gap
  linarith [(abs_le.mp hh).1]

theorem repeated_gap (ha : ∀ z, amplitude v z ≤ 2) (x : Word d n) :
    ties x * gap v x ≤ repeated x * gap v x + (1 + (2 : ℝ)^d) * doubles x := by
  have he := mul_le_mul_of_nonneg_left (gap_le ha x) (sub_nonneg.mpr (repeated_le x))
  have hh := mul_le_mul_of_nonneg_right (ties_sub_le x) (by positivity : 0 ≤ 1 + (2 : ℝ)^d)
  linarith

theorem repeated_lower (hd : 4 ≤ d) (hn : 0 < n) (hv : Laws.linear v = 0)
    (ha : ∀ z, amplitude v z ≤ 2) :
    (n : ℝ) * pairCount d ≤ (n : ℝ)^2 * iid (fun x : Word d n => repeated x * gap v x) +
      remainder d := by
  have hh := iid_mono (d := d) (repeated_gap ha)
  rw [iid_add, iid_mul (1 + (2 : ℝ)^d)] at hh
  have he := mul_le_mul_of_nonneg_left (iid_doubles hn d) (by positivity : 0 ≤ 1 + (2 : ℝ)^d)
  unfold remainder
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (n : ℝ)),
    congrArg (fun t => (n : ℝ) * t) (iid_ties_gap hd hn hv)]

end

end SteinerMatchings.Saturation
