module

public import HamRows.All.Law
public import Mathlib

/-!
# Blocks of rows

The first `m` rows are cut into `K + 1` classes modulo `K + 1`. `psum A g` is the sum of `g i j` over the pairs `i < j` of `A`,
`cl K i j` the (ordered) pair of the classes of `i` and `j`. The number of pairs of a given class is `m² (vb / 2 + o(1))`.
-/

@[expose] public section

namespace HamRows.All

open Finset Equiv Intercalates Filter
open scoped Topology

noncomputable section

variable {n K : ℕ}

/-! ## Sums over pairs -/

def psum (A : Finset (Fin n)) (g : Fin n → Fin n → ℝ) : ℝ := ∑ i ∈ A, ∑ j ∈ A, if i < j then g i j else 0

theorem psum_congr {A : Finset (Fin n)} {g g' : Fin n → Fin n → ℝ} (h : ∀ i ∈ A, ∀ j ∈ A, g i j = g' i j) : psum A g = psum A g' :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [h i hi j hj]

theorem psum_mul (A : Finset (Fin n)) (c : ℝ) (g : Fin n → Fin n → ℝ) : psum A (fun i j => c * g i j) = c * psum A g := by
  unfold psum
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem psum_sub (A : Finset (Fin n)) (g g' : Fin n → Fin n → ℝ) : psum A (fun i j => g i j - g' i j) = psum A g - psum A g' := by
  unfold psum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem psum_sum {ι : Type*} (s : Finset ι) (A : Finset (Fin n)) (g : ι → Fin n → Fin n → ℝ) :
    psum A (fun i j => ∑ p ∈ s, g p i j) = ∑ p ∈ s, psum A (g p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psum]
  | insert p s hp ih =>
    rw [sum_insert hp, ← ih]
    unfold psum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [sum_insert hp]

theorem psum_nonneg {A : Finset (Fin n)} {g : Fin n → Fin n → ℝ} (h : ∀ i j, 0 ≤ g i j) : 0 ≤ psum A g :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs; exacts [h i j, le_rfl]

/-- Only the pairs of `S` count. -/
theorem psum_subset {S A : Finset (Fin n)} (hS : S ⊆ A) {g : Fin n → Fin n → ℝ} (h : ∀ i j, (i ∉ S ∨ j ∉ S) → g i j = 0) :
    psum A g = psum S g := by
  unfold psum
  symm
  rw [← sum_subset hS fun i _ hi => sum_eq_zero fun j _ => by rw [h i j (.inl hi)]; simp]
  exact sum_congr rfl fun i _ => sum_subset hS fun j _ hj => by rw [h i j (.inr hj)]; simp

/-- For a symmetric function. -/
theorem psum_two (A : Finset (Fin n)) {g : Fin n → Fin n → ℝ} (h : ∀ i j, g i j = g j i) :
    2 * psum A g + ∑ i ∈ A, g i i = ∑ i ∈ A, ∑ j ∈ A, g i j := by
  have sw : psum A g = ∑ i ∈ A, ∑ j ∈ A, if j < i then g i j else 0 := by
    unfold psum
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h]
  have dg : ∑ i ∈ A, g i i = ∑ i ∈ A, ∑ j ∈ A, if i = j then g i j else 0 :=
    sum_congr rfl fun i hi => by rw [sum_ite_eq, if_pos hi]
  rw [two_mul]
  nth_rewrite 2 [sw]
  rw [dg]
  unfold psum
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with q | q | q
  · rw [if_pos q, if_neg q.asymm, if_neg q.ne]; ring
  · rw [if_neg (by rw [q]; exact lt_irrefl _), if_neg (by rw [q]; exact lt_irrefl _), if_pos q]; ring
  · rw [if_neg q.asymm, if_pos q, if_neg q.ne']; ring

/-! ## The pairs of a set of rows, in the first places -/

/-- A function of the pairs of `S`, as a function of the positions. -/
def pull (S : Finset (Fin n)) (g : Fin n → Fin n → ℝ) (r s : ℕ) : ℝ :=
  if h : r < S.card ∧ s < S.card then g (S.orderEmbOfFin rfl ⟨r, h.1⟩) (S.orderEmbOfFin rfl ⟨s, h.2⟩) else 0

theorem psum_pull (S : Finset (Fin n)) (g : Fin n → Fin n → ℝ) :
    psum S g = ∑ s ∈ range S.card, ∑ r ∈ range s, pull S g r s := by
  have im : ∀ f : Fin n → ℝ, ∑ i ∈ S, f i = ∑ r : Fin S.card, f (S.orderEmbOfFin rfl r) := fun f => by
    conv_lhs => rw [← map_orderEmbOfFin_univ S rfl]
    rw [sum_map]; rfl
  unfold psum
  rw [im, sum_congr rfl fun r _ => im _, sum_comm, ← Fin.sum_univ_eq_sum_range (fun s => ∑ r ∈ range s, pull S g r s)]
  refine sum_congr rfl fun s _ => ?_
  rw [Squares.sum_lt_ite _ s.2.le, ← Fin.sum_univ_eq_sum_range (fun r => if r < (s : ℕ) then pull S g r s else 0)]
  refine sum_congr rfl fun r _ => ?_
  refine if_congr ?_ ?_ rfl
  · rw [OrderEmbedding.lt_iff_lt]; rfl
  · unfold pull; rw [dif_pos ⟨r.2, s.2⟩]

/-! ## The classes -/

/-- The rows `i < m`. -/
def act (n m : ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) < m

def cls (K : ℕ) (i : Fin n) : Fin (K + 1) := Fin.ofNat (K + 1) i

def cl (K : ℕ) (i j : Fin n) : Fin (K + 1) × Fin (K + 1) := (min (cls K i) (cls K j), max (cls K i) (cls K j))

theorem cl_symm (i j : Fin n) : cl K i j = cl K j i := by unfold cl; rw [min_comm, max_comm]

/-- The number of rows `i < m` in the class `a`. -/
def nc (n m : ℕ) (a : Fin (K + 1)) : ℕ := ((act n m).filter fun i => cls K i = a).card

theorem nc_eq {m : ℕ} (hm : m ≤ n) (a : Fin (K + 1)) : nc n m a = m / (K + 1) + if (a : ℕ) % (K + 1) < m % (K + 1) then 1 else 0 := by
  rw [← Nat.count_modEq_card m (Nat.succ_pos K) a, Nat.count_eq_card_filter_range]
  unfold nc act
  refine card_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun _ _ _ _ e => Fin.ext e) fun b hb => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨mem_range.2 (mem_filter.1 h1).2, ?_⟩
    have := congrArg Fin.val h2
    unfold cls at this
    rw [Fin.val_ofNat] at this
    rw [Nat.ModEq, this, Nat.mod_eq_of_lt a.2]
  · obtain ⟨h1, h2⟩ := mem_filter.1 hb
    have h1 := mem_range.1 h1
    refine ⟨⟨b, by omega⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, ?_⟩, rfl⟩
    refine Fin.ext ?_
    unfold cls
    rw [Fin.val_ofNat]
    rw [Nat.ModEq, Nat.mod_eq_of_lt a.2] at h2
    exact h2

theorem nc_close {m : ℕ} (hm : m ≤ n) (a : Fin (K + 1)) : |(nc n m a : ℝ) - m / (K + 1)| ≤ 1 := by
  rw [nc_eq hm]
  have k0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have e : (m : ℝ) = (K + 1) * (m / (K + 1) : ℕ) + (m % (K + 1) : ℕ) := by exact_mod_cast (Nat.div_add_mod m (K + 1)).symm
  have r1 : ((m % (K + 1) : ℕ) : ℝ) < K + 1 := by exact_mod_cast Nat.mod_lt m (Nat.succ_pos K)
  have r0 : (0 : ℝ) ≤ ((m % (K + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have f : (m : ℝ) / (K + 1) = (m / (K + 1) : ℕ) + ((m % (K + 1) : ℕ) : ℝ) / (K + 1) := by
    rw [div_eq_iff k0.ne', add_mul, div_mul_cancel₀ _ k0.ne']; linarith
  have g0 : 0 ≤ ((m % (K + 1) : ℕ) : ℝ) / (K + 1) := by positivity
  have g1 : ((m % (K + 1) : ℕ) : ℝ) / (K + 1) ≤ 1 := by rw [div_le_one k0]; exact r1.le
  rw [f]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem tendsto_nc {m : ℕ → ℕ} (hm : ∀ n, m n ≤ n) (hx : Tendsto (fun n => (m n : ℝ)) atTop atTop) (a : Fin (K + 1)) :
    Tendsto (fun n => (nc n (m n) a : ℝ) / m n) atTop (𝓝 (1 / (K + 1))) := by
  have h0 : Tendsto (fun n => 1 / (m n : ℝ)) atTop (𝓝 0) := by simpa using hx.const_div_atTop 1
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [hx.eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq]
  have e : (nc n (m n) a : ℝ) / m n - 1 / (K + 1) = ((nc n (m n) a : ℝ) - m n / (K + 1)) / m n := by field_simp
  rw [e, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (nc_close (hm n) a) hn.le

/-! ## The number of pairs of a class -/

/-- The limit variance of a pair of classes. -/
def vb (K : ℕ) (p : Fin (K + 1) × Fin (K + 1)) : ℝ := if p.1 < p.2 then 2 / (K + 1) ^ 2 else if p.1 = p.2 then 1 / (K + 1) ^ 2 else 0

theorem vb_nonneg (p : Fin (K + 1) × Fin (K + 1)) : 0 ≤ vb K p := by unfold vb; split_ifs <;> positivity

theorem sum_vb (K : ℕ) : ∑ p, vb K p = 1 := by
  have k0 : (K : ℝ) + 1 ≠ 0 := by positivity
  have h1 : ∑ p, vb K p = ∑ p : Fin (K + 1) × Fin (K + 1), vb K p.swap := (Equiv.sum_comp (Equiv.prodComm _ _) (vb K)).symm
  have h2 : ∀ p : Fin (K + 1) × Fin (K + 1), vb K p + vb K p.swap = 2 / ((K : ℝ) + 1) ^ 2 := by
    rintro ⟨a, b⟩
    unfold vb
    simp only [Prod.swap]
    rcases lt_trichotomy a b with q | q | q
    · rw [if_pos q, if_neg q.asymm, if_neg q.ne', add_zero]
    · subst q; simp only [lt_irrefl, if_false, if_true]; ring
    · rw [if_neg q.asymm, if_neg q.ne', if_pos q, zero_add]
  have h3 : ∑ p, vb K p + ∑ p, vb K p = 2 := by
    nth_rewrite 2 [h1]
    rw [← sum_add_distrib, sum_congr rfl fun p _ => h2 p, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  linarith

/-- The number of the pairs of the class `p`. -/
def Np (n m : ℕ) (p : Fin (K + 1) × Fin (K + 1)) : ℝ := psum (act n m) fun i j => if cl K i j = p then 1 else 0

theorem cl_eq_iff {i j : Fin n} {a b : Fin (K + 1)} (h : a ≤ b) :
    cl K i j = (a, b) ↔ (cls K i = a ∧ cls K j = b) ∨ (cls K i = b ∧ cls K j = a) := by
  unfold cl
  rw [Prod.mk.injEq]
  rcases le_total (cls K i) (cls K j) with q | q
  · rw [min_eq_left q, max_eq_right q]
    refine ⟨.inl, ?_⟩
    rintro (r | ⟨r1, r2⟩)
    · exact r
    · have : a = b := le_antisymm h (by rw [← r1, ← r2]; exact q)
      exact ⟨by rw [r1, this], by rw [r2, this]⟩
  · rw [min_eq_right q, max_eq_left q]
    constructor
    · rintro ⟨r1, r2⟩; exact .inr ⟨r2, r1⟩
    · rintro (⟨r1, r2⟩ | ⟨r1, r2⟩)
      · have : a = b := le_antisymm h (by rw [← r1, ← r2]; exact q)
        exact ⟨by rw [r2, this], by rw [r1, this]⟩
      · exact ⟨r2, r1⟩

theorem ind_or {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S] (h : ¬(P ∧ R)) :
    (if (P ∧ Q) ∨ (R ∧ S) then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) + (if R then 1 else 0) * if S then 1 else 0 := by
  by_cases p : P <;> by_cases q : Q <;> by_cases r : R <;> by_cases s : S <;> simp_all

theorem sum_cls (m : ℕ) (a : Fin (K + 1)) : ∑ i ∈ act n m, (if cls K i = a then (1 : ℝ) else 0) = nc n m a := by rw [sum_boole]; rfl

/-- Twice the number of pairs of a class, exactly. -/
theorem Np_eq (m : ℕ) (p : Fin (K + 1) × Fin (K + 1)) : 2 * Np n m p =
    if p.1 < p.2 then 2 * ((nc n m p.1 : ℝ) * nc n m p.2) else if p.1 = p.2 then (nc n m p.1 : ℝ) ^ 2 - nc n m p.1 else 0 := by
  obtain ⟨a, b⟩ := p
  dsimp only
  have two := psum_two (act n m) (g := fun i j => if cl K i j = (a, b) then (1 : ℝ) else 0) fun i j => by rw [cl_symm]
  change 2 * Np n m (a, b) + _ = _ at two
  rcases lt_trichotomy a b with q | q | q
  · rw [if_pos q]
    have dg : ∑ i ∈ act n m, (if cl K i i = (a, b) then (1 : ℝ) else 0) = 0 := sum_eq_zero fun i _ => if_neg fun e => by
      rw [cl_eq_iff q.le] at e
      rcases e with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> exact q.ne (by rw [← r1, ← r2])
    rw [dg, add_zero] at two
    rw [two]
    have e : ∀ i j : Fin n, (if cl K i j = (a, b) then (1 : ℝ) else 0) =
        (if cls K i = a then 1 else 0) * (if cls K j = b then 1 else 0) + (if cls K i = b then 1 else 0) * (if cls K j = a then 1 else 0) := by
      intro i j
      simp only [cl_eq_iff q.le]
      exact ind_or fun ⟨r1, r2⟩ => q.ne (r1.symm.trans r2)
    simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul, sum_cls]
    ring
  · subst q
    rw [if_neg (lt_irrefl _), if_pos rfl]
    have e : ∀ i j : Fin n, (if cl K i j = (a, a) then (1 : ℝ) else 0) = (if cls K i = a then 1 else 0) * (if cls K j = a then 1 else 0) := by
      intro i j
      simp only [cl_eq_iff le_rfl, or_self]
      by_cases r1 : cls K i = a <;> by_cases r2 : cls K j = a <;> simp [r1, r2]
    simp only [e] at two
    have dg : ∑ i ∈ act n m, ((if cls K i = a then (1 : ℝ) else 0) * if cls K i = a then 1 else 0) = nc n m a := by
      rw [← sum_cls]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [dg] at two
    simp only [← mul_sum, ← sum_mul, sum_cls] at two
    linarith
  · rw [if_neg q.asymm, if_neg q.ne']
    have z : Np n m (a, b) = 0 := by
      unfold Np psum
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      have c : ¬cl K i j = (a, b) := fun e => by
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        have : a ≤ b := by
          change (cl K i j).1 = a at e1
          change (cl K i j).2 = b at e2
          rw [← e1, ← e2]; exact min_le_max
        exact absurd this (not_le.2 q)
      simp only [if_neg c, ite_self]
    rw [z, mul_zero]

/-- Sums of functions of the class. -/
theorem psum_cls (m : ℕ) (φ : Fin (K + 1) × Fin (K + 1) → ℝ) : psum (act n m) (fun i j => φ (cl K i j)) = ∑ p, φ p * Np n m p := by
  unfold Np
  simp only [← psum_mul]
  rw [← psum_sum]
  refine psum_congr fun i _ j _ => ?_
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]

theorem card_act (m : ℕ) : (act n m).card ≤ m := by
  refine le_of_le_of_eq ?_ (card_range m)
  exact card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => mem_coe.2 (mem_range.2 (mem_filter.1 (mem_coe.1 hi)).2)) fun _ _ _ _ e => Fin.ext e

theorem tendsto_Np {m : ℕ → ℕ} (hm : ∀ n, m n ≤ n) (hx : Tendsto (fun n => (m n : ℝ)) atTop atTop) (p : Fin (K + 1) × Fin (K + 1)) :
    Tendsto (fun n => 2 * Np n (m n) p / (m n : ℝ) ^ 2) atTop (𝓝 (vb K p)) := by
  have h0 : Tendsto (fun n => 1 / (m n : ℝ)) atTop (𝓝 0) := by simpa using hx.const_div_atTop 1
  have h1 := tendsto_nc hm hx p.1
  have h2 := tendsto_nc hm hx p.2
  simp only [Np_eq]
  unfold vb
  split_ifs with q r
  · refine ((h1.mul h2).const_mul 2).congr' ?_ |>.trans (le_of_eq (congrArg 𝓝 ?_))
    · filter_upwards [hx.eventually_gt_atTop 0] with n hn
      field_simp
    · field_simp
  · have := (h1.pow 2).sub (h1.mul h0)
    refine this.congr' ?_ |>.trans (le_of_eq (congrArg 𝓝 ?_))
    · filter_upwards [hx.eventually_gt_atTop 0] with n hn
      field_simp
    · field_simp; ring
  · simp

end

end HamRows.All
