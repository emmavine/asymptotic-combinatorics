module

public import GrayFine.Completion.Fields

/-!
# Lemma 6.2: removing the edges that meet `B`

The entry `γ` of an edge `u v` is replaced by `γ, -γ, γ` on the paths `u, u^j, v^j, v`, averaged over the directions `j`
with `u^j, v^j ∉ B`. The series of the paper is replaced by the inversion of `1 - T` in finite dimension.
-/

@[expose] public section

open Finset SimpleGraph
open RuskeySavage (V)
open RuskeySavage renaming flip → fl
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}

namespace OffB

variable (B : Finset (V d))

/-- The allowed directions for the edge of direction `i` at `u`. -/
def J (u : V d) (i : Fin d) : Finset (Fin d) := univ.filter fun j => j ≠ i ∧ fl j u ∉ B ∧ fl j (fl i u) ∉ B

lemma J_symm (u : V d) (i : Fin d) : J B (fl i u) i = J B u i := by
  ext j
  simp only [J, mem_filter, mem_univ, true_and, flip2]
  tauto

lemma J_card {β : ℝ} (hβ : ∀ v, ((nbrs B v).card : ℝ) ≤ β) (u : V d) (i : Fin d) :
    (d : ℝ) - (J B u i).card ≤ 1 + 2 * β := by
  have h : (univ : Finset (Fin d)) ⊆ J B u i ∪ ({i} ∪ nbrs B u ∪ nbrs B (fl i u)) := by
    intro j _
    simp only [J, nbrs, mem_union, mem_filter, mem_univ, true_and, mem_singleton]
    tauto
  have h1 := card_le_card h
  rw [card_univ, Fintype.card_fin] at h1
  have h2 := card_union_le (J B u i) ({i} ∪ nbrs B u ∪ nbrs B (fl i u))
  have h3 := card_union_le ({i} ∪ nbrs B u) (nbrs B (fl i u))
  have h4 := card_union_le {i} (nbrs B u)
  rw [card_singleton] at h4
  have h5 : d ≤ (J B u i).card + (1 + (nbrs B u).card + (nbrs B (fl i u)).card) := by omega
  have h6 : (d : ℝ) ≤ (J B u i).card + (1 + (nbrs B u).card + (nbrs B (fl i u)).card) := by exact_mod_cast h5
  linarith [hβ u, hβ (fl i u)]

/-- The amount sent by the edge `(u,i)` through the direction `j`. -/
def wt (γ : Field d) (u : V d) (i j : Fin d) : ℝ := if j ∈ J B u i then γ u i / (J B u i).card else 0

def g1 (γ : Field d) (y : V d) (m : Fin d) : ℝ := ∑ i, wt B γ y i m
def g2 (γ : Field d) (y : V d) (m : Fin d) : ℝ := ∑ j, wt B γ (fl j y) m j

def N (γ : Field d) : Field d := fun y m => g1 B γ y m + g1 B γ (fl m y) m - g2 B γ y m

def onB (y : V d) (m : Fin d) : Prop := y ∈ B ∨ fl m y ∈ B

lemma onB_symm (y : V d) (m : Fin d) : onB B (fl m y) m ↔ onB B y m := by
  simp only [onB, flip2]
  exact or_comm

def K (γ : Field d) : Field d := fun y m => if onB B y m then 0 else N B γ y m
def Tm (γ : Field d) : Field d := fun y m => if onB B y m then N B γ y m else 0

lemma K_add_Tm (γ : Field d) : K B γ + Tm B γ = N B γ := by
  funext y m
  simp only [K, Tm, Pi.add_apply]
  split_ifs <;> simp

lemma wt_symm {γ : Field d} (hγ : Symm γ) (u : V d) (i j : Fin d) : wt B γ (fl i u) i j = wt B γ u i j := by
  simp only [wt, J_symm, hγ u i]

lemma g2_symm {γ : Field d} (hγ : Symm γ) (y : V d) (m : Fin d) : g2 B γ (fl m y) m = g2 B γ y m :=
  sum_congr rfl fun j _ => by rw [flip_comm, wt_symm B hγ]

lemma N_symm {γ : Field d} (hγ : Symm γ) : Symm (N B γ) := fun y m => by
  simp only [N, flip2, g2_symm B hγ]
  ring

lemma K_symm {γ : Field d} (hγ : Symm γ) : Symm (K B γ) := fun y m => by
  simp only [K, onB_symm, N_symm B hγ y m]

lemma Tm_symm {γ : Field d} (hγ : Symm γ) : Symm (Tm B γ) := fun y m => by
  simp only [Tm, onB_symm, N_symm B hγ y m]

lemma wt_add (γ δ : Field d) (u : V d) (i j : Fin d) : wt B (γ + δ) u i j = wt B γ u i j + wt B δ u i j := by
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp [add_div]

lemma wt_smul (c : ℝ) (γ : Field d) (u : V d) (i j : Fin d) : wt B (c • γ) u i j = c * wt B γ u i j := by
  simp only [wt, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_div_assoc]

lemma N_add (γ δ : Field d) : N B (γ + δ) = N B γ + N B δ := by
  funext y m
  simp only [N, g1, g2, wt_add, sum_add_distrib, Pi.add_apply]
  ring

lemma N_smul (c : ℝ) (γ : Field d) : N B (c • γ) = c • N B γ := by
  funext y m
  simp only [N, g1, g2, wt_smul, ← mul_sum, Pi.smul_apply, smul_eq_mul]
  ring

lemma sum_wt {γ : Field d} {u : V d} {i : Fin d} (h : γ u i = 0 ∨ (J B u i).Nonempty) : ∑ j, wt B γ u i j = γ u i := by
  simp only [wt]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rcases h with h | h
  · simp [h]
  · have : ((J B u i).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    field_simp

lemma bd_N {γ : Field d} (hJ : ∀ u i, (J B u i).Nonempty) (y : V d) : bd (N B γ) y = bd γ y := by
  have e : ∑ m, g1 B γ (fl m y) m = ∑ m, g2 B γ y m := by
    simp only [g1, g2]
    rw [sum_comm]
  have e' : ∑ m, g1 B γ y m = ∑ i, γ y i := by
    simp only [g1]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_wt B (Or.inr (hJ y i))
  simp only [bd, N, sum_sub_distrib, sum_add_distrib]
  rw [e, e']
  ring

section Bounds

variable {B} {β : ℝ} (hβ : ∀ v, ((nbrs B v).card : ℝ) ≤ β) (hβ0 : 0 ≤ β) (hsmall : 2 + 4 * β ≤ (d : ℝ) / 2) (hd : 0 < d)
include hβ hβ0 hsmall hd

lemma J_half (u : V d) (i : Fin d) : (d : ℝ) / 2 ≤ (J B u i).card := by
  have := J_card B hβ u i
  linarith

lemma J_nonempty (u : V d) (i : Fin d) : (J B u i).Nonempty := by
  rw [← card_pos]
  have h := J_half hβ hβ0 hsmall hd u i
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have : (0 : ℝ) < (J B u i).card := by linarith
  exact_mod_cast this

lemma wt_abs (γ : Field d) (u : V d) (i j : Fin d) : |wt B γ u i j| ≤ 2 / d * |γ u i| := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  unfold wt
  split_ifs
  · have h := J_half hβ hβ0 hsmall hd u i
    have hJ : (0 : ℝ) < (J B u i).card := by linarith
    rw [abs_div, abs_of_pos hJ, div_le_iff₀ hJ]
    calc |γ u i| = 2 / d * |γ u i| * ((d : ℝ) / 2) := by field_simp
      _ ≤ 2 / d * |γ u i| * (J B u i).card := by
        exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [abs_zero]
    positivity

lemma sum_wt_abs (γ : Field d) (u : V d) (i : Fin d) : ∑ j, |wt B γ u i j| = |γ u i| := by
  have hne := J_nonempty hβ hβ0 hsmall hd u i
  have hJ : (0 : ℝ) < (J B u i).card := by exact_mod_cast card_pos.mpr hne
  have e : ∀ j, |wt B γ u i j| = if j ∈ J B u i then |γ u i| / (J B u i).card else 0 := by
    intro j
    unfold wt
    split_ifs
    · rw [abs_div, abs_of_pos hJ]
    · exact abs_zero
  simp only [e]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

/-- The incident norm is at most multiplied by five. -/
lemma N_inc {γ : Field d} {a : ℝ} (h : IncLe γ a) : IncLe (N B γ) (5 * a) := by
  intro y
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ m, |g1 B γ y m| ≤ a := by
    calc ∑ m, |g1 B γ y m| ≤ ∑ m, ∑ i, |wt B γ y i m| := sum_le_sum fun m _ => abs_sum_le_sum_abs _ _
      _ = ∑ i, |γ y i| := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_wt_abs hβ hβ0 hsmall hd γ y i
      _ ≤ a := h y
  have h2 : ∀ z : Fin d → V d, ∑ m, ∑ i, 2 / d * |γ (z m) i| ≤ 2 * a := by
    intro z
    calc ∑ m, ∑ i, 2 / d * |γ (z m) i| ≤ ∑ _m : Fin d, 2 / d * a := by
          refine sum_le_sum fun m _ => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (h (z m)) (by positivity)
      _ = 2 * a := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have h3 : ∑ m, |g1 B γ (fl m y) m| ≤ 2 * a := by
    refine le_trans (sum_le_sum fun m _ => ?_) (h2 fun m => fl m y)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => wt_abs hβ hβ0 hsmall hd γ _ _ _)
  have h4 : ∑ m, |g2 B γ y m| ≤ 2 * a := by
    refine le_trans (sum_le_sum fun m _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => wt_abs hβ hβ0 hsmall hd γ _ _ _)) ?_
    rw [sum_comm]
    exact h2 fun j => fl j y
  have h5 : ∑ m, |N B γ y m| ≤ ∑ m, (|g1 B γ y m| + |g1 B γ (fl m y) m| + |g2 B γ y m|) :=
    sum_le_sum fun m _ => (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [sum_add_distrib, sum_add_distrib] at h5
  linarith

lemma K_inc {γ : Field d} {a : ℝ} (h : IncLe γ a) : IncLe (K B γ) (5 * a) :=
  (N_inc hβ hβ0 hsmall hd h).of_le fun v i => by
    unfold K
    split_ifs <;> simp

/-- A field on the edges at `B` with zero sums on `B` is almost entirely pushed out of `B`. -/
lemma Tm_inc {γ : Field d} (hγ : Symm γ) (hsupp : ∀ v i, ¬ onB B v i → γ v i = 0) (h0 : ∀ v ∈ B, bd γ v = 0)
    {a : ℝ} (h : IncLe γ a) : IncLe (Tm B γ) ((2 + 4 * β) / d * a) := by
  intro v
  have ha := h.nonneg
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  -- a side towards a vertex of `B` only receives from the other end
  have hzero : ∀ (u : V d) (i m : Fin d), fl m u ∈ B → wt B γ u i m = 0 := by
    intro u i m hu
    unfold wt
    rw [if_neg]
    exact fun hm => (mem_filter.mp hm).2.2.1 hu
  have hg2 : ∀ u m, onB B u m → g2 B γ u m = 0 := by
    intro u m hu
    refine sum_eq_zero fun j _ => ?_
    unfold wt
    rw [if_neg]
    intro hj
    have := (mem_filter.mp hj).2
    rw [flip2, flip_comm, flip2] at this
    exact hu.elim this.2.1 this.2.2
  have hg1 : ∀ u m, fl m u ∈ B → g1 B γ u m = 0 := fun u m hu => sum_eq_zero fun i _ => hzero u i m hu
  by_cases hv : v ∈ B
  · have e : ∀ m, Tm B γ v m = ∑ i, γ v i * ((if m ∈ J B v i then 1 / ((J B v i).card : ℝ) else 0) - 1 / d) := by
      intro m
      have hon : onB B v m := Or.inl hv
      have h1 : g1 B γ (fl m v) m = 0 := hg1 _ _ (by rwa [flip2])
      simp only [Tm, if_pos hon, N, h1, hg2 v m hon, add_zero, sub_zero]
      have hs : ∑ i, γ v i = 0 := h0 v hv
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, zero_mul, sub_zero, g1, wt]
      exact sum_congr rfl fun i _ => by split_ifs <;> ring
    have hb : ∀ i, ∑ m, |(if m ∈ J B v i then 1 / ((J B v i).card : ℝ) else 0) - 1 / d| ≤ (2 + 4 * β) / d := by
      intro i
      have hne := J_nonempty hβ hβ0 hsmall hd v i
      have hJ : (0 : ℝ) < (J B v i).card := by exact_mod_cast card_pos.mpr hne
      have hJd : ((J B v i).card : ℝ) ≤ d := by
        exact_mod_cast (card_le_univ (J B v i)).trans_eq (Fintype.card_fin d)
      have e1 : ∀ m, |(if m ∈ J B v i then 1 / ((J B v i).card : ℝ) else 0) - 1 / d| =
          (if m ∈ J B v i then 1 / ((J B v i).card : ℝ) - 2 / d else 0) + 1 / d := by
        intro m
        split_ifs
        · rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hJ hJd))]
          ring
        · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity), zero_add]
      simp only [e1]
      rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul]
      have := J_card B hβ v i
      have e2 : ((J B v i).card : ℝ) * (1 / (J B v i).card - 2 / d) + d * (1 / d) = 2 * ((d - (J B v i).card) / d) := by
        field_simp
        ring
      rw [e2, ← mul_div_assoc]
      gcongr
      linarith
    calc ∑ m, |Tm B γ v m| ≤ ∑ m, ∑ i, |γ v i| * |(if m ∈ J B v i then 1 / ((J B v i).card : ℝ) else 0) - 1 / d| := by
          refine sum_le_sum fun m _ => ?_
          rw [e m]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_mul _ _).le)
      _ = ∑ i, |γ v i| * ∑ m, |(if m ∈ J B v i then 1 / ((J B v i).card : ℝ) else 0) - 1 / d| := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      _ ≤ ∑ i, |γ v i| * ((2 + 4 * β) / d) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
      _ = (∑ i, |γ v i|) * ((2 + 4 * β) / d) := (sum_mul _ _ _).symm
      _ ≤ (2 + 4 * β) / d * a := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (h v) (by positivity)
  · have e : ∀ m, |Tm B γ v m| ≤ if m ∈ nbrs B v then 2 / d * a else 0 := by
      intro m
      by_cases hm : fl m v ∈ B
      · rw [if_pos (by simpa [nbrs] using hm)]
        have hon : onB B v m := Or.inr hm
        simp only [Tm, if_pos hon, N, hg1 v m hm, hg2 v m hon, zero_add, sub_zero]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum fun i _ => wt_abs hβ hβ0 hsmall hd γ (fl m v) i m).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (h _) (by positivity)
      · have hon : ¬ onB B v m := fun h' => h'.elim hv hm
        rw [if_neg (by simpa [nbrs] using hm)]
        simp [Tm, hon]
    refine (sum_le_sum fun m _ => e m).trans ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    calc ((nbrs B v).card : ℝ) * (2 / d * a) ≤ β * (2 / d * a) :=
          mul_le_mul_of_nonneg_right (hβ v) (by positivity)
      _ = (2 * β) / d * a := by ring
      _ ≤ (2 + 4 * β) / d * a := by
          gcongr ?_ / _ * _
          linarith

/-- Pointwise bound for the part of the first round that stays. -/
lemma K_abs {γ : Field d} (hsupp : ∀ v i, ¬ onB B v i → γ v i = 0) {g : ℝ} (hg : ∀ v i, |γ v i| ≤ g)
    (y : V d) (m : Fin d) : |K B γ y m| ≤ 8 * β * g / d := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg y m)
  unfold K
  split_ifs with hon
  · rw [abs_zero]
    positivity
  have hy : y ∉ B := fun h => hon (Or.inl h)
  have hym : fl m y ∉ B := fun h => hon (Or.inr h)
  -- sums with few nonzero terms
  have few : ∀ (f : Fin d → ℝ) (S : Finset (Fin d)), (∀ i ∉ S, f i = 0) → (∀ i, |f i| ≤ 2 / d * g) →
      |∑ i, f i| ≤ S.card * (2 / d * g) := by
    intro f S h0 h1
    rw [← sum_subset (subset_univ S) fun i _ hi => h0 i hi]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => h1 i
  have hw : ∀ u i j, |wt B γ u i j| ≤ 2 / d * g := fun u i j =>
    (wt_abs hβ hβ0 hsmall hd γ u i j).trans (mul_le_mul_of_nonneg_left (hg u i) (by positivity))
  have hw0 : ∀ u i j, γ u i = 0 → wt B γ u i j = 0 := fun u i j h => by
    unfold wt
    split_ifs <;> simp [h]
  have h1 : ∀ u, u ∉ B → |g1 B γ u m| ≤ β * (2 / d * g) := by
    intro u hu
    refine (few _ (nbrs B u) (fun i hi => hw0 _ _ _ (hsupp _ _ fun h => ?_)) fun i => hw _ _ _).trans
      (mul_le_mul_of_nonneg_right (hβ u) (by positivity))
    exact h.elim hu fun h' => hi (by simpa [nbrs] using h')
  have h2 : |g2 B γ y m| ≤ 2 * β * (2 / d * g) := by
    refine (few _ (nbrs B y ∪ nbrs B (fl m y)) (fun j hj => hw0 _ _ _ (hsupp _ _ fun h => ?_)) fun j => hw _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    · simp only [mem_union, nbrs, mem_filter, mem_univ, true_and, not_or] at hj
      rcases h with h | h
      · exact hj.1 h
      · rw [flip_comm] at h
        exact hj.2 h
    · have := card_union_le (nbrs B y) (nbrs B (fl m y))
      have h' : ((nbrs B y ∪ nbrs B (fl m y)).card : ℝ) ≤ (nbrs B y).card + (nbrs B (fl m y)).card := by
        exact_mod_cast this
      linarith [hβ y, hβ (fl m y)]
  refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (h1 y hy) (h1 _ hym)) h2).trans (le_of_eq ?_)
  ring

omit hβ hβ0 hsmall hd in
/-- The edges at `B` with zero sums on `B`. -/
def Γ (B : Finset (V d)) : Submodule ℝ (Field d) where
  carrier := {γ | Symm γ ∧ (∀ v i, ¬ onB B v i → γ v i = 0) ∧ ∀ v ∈ B, bd γ v = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => by simp [bd]⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, fun v i h => by simp [ha.2.1 v i h, hb.2.1 v i h],
    fun v hv => by rw [bd_add, ha.2.2 v hv, hb.2.2 v hv, add_zero]⟩
  smul_mem' := fun c x hx => ⟨fun v i => by simp [hx.1 v i], fun v i h => by simp [hx.2.1 v i h],
    fun v hv => by
      have := hx.2.2 v hv
      simp only [bd] at this ⊢
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, this, mul_zero]⟩

lemma Tm_mem {γ : Field d} (hγ : γ ∈ Γ B) : Tm B γ ∈ Γ B := by
  refine ⟨Tm_symm B hγ.1, fun v i h => by simp [Tm, h], fun v hv => ?_⟩
  have e : bd (Tm B γ) v = bd (N B γ) v := sum_congr rfl fun i _ => by simp [Tm, onB, hv]
  rw [e, bd_N B (J_nonempty hβ hβ0 hsmall hd), hγ.2.2 v hv]

def TL : Γ B →ₗ[ℝ] Γ B where
  toFun γ := ⟨Tm B γ.1, Tm_mem hβ hβ0 hsmall hd γ.2⟩
  map_add' γ δ := by
    refine Subtype.ext (funext fun v => funext fun i => ?_)
    show Tm B (γ.1 + δ.1) v i = Tm B γ.1 v i + Tm B δ.1 v i
    simp only [Tm, N_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c γ := by
    refine Subtype.ext (funext fun v => funext fun i => ?_)
    show Tm B (c • γ.1) v i = c * Tm B γ.1 v i
    simp only [Tm, N_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp

-- the least bound of the incident norm
omit hβ hβ0 hsmall hd in
lemma exists_max (γ : Field d) : ∃ a, IncLe γ a ∧ ∀ b, IncLe γ b → a ≤ b := by
  obtain ⟨v, -, hv⟩ := exists_max_image univ (fun v => ∑ i, |γ v i|) univ_nonempty
  exact ⟨_, fun w => hv w (mem_univ _), fun b hb => hb v⟩

/-- `η - T η = γ` has a solution, which is small. -/
lemma solve {γ : Field d} (hγ : γ ∈ Γ B) {a : ℝ} (ha : IncLe γ a) :
    ∃ η ∈ Γ B, η = γ + Tm B η ∧ IncLe η (2 * a) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hε : (2 + 4 * β) / d ≤ 1 / 2 := by
    rw [div_le_iff₀ hp]
    linarith
  have hhalf : ∀ η ∈ Γ B, ∀ b, IncLe η b → IncLe (Tm B η) (b / 2) := by
    intro η hη b hb
    refine (Tm_inc hβ hβ0 hsmall hd hη.1 hη.2.1 hη.2.2 hb).mono ?_
    have := mul_le_mul_of_nonneg_right hε hb.nonneg
    linarith
  let f : Γ B →ₗ[ℝ] Γ B := LinearMap.id - TL hβ hβ0 hsmall hd
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro η hη
    have e : η.1 = Tm B η.1 := by
      have := congrArg Subtype.val (sub_eq_zero.mp hη)
      exact this
    obtain ⟨b, hb, hmin⟩ := exists_max η.1
    have h2 := hhalf _ η.2 b hb
    rw [← e] at h2
    have hb0 : b ≤ 0 := by linarith [hmin _ h2]
    refine Subtype.ext (funext fun v => funext fun i => ?_)
    exact abs_eq_zero.mp (le_antisymm ((hb.entry v i).trans hb0) (abs_nonneg _))
  obtain ⟨η, hη⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨γ, hγ⟩
  have e : η.1 = γ + Tm B η.1 := by
    have h' : η.1 - Tm B η.1 = γ := congrArg Subtype.val hη
    rw [← h']
    abel
  refine ⟨η.1, η.2, e, ?_⟩
  obtain ⟨b, hb, hmin⟩ := exists_max η.1
  have h1 : IncLe η.1 (a + b / 2) := by
    have := ha.add (hhalf _ η.2 b hb)
    rwa [← e] at this
  exact hb.mono (by linarith [hmin _ h1])

end Bounds

end OffB

open OffB in
/-- **Lemma 6.2.** `x' = x₀ + k + r`, where `x₀` is `x` outside `B`. -/
theorem offB (B : Finset (V d)) {β : ℝ} (hβ : ∀ v, ((nbrs B v).card : ℝ) ≤ β) (hβ0 : 0 ≤ β)
    (hsmall : 2 + 4 * β ≤ (d : ℝ) / 2) (hd : 0 < d) {x : Field d} (hx : Symm x) (h0 : ∀ v ∈ B, bd x v = 0)
    {a g : ℝ} (ha : IncLe (fun v i => if onB B v i then x v i else 0) a)
    (hg : ∀ v i, onB B v i → |x v i| ≤ g) (hg0 : 0 ≤ g) :
    ∃ k r : Field d, Symm k ∧ Symm r ∧ (∀ v i, onB B v i → k v i = 0 ∧ r v i = 0) ∧
      (∀ v, bd (fun v i => if onB B v i then 0 else x v i) v + bd k v + bd r v = bd x v) ∧
      IncLe k (5 * a) ∧ (∀ v i, |k v i| ≤ 8 * β * g / d) ∧ IncLe r (10 * ((2 + 4 * β) / d * a)) := by
  set γ : Field d := fun v i => if onB B v i then x v i else 0 with hγdef
  have hsupp : ∀ v i, ¬ onB B v i → γ v i = 0 := fun v i h => if_neg h
  have hγs : Symm γ := fun v i => by simp only [hγdef, onB_symm, hx v i]
  have hγ : γ ∈ Γ B := by
    refine ⟨hγs, hsupp, fun v hv => ?_⟩
    rw [← h0 v hv]
    exact sum_congr rfl fun i _ => by simp [hγdef, onB, hv]
  obtain ⟨η, hη, he, hi⟩ := solve hβ hβ0 hsmall hd hγ ha
  have hζ := Tm_mem hβ hβ0 hsmall hd hη
  refine ⟨K B γ, K B (Tm B η), K_symm B hγs, K_symm B hζ.1, fun v i h => by simp [K, h], fun v => ?_,
    K_inc hβ hβ0 hsmall hd ha, ?_, ?_⟩
  · have e1 : bd (fun v i => if onB B v i then 0 else x v i) v = bd x v - bd γ v := by
      simp only [bd, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by
        simp only [hγdef]
        split_ifs <;> simp
    have e2 : bd (K B γ) v + bd (K B (Tm B η)) v = bd γ v := by
      have hK : K B γ + K B (Tm B η) = K B η := by
        funext y m
        have hN : N B η = N B γ + N B (Tm B η) := by
          rw [← N_add]
          exact congrArg (N B) he
        simp only [K, Pi.add_apply, hN]
        split_ifs <;> simp
      have hsplit : bd (K B η) v + bd (Tm B η) v = bd η v := by
        rw [← bd_add, K_add_Tm, bd_N B (J_nonempty hβ hβ0 hsmall hd)]
      have he' : bd η v = bd γ v + bd (Tm B η) v := by
        rw [← bd_add, ← he]
      rw [← bd_add, hK]
      linarith
    rw [e1]
    linarith
  · refine K_abs hβ hβ0 hsmall hd hsupp fun v i => ?_
    simp only [hγdef]
    split_ifs with h
    · exact hg v i h
    · simpa using hg0
  · have h := Tm_inc hβ hβ0 hsmall hd hη.1 hη.2.1 hη.2.2 hi
    refine (K_inc hβ hβ0 hsmall hd h).mono (le_of_eq ?_)
    ring

end GrayFine
