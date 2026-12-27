module

public import Intercalates.Assembly.Blocks

@[expose] public section

/-!
# Exchangeability of the rows

`Zc F i j l` counts the pairs of columns `c < d` with `F j c = F i d` and `F l d = F i c`. Its mean is `alph n` if
`j = l ≠ i` (the number of intercalates of two rows) and `bet n` if `i, j, l` are distinct; `alph n + (n - 2) bet n = n / 2`.
-/

namespace Intercalates.Mean

open Finset Equiv
open Intercalates.Assembly

variable {n : ℕ}

/-! ## Averages -/

theorem EU_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Perm (Fin n)) → ℝ) :
    EU n (fun F => ∑ i ∈ s, f i F) = ∑ i ∈ s, EU n (f i) := by
  unfold EU; rw [sum_comm, smul_sum]

theorem EU_congr {f g : (Fin n → Perm (Fin n)) → ℝ} (H : ∀ F ∈ latinSquares n, f F = g F) : EU n f = EU n g := by
  unfold EU; rw [sum_congr rfl H]

theorem EU_mono {f g : (Fin n → Perm (Fin n)) → ℝ} (H : ∀ F ∈ latinSquares n, f F ≤ g F) : EU n f ≤ EU n g := by
  unfold EU
  exact smul_le_smul_of_nonneg_left (sum_le_sum H) (by positivity)

theorem EU_sub (f g : (Fin n → Perm (Fin n)) → ℝ) : EU n (fun F => f F - g F) = EU n f - EU n g := by
  unfold EU; rw [sum_sub_distrib, smul_sub]

theorem EU_const_mul (c : ℝ) (f : (Fin n → Perm (Fin n)) → ℝ) : EU n (fun F => c * f F) = c * EU n f := by
  unfold EU; simp only [smul_eq_mul, ← mul_sum]; ring

theorem abs_EU_sub_le {f g : (Fin n → Perm (Fin n)) → ℝ} {e : ℝ} (H : ∀ F ∈ latinSquares n, |f F - g F| ≤ e) :
    |EU n f - EU n g| ≤ e := by
  rw [← EU_sub, abs_le]
  constructor
  · have := EU_mono (f := fun _ => -e) (g := fun F => f F - g F) fun F hF => (abs_le.1 (H F hF)).1
    rwa [EU_const] at this
  · have := EU_mono (f := fun F => f F - g F) (g := fun _ => e) fun F hF => (abs_le.1 (H F hF)).2
    rwa [EU_const] at this

/-! ## One Latin square -/

def Zc (F : Fin n → Perm (Fin n)) (i j l : ℕ) : ℝ :=
  ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ ext F j p.1 = ext F i p.2 ∧ ext F l p.2 = ext F i p.1).card : ℝ)

theorem Zc_nonneg (F : Fin n → Perm (Fin n)) (i j l : ℕ) : 0 ≤ Zc F i j l := Nat.cast_nonneg _

theorem Zc_same (F : Fin n → Perm (Fin n)) (i j : ℕ) : Zc F i j j = (rowX (ext F i) (ext F j) : ℝ) := by
  unfold Zc rowX
  congr 2
  refine filter_congr fun p _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1.symm⟩

theorem coll_rounds {F : Fin n → Perm (Fin n)} (hF : LatinSeq.IsLatinSquare F) {t i : ℕ} (ht : t ≤ n) (hi : i < n) :
    (coll (hostG (rounds t F)) (ext F i) : ℝ) = ∑ j ∈ (range t).erase i, ∑ l ∈ (range t).erase i, Zc F i j l := by
  have used : ∀ c s : Fin n, ¬hostG (rounds t F) c s ↔ ∃ j ∈ range t, ext F j c = s := by
    intro c s
    simp [hostG, rounds, List.forall_mem_ofFn_iff]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, x.2, hx⟩
    · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj⟩, h⟩
  have uniq : ∀ (c : Fin n) (j l : ℕ), j < n → l < n → ext F j c = ext F l c → j = l := by
    intro c j l hj hl h
    rw [ext_of_lt F hj, ext_of_lt F hl] at h
    obtain ⟨m, -, u⟩ := hF c (F ⟨j, hj⟩ c)
    exact congrArg Fin.val ((u ⟨j, hj⟩ rfl).trans (u ⟨l, hl⟩ h.symm).symm)
  have one : ∀ (c s : Fin n), ext F i c ≠ s →
      (if ¬hostG (rounds t F) c s then (1 : ℝ) else 0) = ∑ j ∈ (range t).erase i, if ext F j c = s then (1 : ℝ) else 0 := by
    intro c s ne
    by_cases h : ¬hostG (rounds t F) c s
    · rw [if_pos h]
      obtain ⟨j, hj, e⟩ := (used c s).1 h
      have ji : j ≠ i := fun q => ne (q ▸ e)
      rw [sum_eq_single_of_mem j (mem_erase.2 ⟨ji, hj⟩), if_pos e]
      intro l hl lj
      refine if_neg fun q => lj ?_
      exact uniq c l j ((mem_range.1 (mem_of_mem_erase hl)).trans_le ht) ((mem_range.1 hj).trans_le ht) (q.trans e.symm)
    · rw [if_neg h]
      refine (sum_eq_zero fun j hj => if_neg fun q => h ?_).symm
      exact (used c s).2 ⟨j, mem_of_mem_erase hj, q⟩
  have rhs : ∑ j ∈ (range t).erase i, ∑ l ∈ (range t).erase i, Zc F i j l = ∑ p : Fin n × Fin n, if p.1 < p.2 then
      (∑ j ∈ (range t).erase i, if ext F j p.1 = ext F i p.2 then (1 : ℝ) else 0) *
        (∑ l ∈ (range t).erase i, if ext F l p.2 = ext F i p.1 then (1 : ℝ) else 0) else 0 := by
    unfold Zc
    simp only [← sum_boole]
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [sum_mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by
        by_cases a : ext F j p.1 = ext F i p.2 <;> simp [a, h]
    · exact sum_eq_zero fun j _ => sum_eq_zero fun l _ => if_neg fun q => h q.1
  rw [rhs]
  unfold coll
  rw [← sum_boole]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.1 < p.2
  · have ne : ∀ a b : Fin n, a ≠ b → ext F i a ≠ ext F i b := fun a b ab q => ab ((ext F i).injective q)
    rw [if_pos h, ← one _ _ (ne _ _ h.ne), ← one _ _ (ne _ _ h.ne')]
    by_cases a : hostG (rounds t F) p.1 (ext F i p.2) <;> by_cases b : hostG (rounds t F) p.2 (ext F i p.1) <;>
      simp [a, b, h]
  · rw [if_neg h, if_neg fun q => h q.1]

theorem sum_cast_range (a : ℕ) : ∑ t ∈ range a, (t : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih]; push_cast; ring

theorem card_lt_pairs (n : ℕ) :
    ((univ.filter fun p : Fin n × Fin n => p.1 < p.2).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have c : (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = ∑ j : Fin n, j.1 := by
    rw [card_filter, ← univ_product_univ, sum_product_right]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_filter, show (univ.filter fun i : Fin n => i < j) = Iio j by ext; simp, Fin.card_Iio]
  rw [c, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)), sum_cast_range]

/-- With all the rows, the count does not depend on the square. -/
theorem sum_Zc_all {F : Fin n → Perm (Fin n)} (hF : LatinSeq.IsLatinSquare F) {i : ℕ} (hi : i < n) :
    ∑ j ∈ (range n).erase i, ∑ l ∈ (range n).erase i, Zc F i j l = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [← coll_rounds hF le_rfl hi, ← card_lt_pairs]
  unfold coll
  congr 2
  refine filter_congr fun p _ => and_iff_left_of_imp fun _ => ?_
  have full : ∀ c s : Fin n, ¬hostG (rounds n F) c s := by
    intro c s h
    obtain ⟨j, hj, -⟩ := hF c s
    refine h (F j) ?_ hj
    unfold rounds
    rw [List.mem_ofFn]
    exact ⟨j, ext_of_lt F j.2⟩
  exact ⟨full _ _, full _ _⟩

/-! ## Exchangeability -/

theorem ext_perm (F : Fin n → Perm (Fin n)) (ρ : Perm (Fin n)) {i : ℕ} (hi : i < n) :
    ext (F ∘ ρ) i = ext F (ρ ⟨i, hi⟩) := by
  rw [ext_of_lt _ hi, ext_of_lt F (ρ ⟨i, hi⟩).2]; rfl

theorem exists_row_perm {k : ℕ} (hk : k ≤ n) (p : Fin k → ℕ) (lt : ∀ r, p r < n) (inj : Function.Injective p) :
    ∃ ρ : Perm (Fin n), ∀ r : Fin k, (ρ ⟨r, r.2.trans_le hk⟩ : ℕ) = p r := by
  obtain ⟨ρ, hρ⟩ := Schedules.exists_perm_comp (κ := Fin k) (I := Fin n) (Fin.castLEEmb hk)
    ⟨fun r => ⟨p r, lt r⟩, fun a b h => inj (congrArg Fin.val h)⟩
  exact ⟨ρ, fun r => congrArg Fin.val (hρ r)⟩

/-- The mean number of intercalates of two rows. -/
noncomputable def alph (n : ℕ) : ℝ := EU n fun F => Zc F 0 1 1

/-- The same for three different rows. -/
noncomputable def bet (n : ℕ) : ℝ := EU n fun F => Zc F 0 1 2

theorem EU_Zc_two {i j : ℕ} (hi : i < n) (hj : j < n) (ne : i ≠ j) : EU n (fun F => Zc F i j j) = alph n := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨ρ, hρ⟩ := exists_row_perm h2 ![i, j] (fun r => by fin_cases r <;> simpa) (by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
  unfold alph
  rw [← EU_comp_perm ρ fun F => Zc F 0 1 1]
  refine EU_congr fun F _ => ?_
  have e0 := hρ 0
  have e1 := hρ 1
  simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  unfold Zc
  rw [ext_perm F ρ (show 0 < n by omega), ext_perm F ρ (show 1 < n by omega), e0, e1]

theorem EU_Zc_three {i j l : ℕ} (hi : i < n) (hj : j < n) (hl : l < n) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    EU n (fun F => Zc F i j l) = bet n := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨ρ, hρ⟩ := exists_row_perm h3 ![i, j, l] (fun r => by fin_cases r <;> simpa) (by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
  unfold bet
  rw [← EU_comp_perm ρ fun F => Zc F 0 1 2]
  refine EU_congr fun F _ => ?_
  have e0 := hρ 0
  have e1 := hρ 1
  have e2 := hρ 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e0 e1 e2
  unfold Zc
  rw [ext_perm F ρ (show 0 < n by omega), ext_perm F ρ (show 1 < n by omega), ext_perm F ρ (show 2 < n by omega),
    e0, e1, e2]

/-- The mean of the double sum over the other rows among the first `t`. -/
theorem EU_sum_Zc {t i : ℕ} (ht : t ≤ n) (hi : i < t) :
    EU n (fun F => ∑ j ∈ (range t).erase i, ∑ l ∈ (range t).erase i, Zc F i j l) =
      ((t : ℝ) - 1) * alph n + ((t : ℝ) - 1) * ((t : ℝ) - 2) * bet n := by
  have card : (((range t).erase i).card : ℝ) = (t : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_range.2 hi), card_range, Nat.cast_sub (by omega), Nat.cast_one]
  have inner : ∀ j ∈ (range t).erase i, ∑ l ∈ (range t).erase i, EU n (fun F => Zc F i j l) =
      alph n + ((t : ℝ) - 2) * bet n := by
    intro j hj
    obtain ⟨ji, jt⟩ := mem_erase.1 hj
    have jn : j < n := (mem_range.1 jt).trans_le ht
    have rest : ∀ l ∈ ((range t).erase i).erase j, EU n (fun F => Zc F i j l) = bet n := by
      intro l hl
      obtain ⟨lj, hl'⟩ := mem_erase.1 hl
      obtain ⟨li, lt⟩ := mem_erase.1 hl'
      exact EU_Zc_three (hi.trans_le ht) jn ((mem_range.1 lt).trans_le ht) ji.symm li.symm lj.symm
    rw [← add_sum_erase _ _ hj, sum_congr rfl rest, sum_const, nsmul_eq_mul, EU_Zc_two (hi.trans_le ht) jn ji.symm]
    have c : ((((range t).erase i).erase j).card : ℝ) = (t : ℝ) - 2 := by
      have := card_erase_add_one hj
      have h : ((((range t).erase i).erase j).card : ℝ) + 1 = (((range t).erase i).card : ℝ) := by exact_mod_cast this
      linarith
    rw [c]
  rw [EU_sum, sum_congr rfl fun j _ => EU_sum _ _, sum_congr rfl inner, sum_const, nsmul_eq_mul, card]
  ring

theorem alph_bet (h3 : 3 ≤ n) : alph n + ((n : ℝ) - 2) * bet n = (n : ℝ) / 2 := by
  have h := EU_sum_Zc (n := n) (t := n) (i := 0) le_rfl (by omega)
  have e : EU n (fun F => ∑ j ∈ (range n).erase 0, ∑ l ∈ (range n).erase 0, Zc F 0 j l) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [EU_congr (g := fun _ => (n : ℝ) * ((n : ℝ) - 1) / 2) fun F hF =>
      sum_Zc_all (mem_latinSquares.1 hF) (by omega), EU_const]
  rw [e] at h
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast h3
    intro q; linarith
  refine mul_left_cancel₀ h1 ?_
  linear_combination -h

theorem alph_nonneg (n : ℕ) : 0 ≤ alph n := by
  unfold alph EU
  exact smul_nonneg (by positivity) (sum_nonneg fun F _ => Zc_nonneg _ _ _ _)

theorem bet_nonneg (n : ℕ) : 0 ≤ bet n := by
  unfold bet EU
  exact smul_nonneg (by positivity) (sum_nonneg fun F _ => Zc_nonneg _ _ _ _)

/-- The expected number of intercalates. -/
theorem mean_numIntercalates (n : ℕ) :
    mean n (fun F => (numIntercalates F : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 * alph n := by
  have e : mean n (fun F => (numIntercalates F : ℝ)) = EU n (fun F => (numIntercalates F : ℝ)) := by
    unfold mean EU; rw [smul_eq_mul, div_eq_inv_mul]
  have X : ∀ F : Fin n → Perm (Fin n), (numIntercalates F : ℝ) =
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), Zc F p.1.1 p.2.1 p.2.1 := by
    intro F
    rw [numIntercalates_eq, sum_filter, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range fun c => ∑ c' ∈ range n, if c < c' then rowX (ext F c) (ext F c') else 0]
    push_cast
    refine sum_congr rfl fun c _ => ?_
    rw [← Fin.sum_univ_eq_sum_range fun c' => if (c : ℕ) < c' then ((rowX (ext F c) (ext F c') : ℕ) : ℝ) else 0]
    exact sum_congr rfl fun c' _ => by
      rw [Zc_same]
      exact if_congr Fin.lt_def.symm rfl rfl
  rw [e, EU_congr fun F _ => X F, EU_sum, ← card_lt_pairs, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp => ?_
  have lt : p.1 < p.2 := (mem_filter.1 hp).2
  exact EU_Zc_two p.1.2 p.2.2 fun q => lt.ne (Fin.ext q)

end Intercalates.Mean
