module

public import Schedules.T2E
public import Schedules.LotFBlocks

/-!
# Theorem 2: the colours are exchangeable
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix Sequential Filter
open scoped Topology

variable {N : ℕ}

/-! ## Averages -/

theorem EU_const (ne : (factorizations N).Nonempty) (c : ℝ) : EU N (fun _ => c) = c := by
  unfold EU
  rw [sum_const, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (card_pos.2 ne).ne' : ((factorizations N).card : ℝ) ≠ 0), one_mul]

theorem EU_add (f g : (Fin (N - 1) → Perm (Fin N)) → ℝ) : EU N (fun F => f F + g F) = EU N f + EU N g := by
  unfold EU; rw [sum_add_distrib, smul_add]

theorem EU_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin (N - 1) → Perm (Fin N)) → ℝ) :
    EU N (fun F => ∑ i ∈ s, f i F) = ∑ i ∈ s, EU N (f i) := by
  unfold EU
  rw [sum_comm, smul_sum]

theorem EU_mono {f g : (Fin (N - 1) → Perm (Fin N)) → ℝ} (H : ∀ F ∈ factorizations N, f F ≤ g F) :
    EU N f ≤ EU N g := by
  unfold EU
  rw [smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum H) (by positivity)

theorem EU_congr {f g : (Fin (N - 1) → Perm (Fin N)) → ℝ} (H : ∀ F ∈ factorizations N, f F = g F) :
    EU N f = EU N g := by
  unfold EU; rw [sum_congr rfl H]

theorem EU_const_mul (c : ℝ) (f : (Fin (N - 1) → Perm (Fin N)) → ℝ) : EU N (fun F => c * f F) = c * EU N f := by
  unfold EU; simp only [smul_eq_mul, ← mul_sum]; ring

/-- A bound on every factorization passes to the mean. -/
theorem abs_EU_sub_le (ne : (factorizations N).Nonempty) {f g : (Fin (N - 1) → Perm (Fin N)) → ℝ} {e : ℝ}
    (H : ∀ F ∈ factorizations N, |f F - g F| ≤ e) : |EU N f - EU N g| ≤ e := by
  have a := EU_mono (f := f) (g := fun F => g F + e) fun F hF => by
    have := (abs_le.1 (H F hF)).2; linarith
  have b := EU_mono (f := g) (g := fun F => f F + e) fun F hF => by
    have := (abs_le.1 (H F hF)).1; linarith
  rw [EU_add, EU_const ne] at a b
  rw [abs_le]; constructor <;> linarith

/-! ## One factorization -/

section One

variable {F : Fin (N - 1) → Perm (Fin N)}

theorem ext_matching (Fo : IsOneFactorization F) {i : ℕ} (hi : i < N - 1) : IsMatching (ext F i) := by
  rw [ext_of_lt F hi]; exact Fo.1 _

theorem ext_inj (Fo : IsOneFactorization F) {i j : ℕ} (hi : i < N - 1) (hj : j < N - 1) {x : Fin N}
    (q : ext F i x = ext F j x) : i = j := by
  rw [ext_of_lt F hi, ext_of_lt F hj] at q
  obtain ⟨c, -, un⟩ := Fo.2 x (F ⟨i, hi⟩ x) ((Fo.1 ⟨i, hi⟩).1 x).symm
  have a1 := un ⟨i, hi⟩ rfl
  have a2 := un ⟨j, hj⟩ q.symm
  exact congrArg Fin.val (a1.trans a2.symm)

theorem sched_rounds (Fo : IsOneFactorization F) {t : ℕ} (ht : t ≤ N - 1) : Sched (rounds t F) := by
  constructor
  · intro σ hσ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hσ
    exact ext_matching Fo (lt_of_lt_of_le i.2 ht)
  · unfold rounds
    rw [List.pairwise_ofFn]
    intro i j ij v q
    have := ext_inj Fo (lt_of_lt_of_le i.2 ht) (lt_of_lt_of_le j.2 ht) q
    exact absurd this (ne_of_lt ij)

theorem rnd_rounds {t i : ℕ} (hi : i < t) : rnd (rounds t F) i = ext F i := getD_rounds hi F

/-- `#{x : F_l F_i x = F_i F_j x}`. -/
def Zc (F : Fin (N - 1) → Perm (Fin N)) (i j l : ℕ) : ℝ :=
  ∑ x, if ext F l (ext F i x) = ext F i (ext F j x) then 1 else 0

theorem fm_rounds (Fo : IsOneFactorization F) {t : ℕ} (ht : t ≤ N - 1) (x w : Fin N) :
    fm (hostGraph (rounds t F)) x w = ∑ j ∈ range t, if ext F j x = w then (1 : ℝ) else 0 := by
  have m : w ∈ fN (hostGraph (rounds t F)) x ↔ ∃ j ∈ range t, ext F j x = w := by
    rw [mem_fN_host (sched_rounds Fo ht)]
    constructor
    · rintro ⟨σ, hσ, e⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hσ
      exact ⟨i, mem_range.2 i.2, e⟩
    · rintro ⟨j, hj, e⟩
      exact ⟨_, List.mem_ofFn.2 ⟨⟨j, mem_range.1 hj⟩, rfl⟩, e⟩
  rw [fm_apply]
  split_ifs with c
  · obtain ⟨j, hj, e⟩ := m.1 c
    rw [sum_eq_single_of_mem j hj, if_pos e]
    intro k hk ne
    refine if_neg fun q => ne ?_
    exact ext_inj Fo (lt_of_lt_of_le (mem_range.1 hk) ht) (lt_of_lt_of_le (mem_range.1 hj) ht) (q.trans e.symm)
  · exact (sum_eq_zero fun j hj => if_neg fun q => c (m.2 ⟨j, hj, q⟩)).symm

theorem Ust_rounds (Fo : IsOneFactorization F) {t : ℕ} (ht : t ≤ N - 1) (i : ℕ) :
    Ust (hostGraph (rounds t F)) (ext F i) = ∑ j ∈ range t, ∑ l ∈ range t, Zc F i j l := by
  have row : ∀ x : Fin N, ∑ a, fm (hostGraph (rounds t F)) x a * fm (hostGraph (rounds t F)) (ext F i x) (ext F i a) =
      ∑ j ∈ range t, ∑ l ∈ range t,
        if ext F l (ext F i x) = ext F i (ext F j x) then (1 : ℝ) else 0 := by
    intro x
    calc _ = ∑ a, ∑ j ∈ range t, (if ext F j x = a then (1 : ℝ) else 0) *
          fm (hostGraph (rounds t F)) (ext F i x) (ext F i a) := by
          refine sum_congr rfl fun a _ => ?_
          rw [fm_rounds Fo ht, sum_mul]
      _ = ∑ j ∈ range t, fm (hostGraph (rounds t F)) (ext F i x) (ext F i (ext F j x)) := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          simp only [ite_mul, one_mul, zero_mul]
          rw [sum_ite_eq univ (ext F j x), if_pos (mem_univ _)]
      _ = _ := sum_congr rfl fun j _ => fm_rounds Fo ht _ _
  unfold Ust Zc
  rw [sum_congr rfl fun x _ => row x, sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

/-- With all the colours, the count is deterministic. -/
theorem sum_Zc_all (Fo : IsOneFactorization F) {i : ℕ} (hi : i < N - 1) :
    ∑ j ∈ range (N - 1), ∑ l ∈ range (N - 1), Zc F i j l = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
  have one : ∀ j < N - 1, ∀ x : Fin N, ∑ l ∈ range (N - 1),
      (if ext F l (ext F i x) = ext F i (ext F j x) then (1 : ℝ) else 0) = 1 := by
    intro j hj x
    have ne : ext F i x ≠ ext F i (ext F j x) := fun q =>
      (ext_matching Fo hj).1 x ((ext F i).injective q).symm
    obtain ⟨c, hc, -⟩ := Fo.2 (ext F i x) (ext F i (ext F j x)) ne
    have e : ext F c.1 (ext F i x) = ext F i (ext F j x) := by
      rw [ext_of_lt F c.2]; exact hc
    rw [sum_eq_single_of_mem c.1 (mem_range.2 c.2), if_pos e]
    intro k hk kne
    refine if_neg fun q => kne ?_
    exact ext_inj Fo (mem_range.1 hk) c.2 (q.trans e.symm)
  have e : ∀ j ∈ range (N - 1), ∑ l ∈ range (N - 1), Zc F i j l = (N : ℝ) := by
    intro j hj
    unfold Zc
    rw [sum_comm, sum_congr rfl fun x _ => one j (mem_range.1 hj) x, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem Zc_iii (Fo : IsOneFactorization F) {i : ℕ} (hi : i < N - 1) : Zc F i i i = N := by
  unfold Zc
  rw [sum_congr rfl fun x _ => if_pos rfl, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem Zc_iil (Fo : IsOneFactorization F) {i l : ℕ} (hi : i < N - 1) (hl : l < N - 1) (ne : l ≠ i) :
    Zc F i i l = 0 := by
  refine sum_eq_zero fun x _ => if_neg fun q => ne ?_
  have m := ext_matching Fo hi
  refine ext_inj Fo hl hi (x := ext F i x) ?_
  rw [q]

theorem Zc_iji (Fo : IsOneFactorization F) {i j : ℕ} (hi : i < N - 1) (hj : j < N - 1) (ne : j ≠ i) :
    Zc F i j i = 0 := by
  refine sum_eq_zero fun x _ => if_neg fun q => ne ?_
  exact ext_inj Fo hj hi (x := x) ((ext F i).injective q).symm

/-- `Y(τ_i, σ_j)`. -/
theorem Zc_ijj (i j : ℕ) : Zc F i j j = (Yst (ext F i) (ext F j) : ℝ) := by
  unfold Zc Yst
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun x _ => by push_cast; rfl

end One

/-! ## Exchangeability -/

theorem ext_perm (F : Fin (N - 1) → Perm (Fin N)) (ρ : Perm (Fin (N - 1))) {i : ℕ} (hi : i < N - 1) :
    ext (F ∘ ρ) i = ext F (ρ ⟨i, hi⟩).1 := by
  rw [ext_of_lt _ hi, ext_of_lt F (ρ ⟨i, hi⟩).2]
  rfl

/-- Some permutation of the colours sends `0, 1, 2` to `i, j, l`. -/
theorem exists_colour_perm {k : ℕ} (hk : k ≤ N - 1) (p : Fin k → ℕ) (lt : ∀ r, p r < N - 1)
    (inj : Function.Injective p) :
    ∃ ρ : Perm (Fin (N - 1)), ∀ r : Fin k, (ρ ⟨r.1, lt_of_lt_of_le r.2 hk⟩).1 = p r := by
  obtain ⟨ρ, hρ⟩ := exists_perm_comp (κ := Fin k) (I := Fin (N - 1))
    ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hk⟩, fun a b q => Fin.ext (by simpa using congrArg Fin.val q)⟩
    ⟨fun r => ⟨p r, lt r⟩, fun a b q => inj (by simpa using congrArg Fin.val q)⟩
  refine ⟨ρ, fun r => ?_⟩
  have := hρ r
  exact congrArg Fin.val this

/-- `E Y(τ_0, σ_1)`. -/
noncomputable def gam (N : ℕ) : ℝ := EU N (fun F => Zc F 0 1 1)

/-- The same for three different colours. -/
noncomputable def bet (N : ℕ) : ℝ := EU N (fun F => Zc F 0 1 2)

theorem EU_Zc_two (h2 : 2 ≤ N - 1) {i j : ℕ} (hi : i < N - 1) (hj : j < N - 1) (ne : i ≠ j) :
    EU N (fun F => Zc F i j j) = gam N := by
  obtain ⟨ρ, hρ⟩ := exists_colour_perm h2 ![i, j] (fun r => by fin_cases r <;> simpa) (fun a b q => by
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
  unfold gam
  rw [← EU_comp_perm ρ (fun F => Zc F 0 1 1)]
  refine EU_congr fun F _ => ?_
  have e0 : ext (F ∘ ρ) 0 = ext F i := by
    rw [ext_perm F ρ (show 0 < N - 1 by omega), show (ρ ⟨0, _⟩).1 = i from hρ 0]
  have e1 : ext (F ∘ ρ) 1 = ext F j := by
    rw [ext_perm F ρ (show 1 < N - 1 by omega), show (ρ ⟨1, _⟩).1 = j from hρ 1]
  unfold Zc
  rw [e0, e1]

theorem EU_Zc_three (h3 : 3 ≤ N - 1) {i j l : ℕ} (hi : i < N - 1) (hj : j < N - 1) (hl : l < N - 1)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) : EU N (fun F => Zc F i j l) = bet N := by
  obtain ⟨ρ, hρ⟩ := exists_colour_perm h3 ![i, j, l] (fun r => by fin_cases r <;> simpa) (fun a b q => by
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
  unfold bet
  rw [← EU_comp_perm ρ (fun F => Zc F 0 1 2)]
  refine EU_congr fun F _ => ?_
  have e0 : ext (F ∘ ρ) 0 = ext F i := by
    rw [ext_perm F ρ (show 0 < N - 1 by omega), show (ρ ⟨0, _⟩).1 = i from hρ 0]
  have e1 : ext (F ∘ ρ) 1 = ext F j := by
    rw [ext_perm F ρ (show 1 < N - 1 by omega), show (ρ ⟨1, _⟩).1 = j from hρ 1]
  have e2 : ext (F ∘ ρ) 2 = ext F l := by
    rw [ext_perm F ρ (show 2 < N - 1 by omega), show (ρ ⟨2, _⟩).1 = l from hρ 2]
  unfold Zc
  rw [e0, e1, e2]

/-- The mean of the double sum over the first `t` colours. -/
theorem EU_sum_Zc (ne : (factorizations N).Nonempty) (h3 : 3 ≤ N - 1) {t i : ℕ} (ht : t ≤ N - 1) (hi : i < t) :
    EU N (fun F => ∑ j ∈ range t, ∑ l ∈ range t, Zc F i j l) =
      N + ((t : ℝ) - 1) * gam N + ((t : ℝ) - 1) * ((t : ℝ) - 2) * bet N := by
  have iN : i < N - 1 := lt_of_lt_of_le hi ht
  have lt : ∀ j ∈ range t, j < N - 1 := fun j hj => lt_of_lt_of_le (mem_range.1 hj) ht
  rw [EU_sum]
  rw [sum_congr rfl fun j _ => EU_sum (range t) (fun l F => Zc F i j l)]
  have iR : i ∈ range t := mem_range.2 hi
  have card1 : (((range t).erase i).card : ℝ) = (t : ℝ) - 1 := by
    rw [card_erase_of_mem iR, card_range, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have diag : ∑ l ∈ range t, EU N (fun F => Zc F i i l) = N := by
    rw [sum_eq_single_of_mem i iR]
    · rw [EU_congr (g := fun _ => (N : ℝ)) fun F hF => Zc_iii (mem_factorizations.1 hF) iN, EU_const ne]
    · intro l hl q
      rw [EU_congr (g := fun _ => (0 : ℝ)) fun F hF => Zc_iil (mem_factorizations.1 hF) iN (lt l hl) q,
        EU_const ne]
  have other : ∀ j ∈ (range t).erase i, ∑ l ∈ range t, EU N (fun F => Zc F i j l) =
      gam N + ((t : ℝ) - 2) * bet N := by
    intro j hj
    obtain ⟨ji, jR⟩ := mem_erase.1 hj
    rw [← add_sum_erase _ _ iR]
    have z : EU N (fun F => Zc F i j i) = 0 := by
      rw [EU_congr (g := fun _ => (0 : ℝ)) fun F hF => Zc_iji (mem_factorizations.1 hF) iN (lt j jR) ji,
        EU_const ne]
    have jE : j ∈ (range t).erase i := mem_erase.2 ⟨ji, jR⟩
    rw [z, zero_add, ← add_sum_erase _ _ jE, EU_Zc_two (by omega) iN (lt j jR) (Ne.symm ji)]
    congr 1
    have each : ∀ l ∈ ((range t).erase i).erase j, EU N (fun F => Zc F i j l) = bet N := by
      intro l hl
      obtain ⟨lj, hl'⟩ := mem_erase.1 hl
      obtain ⟨li, lR⟩ := mem_erase.1 hl'
      exact EU_Zc_three h3 iN (lt j jR) (lt l lR) (Ne.symm ji) (Ne.symm li) (Ne.symm lj)
    have t2 : 2 ≤ t := by
      have := mem_range.1 jR
      omega
    rw [sum_congr rfl each, sum_const, nsmul_eq_mul, card_erase_of_mem jE, card_erase_of_mem iR, card_range,
      show t - 1 - 1 = t - 2 by omega, Nat.cast_sub t2, Nat.cast_ofNat]
  rw [← add_sum_erase _ _ iR, diag, sum_congr rfl other, sum_const, nsmul_eq_mul, card1]
  ring

theorem bet_eq (ne : (factorizations N).Nonempty) (h4 : 4 ≤ N - 1) : ((N : ℝ) - 3) * bet N = N - gam N := by
  have A := EU_sum_Zc ne (by omega) (le_refl (N - 1)) (show 0 < N - 1 by omega)
  rw [EU_congr (g := fun _ => (N : ℝ) * ((N - 1 : ℕ) : ℝ))
    (fun F hF => sum_Zc_all (mem_factorizations.1 hF) (show 0 < N - 1 by omega)), EU_const ne] at A
  have c : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [c] at A
  have n2 : (N : ℝ) - 2 ≠ 0 := by
    have : (5 : ℝ) ≤ N := by exact_mod_cast (show 5 ≤ N by omega)
    linarith
  refine mul_left_cancel₀ n2 ?_
  linear_combination -A

theorem gam_bounds (ne : (factorizations N).Nonempty) : 0 ≤ gam N ∧ gam N ≤ N := by
  have pt : ∀ F : Fin (N - 1) → Perm (Fin N), 0 ≤ Zc F 0 1 1 ∧ Zc F 0 1 1 ≤ N := by
    intro F
    refine ⟨sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
    refine (sum_le_sum fun x _ => show _ ≤ (1 : ℝ) by split_ifs <;> norm_num).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold gam
  constructor
  · have := EU_mono (N := N) (f := fun _ => (0 : ℝ)) (g := fun F => Zc F 0 1 1) fun F _ => (pt F).1
    rwa [EU_const ne] at this
  · have := EU_mono (N := N) (f := fun F => Zc F 0 1 1) (g := fun _ => (N : ℝ)) fun F _ => (pt F).2
    rwa [EU_const ne] at this

end Schedules
