module

public import Schedules.Lemma8A
public import Schedules.Lemma6

/-!
# Lemma 9, preliminaries: the increment of `V^A` and the estimate (5) on `c_A`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N t : ℕ}

/-- The matching of the round `i`. -/
def rnd (h : List (Perm (Fin N))) (i : ℕ) : Perm (Fin N) := h.getD i 1

/-- The colours of `A` already used. -/
def At (A : Finset ℕ) (h : List (Perm (Fin N))) : Finset ℕ := (range h.length).filter (· ∈ A)

/-- `V^A`, counted as ordered pairs (four times the paper's). -/
noncomputable def Vst (A : Finset ℕ) (h : List (Perm (Fin N))) : ℝ :=
  ∑ i ∈ At A h, (Ust (hostGraph h) (rnd h i) - N)

theorem At_card_le (A : Finset ℕ) (h : List (Perm (Fin N))) : (At A h).card ≤ h.length :=
  (card_filter_le _ _).trans (card_range _).le

theorem At_snoc (A : Finset ℕ) (h : List (Perm (Fin N))) (a : Perm (Fin N)) :
    At A (h ++ [a]) = if h.length ∈ A then insert h.length (At A h) else At A h := by
  unfold At
  rw [List.length_append, List.length_singleton, range_add_one, filter_insert]

theorem rnd_mem {h : List (Perm (Fin N))} {i : ℕ} (hi : i < h.length) : rnd h i ∈ h := by
  unfold rnd
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem rnd_matching {h : List (Perm (Fin N))} (hh : Sched h) {i : ℕ} (hi : i < h.length) :
    Sequential.IsMatching (rnd h i) := hh.1 _ (rnd_mem hi)

theorem rnd_fm {h : List (Perm (Fin N))} (hh : Sched h) {i : ℕ} (hi : i < h.length) (x : Fin N) :
    fm (hostGraph h) x (rnd h i x) = 1 := by
  rw [fm_apply, if_pos]
  exact (mem_fN_host hh).2 ⟨_, rnd_mem hi, rfl⟩

theorem rnd_ne {h : List (Perm (Fin N))} (hh : Sched h) {i k : ℕ} (hi : i < h.length) (hk : k < h.length)
    (ik : i ≠ k) (x : Fin N) : rnd h i x ≠ rnd h k x := by
  unfold rnd
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
  rcases lt_or_gt_of_ne ik with o | o
  · exact List.pairwise_iff_getElem.1 hh.2 i k hi hk o x
  · exact (List.pairwise_iff_getElem.1 hh.2 k i hk hi o x).symm

/-- `c_A(x, y) = #{i ∈ A_t : σ_i x σ_i y ∈ F}`. -/
noncomputable def wA (A : Finset ℕ) (h : List (Perm (Fin N))) (x y : Fin N) : ℝ :=
  ∑ i ∈ At A h, fm (hostGraph h) (rnd h i x) (rnd h i y)

/-- **The increment of `V^A`.** -/
theorem Vst_snoc {A : Finset ℕ} {h : List (Perm (Fin N))} {a : Perm (Fin N)} (hh : Sched h) (ha : a ∈ nextSet h) :
    Vst A (h ++ [a]) = Vst A h + (2 * (∑ x, wA A h x (a x)) + ∑ i ∈ At A h, (Yst (rnd h i) a : ℝ)) +
      if h.length ∈ A then Ust (hostGraph h) a else 0 := by
  have nf := next_notMem_fN ha
  have inv := (mem_nextSet.1 ha).1
  have snoc := fm_snoc hh ha nf
  have old : ∀ i ∈ At A h, Ust (hostGraph (h ++ [a])) (rnd (h ++ [a]) i) - N =
      (Ust (hostGraph h) (rnd h i) - N) + (2 * Cst (hostGraph h) (rnd h i) a + (Yst (rnd h i) a : ℝ)) := by
    intro i hi
    have il : i < h.length := mem_range.1 (mem_filter.1 hi).1
    have e : rnd (h ++ [a]) i = rnd h i := getD_append_lt _ _ _ il
    have iτ := (rnd_matching hh il).2
    rw [e, ← trace_AMAM iτ, ← trace_AMAM iτ, snoc, trace_U_add, trace_cross inv iτ, trace_MTMT inv iτ]
    ring
  have sumC : ∑ x, wA A h x (a x) = ∑ i ∈ At A h, Cst (hostGraph h) (rnd h i) a := by
    unfold wA Cst
    rw [sum_comm]
  have main : ∑ i ∈ At A h, (Ust (hostGraph (h ++ [a])) (rnd (h ++ [a]) i) - N) =
      Vst A h + (2 * (∑ x, wA A h x (a x)) + ∑ i ∈ At A h, (Yst (rnd h i) a : ℝ)) := by
    rw [sum_congr rfl old, sum_add_distrib, sum_add_distrib, sumC, mul_sum]
    rfl
  have new : Ust (hostGraph (h ++ [a])) (rnd (h ++ [a]) h.length) - N = Ust (hostGraph h) a := by
    have e : rnd (h ++ [a]) h.length = a := by
      unfold rnd
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
      simp
    have M2 := pM_sq inv
    have tXM : trace (fm (hostGraph h) * pM a) = 0 := by
      rw [trace_mul_pM _ inv]
      exact sum_eq_zero fun x _ => by rw [fm_apply, if_neg (nf x)]
    have c : trace (fm (hostGraph h) * pM a * (pM a * pM a)) = 0 := by rw [M2, Matrix.mul_one, tXM]
    have d : trace (pM a * pM a * (pM a * pM a)) = N := by
      rw [M2, Matrix.one_mul, trace_one, Fintype.card_fin]
    rw [e, ← trace_AMAM inv, ← trace_AMAM inv, snoc, trace_U_add, c, d]
    ring
  unfold Vst
  rw [At_snoc]
  split_ifs with q
  · have ni : h.length ∉ At A h := fun m => by have := mem_range.1 (mem_filter.1 m).1; omega
    rw [sum_insert ni, new, main]
    unfold Vst; ring
  · rw [main, add_zero]
    rfl

theorem wA_nonneg (A : Finset ℕ) (h : List (Perm (Fin N))) (x y : Fin N) : 0 ≤ wA A h x y :=
  sum_nonneg fun _ _ => fm_nonneg _ _

theorem sum_wA {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) :
    ∑ x, ∑ y, wA A h x y = (At A h).card * (N * h.length) := by
  have H := isHost_of_sched hh
  have each : ∀ i : ℕ, ∑ x, ∑ y, fm (hostGraph h) (rnd h i x) (rnd h i y) = (N : ℝ) * h.length := by
    intro i
    have a : ∀ x : Fin N, ∑ y, fm (hostGraph h) (rnd h i x) (rnd h i y) = (h.length : ℝ) := by
      intro x
      rw [Equiv.sum_comp (rnd h i) (fun y => fm (hostGraph h) (rnd h i x) y), sum_fm H]
    simp only [a]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have sw : ∑ x, ∑ y, wA A h x y = ∑ i ∈ At A h, ∑ x, ∑ y, fm (hostGraph h) (rnd h i x) (rnd h i y) := by
    unfold wA
    rw [sum_comm (s := At A h)]
    exact sum_congr rfl fun x _ => sum_comm
  rw [sw]
  simp only [each]
  rw [sum_const, nsmul_eq_mul]

/-- `Σ_{x,y} g(x,y) g(σx,σy) = N (N - 2t) + V(σ)`. -/
theorem sum_gg {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (h : IsHost G N t) {σ : Perm (Fin N)}
    (inv : ∀ x, σ (σ x) = x) :
    ∑ x, ∑ y, gi G x y * gi G (σ x) (σ y) = (N : ℝ) * (N - 2 * t) + (Ust G σ - N) := by
  have g : ∀ u v : Fin N, gi G u v = 1 - (1 : Mat N) u v - fm G u v := by
    intro u v; unfold gi; rw [gm_eq, Matrix.sub_apply, Matrix.sub_apply]; rfl
  have e : ∀ x y : Fin N, gi G x y * gi G (σ x) (σ y) =
      1 - (1 : Mat N) x y - fm G x y - fm G (σ x) (σ y) + fm G x y * fm G (σ x) (σ y) := by
    intro x y
    rw [g, g]
    have o : (1 : Mat N) (σ x) (σ y) = (1 : Mat N) x y := by
      simp only [Matrix.one_apply, σ.injective.eq_iff]
    rw [o]
    by_cases q : x = y
    · subst q; simp [Matrix.one_apply, fm_diag]
    · rw [Matrix.one_apply_ne q]; ring
  have r1 : ∑ x : Fin N, ∑ y : Fin N, (1 : Mat N) x y = N := by
    simp [Matrix.one_apply]
  have r2 : ∑ x : Fin N, ∑ y, fm G x y = (N : ℝ) * t := by
    simp only [sum_fm h]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have r3 : ∑ x : Fin N, ∑ y, fm G (σ x) (σ y) = (N : ℝ) * t := by
    have a : ∀ x : Fin N, ∑ y, fm G (σ x) (σ y) = (t : ℝ) := fun x => by
      rw [Equiv.sum_comp σ (fun y => fm G (σ x) y), sum_fm h]
    simp only [a]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [e, sum_add_distrib, sum_sub_distrib]
  rw [r1, r2, r3]
  have c : ∑ x : Fin N, ∑ y : Fin N, (1 : ℝ) = (N : ℝ) * N := by simp
  rw [c]; unfold Ust; ring

theorem sum_g_wA {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) :
    ∑ x, ∑ y, gi (hostGraph h) x y * wA A h x y =
      (At A h).card * (N : ℝ) * ((h.length : ℝ) - 1) - Vst A h := by
  have H := isHost_of_sched hh
  have each : ∀ i ∈ At A h, ∑ x, ∑ y, gi (hostGraph h) x y * fm (hostGraph h) (rnd h i x) (rnd h i y) =
      (N : ℝ) * h.length - Ust (hostGraph h) (rnd h i) := by
    intro i _
    set σ := rnd h i with hσ
    have g : ∀ u v : Fin N, gi (hostGraph h) u v = 1 - (1 : Mat N) u v - fm (hostGraph h) u v := by
      intro u v; unfold gi; rw [gm_eq, Matrix.sub_apply, Matrix.sub_apply]; rfl
    have e : ∀ x y : Fin N, gi (hostGraph h) x y * fm (hostGraph h) (σ x) (σ y) =
        fm (hostGraph h) (σ x) (σ y) - (1 : Mat N) x y * fm (hostGraph h) (σ x) (σ y) - fm (hostGraph h) x y * fm (hostGraph h) (σ x) (σ y) := by
      intro x y; rw [g]; ring
    have d : ∀ x : Fin N, ∑ y, (1 : Mat N) x y * fm (hostGraph h) (σ x) (σ y) = 0 := by
      intro x
      simp [Matrix.one_apply, fm_diag]
    have a : ∀ x : Fin N, ∑ y, fm (hostGraph h) (σ x) (σ y) = (h.length : ℝ) := fun x => by
      rw [Equiv.sum_comp σ (fun y => fm (hostGraph h) (σ x) y), sum_fm H]
    simp only [e, sum_sub_distrib, d, a, sum_const_zero, sub_zero]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have sw : ∑ x, ∑ y, gi (hostGraph h) x y * wA A h x y =
      ∑ i ∈ At A h, ∑ x, ∑ y, gi (hostGraph h) x y * fm (hostGraph h) (rnd h i x) (rnd h i y) := by
    unfold wA
    simp only [mul_sum]
    rw [sum_comm (s := At A h)]
    exact sum_congr rfl fun x _ => sum_comm
  rw [sw, sum_congr rfl each]
  unfold Vst
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

end Schedules
