module

public import HamRows.Deg.Bonf

/-!
# A given row and few other rows

`few_rows`: for `T` a set of at most `n / 1000 - 1` rows without `r`, the generating function of the number of the rows of `T` which form
a Hamiltonian pair with `r` is `exp (-(1 - x) e |T| / n) + o(1)`, uniformly. The row `r` and the rows of `T` are brought to the first places.
-/

@[expose] public section

namespace HamRows.Deg

open Finset Equiv Intercalates HamRows.Squares HamRows.First Filter
open Intercalates.Assembly (EU rounds length_rounds norm_EU_sub_le EU_comp_perm EU_const)
open Variance.BlockUI (EU_mono EU_add EU_mul)
open Schedules (Kern)
open scoped Classical Topology

noncomputable section

variable {n : ℕ}

/-- The number of the rows after the first one which form a Hamiltonian pair with it. -/
def SD (h : List (Perm (Fin n))) : ℕ := ∑ l ∈ range h.length, if 0 < l ∧ IsHam (row h 0) (row h l) then 1 else 0

theorem SD_snoc (h : List (Perm (Fin n))) (σ : Perm (Fin n)) :
    SD (h ++ [σ]) = SD h + if 0 < h.length ∧ IsHam (row h 0) σ then 1 else 0 := by
  unfold SD
  rw [List.length_append, List.length_singleton, sum_range_succ, row_last]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    have hl := mem_range.1 hl
    rw [row_append _ hl, row_append _ (by omega : 0 < h.length)]
  · by_cases p : 0 < h.length
    · rw [row_append _ p]
    · rw [if_neg fun q => p q.1, if_neg fun q => p q.1]

/-- The error of one step. -/
def er (n : ℕ) (h : List (Perm (Fin n))) : ℝ := if h.length = 0 then 0 else |pH h 0 - Real.exp 1 / n| + (3 / n) ^ 2

theorem SD_step {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (hn : 3 ≤ n) {h : List (Perm (Fin n))} (ne : (nextSet h).Nonempty) :
    |(qKern n).mean (fun σ => x ^ SD (h ++ [σ])) h - Real.exp (-(if h.length = 0 then 0 else (1 - x) * (Real.exp 1 / n))) * x ^ SD h| ≤ er n h := by
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  unfold er
  simp only [SD_snoc]
  rcases Nat.eq_zero_or_pos h.length with z | p
  · simp only [z, lt_irrefl, false_and, if_false, add_zero, if_true, neg_zero, Real.exp_zero, one_mul]
    rw [Kern.mean_const, sub_self, abs_zero]
  · have pn : h.length ≠ 0 := by omega
    simp only [p, true_and, if_neg pn]
    set a := (1 - x) * (Real.exp 1 / n) with ha
    have c0 : 0 ≤ Real.exp 1 / n := by positivity
    have a0 : 0 ≤ a := mul_nonneg (by linarith) c0
    have a2 : a ≤ 3 / n := (mul_le_of_le_one_left c0 (by linarith)).trans (div_le_div_of_nonneg_right e3 n0.le)
    have a1 : a ≤ 1 := a2.trans (by rw [div_le_one n0]; exact n3)
    have e : (qKern n).mean (fun σ => x ^ (SD h + if IsHam (row h 0) σ then 1 else 0)) h = x ^ SD h * (1 - (1 - x) * pH h 0) := by
      have s : (fun σ => x ^ (SD h + if IsHam (row h 0) σ then 1 else 0)) = fun σ => x ^ SD h * (1 - (1 - x) * hamI (row h 0) σ) := funext fun σ => by
        rw [pow_add]; unfold hamI; split_ifs <;> simp
      rw [s, Kern.mean_mul, mean_ex ne, ex_sub, ex_const ne, ex_const_mul]; rfl
    rw [e, mul_comm (Real.exp (-a)), ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ x0 x1)).trans ?_
    have t := abs_sub_le (1 - (1 - x) * pH h 0) (1 - a) (Real.exp (-a))
    have d1 : |(1 - (1 - x) * pH h 0) - (1 - a)| ≤ |pH h 0 - Real.exp 1 / n| := by
      have : (1 - (1 - x) * pH h 0) - (1 - a) = -(1 - x) * (pH h 0 - Real.exp 1 / n) := by rw [ha]; ring
      rw [this, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have d2 := (Pois.exp_quad a0 a1).trans (pow_le_pow_left₀ a0 a2 2)
    linarith

/-! ## The mean error -/

theorem abs_le_quad {y s : ℝ} (hs : 0 < s) : |y| ≤ s / 2 + y ^ 2 / (2 * s) := by
  have : 0 ≤ (|y| - s) ^ 2 / (2 * s) := by positivity
  have e : (|y| - s) ^ 2 / (2 * s) = s / 2 + |y| ^ 2 / (2 * s) - |y| := by field_simp; ring
  rw [sq_abs] at e; linarith

/-- `E_Q |p_{0,l} - e / n| ≤ η / n`, for `n` large, uniformly in `l`. -/
theorem mean_err (PN : PairNear) (MS : MeanSquare) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ l : ℕ, 0 < l → 1000 * l ≤ n → (qKern n).E l (fun h => |pH h 0 - Real.exp 1 / n|) [] ≤ η / n := by
  obtain ⟨C, n₁, P⟩ := PN
  obtain ⟨n₂, M⟩ := MS (η ^ 2 / 4) (by positivity)
  obtain ⟨c, hc, C', C0', n₃, TV⟩ := dist_small
  set D := |C| + 1 with hD
  have D0 : 0 < D := by positivity
  have lim : Tendsto (fun n : ℕ => D * (2 * (C' * (n : ℝ) ^ (-c)))) atTop (𝓝 0) := by
    simpa using ((((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul C').const_mul 2).const_mul D
  obtain ⟨n₄, S⟩ := eventually_atTop.1 ((tendsto_order.1 lim).2 (η / 2) (by positivity))
  refine ⟨max (max n₁ n₂) (max n₃ (max n₄ 1)), fun n hn l hl hl2 => ?_⟩
  have n1 : 1 ≤ n := by omega
  have n1r : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) < n := by linarith
  -- a bounded function
  set f : List (Perm (Fin n)) → ℝ := fun h => min 1 (n / D * |pH h 0 - Real.exp 1 / n|) with hf
  have f0 : ∀ h, 0 ≤ f h := fun h => le_min zero_le_one (by positivity)
  have fb : ∀ h, ‖f h‖ ≤ 1 := fun h => by rw [Real.norm_of_nonneg (f0 h)]; exact min_le_left _ _
  have a : (qKern n).E l (fun h => |pH h 0 - Real.exp 1 / n|) [] ≤ D / n * (qKern n).E l f [] := by
    rw [← Kern.E_mul]
    refine E_mono_rect (by omega) fun h hlen hh => ?_
    have p := P n (by omega) h hh (by omega) 0 (by omega)
    have b : n / D * |pH h 0 - Real.exp 1 / n| ≤ 1 := by
      have e : n * pH h 0 - Real.exp 1 = n * (pH h 0 - Real.exp 1 / n) := by field_simp
      rw [e, abs_mul, abs_of_pos n0] at p
      have q : C * ((h.length : ℝ) / n) ≤ D := by
        have x : (h.length : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast (by omega : h.length ≤ n)
        have x0 : 0 ≤ (h.length : ℝ) / n := by positivity
        nlinarith [le_abs_self C, abs_nonneg C]
      rw [div_mul_eq_mul_div, div_le_one D0]; exact p.trans q
    rw [hf]; dsimp only
    rw [min_eq_right b]
    refine le_of_eq ?_
    field_simp
  have t := norm_EU_sub_le (by omega : l ≤ n) f fb
  rw [Real.norm_eq_abs] at t
  have t := (abs_le.1 t).1
  have tv := TV n (by omega) l hl2
  have s := S n (by omega)
  have u : EU n (fun F => f (rounds l F)) ≤ n / D * (η / (2 * n)) := by
    have pt : ∀ F : Fin n → Perm (Fin n), f (rounds l F) ≤ n / D * (η / (4 * n)) + n ^ 2 / (D * η) * (pH (rounds l F) 0 - Real.exp 1 / n) ^ 2 := fun F => by
      refine (min_le_right _ _).trans ?_
      have q := abs_le_quad (y := pH (rounds l F) 0 - Real.exp 1 / n) (s := η / (2 * n)) (by positivity)
      have := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (n : ℝ) / D)
      refine this.trans (le_of_eq ?_)
      field_simp; ring
    refine (EU_mono pt).trans ?_
    rw [EU_add, EU_const, EU_mul]
    have m := M n (by omega) l hl2 0 hl
    have m' : EU n (fun F => (pH (rounds l F) 0 - Real.exp 1 / n) ^ 2) ≤ η ^ 2 / 4 / (n : ℝ) ^ 2 := by
      set y := EU n (fun F => (pH (rounds l F) 0 - Real.exp 1 / n) ^ 2)
      have y0 : 0 ≤ y := (EU_const (n := n) (0 : ℝ)).symm.le.trans (EU_mono fun F => sq_nonneg _)
      rw [le_div_iff₀ (by positivity)]
      have : y * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * y := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ n1r (by norm_num : 2 ≤ 3)) y0; linarith
      linarith
    have := mul_le_mul_of_nonneg_left m' (by positivity : 0 ≤ (n : ℝ) ^ 2 / (D * η))
    refine (add_le_add le_rfl this).trans (le_of_eq ?_)
    field_simp; ring
  refine a.trans ?_
  have v : (qKern n).E l f [] ≤ n / D * (η / (2 * n)) + 2 * (C' * (n : ℝ) ^ (-c)) := by linarith
  refine (mul_le_mul_of_nonneg_left v (by positivity)).trans ?_
  have w : D / n * (n / D * (η / (2 * n)) + 2 * (C' * (n : ℝ) ^ (-c))) = (η / 2 + D * (2 * (C' * (n : ℝ) ^ (-c)))) / n := by field_simp
  rw [w]
  exact div_le_div_of_nonneg_right (by linarith) n0.le

/-- The generating function for the first rows, under the uniform law. -/
theorem first_gen (PN : PairNear) (MS : MeanSquare) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : ℕ, 1000 * (M + 1) ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |EU n (fun F => x ^ SD (rounds (M + 1) F)) - Real.exp (-((1 - x) * (Real.exp 1 / n) * M))| ≤ ε := by
  obtain ⟨n₁, E⟩ := mean_err PN MS (show 0 < ε / 3 by positivity)
  obtain ⟨c, hc, C', C0', n₃, TV⟩ := dist_small
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => 2 * (C' * (n : ℝ) ^ (-c))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hc).comp cast).const_mul C').const_mul 2
  obtain ⟨n₄, S⟩ := eventually_atTop.1 (((tendsto_order.1 lim).2 (ε / 3) (by positivity)).and (cast.eventually_ge_atTop (27 / ε)))
  refine ⟨max (max n₁ 3) (max n₃ n₄), fun n hn M hM x x0 x1 => ?_⟩
  obtain ⟨s1, s2⟩ := S n (by omega)
  have n3 : 3 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have Mn : ((M : ℝ) + 1) ≤ n := by exact_mod_cast (by omega : M + 1 ≤ n)
  have g := Pois.gen_rec (n := n) (m := M + 1) SD (by simp [SD]) (x := x) (a := fun l => if l = 0 then 0 else (1 - x) * (Real.exp 1 / n))
    (fun l => by split_ifs; exacts [le_rfl, mul_nonneg (by linarith) (by positivity)]) (er n) (by omega)
    fun h hh hl => SD_step x0 x1 n3 (nextSet_nonempty hh (by omega))
  have a1 : ∑ l ∈ range (M + 1), (if l = 0 then 0 else (1 - x) * (Real.exp 1 / n)) = (1 - x) * (Real.exp 1 / n) * M := by
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_true, add_zero, sum_const, card_range, nsmul_eq_mul]; ring
  rw [a1] at g
  have a2 : ∑ l ∈ range (M + 1), (qKern n).E l (er n) [] ≤ 2 * (ε / 3) := by
    rw [sum_range_succ']
    have z : (qKern n).E 0 (er n) [] = 0 := by simp [Kern.E, er]
    rw [z, add_zero]
    have one : ∀ l ∈ range M, (qKern n).E (l + 1) (er n) [] ≤ ε / 3 / n + (3 / n) ^ 2 := by
      intro l hl
      have hl := mem_range.1 hl
      have e : (qKern n).E (l + 1) (er n) [] = (qKern n).E (l + 1) (fun h => |pH h 0 - Real.exp 1 / n| + (3 / n) ^ 2) [] :=
        Kern.E_congr _ fun h hh => if_neg (by simp only [List.length_nil, zero_add] at hh; omega)
      rw [e, Kern.E_add, Kern.E_const]
      exact add_le_add (E n (by omega) (l + 1) (by omega) (by omega)) le_rfl
    refine (sum_le_sum one).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have M0 : (M : ℝ) ≤ n := by linarith
    refine (mul_le_mul_of_nonneg_right M0 (by positivity)).trans ?_
    have e : (n : ℝ) * (ε / 3 / n + (3 / n) ^ 2) = ε / 3 + 9 / n := by field_simp; norm_num
    rw [e]
    have : 9 / (n : ℝ) ≤ ε / 3 := by
      rw [div_le_iff₀ hε] at s2
      rw [div_le_iff₀ n0]; linarith
    linarith
  have t := norm_EU_sub_le (by omega : M + 1 ≤ n) (fun h : List (Perm (Fin n)) => x ^ SD h) fun h => by
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ x0 x1
  rw [Real.norm_eq_abs] at t
  have tv := mul_le_mul_of_nonneg_left (TV n (by omega) (M + 1) hM) two_pos.le
  have tri := abs_sub_le (EU n (fun F => x ^ SD (rounds (M + 1) F))) ((qKern n).E (M + 1) (fun h => x ^ SD h) [])
    (Real.exp (-((1 - x) * (Real.exp 1 / n) * M)))
  linarith

/-! ## A given set of rows -/

/-- The number of the rows of `T` which form a Hamiltonian pair with the row `r`. -/
def dT (T : Finset (Fin n)) (r : Fin n) (F : Fin n → Perm (Fin n)) : ℕ := (T.filter fun j => IsHam (F r) (F j)).card

theorem dT_front {T : Finset (Fin n)} {r : Fin n} (hr : r ∉ T) : ∃ ρ : Perm (Fin n), ∀ F : Fin n → Perm (Fin n),
    SD (rounds (T.card + 1) (F ∘ ρ)) = dT T r F := by
  have le : T.card + 1 ≤ n := by
    have := card_le_univ (insert r T)
    rwa [card_insert_of_notMem hr, Fintype.card_fin] at this
  set e := T.orderEmbOfFin rfl with he
  have emem : ∀ i, e i ∈ T := fun i => orderEmbOfFin_mem T rfl i
  have inj : Function.Injective (Fin.cons r (fun i => e i) : Fin (T.card + 1) → Fin n) := by
    rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨i, hi⟩ => hr (hi ▸ emem i), e.injective⟩
  obtain ⟨ρ, hρ⟩ := Schedules.exists_perm_comp (Fin.castLEEmb le) ⟨_, inj⟩
  refine ⟨ρ, fun F => ?_⟩
  have r0 : row (rounds (T.card + 1) (F ∘ ρ)) 0 = F r := by
    rw [All.row_rounds le _ (Nat.succ_pos _)]
    exact congrArg F (hρ 0)
  have rs : ∀ i : Fin T.card, row (rounds (T.card + 1) (F ∘ ρ)) ((i : ℕ) + 1) = F (e i) := fun i => by
    rw [All.row_rounds le _ (Nat.succ_lt_succ i.2)]
    exact congrArg F (hρ i.succ)
  unfold SD dT
  rw [length_rounds, sum_range_succ', if_neg fun q => lt_irrefl _ q.1, add_zero, card_filter]
  have im : ∑ j ∈ T, (if IsHam (F r) (F j) then 1 else 0) = ∑ i : Fin T.card, if IsHam (F r) (F (e i)) then 1 else 0 := by
    conv_lhs => rw [← map_orderEmbOfFin_univ T rfl]
    rw [sum_map]; rfl
  rw [im, ← Fin.sum_univ_eq_sum_range fun l => if 0 < l + 1 ∧ IsHam (row (rounds (T.card + 1) (F ∘ ρ)) 0)
    (row (rounds (T.card + 1) (F ∘ ρ)) (l + 1)) then 1 else 0]
  refine sum_congr rfl fun i _ => ?_
  rw [r0, rs]
  exact if_congr ⟨fun q => q.2, fun q => ⟨Nat.succ_pos _, q⟩⟩ rfl rfl

theorem few_rows (PN : PairNear) (MS : MeanSquare) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (r : Fin n) (T : Finset (Fin n)), r ∉ T → 1000 * (T.card + 1) ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |EU n (fun F => x ^ dT T r F) - Real.exp (-((1 - x) * (Real.exp 1 / n) * T.card))| ≤ ε := by
  obtain ⟨n₀, H⟩ := first_gen PN MS hε
  refine ⟨n₀, fun n hn r T hr hT x x0 x1 => ?_⟩
  have h := H n hn T.card hT x x0 x1
  obtain ⟨ρ, hρ⟩ := dT_front hr
  rw [← EU_comp_perm ρ] at h
  simp only [hρ] at h
  exact h

end

end HamRows.Deg
