module

public import Schedules.Interface

/-!
# Lot E: finite martingales

Proofs of `MartingaleCLT`, `AzumaBound`, `LinearRecursion` (statements in `Interface.lean`), by induction on the number of
steps.  Paper: lemmas 13, 7 of the drafts of the article.
-/

@[expose] public section


namespace Schedules

open Finset Filter
open scoped Topology

namespace Kern

variable {α : Type} [Fintype α] (K : Kern α)

/-! ## Calculus of `E` -/

section Module
variable {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem E_zero (f : List α → F) (h : List α) : K.E 0 f h = f h := rfl

/-- The last step first. -/
theorem E_succ' (n : ℕ) (f : List α → F) (h : List α) :
    K.E (n + 1) f h = K.E n (fun h' => ∑ a, K.p h' a • f (h' ++ [a])) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [E]
    simp only [ih]
    rfl

/-- `E n f h` only sees the histories with `n` more steps. -/
theorem E_congr {n : ℕ} {f g : List α → F} {h : List α} (H : ∀ h' : List α, h'.length = h.length + n → f h' = g h') :
    K.E n f h = K.E n g h := by
  induction n generalizing h with
  | zero => exact H h rfl
  | succ n ih =>
    refine sum_congr rfl fun a _ => ?_
    rw [ih fun h' hh' => H h' (by rw [hh', List.length_append, List.length_singleton]; ring)]

theorem E_add (n : ℕ) (f g : List α → F) (h : List α) : K.E n (fun h => f h + g h) h = K.E n f h + K.E n g h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [E, ih, smul_add, sum_add_distrib]

theorem E_neg (n : ℕ) (f : List α → F) (h : List α) : K.E n (fun h => -f h) h = -K.E n f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [E, ih, smul_neg, sum_neg_distrib]

theorem E_sub (n : ℕ) (f g : List α → F) (h : List α) : K.E n (fun h => f h - g h) h = K.E n f h - K.E n g h := by
  simp only [sub_eq_add_neg, E_add, E_neg]

theorem E_const (n : ℕ) (c : F) (h : List α) : K.E n (fun _ => c) h = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [E, ih, ← sum_smul, K.sum_one, one_smul]

theorem E_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → List α → F) (h : List α) :
    K.E n (fun h => ∑ i ∈ s, f i h) h = ∑ i ∈ s, K.E n (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E_const]
  | insert i s hi ih => simp only [sum_insert hi, E_add, ih]

/-- A function of the first `t` values. -/
theorem E_take {t T : ℕ} (h : t ≤ T) (f : List α → F) : K.E T (fun h => f (h.take t)) [] = K.E t f [] := by
  induction T, h using Nat.le_induction with
  | base => exact K.E_congr fun h' hh' => by rw [List.take_of_length_le (by simp at hh'; omega)]
  | succ T hT ih =>
    rw [E_succ', ← ih]
    refine K.E_congr fun h' hh' => ?_
    have : ∀ a, (h' ++ [a]).take t = h'.take t := fun a =>
      List.take_append_of_le_length (by simp at hh'; omega)
    simp only [this, ← sum_smul, K.sum_one, one_smul]

end Module

theorem E_mul (n : ℕ) (c : ℝ) (f : List α → ℝ) (h : List α) : K.E n (fun h => c * f h) h = c * K.E n f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [E, ih, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun a _ => by ring

theorem E_mono {n : ℕ} {f g : List α → ℝ} {h : List α} (H : ∀ h' : List α, h'.length = h.length + n → f h' ≤ g h') :
    K.E n f h ≤ K.E n g h := by
  induction n generalizing h with
  | zero => exact H h rfl
  | succ n ih =>
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih fun h' hh' => H h' ?_) (K.nonneg h a)
    rw [hh', List.length_append, List.length_singleton]; ring

theorem E_nonneg {n : ℕ} {f : List α → ℝ} {h : List α} (H : ∀ h', 0 ≤ f h') : 0 ≤ K.E n f h := by
  rw [← K.E_const n (0 : ℝ) h]
  exact K.E_mono fun h' _ => H h'

theorem norm_E_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (f : List α → F) (h : List α) :
    ‖K.E n f h‖ ≤ K.E n (fun h => ‖f h‖) h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (K.nonneg h a)]
    exact mul_le_mul_of_nonneg_left (ih _) (K.nonneg h a)

/-- The mean of the absolute value is at most the quadratic mean. -/
theorem E_abs_le_sqrt (n : ℕ) (f : List α → ℝ) (h : List α) :
    K.E n (fun h => |f h|) h ≤ Real.sqrt (K.E n (fun h => f h ^ 2) h) := by
  set M := K.E n (fun h => |f h|) h with hM
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : 0 ≤ K.E n (fun h => (|f h| - M) ^ 2) h := K.E_nonneg fun _ => sq_nonneg _
  have h2 : K.E n (fun h => (|f h| - M) ^ 2) h = K.E n (fun h => f h ^ 2) h - 2 * M * M + M ^ 2 := by
    have : (fun h : List α => (|f h| - M) ^ 2) = fun h => (f h ^ 2 - 2 * M * |f h|) + M ^ 2 := by
      funext h; rw [← sq_abs (f h)]; ring
    rw [this, E_add, E_sub, E_mul, E_const, ← hM]
  nlinarith

/-! ## Means of one step -/

theorem mean_nonneg {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (h : List α) : 0 ≤ K.mean f h :=
  sum_nonneg fun a _ => mul_nonneg (K.nonneg h a) (hf a)

theorem mean_const (c : ℝ) (h : List α) : K.mean (fun _ => c) h = c := by
  simp only [mean, ← sum_mul, K.sum_one, one_mul]

theorem mean_mul (c : ℝ) (f : α → ℝ) (h : List α) : K.mean (fun a => c * f a) h = c * K.mean f h := by
  simp only [mean, mul_sum]; exact sum_congr rfl fun a _ => by ring

theorem mean_add (f g : α → ℝ) (h : List α) : K.mean (fun a => f a + g a) h = K.mean f h + K.mean g h := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (f g : α → ℝ) (h : List α) : K.mean (fun a => f a - g a) h = K.mean f h - K.mean g h := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_mono {f g : α → ℝ} {h : List α} (hfg : ∀ a, K.p h a ≠ 0 → f a ≤ g a) : K.mean f h ≤ K.mean g h := by
  refine sum_le_sum fun a _ => ?_
  rcases eq_or_ne (K.p h a) 0 with e | e
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (hfg a e) (K.nonneg h a)

theorem E_succ_real (n : ℕ) (f : List α → ℝ) (h : List α) :
    K.E (n + 1) f h = K.E n (fun h' => K.mean (fun a => f (h' ++ [a])) h') h := E_succ' K n f h

end Kern

/-! ## Sums along a path -/

variable {α : Type}

@[simp] theorem pathSum_nil (ξ : List α → α → ℝ) : pathSum ξ [] = 0 := by simp [pathSum]

theorem pathSum_append (ξ : List α → α → ℝ) (h : List α) (a : α) :
    pathSum ξ (h ++ [a]) = pathSum ξ h + ξ h a := by
  have e : ∀ (h : List α) (d : α), pathSum ξ h = ∑ t ∈ range h.length, ξ (h.take t) (h.getD t d) := by
    intro h d
    rw [← Fin.sum_univ_eq_sum_range fun t => ξ (h.take t) (h.getD t d)]
    exact sum_congr rfl fun t _ => by simp [List.getD_eq_getElem?_getD]
  rw [e _ a, e _ a, List.length_append, List.length_singleton, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [List.take_append_of_le_length ht.le, List.getD_append _ _ _ _ ht]
  · simp

/-- A sum of functions of the past, along a complete path. -/
theorem sum_take (g : List α → ℝ) {T : ℕ} {h : List α} (hh : h.length = T) :
    ∑ t ∈ range T, g (h.take t) = pathSum (fun h _ => g h) h := by
  subst hh
  rw [pathSum, ← Fin.sum_univ_eq_sum_range fun t => g (h.take t)]

section Paths
variable [Fintype α] (K : Kern α)

theorem Kern.E_pathSum (n : ℕ) (ξ : List α → α → ℝ) :
    K.E n (pathSum ξ) [] = ∑ s ∈ range n, K.E s (fun h => K.mean (ξ h) h) [] := by
  induction n with
  | zero => simp [Kern.E_zero]
  | succ n ih =>
    rw [K.E_succ_real, sum_range_succ, ← ih, ← K.E_add]
    simp only [pathSum_append, K.mean_add, K.mean_const]

/-- Orthogonality of centred increments. -/
theorem Kern.E_pathSum_sq (n : ℕ) (ξ : List α → α → ℝ) (hξ : ∀ h : List α, h.length < n → K.mean (ξ h) h = 0) :
    K.E n (fun h => pathSum ξ h ^ 2) [] = ∑ s ∈ range n, K.E s (fun h => K.mean (fun a => ξ h a ^ 2) h) [] := by
  induction n with
  | zero => simp [Kern.E_zero]
  | succ n ih =>
    rw [K.E_succ_real, sum_range_succ, ← ih fun h hh => hξ h (by omega), ← K.E_add]
    refine K.E_congr fun h hh => ?_
    have e : (fun a => pathSum ξ (h ++ [a]) ^ 2) = fun a => (pathSum ξ h ^ 2 + 2 * pathSum ξ h * ξ h a) + ξ h a ^ 2 := by
      funext a; rw [pathSum_append]; ring
    rw [e, K.mean_add, K.mean_add, K.mean_mul, K.mean_const, hξ h (by simp at hh; omega)]
    ring

end Paths

/-! ## Azuma -/

/-- `e^(l x) ≤ cosh (l c) + (x / c) sinh (l c)` for `|x| ≤ c`. -/
theorem exp_le_chord {c x : ℝ} (hc : 0 < c) (hx : |x| ≤ c) (l : ℝ) :
    Real.exp (l * x) ≤ Real.cosh (l * c) + Real.sinh (l * c) / c * x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have p1 : (0 : ℝ) ≤ (1 + x / c) / 2 := by
    have : -1 ≤ x / c := by rw [le_div_iff₀ hc]; linarith
    linarith
  have p2 : (0 : ℝ) ≤ (1 - x / c) / 2 := by
    have : x / c ≤ 1 := by rw [div_le_iff₀ hc]; linarith
    linarith
  have h := convexOn_exp.2 (Set.mem_univ (l * c)) (Set.mem_univ (-(l * c))) p1 p2 (by ring)
  simp only [smul_eq_mul] at h
  have e : (1 + x / c) / 2 * (l * c) + (1 - x / c) / 2 * -(l * c) = l * x := by field_simp; ring
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.cosh_eq, Real.sinh_eq]; ring

section
variable [Fintype α] (K : Kern α)

theorem mean_exp_le {ξ : α → ℝ} {c : ℝ} (hc : 0 < c) {h : List α} (h0 : K.mean ξ h = 0)
    (hξ : ∀ a, K.p h a ≠ 0 → |ξ a| ≤ c) (l : ℝ) :
    K.mean (fun a => Real.exp (l * ξ a)) h ≤ Real.exp (l ^ 2 * c ^ 2 / 2) := by
  calc _ ≤ K.mean (fun a => Real.cosh (l * c) + Real.sinh (l * c) / c * ξ a) h :=
        K.mean_mono fun a ha => exp_le_chord hc (hξ a ha) l
    _ = Real.cosh (l * c) := by rw [K.mean_add, K.mean_mul, h0, K.mean_const]; ring
    _ ≤ _ := by
        refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
        rw [mul_pow]

theorem E_exp_pathSum_le {ξ : List α → α → ℝ} {c : ℝ} (hc : 0 < c) (l : ℝ) (n : ℕ)
    (h0 : ∀ h : List α, h.length < n → K.mean (ξ h) h = 0)
    (hξ : ∀ h a, h.length < n → K.p h a ≠ 0 → |ξ h a| ≤ c) :
    K.E n (fun h => Real.exp (l * pathSum ξ h)) [] ≤ Real.exp (n * (l ^ 2 * c ^ 2 / 2)) := by
  induction n with
  | zero => simp [Kern.E_zero]
  | succ n ih =>
    rw [K.E_succ_real]
    calc _ ≤ K.E n (fun h => Real.exp (l ^ 2 * c ^ 2 / 2) * Real.exp (l * pathSum ξ h)) [] := by
          refine K.E_mono fun h hh => ?_
          have hh : h.length < n + 1 := by simp at hh; omega
          have e : (fun a => Real.exp (l * pathSum ξ (h ++ [a]))) =
              fun a => Real.exp (l * pathSum ξ h) * Real.exp (l * ξ h a) := by
            funext a; rw [pathSum_append, mul_add, Real.exp_add]
          rw [e, K.mean_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (mean_exp_le K hc (h0 h hh) (fun a => hξ h a hh) l) (Real.exp_pos _).le
      _ ≤ Real.exp (l ^ 2 * c ^ 2 / 2) * Real.exp (n * (l ^ 2 * c ^ 2 / 2)) := by
          rw [K.E_mul]
          exact mul_le_mul_of_nonneg_left (ih (fun h hh => h0 h (by omega)) fun h a hh => hξ h a (by omega))
            (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

end

theorem azumaBound : AzumaBound := by
  intro α _ K T ξ c x hc hx h0 hξ
  classical
  set l : ℝ := x / (T * c ^ 2) with hl
  have h1 := E_exp_pathSum_le K hc l T h0 hξ
  have h2 := E_exp_pathSum_le K hc (-l) T h0 hξ
  have hl0 : 0 ≤ l := by positivity
  have h3 : K.pr T (fun h => x ≤ |pathSum ξ h|) ≤
      K.E T (fun h => Real.exp (-(l * x)) * (Real.exp (l * pathSum ξ h) + Real.exp (-l * pathSum ξ h))) [] := by
    refine K.E_mono fun h _ => ?_
    split_ifs with hx'
    · rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      rcases le_abs.1 hx' with h4 | h4
      · have := Real.one_le_exp (by nlinarith : 0 ≤ -(l * x) + l * pathSum ξ h)
        have := Real.exp_pos (-(l * x) + -l * pathSum ξ h)
        linarith
      · have := Real.one_le_exp (by nlinarith : 0 ≤ -(l * x) + -l * pathSum ξ h)
        have := Real.exp_pos (-(l * x) + l * pathSum ξ h)
        linarith
    · positivity
  refine h3.trans ?_
  rw [K.E_mul, K.E_add]
  rw [neg_sq] at h2
  calc _ ≤ Real.exp (-(l * x)) * (Real.exp (T * (l ^ 2 * c ^ 2 / 2)) + Real.exp (T * (l ^ 2 * c ^ 2 / 2))) := by gcongr
    _ = 2 * Real.exp (-(l * x) + T * (l ^ 2 * c ^ 2 / 2)) := by rw [Real.exp_add]; ring
    _ = _ := by
        congr 2
        rcases Nat.eq_zero_or_pos T with rfl | hT
        · simp [hl]
        · have : (0 : ℝ) < T := by exact_mod_cast hT
          rw [hl]; field_simp; ring

/-! ## Linear recursions with small errors -/

section
variable [Fintype α] (K : Kern α)

theorem prod_inv_bounds {T : ℕ} {lam : ℕ → ℝ} {Lam : ℝ} (hlam : ∀ t < T, 0 ≤ lam t ∧ lam t ≤ 1 / 2)
    (hLam : ∑ t ∈ range T, lam t ≤ Lam) : ∀ t ≤ T,
      1 ≤ ∏ s ∈ range t, (1 - lam s)⁻¹ ∧ ∏ s ∈ range t, (1 - lam s)⁻¹ ≤ Real.exp (2 * Lam) := by
  intro t ht
  constructor
  · have h1 : ∏ _s ∈ range t, (1 : ℝ) ≤ ∏ s ∈ range t, (1 - lam s)⁻¹ := by
      refine prod_le_prod₀ (fun _ _ => zero_le_one) fun s hs => ?_
      obtain ⟨h1, h2⟩ := hlam s ((mem_range.1 hs).trans_le ht)
      exact (one_le_inv₀ (by linarith)).2 (by linarith)
    simpa using h1
  · calc ∏ s ∈ range t, (1 - lam s)⁻¹ ≤ ∏ s ∈ range t, Real.exp (2 * lam s) := by
          refine prod_le_prod₀ (fun s hs => ?_) fun s hs => ?_
          · have := hlam s ((mem_range.1 hs).trans_le ht)
            exact inv_nonneg.2 (by linarith)
          · obtain ⟨h1, h2⟩ := hlam s ((mem_range.1 hs).trans_le ht)
            rw [inv_le_iff_one_le_mul₀ (by linarith)]
            have := Real.add_one_le_exp (2 * lam s)
            nlinarith
      _ = Real.exp (2 * ∑ s ∈ range t, lam s) := by rw [← Real.exp_sum, mul_sum]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_trans ?_ hLam) (by norm_num))
          exact sum_le_sum_of_subset_of_nonneg (range_mono ht) fun s hs _ => (hlam s (mem_range.1 hs)).1

theorem linearRecursion : LinearRecursion := by
  intro α _ K T Z lam d z ε good _ B Lam eps var hlam hLam hZ hz hz0 hrec hmean heps hvar t ht
  classical
  set W : ℕ → ℝ := fun t => ∏ s ∈ range t, (1 - lam s)⁻¹ with hW
  have hWb := prod_inv_bounds hlam hLam
  set X := Real.exp (2 * Lam) with hX
  have hX0 : 0 < X := Real.exp_pos _
  -- all histories up to now are good
  let I : List α → Prop := fun h => ∀ s ≤ h.length, good (h.take s)
  let m : List α → ℝ := fun h => K.mean (fun a => Z (h ++ [a])) h
  let ξ : List α → α → ℝ := fun h a => if I h then W (h.length + 1) * (Z (h ++ [a]) - m h) else 0
  let ρ : List α → α → ℝ := fun h _ => if I h then W (h.length + 1) * ε h else 0
  have hIg : ∀ h, I h → good h := fun h hI => by simpa using hI h.length le_rfl
  -- decomposition
  have key : ∀ h : List α, h.length ≤ T → (∀ s < h.length, good (h.take s)) →
      W h.length * (Z h - z h.length) = pathSum ξ h + pathSum ρ h := by
    intro h
    induction h using List.reverseRecOn with
    | nil => intro _ _; simp [hz0]
    | append_singleton h a ih =>
      intro hT hg
      rw [List.length_append, List.length_singleton] at hT hg
      have hT' : h.length < T := by omega
      have hI : I h := fun s hs => by
        have := hg s (by omega)
        rwa [List.take_append_of_le_length hs] at this
      have ih := ih hT'.le fun s hs => hI s hs.le
      rw [pathSum_append, pathSum_append, List.length_append, List.length_singleton]
      have e1 : ξ h a = W (h.length + 1) * (Z (h ++ [a]) - m h) := if_pos hI
      have e2 : ρ h a = W (h.length + 1) * ε h := if_pos hI
      have e3 : m h = (1 - lam h.length) * Z h + d h.length + ε h := hmean h hT' (hIg h hI)
      have e4 : W (h.length + 1) * (1 - lam h.length) = W h.length := by
        have := (hlam _ hT').2
        simp only [hW, prod_range_succ]
        rw [mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
      rw [e1, e2, e3, hrec _ hT', add_add_add_comm, ← ih, ← e4]
      ring
  -- the martingale part
  have hξ0 : ∀ h : List α, h.length < t → K.mean (ξ h) h = 0 := by
    intro h _
    by_cases hI : I h
    · have : ξ h = fun a => W (h.length + 1) * (Z (h ++ [a]) - m h) := funext fun a => if_pos hI
      rw [this, K.mean_mul, K.mean_sub, K.mean_const]; simp [m]
    · have : ξ h = fun _ => 0 := funext fun a => if_neg hI
      rw [this, K.mean_const]
  have hM : K.E t (fun h => |pathSum ξ h|) [] ≤ X * Real.sqrt (t * var) := by
    refine (K.E_abs_le_sqrt t _ _).trans ?_
    rw [K.E_pathSum_sq t ξ hξ0]
    have h1 : ∑ s ∈ range t, K.E s (fun h => K.mean (fun a => ξ h a ^ 2) h) [] ≤ X ^ 2 * (t * var) := by
      calc _ ≤ ∑ s ∈ range t, X ^ 2 * var := by
            refine sum_le_sum fun s hs => ?_
            have hsT : s < T := (mem_range.1 hs).trans_le ht
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (hvar s hsT) (sq_nonneg X))
            rw [← K.E_mul]
            refine K.E_mono fun h hh => ?_
            have hh : h.length = s := by simpa using hh
            by_cases hI : I h
            · rw [if_pos (hIg h hI)]
              have : (fun a => ξ h a ^ 2) = fun a => W (h.length + 1) ^ 2 * (Z (h ++ [a]) - m h) ^ 2 := by
                funext a; simp only [ξ, if_pos hI, mul_pow]
              rw [this, K.mean_mul]
              have h2 := hWb (h.length + 1) (by omega)
              refine mul_le_mul_of_nonneg_right ?_ (K.mean_nonneg (fun a => sq_nonneg _) h)
              exact pow_le_pow_left₀ (by linarith [h2.1]) h2.2 2
            · have : (fun a => ξ h a ^ 2) = fun _ => (0 : ℝ) := by
                funext a; simp only [ξ, if_neg hI]; norm_num
              rw [this, K.mean_const]
              refine mul_nonneg (sq_nonneg _) ?_
              split_ifs
              · exact K.mean_nonneg (fun a => sq_nonneg _) h
              · exact le_rfl
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc _ ≤ Real.sqrt (X ^ 2 * (t * var)) := Real.sqrt_le_sqrt h1
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX0.le]
  -- the accumulated errors
  have hR : K.E t (fun h => |pathSum ρ h|) [] ≤ X * (t * eps) := by
    have h1 : ∀ h : List α, |pathSum ρ h| ≤ pathSum (fun h a => |ρ h a|) h := fun h => abs_sum_le_sum_abs _ _
    refine (K.E_mono fun h _ => h1 h).trans ?_
    have h2 := K.E_pathSum t fun h a => |ρ h a|
    refine (le_of_eq h2).trans ?_
    calc _ ≤ ∑ s ∈ range t, X * eps := by
          refine sum_le_sum fun s hs => ?_
          have hsT : s < T := (mem_range.1 hs).trans_le ht
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (heps s hsT) hX0.le)
          rw [← K.E_mul]
          refine K.E_mono fun h hh => ?_
          have hh : h.length = s := by simpa using hh
          simp only [ρ, K.mean_const]
          by_cases hI : I h
          · rw [if_pos (hIg h hI), if_pos hI, abs_mul]
            have h2 := hWb (h.length + 1) (by omega)
            rw [abs_of_nonneg (by linarith [h2.1] : 0 ≤ W (h.length + 1))]
            exact mul_le_mul_of_nonneg_right h2.2 (abs_nonneg _)
          · rw [if_neg hI, abs_zero]
            refine mul_nonneg hX0.le ?_
            split_ifs
            · exact abs_nonneg _
            · exact le_rfl
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- conclusion
  have hfin : K.E t (fun h => |Z h - z t|) [] ≤ K.E t (fun h => (|pathSum ξ h| + |pathSum ρ h|) +
      2 * B * if ∃ s < t, ¬ good (h.take s) then (1 : ℝ) else 0) [] := by
    refine K.E_mono fun h hh => ?_
    have hh : h.length = t := by simpa using hh
    by_cases hg : ∃ s < t, ¬ good (h.take s)
    · rw [if_pos hg]
      have h1 := hZ h (by omega)
      have h2 := hz t ht
      have h3 := abs_sub (Z h) (z t)
      have := abs_nonneg (pathSum ξ h)
      have := abs_nonneg (pathSum ρ h)
      linarith
    · rw [if_neg hg, mul_zero, add_zero]
      push Not at hg
      have h1 := key h (by omega) (by rw [hh]; exact hg)
      rw [hh] at h1
      have h2 := (hWb t ht).1
      calc |Z h - z t| ≤ W t * |Z h - z t| := le_mul_of_one_le_left (abs_nonneg _) h2
        _ = |W t * (Z h - z t)| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ W t)]
        _ ≤ _ := by rw [h1]; exact abs_add_le _ _
  rw [K.E_add, K.E_add, K.E_mul] at hfin
  refine hfin.trans ?_
  unfold Kern.pr
  have : X * (t * eps + Real.sqrt (t * var)) = X * Real.sqrt (t * var) + X * (t * eps) := by ring
  rw [this]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hZ [] (Nat.zero_le _))
  gcongr
  refine K.E_mono fun h _ => le_of_eq ?_
  congr

end

/-! ## The central limit theorem -/

section CLT
open Complex

/-- Taylor expansion of order two of `exp (i x)`. -/
theorem norm_exp_taylor_le (x : ℝ) : ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ 4 * |x| ^ 3 := by
  have hn : ‖(x : ℂ) * I‖ = |x| := by simp
  rcases le_total |x| 1 with h | h
  · have h1 := Complex.exp_bound (x := x * I) (by rw [hn]; exact h) (n := 3) (by norm_num)
    rw [hn] at h1
    have e : ∑ j ∈ range 3, ((x : ℂ) * I) ^ j / (j.factorial : ℂ) = 1 + x * I - (x : ℂ) ^ 2 / 2 := by
      simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
      push_cast
      have : ((x : ℂ) * I) ^ 2 = -(x : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
      rw [this]; ring
    rw [e] at h1
    have e2 : exp (x * I) - (1 + x * I - (x : ℂ) ^ 2 / 2) = exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2 := by ring
    rw [e2] at h1
    refine h1.trans ?_
    have h3 : 0 ≤ |x| ^ 3 := by positivity
    have : ((Nat.succ 3 : ℕ) : ℝ) * (((Nat.factorial 3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))⁻¹ ≤ 1 := by
      norm_num [Nat.factorial]
    calc _ ≤ |x| ^ 3 * 1 := by gcongr
      _ ≤ _ := by linarith
  · have h1 : ‖exp (x * I)‖ = 1 := norm_exp_ofReal_mul_I x
    have h2 : ‖(x : ℂ) ^ 2 / 2‖ = |x| ^ 2 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have h3 : ‖exp (x * I) - 1 - x * I‖ ≤ 1 + 1 + |x| := by
      refine (norm_sub_le _ _).trans ?_
      rw [hn]
      have := norm_sub_le (exp (x * I)) 1
      rw [h1, norm_one] at this
      linarith
    have h4 := norm_add_le (exp (x * I) - 1 - x * I) ((x : ℂ) ^ 2 / 2)
    rw [h2] at h4
    have h5 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ h (by norm_num)
    have h6 : |x| ≤ |x| ^ 3 := le_self_pow₀ h (by norm_num)
    linarith

/-- `|e^a - 1 - a e^a| ≤ a² e^a` for `a ≥ 0`. -/
theorem abs_exp_sub_le {a : ℝ} (ha : 0 ≤ a) : |Real.exp a - 1 - a * Real.exp a| ≤ a ^ 2 * Real.exp a := by
  have h1 := Real.add_one_le_exp a
  have h2 := Real.add_one_le_exp (-a)
  have h3 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos a
  have h5 : (-a + 1) * Real.exp a ≤ 1 := by
    calc _ ≤ Real.exp (-a) * Real.exp a := by gcongr
      _ = 1 := h3
  have h6 : a * (Real.exp a - 1) ≤ a * (a * Real.exp a) := mul_le_mul_of_nonneg_left (by linarith) ha
  rw [abs_le]
  constructor <;> nlinarith

/-- `|e^x - e^y| ≤ e^M |x - y|` for `x, y ≤ M`. -/
theorem abs_exp_sub_exp_le {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have key : ∀ {x y : ℝ}, x ≤ M → y ≤ x → Real.exp x - Real.exp y ≤ Real.exp M * (x - y) := by
    intro x y hx hxy
    have h1 := Real.add_one_le_exp (y - x)
    have h2 : Real.exp y = Real.exp x * Real.exp (y - x) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.exp_pos x
    calc _ ≤ Real.exp x * (x - y) := by rw [h2]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (by linarith)
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key hx h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key hy h

variable [Fintype α] (K : Kern α)

theorem Kern.E_mul_complex (n : ℕ) (c : ℂ) (f : List α → ℂ) (h : List α) :
    K.E n (fun h => c * f h) h = c * K.E n f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [Kern.E, ih, mul_sum]
    exact sum_congr rfl fun a _ => (mul_smul_comm _ _ _).symm

/-- Conditional variance along the path. -/
noncomputable def cvar (ξ : List α → α → ℝ) (h : List α) : ℝ := K.mean (fun a => ξ h a ^ 2) h

/-- The compensated characteristic function. -/
noncomputable def compExp (ξ : List α → α → ℝ) (u : ℝ) (h : List α) : ℂ :=
  exp ((u * pathSum ξ h : ℝ) * I + (u ^ 2 / 2 * pathSum (fun h _ => cvar K ξ h) h : ℝ))

theorem cvar_nonneg (ξ : List α → α → ℝ) (h : List α) : 0 ≤ cvar K ξ h := K.mean_nonneg (fun _ => sq_nonneg _) h

theorem cvar_sq_le (ξ : List α → α → ℝ) (h : List α) : cvar K ξ h ^ 2 ≤ K.mean (fun a => ξ h a ^ 4) h := by
  have h1 := K.mean_nonneg (f := fun a => (ξ h a ^ 2 - cvar K ξ h) ^ 2) (fun _ => sq_nonneg _) h
  have e : (fun a => (ξ h a ^ 2 - cvar K ξ h) ^ 2) =
      fun a => (ξ h a ^ 4 - 2 * cvar K ξ h * ξ h a ^ 2) + cvar K ξ h ^ 2 := by funext a; ring
  rw [e, K.mean_add, K.mean_sub, K.mean_mul, K.mean_const] at h1
  have : K.mean (fun a => ξ h a ^ 2) h = cvar K ξ h := rfl
  rw [this] at h1
  nlinarith

theorem third_le (ξ : List α → α → ℝ) (h : List α) {η : ℝ} (hη : 0 < η) :
    K.mean (fun a => |ξ h a| ^ 3) h ≤ η / 2 * cvar K ξ h + 1 / (2 * η) * K.mean (fun a => ξ h a ^ 4) h := by
  rw [cvar, ← K.mean_mul, ← K.mean_mul, ← K.mean_add]
  refine K.mean_mono fun a _ => ?_
  have h1 : 0 ≤ |ξ h a| ^ 2 * (η - |ξ h a|) ^ 2 / (2 * η) := by positivity
  have h2 : ξ h a ^ 4 = |ξ h a| ^ 4 := (Even.pow_abs (by decide) _).symm
  have h3 : η / 2 * |ξ h a| ^ 2 + 1 / (2 * η) * |ξ h a| ^ 4 - |ξ h a| ^ 3 = |ξ h a| ^ 2 * (η - |ξ h a|) ^ 2 / (2 * η) := by
    field_simp; ring
  rw [h2, ← sq_abs (ξ h a)]
  linarith

/-- One step of the compensated characteristic function. -/
theorem norm_step_le {ξ : List α → α → ℝ} {u B : ℝ} {h : List α} (h0 : K.mean (ξ h) h = 0)
    (hB : pathSum (fun h _ => cvar K ξ h) h + cvar K ξ h ≤ B) :
    ‖(∑ a, K.p h a • compExp K ξ u (h ++ [a])) - compExp K ξ u h‖ ≤
      Real.exp (u ^ 2 / 2 * B) * (u ^ 4 / 4 * K.mean (fun a => ξ h a ^ 4) h + 4 * |u| ^ 3 * K.mean (fun a => |ξ h a| ^ 3) h) := by
  set b := u ^ 2 / 2 * cvar K ξ h with hb
  have hb0 : 0 ≤ b := mul_nonneg (by positivity) (cvar_nonneg K ξ h)
  have hΦ : ‖compExp K ξ u h‖ = Real.exp (u ^ 2 / 2 * pathSum (fun h _ => cvar K ξ h) h) := by
    rw [compExp, Complex.norm_exp, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add,
      Complex.ofReal_re]
  have c0 : ∑ a, (K.p h a : ℂ) = 1 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (K.sum_one h)
  have c1 : ∑ a, (K.p h a : ℂ) * (ξ h a : ℂ) = 0 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h0
  have c2 : ∑ a, (K.p h a : ℂ) * (ξ h a : ℂ) ^ 2 = cvar K ξ h := by
    have : ∑ a, K.p h a * ξ h a ^ 2 = cvar K ξ h := rfl
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
  have e1 : (∑ a, K.p h a • compExp K ξ u (h ++ [a])) - compExp K ξ u h =
      compExp K ξ u h * ∑ a, (K.p h a : ℂ) * ((Real.exp b - 1 - b * Real.exp b : ℝ) + Real.exp b *
        (exp ((u * ξ h a : ℝ) * I) - 1 - (u * ξ h a : ℝ) * I + ((u * ξ h a : ℝ) : ℂ) ^ 2 / 2)) := by
    have e2 : ∀ a, K.p h a • compExp K ξ u (h ++ [a]) =
        compExp K ξ u h * ((K.p h a : ℂ) * (Real.exp b * exp ((u * ξ h a : ℝ) * I))) := by
      intro a
      have : compExp K ξ u (h ++ [a]) = compExp K ξ u h * (Real.exp b * exp ((u * ξ h a : ℝ) * I)) := by
        rw [compExp, compExp, pathSum_append, pathSum_append, hb, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast; ring
      rw [this, Complex.real_smul]; ring
    have e3 : ∀ a, (K.p h a : ℂ) * ((Real.exp b - 1 - b * Real.exp b : ℝ) + Real.exp b *
        (exp ((u * ξ h a : ℝ) * I) - 1 - (u * ξ h a : ℝ) * I + ((u * ξ h a : ℝ) : ℂ) ^ 2 / 2)) =
        (K.p h a : ℂ) * (Real.exp b * exp ((u * ξ h a : ℝ) * I)) - (1 + b * Real.exp b) * (K.p h a : ℂ) -
          Real.exp b * u * I * ((K.p h a : ℂ) * (ξ h a : ℂ)) +
          Real.exp b * u ^ 2 / 2 * ((K.p h a : ℂ) * (ξ h a : ℂ) ^ 2) := by
      intro a; push_cast; ring
    simp only [e2, e3, sum_add_distrib, sum_sub_distrib, ← mul_sum, c0, c1, c2]
    rw [hb]; push_cast; ring
  have h2 : ‖∑ a, (K.p h a : ℂ) * ((Real.exp b - 1 - b * Real.exp b : ℝ) + Real.exp b *
        (exp ((u * ξ h a : ℝ) * I) - 1 - (u * ξ h a : ℝ) * I + ((u * ξ h a : ℝ) : ℂ) ^ 2 / 2))‖ ≤
      Real.exp b * (b ^ 2 + 4 * |u| ^ 3 * K.mean (fun a => |ξ h a| ^ 3) h) := by
    calc _ ≤ ∑ a, K.p h a * (b ^ 2 * Real.exp b + Real.exp b * (4 * |u| ^ 3 * |ξ h a| ^ 3)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (K.nonneg h a)]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (K.nonneg h a)
          · rw [Complex.norm_real]; exact abs_exp_sub_le hb0
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos b).le]
            refine mul_le_mul_of_nonneg_left ((norm_exp_taylor_le _).trans (le_of_eq ?_)) (Real.exp_pos b).le
            rw [abs_mul, mul_pow]; ring
      _ = K.mean (fun a => b ^ 2 * Real.exp b + Real.exp b * (4 * |u| ^ 3) * |ξ h a| ^ 3) h :=
          sum_congr rfl fun a _ => by ring
      _ = _ := by rw [K.mean_add, K.mean_const, K.mean_mul]; ring
  have h3 : b ^ 2 ≤ u ^ 4 / 4 * K.mean (fun a => ξ h a ^ 4) h := by
    calc b ^ 2 = u ^ 4 / 4 * cvar K ξ h ^ 2 := by rw [hb]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cvar_sq_le K ξ h) (by positivity)
  have h4 : 0 ≤ K.mean (fun a => |ξ h a| ^ 3) h := K.mean_nonneg (fun _ => by positivity) h
  rw [e1, norm_mul, hΦ]
  calc _ ≤ Real.exp (u ^ 2 / 2 * pathSum (fun h _ => cvar K ξ h) h) *
        (Real.exp b * (b ^ 2 + 4 * |u| ^ 3 * K.mean (fun a => |ξ h a| ^ 3) h)) := by gcongr
    _ = Real.exp (u ^ 2 / 2 * (pathSum (fun h _ => cvar K ξ h) h + cvar K ξ h)) *
        (b ^ 2 + 4 * |u| ^ 3 * K.mean (fun a => |ξ h a| ^ 3) h) := by
        rw [← mul_assoc, ← Real.exp_add, hb]; congr 2; ring
    _ ≤ _ := by gcongr

/-- Bounded conditional variances: the compensated characteristic function stays close to `1`. -/
theorem norm_E_compExp_sub_one_le {ξ : List α → α → ℝ} (u : ℝ) {B : ℝ} (n : ℕ)
    (h0 : ∀ h : List α, h.length < n → K.mean (ξ h) h = 0)
    (hB : ∀ h, pathSum (fun h _ => cvar K ξ h) h + cvar K ξ h ≤ B) :
    ‖K.E n (compExp K ξ u) [] - 1‖ ≤ ∑ t ∈ range n, K.E t (fun h => Real.exp (u ^ 2 / 2 * B) *
      (u ^ 4 / 4 * K.mean (fun a => ξ h a ^ 4) h + 4 * |u| ^ 3 * K.mean (fun a => |ξ h a| ^ 3) h)) [] := by
  induction n with
  | zero => simp [Kern.E_zero, compExp]
  | succ n ih =>
    rw [K.E_succ', sum_range_succ]
    have e : K.E n (fun h => ∑ a, K.p h a • compExp K ξ u (h ++ [a])) [] - 1 =
        (K.E n (compExp K ξ u) [] - 1) +
          K.E n (fun h => (∑ a, K.p h a • compExp K ξ u (h ++ [a])) - compExp K ξ u h) [] := by
      rw [K.E_sub]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (ih fun h hh => h0 h (by omega)) ?_)
    refine (K.norm_E_le _ _ _).trans (K.E_mono fun h hh => ?_)
    exact norm_step_le K (h0 h (by simp at hh; omega)) (hB h)

/-- Quantitative central limit theorem: `δ` is the `L^1` distance of the sum of the conditional variances to `v`, `w` the
sum of the fourth moments, `η` a free parameter. -/
theorem norm_charFun_sub_le (T : ℕ) (ξ : List α → α → ℝ) (h0 : ∀ h : List α, h.length < T → K.mean (ξ h) h = 0)
    {v : ℝ} (hv : 0 ≤ v) (u : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖K.E T (fun h => exp (I * (u * pathSum ξ h : ℝ))) [] - exp (-((u ^ 2 * v / 2 : ℝ) : ℂ))‖ ≤
      (2 + Real.exp (u ^ 2 / 2 * (v + 1)) * (u ^ 2 / 2 * (v + 1))) *
          K.E T (fun h => |(∑ t ∈ range T, K.mean (fun a => ξ (h.take t) a ^ 2) (h.take t)) - v|) [] +
        Real.exp (u ^ 2 / 2 * (v + 1)) * ((u ^ 4 / 4 + 4 * |u| ^ 3 / (2 * η)) *
          K.E T (fun h => ∑ t ∈ range T, K.mean (fun a => ξ (h.take t) a ^ 4) (h.take t)) [] +
            4 * |u| ^ 3 * η / 2 * (v + 1)) := by
  classical
  set B := v + 1 with hBdef
  have hB0 : 0 ≤ B := by linarith
  let V : List α → ℝ := pathSum fun h _ => cvar K ξ h
  -- the increments stopped before the variance exceeds `B`
  let ξ' : List α → α → ℝ := fun h a => if V h + cvar K ξ h ≤ B then ξ h a else 0
  have hpos : ∀ h, V h + cvar K ξ h ≤ B → ξ' h = ξ h := fun h hh => funext fun a => if_pos hh
  have hneg : ∀ h, ¬ V h + cvar K ξ h ≤ B → ξ' h = fun _ => 0 := fun h hh => funext fun a => if_neg hh
  have hvpos : ∀ h, V h + cvar K ξ h ≤ B → cvar K ξ' h = cvar K ξ h := fun h hh => by
    unfold cvar; rw [hpos h hh]
  have hvneg : ∀ h, ¬ V h + cvar K ξ h ≤ B → cvar K ξ' h = 0 := fun h hh => by
    unfold cvar; rw [hneg h hh]; simp [K.mean_const]
  let V' : List α → ℝ := pathSum fun h _ => cvar K ξ' h
  have hinv : ∀ h, V' h ≤ B ∧ (V h ≤ B → pathSum ξ' h = pathSum ξ h ∧ V' h = V h) := by
    intro h
    induction h using List.reverseRecOn with
    | nil => simp [V, V', hB0]
    | append_singleton h a ih =>
      have e1 : V (h ++ [a]) = V h + cvar K ξ h := pathSum_append _ h a
      have e2 : V' (h ++ [a]) = V' h + cvar K ξ' h := pathSum_append _ h a
      by_cases hh : V h + cvar K ξ h ≤ B
      · have h1 : V h ≤ B := by have := cvar_nonneg K ξ h; linarith
        obtain ⟨i1, i2⟩ := ih.2 h1
        rw [e1, e2, i2, hvpos h hh, pathSum_append, pathSum_append, i1, hpos h hh]
        exact ⟨hh, fun _ => ⟨rfl, rfl⟩⟩
      · rw [e1, e2, hvneg h hh, add_zero]
        exact ⟨ih.1, fun h' => absurd h' hh⟩
  have hcap : ∀ h, V' h + cvar K ξ' h ≤ B := by
    intro h
    by_cases hh : V h + cvar K ξ h ≤ B
    · rw [hvpos h hh, ((hinv h).2 (by have := cvar_nonneg K ξ h; linarith)).2]; exact hh
    · rw [hvneg h hh, add_zero]; exact (hinv h).1
  have h0' : ∀ h : List α, h.length < T → K.mean (ξ' h) h = 0 := by
    intro h hh
    by_cases hc : V h + cvar K ξ h ≤ B
    · rw [hpos h hc]; exact h0 h hh
    · rw [hneg h hc, K.mean_const]
  have hfour : ∀ h, K.mean (fun a => ξ' h a ^ 4) h ≤ K.mean (fun a => ξ h a ^ 4) h := by
    intro h
    by_cases hc : V h + cvar K ξ h ≤ B
    · rw [hpos h hc]
    · rw [hneg h hc]; exact K.mean_mono fun a _ => by norm_num; positivity
  set X := Real.exp (u ^ 2 / 2 * B) with hX
  have hX0 : 0 < X := Real.exp_pos _
  set w := K.E T (fun h => ∑ t ∈ range T, K.mean (fun a => ξ (h.take t) a ^ 4) (h.take t)) [] with hw
  have hwsum : w = ∑ t ∈ range T, K.E t (fun h => K.mean (fun a => ξ h a ^ 4) h) [] := by
    rw [hw, K.E_sum]
    exact sum_congr rfl fun t ht => K.E_take (mem_range.1 ht).le fun h => K.mean (fun a => ξ h a ^ 4) h
  -- the stopped process
  have hcore : ‖K.E T (compExp K ξ' u) [] - 1‖ ≤ X * ((u ^ 4 / 4 + 4 * |u| ^ 3 / (2 * η)) * w + 4 * |u| ^ 3 * η / 2 * B) := by
    refine (norm_E_compExp_sub_one_le K u T h0' hcap).trans ?_
    have hvar : ∑ t ∈ range T, K.E t (fun h => cvar K ξ' h) [] ≤ B := by
      have h1 := K.E_pathSum T fun h _ => cvar K ξ' h
      simp only [K.mean_const] at h1
      rw [← h1, ← K.E_const T B []]
      exact K.E_mono fun h _ => (hinv h).1
    calc _ ≤ ∑ t ∈ range T, K.E t (fun h => X * (u ^ 4 / 4 + 4 * |u| ^ 3 / (2 * η)) * K.mean (fun a => ξ h a ^ 4) h +
          X * (4 * |u| ^ 3 * η / 2) * cvar K ξ' h) [] := by
          refine sum_le_sum fun t _ => K.E_mono fun h _ => ?_
          have h1 := third_le K ξ' h hη
          have h2 := hfour h
          calc _ ≤ X * (u ^ 4 / 4 * K.mean (fun a => ξ h a ^ 4) h + 4 * |u| ^ 3 *
                (η / 2 * cvar K ξ' h + 1 / (2 * η) * K.mean (fun a => ξ h a ^ 4) h)) := by
                gcongr
                refine h1.trans ?_
                gcongr
            _ = _ := by ring
      _ = X * (u ^ 4 / 4 + 4 * |u| ^ 3 / (2 * η)) * w +
          X * (4 * |u| ^ 3 * η / 2) * ∑ t ∈ range T, K.E t (fun h => cvar K ξ' h) [] := by
          simp only [K.E_add, K.E_mul, sum_add_distrib, ← mul_sum, hwsum]
      _ ≤ X * (u ^ 4 / 4 + 4 * |u| ^ 3 / (2 * η)) * w + X * (4 * |u| ^ 3 * η / 2) * B := by gcongr
      _ = _ := by ring
  -- comparison
  set c : ℂ := exp (-((u ^ 2 * v / 2 : ℝ) : ℂ)) with hc
  have hcn : ‖c‖ ≤ 1 := by
    rw [hc, Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ u ^ 2 * v / 2 := by positivity
    rw [Complex.neg_re, Complex.ofReal_re]; linarith
  let A : List α → ℂ := fun h => exp (I * (u * pathSum ξ h : ℝ)) - c - c * (compExp K ξ' u h - 1)
  have hA : ∀ h : List α, h.length = T → ‖A h‖ ≤ (2 + X * (u ^ 2 / 2 * B)) *
      |(∑ t ∈ range T, K.mean (fun a => ξ (h.take t) a ^ 2) (h.take t)) - v| := by
    intro h hh
    have e1 : ∑ t ∈ range T, K.mean (fun a => ξ (h.take t) a ^ 2) (h.take t) = V h := sum_take (cvar K ξ) hh
    rw [e1]
    have hcc : c * exp ((u ^ 2 * v / 2 : ℝ) : ℂ) = 1 := by rw [hc, ← Complex.exp_add]; simp
    have e2 : A h = (exp (I * (u * pathSum ξ h : ℝ)) - exp (I * (u * pathSum ξ' h : ℝ))) +
        c * (exp (I * (u * pathSum ξ' h : ℝ)) * ((Real.exp (u ^ 2 / 2 * v) - Real.exp (u ^ 2 / 2 * V' h) : ℝ) : ℂ)) := by
      have e3 : compExp K ξ' u h = exp (I * (u * pathSum ξ' h : ℝ)) * (Real.exp (u ^ 2 / 2 * V' h) : ℂ) := by
        rw [compExp, Complex.exp_add, mul_comm I, ← Complex.ofReal_exp]
      have e4 : (Real.exp (u ^ 2 / 2 * v) : ℂ) = exp ((u ^ 2 * v / 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 2; ring
      simp only [A]
      rw [e3, Complex.ofReal_sub, e4]
      linear_combination (-exp (I * (u * pathSum ξ' h : ℝ))) * hcc
    have hunit : ∀ x : ℝ, ‖exp (I * x)‖ = 1 := fun x => by rw [mul_comm]; exact norm_exp_ofReal_mul_I x
    have hvB : u ^ 2 / 2 * v ≤ u ^ 2 / 2 * B := by gcongr; linarith
    have hVB : u ^ 2 / 2 * V' h ≤ u ^ 2 / 2 * B := by have := (hinv h).1; gcongr
    have hV0 : 0 ≤ V' h := by
      have : ∀ h, 0 ≤ V' h := fun h => sum_nonneg fun t _ => cvar_nonneg K ξ' _
      exact this h
    have d1 : ‖exp (I * (u * pathSum ξ h : ℝ)) - exp (I * (u * pathSum ξ' h : ℝ))‖ ≤ 2 * |V h - v| := by
      by_cases hh : V h ≤ B
      · rw [((hinv h).2 hh).1, sub_self, norm_zero]; positivity
      · refine (norm_sub_le _ _).trans ?_
        rw [hunit, hunit]
        have : 1 ≤ |V h - v| := by
          rw [not_le] at hh
          exact le_trans (by linarith) (le_abs_self _)
        linarith
    have d2 : |v - V' h| ≤ B * |V h - v| := by
      by_cases hh : V h ≤ B
      · rw [((hinv h).2 hh).2, abs_sub_comm]
        exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
      · have h1 : 1 ≤ |V h - v| := by
          rw [not_le] at hh
          exact le_trans (by linarith) (le_abs_self _)
        have h2 : |v - V' h| ≤ B := by
          have := (hinv h).1
          rw [abs_le]; constructor <;> linarith
        exact h2.trans (le_mul_of_one_le_right hB0 h1)
    have d3 : ‖c * (exp (I * (u * pathSum ξ' h : ℝ)) *
        ((Real.exp (u ^ 2 / 2 * v) - Real.exp (u ^ 2 / 2 * V' h) : ℝ) : ℂ))‖ ≤ X * (u ^ 2 / 2 * B) * |V h - v| := by
      rw [norm_mul, norm_mul, hunit, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ 1 * (X * |u ^ 2 / 2 * v - u ^ 2 / 2 * V' h|) := by
            gcongr
            exact abs_exp_sub_exp_le hvB hVB
        _ = X * (u ^ 2 / 2 * |v - V' h|) := by
            rw [one_mul, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]
        _ ≤ X * (u ^ 2 / 2 * (B * |V h - v|)) := by gcongr
        _ = _ := by ring
    rw [e2]
    refine (norm_add_le _ _).trans ((add_le_add d1 d3).trans (le_of_eq (by ring)))
  have hsplit : K.E T (fun h => exp (I * (u * pathSum ξ h : ℝ))) [] - c =
      K.E T A [] + c * (K.E T (compExp K ξ' u) [] - 1) := by
    simp only [A, K.E_sub, K.E_mul_complex, K.E_const]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (K.norm_E_le _ _ _).trans ?_
    rw [← K.E_mul]
    exact K.E_mono fun h hh => hA h (by simpa using hh)
  · rw [norm_mul]
    calc _ ≤ 1 * ‖K.E T (compExp K ξ' u) [] - 1‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact hcore

end CLT

theorem martingaleCLT : MartingaleCLT := by
  intro α _ K T ξ v hv h0 hV hF u
  set X := Real.exp (u ^ 2 / 2 * (v + 1)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D := X * (4 * |u| ^ 3 / 2 * (v + 1)) with hD
  have hD0 : 0 ≤ D := by positivity
  set η := ε / (D + 1) with hηdef
  have hη : 0 < η := by positivity
  have h1 := ((hV.const_mul (2 + X * (u ^ 2 / 2 * (v + 1)))).add
    ((hF.const_mul (X * (u ^ 4 / 4 + 4 * |u| ^ 3 / (2 * η)))))).add_const (D * η)
  have h2 : (2 + X * (u ^ 2 / 2 * (v + 1))) * 0 + X * (u ^ 4 / 4 + 4 * |u| ^ 3 / (2 * η)) * 0 + D * η < ε := by
    rw [mul_zero, mul_zero, zero_add, zero_add, hηdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [h1.eventually_lt_const h2] with n hn
  rw [dist_eq_norm]
  refine ((norm_charFun_sub_le (K n) (T n) (ξ n) (h0 n) hv u hη).trans (le_of_eq ?_)).trans_lt hn
  rw [hD]; ring

end Schedules
