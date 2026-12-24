module

public import DenseHost.Switch.Trail
public import DenseHost.Switch.Count

@[expose] public section

/-!
# The number of alternating trails with prescribed ends

`H₀` and `H₁` are edge-disjoint regular graphs of degrees `h₀`, `h₁`. We count the sequences `x, z 0, …, z (n-1), y` whose
steps are alternately in `H₀` (even places) and `H₁` (odd places), with distinct edges avoiding `E₀ ⊂ H₀` and `E₁ ⊂ H₁`. In
the scale of the product of the degrees the number is

`(1/N) (1 - d(x)/h₀) (1 - d(y)/h₀) ± (η + K/(h₀ h₁ max(h₀, h₁)))`,

`d` the degree in `E₀`, `η` the deviation of the alternating products from `1/N` (`trail_count`). This single statement
replaces Lemmas 7.5 and 7.7 of the article: no term comes from repeated vertices.
-/

namespace DenseHost.Switch

open Finset OneFactorizations
open scoped Classical

noncomputable section

variable {N n h₀ h₁ : ℕ}

/-! ## Masks -/

/-- The step `r` multiplied entrywise by `f`. -/
def mask (X : ℕ → Matrix (Fin N) (Fin N) ℝ) (r : ℕ) (f : Fin N → Fin N → ℝ) (i : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  if i = r then Matrix.of fun u v => X r u v * f u v else X i

lemma mask_self (X : ℕ → Matrix (Fin N) (Fin N) ℝ) (r : ℕ) (f : Fin N → Fin N → ℝ) (u v : Fin N) :
    mask X r f r u v = X r u v * f u v := by simp [mask]

lemma mask_ne (X : ℕ → Matrix (Fin N) (Fin N) ℝ) {r i : ℕ} (f : Fin N → Fin N → ℝ) (h : i ≠ r) :
    mask X r f i = X i := by simp [mask, h]

lemma pe_mask (X : ℕ → Matrix (Fin N) (Fin N) ℝ) (r : Fin (n + 1)) (f : Fin N → Fin N → ℝ) (x y : Fin N)
    (z : Fin n → Fin N) :
    pe (mask X r f) n 0 x z y = pe X n 0 x z y * f (cyc x z y r.castSucc) (cyc x z y r.succ) := by
  rw [pe_eq_prod, pe_eq_prod]
  have h : ∀ i : Fin (n + 1), mask X r f (0 + i.val) (cyc x z y i.castSucc) (cyc x z y i.succ) =
      X (0 + i.val) (cyc x z y i.castSucc) (cyc x z y i.succ) *
        (if i = r then f (cyc x z y i.castSucc) (cyc x z y i.succ) else 1) := by
    intro i
    by_cases hi : i = r
    · subst hi; rw [if_pos rfl]; simp only [zero_add]; exact mask_self _ _ _ _ _
    · rw [if_neg hi, mul_one, mask_ne]
      rw [zero_add]; exact fun h => hi (Fin.ext h)
  rw [prod_congr rfl fun i _ => h i, prod_mul_distrib, prod_ite_eq' univ r]
  simp

lemma mprod_congr {X X' : ℕ → Matrix (Fin N) (Fin N) ℝ} : ∀ (m i : ℕ), (∀ j, i ≤ j → j < i + m → X j = X' j) →
    mprod X i m = mprod X' i m := by
  intro m
  induction m with
  | zero => intro i _; rfl
  | succ m ih =>
    intro i h
    rw [mprod_succ, mprod_succ, h i le_rfl (by omega), ih (i + 1) fun j h1 h2 => h j (by omega) (by omega)]

lemma mprod_mask (X : ℕ → Matrix (Fin N) (Fin N) ℝ) (f : Fin N → Fin N → ℝ) {a m r : ℕ} (h1 : a ≤ r) (h2 : r < a + m)
    (x y : Fin N) :
    mprod (mask X r f) a m x y =
      ∑ u, ∑ v, mprod X a (r - a) x u * (X r u v * f u v) * mprod X (r + 1) (a + m - r - 1) v y := by
  have e : mprod (mask X r f) a m = mprod X a (r - a) * (mask X r f r * mprod X (r + 1) (a + m - r - 1)) := by
    obtain ⟨p, rfl⟩ : ∃ p, r = a + p := ⟨r - a, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, m = p + (q + 1) := ⟨m - p - 1, by omega⟩
    rw [mprod_add, mprod_succ, show a + p - a = p by omega, show a + (p + (q + 1)) - (a + p) - 1 = q by omega]
    congr 1
    · exact mprod_congr _ _ fun j h3 h4 => mask_ne _ _ (by omega)
    · congr 1
      exact mprod_congr _ _ fun j h3 h4 => mask_ne _ _ (by omega)
  rw [e, Matrix.mul_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_apply, mul_sum]
  exact sum_congr rfl fun v _ => by rw [mask_self]; ring

/-- The indicator of an ordered pair. -/
def dlt (u v : Fin N) (a b : Fin N) : ℝ := if a = u ∧ b = v then 1 else 0

lemma sum_mask_dlt (X : ℕ → Matrix (Fin N) (Fin N) ℝ) (u v : Fin N) {a m r : ℕ} (h1 : a ≤ r) (h2 : r < a + m)
    (x y : Fin N) :
    mprod (mask X r (dlt u v)) a m x y = mprod X a (r - a) x u * X r u v * mprod X (r + 1) (a + m - r - 1) v y := by
  rw [mprod_mask X _ h1 h2, sum_eq_single u, sum_eq_single v]
  · simp [dlt]
  · intro b _ hb; simp [dlt, hb]
  · simp
  · intro b _ hb; simp [dlt, hb]
  · simp

/-! ## Entries of the alternating products -/

/-- The largest entry of the step `i`. -/
def xb (h₀ h₁ i : ℕ) : ℝ := if Even i then (h₀ : ℝ)⁻¹ else (h₁ : ℝ)⁻¹

/-- The largest entry of a product of at least two steps. -/
def tau (h₀ h₁ : ℕ) : ℝ := ((max h₀ h₁ : ℕ) : ℝ)⁻¹

lemma xb_nonneg (i : ℕ) : 0 ≤ xb h₀ h₁ i := by unfold xb; split_ifs <;> positivity
lemma tau_nonneg : 0 ≤ tau h₀ h₁ := by unfold tau; positivity

lemma xb_mul (i : ℕ) : xb h₀ h₁ i * xb h₀ h₁ (i + 1) = (h₀ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹ := by
  unfold xb
  by_cases h : Even i
  · rw [if_pos h, if_neg (by rw [Nat.even_add_one]; exact not_not.2 h)]
  · rw [if_neg h, if_pos (by rw [Nat.even_add_one]; exact h), mul_comm]

lemma xb_parity {i j : ℕ} (h : Even i ↔ Even j) : xb h₀ h₁ i = xb h₀ h₁ j := by unfold xb; simp only [h]

section Entries

variable {H₀ H₁ : SimpleGraph (Fin N)}

lemma nM_le (i : ℕ) (u v : Fin N) : nM H₀ H₁ h₀ h₁ i u v ≤ xb h₀ h₁ i := by
  unfold nM xb; split_ifs <;> exact nadj_le _ _ _ _

lemma nM_symm (i : ℕ) (u v : Fin N) : nM H₀ H₁ h₀ h₁ i u v = nM H₀ H₁ h₀ h₁ i v u := by
  unfold nM; split_ifs <;> simp only [nadj_apply] <;> rw [adj_symm]

lemma nM_diag (i : ℕ) (u : Fin N) : nM H₀ H₁ h₀ h₁ i u u = 0 := by
  unfold nM; split_ifs <;> simp [nadj_apply, adj]

lemma nM_parity {i j : ℕ} (h : Even i ↔ Even j) : nM H₀ H₁ h₀ h₁ i = nM H₀ H₁ h₀ h₁ j := by unfold nM; simp only [h]

/-- Consecutive steps are in disjoint graphs. -/
lemma nM_disjoint (hd : ∀ u v, H₀.Adj u v → ¬H₁.Adj u v) {i j : ℕ} (h : Even i ↔ ¬Even j) (u v : Fin N) :
    nM H₀ H₁ h₀ h₁ i u v * nM H₀ H₁ h₀ h₁ j u v = 0 := by
  have key : adj H₀ u v * adj H₁ u v = 0 := by
    simp only [adj, Matrix.of_apply]
    by_cases h1 : H₀.Adj u v
    · simp [hd u v h1]
    · simp [h1]
  unfold nM
  by_cases hi : Even i
  · rw [if_pos hi, if_neg (h.1 hi), nadj_apply, nadj_apply]; linear_combination (h₀ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹ * key
  · have hj : Even j := by by_contra hj; exact hi (h.2 hj)
    rw [if_neg hi, if_pos hj, nadj_apply, nadj_apply]; linear_combination (h₀ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹ * key

variable (hr₀ : IsRegular H₀ h₀) (hr₁ : IsRegular H₁ h₁) (h0 : 0 < h₀) (h1 : 0 < h₁)

include hr₀ hr₁ h0 h1

lemma mprod_nonneg (i m : ℕ) (u v : Fin N) : 0 ≤ mprod (nM H₀ H₁ h₀ h₁) i m u v :=
  (DS.mprod (ds_nM hr₀ hr₁ h0 h1) m i).nonneg u v

lemma mprod_le_xb {i m r : ℕ} (hr : i ≤ r) (hr' : r < i + m) (u v : Fin N) :
    mprod (nM H₀ H₁ h₀ h₁) i m u v ≤ xb h₀ h₁ r :=
  mprod_entry_le (ds_nM hr₀ hr₁ h0 h1) m i r hr hr' (nM_le r) u v

lemma mprod_le_tau {i m : ℕ} (hm : 2 ≤ m) (u v : Fin N) : mprod (nM H₀ H₁ h₀ h₁) i m u v ≤ tau h₀ h₁ := by
  have key : xb h₀ h₁ i = tau h₀ h₁ ∨ xb h₀ h₁ (i + 1) = tau h₀ h₁ := by
    unfold xb tau
    by_cases h : Even i
    · rw [if_pos h, if_neg (show ¬Even (i + 1) by rw [Nat.even_add_one]; exact not_not.2 h)]
      rcases le_total h₀ h₁ with h2 | h2
      · right; rw [max_eq_right h2]
      · left; rw [max_eq_left h2]
    · rw [if_neg h, if_pos (show Even (i + 1) by rw [Nat.even_add_one]; exact h)]
      rcases le_total h₀ h₁ with h2 | h2
      · left; rw [max_eq_right h2]
      · right; rw [max_eq_left h2]
  rcases key with h | h
  · rw [← h]; exact mprod_le_xb hr₀ hr₁ h0 h1 le_rfl (by omega) u v
  · rw [← h]; exact mprod_le_xb hr₀ hr₁ h0 h1 (by omega) (by omega) u v

/-! ## The bad events -/

/-- An inner step is a prescribed ordered pair. -/
lemma bad_step (hn : 4 ≤ n) (x y u v : Fin N) (r : Fin (n + 1)) (hr1 : 1 ≤ r.val) (hr2 : r.val < n) :
    ∑ z, pe (nM H₀ H₁ h₀ h₁) n 0 x z y * dlt u v (cyc x z y r.castSucc) (cyc x z y r.succ) ≤
      tau h₀ h₁ * ((h₀ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹) := by
  simp only [← pe_mask]
  rw [sum_pe, sum_mask_dlt _ _ _ (Nat.zero_le _) (by omega), Nat.sub_zero,
    show 0 + (n + 1) - r.val - 1 = n - r.val by omega]
  have p1 := mprod_nonneg hr₀ hr₁ h0 h1 0 r.val x u
  have p2 := mprod_nonneg hr₀ hr₁ h0 h1 (r.val + 1) (n - r.val) v y
  have p3 : 0 ≤ nM H₀ H₁ h₀ h₁ r.val u v := (ds_nM hr₀ hr₁ h0 h1 _).nonneg _ _
  rcases Nat.lt_or_ge r.val 2 with h | h
  · have hr : r.val = 1 := by omega
    have q1 : mprod (nM H₀ H₁ h₀ h₁) 0 r.val x u ≤ xb h₀ h₁ 0 := mprod_le_xb hr₀ hr₁ h0 h1 le_rfl (by omega) _ _
    have q2 := mprod_le_tau hr₀ hr₁ h0 h1 (i := r.val + 1) (m := n - r.val) (by omega) v y
    have q3 : nM H₀ H₁ h₀ h₁ r.val u v ≤ xb h₀ h₁ 1 := by rw [hr]; exact nM_le _ _ _
    calc _ ≤ xb h₀ h₁ 0 * xb h₀ h₁ 1 * tau h₀ h₁ :=
          mul_le_mul (mul_le_mul q1 q3 p3 (xb_nonneg _)) q2 p2 (mul_nonneg (xb_nonneg _) (xb_nonneg _))
      _ = _ := by rw [xb_mul 0]; ring
  · have q1 := mprod_le_tau hr₀ hr₁ h0 h1 (i := 0) (m := r.val) h x u
    have q2 : mprod (nM H₀ H₁ h₀ h₁) (r.val + 1) (n - r.val) v y ≤ xb h₀ h₁ (r.val + 1) :=
      mprod_le_xb hr₀ hr₁ h0 h1 le_rfl (by omega) _ _
    calc _ ≤ tau h₀ h₁ * xb h₀ h₁ r.val * xb h₀ h₁ (r.val + 1) :=
          mul_le_mul (mul_le_mul q1 (nM_le _ _ _) p3 tau_nonneg) q2 p2 (mul_nonneg tau_nonneg (xb_nonneg _))
      _ = _ := by rw [mul_assoc, xb_mul]

/-- Two steps carry the same edge. -/
lemma bad_repeat (hd : ∀ u v, H₀.Adj u v → ¬H₁.Adj u v) {x y : Fin N} (hxy : x ≠ y) (hxy0 : ¬H₀.Adj x y)
    (r s : Fin (n + 1)) (hrs : r < s) :
    ∑ z, (if es (cyc x z y) r.castSucc = es (cyc x z y) s.castSucc then pe (nM H₀ H₁ h₀ h₁) n 0 x z y else 0) ≤
      2 * (tau h₀ h₁ * ((h₀ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹)) := by
  set X := nM H₀ H₁ h₀ h₁ with hX
  have hds := ds_nM hr₀ hr₁ h0 h1
  have hrs' : r.val < s.val := hrs
  have hs := s.isLt
  have hpe : ∀ z, 0 ≤ pe X n 0 x z y := fun z => pe_nonneg (fun i => (hds i).nonneg) n 0 x z y
  have hB : 0 ≤ tau h₀ h₁ * ((h₀ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹) := mul_nonneg tau_nonneg (by positivity)
  -- the sum for prescribed edges
  have hval : ∀ u v u' v', ∑ z, pe X n 0 x z y * dlt u v (cyc x z y r.castSucc) (cyc x z y r.succ) *
      dlt u' v' (cyc x z y s.castSucc) (cyc x z y s.succ) =
      mprod X 0 r x u * X r u v * mprod X (r + 1) (s - r - 1) v u' * X s u' v' * mprod X (s + 1) (n - s) v' y := by
    intro u v u' v'
    simp only [← pe_mask]
    rw [sum_pe, sum_mask_dlt _ _ _ (Nat.zero_le _) (by omega), Nat.sub_zero, sum_mask_dlt _ _ _ (Nat.zero_le _) (by omega),
      Nat.sub_zero, mask_ne _ _ (by omega : s.val ≠ r.val), show 0 + (n + 1) - s.val - 1 = n - s.val by omega,
      show 0 + s.val - r.val - 1 = s.val - r.val - 1 by omega]
    have e1 : mprod (mask X r.val (dlt u v)) (s.val + 1) (n - s.val) = mprod X (s.val + 1) (n - s.val) :=
      mprod_congr _ _ fun j h3 h4 => mask_ne _ _ (by omega)
    rw [e1]
  -- both orientations
  have hsplit : ∑ z, (if es (cyc x z y) r.castSucc = es (cyc x z y) s.castSucc then pe X n 0 x z y else 0) ≤
      ∑ u, ∑ v, mprod X 0 r x u * X r u v * mprod X (r + 1) (s - r - 1) v u * X s u v * mprod X (s + 1) (n - s) v y +
      ∑ u, ∑ v, mprod X 0 r x u * X r u v * mprod X (r + 1) (s - r - 1) v v * X s v u * mprod X (s + 1) (n - s) u y := by
    simp only [← hval]
    rw [← sum_add_distrib]
    have e : ∀ f : Fin N → Fin N → (Fin n → Fin N) → ℝ, ∑ u, ∑ v, ∑ z, f u v z = ∑ z, ∑ u, ∑ v, f u v z := by
      intro f
      exact (sum_congr rfl fun u _ => sum_comm).trans sum_comm
    simp only [sum_add_distrib]
    rw [e, e, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have h2 := hpe z
    set c := cyc x z y with hc
    have t1 : ∀ u v u' v', 0 ≤ pe X n 0 x z y * dlt u v (c r.castSucc) (c r.succ) * dlt u' v' (c s.castSucc) (c s.succ) := by
      intro u v u' v'
      refine mul_nonneg (mul_nonneg h2 ?_) ?_ <;> unfold dlt <;> split_ifs <;> norm_num
    have n1 := sum_nonneg fun u (_ : u ∈ (univ : Finset (Fin N))) => sum_nonneg fun v (_ : v ∈ (univ : Finset (Fin N))) => t1 u v u v
    have n2 := sum_nonneg fun u (_ : u ∈ (univ : Finset (Fin N))) => sum_nonneg fun v (_ : v ∈ (univ : Finset (Fin N))) => t1 u v v u
    split_ifs with h
    · unfold es at h
      rw [Fin.coeSucc_eq_succ, Fin.coeSucc_eq_succ] at h
      rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have a1 := single_le_sum (fun u _ => sum_nonneg fun v (_ : v ∈ (univ : Finset (Fin N))) => t1 u v u v) (mem_univ (c r.castSucc))
        have a2 := single_le_sum (fun v _ => t1 (c r.castSucc) v (c r.castSucc) v) (mem_univ (c r.succ))
        have a3 : pe X n 0 x z y * dlt (c r.castSucc) (c r.succ) (c r.castSucc) (c r.succ) *
            dlt (c r.castSucc) (c r.succ) (c s.castSucc) (c s.succ) = pe X n 0 x z y := by simp [dlt, h3, h4]
        rw [a3] at a2
        linarith
      · have a1 := single_le_sum (fun u _ => sum_nonneg fun v (_ : v ∈ (univ : Finset (Fin N))) => t1 u v v u) (mem_univ (c r.castSucc))
        have a2 := single_le_sum (fun v _ => t1 (c r.castSucc) v v (c r.castSucc)) (mem_univ (c r.succ))
        have a3 : pe X n 0 x z y * dlt (c r.castSucc) (c r.succ) (c r.castSucc) (c r.succ) *
            dlt (c r.succ) (c r.castSucc) (c s.castSucc) (c s.succ) = pe X n 0 x z y := by simp [dlt, h3, h4]
        rw [a3] at a2
        linarith
    · linarith
  refine hsplit.trans ?_
  rw [two_mul]
  have pp : ∀ i m u v, 0 ≤ mprod X i m u v := mprod_nonneg hr₀ hr₁ h0 h1
  have px : ∀ i u v, 0 ≤ X i u v := fun i => (hds i).nonneg
  by_cases hpar : Even r.val ↔ Even s.val
  · -- same parity
    have hXrs : X s = X r := nM_parity hpar.symm
    have hsr : r.val + 2 ≤ s.val := by
      by_contra h
      have : s.val = r.val + 1 := by omega
      rw [this, Nat.even_add_one] at hpar; tauto
    have hgap : s.val - r.val - 1 = 1 ∨ 2 ≤ s.val - r.val - 1 := by omega
    -- the opposite parity occurs in the remaining product, or the remaining product vanishes at `(x, y)`
    refine add_le_add ?_ ?_
    · have hterm : ∀ u v, mprod X 0 r x u * X r u v * mprod X (r + 1) (s - r - 1) v u * X s u v * mprod X (s + 1) (n - s) v y ≤
          tau h₀ h₁ * xb h₀ h₁ r * (mprod X 0 r x u * X r u v * mprod X (s + 1) (n - s) v y) := by
        intro u v
        have h5 : X r u v * mprod X (r + 1) (s - r - 1) v u ≤ X r u v * tau h₀ h₁ := by
          rcases hgap with hg | hg
          · rw [hg, mprod_one, hX, nM_symm (r.val + 1), nM_disjoint hd (by rw [Nat.even_add_one, not_not])]
            exact mul_nonneg (px _ _ _) tau_nonneg
          · exact mul_le_mul_of_nonneg_left (mprod_le_tau hr₀ hr₁ h0 h1 hg _ _) (px _ _ _)
        have h6 : X s u v ≤ xb h₀ h₁ r := by rw [hXrs]; exact nM_le _ _ _
        have h7 := mul_nonneg (pp 0 r x u) (pp (s + 1) (n - s) v y)
        calc _ = (mprod X 0 r x u * mprod X (s + 1) (n - s) v y) * ((X r u v * mprod X (r + 1) (s - r - 1) v u) * X s u v) := by
              ring
          _ ≤ (mprod X 0 r x u * mprod X (s + 1) (n - s) v y) * ((X r u v * tau h₀ h₁) * xb h₀ h₁ r) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 (px _ _ _) (mul_nonneg (px _ _ _) tau_nonneg)) h7
          _ = _ := by ring
      refine (sum_le_sum fun u _ => sum_le_sum fun v _ => hterm u v).trans ?_
      simp only [← mul_sum]
      have hrest : ∑ u, ∑ v, mprod X 0 r x u * X r u v * mprod X (s + 1) (n - s) v y ≤ xb h₀ h₁ (r + 1) := by
        have e : ∑ u, ∑ v, mprod X 0 r x u * X r u v * mprod X (s + 1) (n - s) v y =
            (mprod X 0 (r + 1) * mprod X (s + 1) (n - s)) x y := by
          rw [mprod_add, mprod_one, zero_add, Matrix.mul_apply, sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [Matrix.mul_apply, sum_mul]
        rw [e]
        rcases Nat.eq_zero_or_pos r.val with hr0 | hr0
        · rcases Nat.lt_or_ge s.val n with hsn | hsn
          · refine mul_entry_le_right (DS.mprod hds _ _) (fun u v => ?_) x y
            have : xb h₀ h₁ (r.val + 1) = xb h₀ h₁ (s.val + 1) := xb_parity (by simp only [Nat.even_add_one, hpar])
            rw [this]
            exact mprod_le_xb hr₀ hr₁ h0 h1 le_rfl (by omega) u v
          · rw [show n - s.val = 0 by omega, mprod_zero, mul_one, hr0, zero_add, mprod_one]
            have : X 0 x y = 0 := by simp [hX, nM, nadj_apply, adj, hxy0]
            rw [this]; exact xb_nonneg _
        · refine mul_entry_le_left (DS.mprod hds _ _) (fun u v => ?_) x y
          have : xb h₀ h₁ (r.val + 1) = xb h₀ h₁ (r.val - 1) := by
            refine xb_parity ?_
            obtain ⟨q, hq⟩ : ∃ q, r.val = q + 1 := ⟨r.val - 1, by omega⟩
            rw [hq, Nat.add_sub_cancel, Nat.even_add_one, Nat.even_add_one, not_not]
          rw [this]
          exact mprod_le_xb hr₀ hr₁ h0 h1 (Nat.zero_le _) (by omega) u v
      calc _ ≤ tau h₀ h₁ * xb h₀ h₁ r * xb h₀ h₁ (r + 1) :=
            mul_le_mul_of_nonneg_left hrest (mul_nonneg tau_nonneg (xb_nonneg _))
        _ = _ := by rw [mul_assoc, xb_mul]
    · have hterm : ∀ u v, mprod X 0 r x u * X r u v * mprod X (r + 1) (s - r - 1) v v * X s v u * mprod X (s + 1) (n - s) u y ≤
          tau h₀ h₁ * xb h₀ h₁ r * (mprod X 0 r x u * X r u v * mprod X (s + 1) (n - s) u y) := by
        intro u v
        have h5 : mprod X (r + 1) (s - r - 1) v v ≤ tau h₀ h₁ := by
          rcases hgap with hg | hg
          · rw [hg, mprod_one, hX, nM_diag]; exact tau_nonneg
          · exact mprod_le_tau hr₀ hr₁ h0 h1 hg _ _
        have h6 : X s v u ≤ xb h₀ h₁ r := by rw [hXrs]; exact nM_le _ _ _
        have h7 := mul_nonneg (mul_nonneg (pp 0 r x u) (px r u v)) (pp (s + 1) (n - s) u y)
        calc _ = (mprod X 0 r x u * X r u v * mprod X (s + 1) (n - s) u y) * (mprod X (r + 1) (s - r - 1) v v * X s v u) := by
              ring
          _ ≤ (mprod X 0 r x u * X r u v * mprod X (s + 1) (n - s) u y) * (tau h₀ h₁ * xb h₀ h₁ r) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 (px _ _ _) tau_nonneg) h7
          _ = _ := by ring
      refine (sum_le_sum fun u _ => sum_le_sum fun v _ => hterm u v).trans ?_
      simp only [← mul_sum]
      have hrest : ∑ u, ∑ v, mprod X 0 r x u * X r u v * mprod X (s + 1) (n - s) u y ≤ xb h₀ h₁ (r + 1) := by
        have e : ∑ u, ∑ v, mprod X 0 r x u * X r u v * mprod X (s + 1) (n - s) u y =
            (mprod X 0 r * mprod X (s + 1) (n - s)) x y := by
          rw [Matrix.mul_apply]
          refine sum_congr rfl fun u _ => ?_
          have : ∀ v, mprod X 0 r x u * X r u v * mprod X (s + 1) (n - s) u y =
              (mprod X 0 r x u * mprod X (s + 1) (n - s) u y) * X r u v := fun v => by ring
          rw [sum_congr rfl fun v _ => this v, ← mul_sum, (hds r).row, mul_one]
        rw [e]
        rcases Nat.eq_zero_or_pos r.val with hr0 | hr0
        · rcases Nat.lt_or_ge s.val n with hsn | hsn
          · refine mul_entry_le_right (DS.mprod hds _ _) (fun u v => ?_) x y
            have : xb h₀ h₁ (r.val + 1) = xb h₀ h₁ (s.val + 1) := xb_parity (by simp only [Nat.even_add_one, hpar])
            rw [this]
            exact mprod_le_xb hr₀ hr₁ h0 h1 le_rfl (by omega) u v
          · rw [show n - s.val = 0 by omega, hr0, mprod_zero, mprod_zero, one_mul, Matrix.one_apply, if_neg hxy]
            exact xb_nonneg _
        · refine mul_entry_le_left (DS.mprod hds _ _) (fun u v => ?_) x y
          have : xb h₀ h₁ (r.val + 1) = xb h₀ h₁ (r.val - 1) := by
            refine xb_parity ?_
            obtain ⟨q, hq⟩ : ∃ q, r.val = q + 1 := ⟨r.val - 1, by omega⟩
            rw [hq, Nat.add_sub_cancel, Nat.even_add_one, Nat.even_add_one, not_not]
          rw [this]
          exact mprod_le_xb hr₀ hr₁ h0 h1 (Nat.zero_le _) (by omega) u v
      calc _ ≤ tau h₀ h₁ * xb h₀ h₁ r * xb h₀ h₁ (r + 1) :=
            mul_le_mul_of_nonneg_left hrest (mul_nonneg tau_nonneg (xb_nonneg _))
        _ = _ := by rw [mul_assoc, xb_mul]
  · -- different parities: the two graphs are disjoint
    have hpar' : Even r.val ↔ ¬Even s.val := by tauto
    have z1 : ∑ u, ∑ v, mprod X 0 r x u * X r u v * mprod X (r + 1) (s - r - 1) v u * X s u v * mprod X (s + 1) (n - s) v y = 0 := by
      refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
      have := nM_disjoint (h₀ := h₀) (h₁ := h₁) hd hpar' u v
      linear_combination (mprod X 0 r x u * mprod X (r + 1) (s - r - 1) v u * mprod X (s + 1) (n - s) v y) * this
    have z2 : ∑ u, ∑ v, mprod X 0 r x u * X r u v * mprod X (r + 1) (s - r - 1) v v * X s v u * mprod X (s + 1) (n - s) u y = 0 := by
      refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
      have := nM_disjoint (h₀ := h₀) (h₁ := h₁) hd hpar' u v
      rw [nM_symm s.val u v] at this
      linear_combination (mprod X 0 r x u * mprod X (r + 1) (s - r - 1) v v * mprod X (s + 1) (n - s) u y) * this
    rw [z1, z2]; linarith

end Entries

end

end DenseHost.Switch
