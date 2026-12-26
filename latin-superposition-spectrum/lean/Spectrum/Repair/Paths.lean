module

public import Spectrum.Repair.Reserves

/-!
# The repair lemma, third part: random paths, their loads, and the local lemma
-/

@[expose] public section

namespace Spectrum.Rep

open Finset Real
open Spectrum.Prob
open scoped Classical

variable {n d b : ℕ} (S : Sys n d b) (ω : Fin (d + b) × Fin 4 → Bool)

/-- The kept colours. -/
def Kept (i : Fin (d + b)) : Prop := Fine S i ∧ ∀ j, ω (i, j) = false

/-- The demands. -/
abbrev Dem := {δ : Fin (d + b) × Fin n // Kept S ω δ.1 ∧ δ.2 ∈ Xm S δ.1}

/-- The possible first inner vertices. -/
noncomputable def A1 (i : Fin (d + b)) (x v : Fin n) : Finset (Fin n) := univ.filter fun u => u ∈ Dm S i ∧
  S.G x (mu S i u) ∧ ω (S.col x (mu S i u), 0) = true ∧ S.G u v ∧ ω (S.col u v, 1) = true

noncomputable def A3 (i : Fin (d + b)) (u2 y : Fin n) : Finset (Fin n) := univ.filter fun u => u ∈ Dm S i ∧
  S.G u2 (mu S i u) ∧ ω (S.col u2 (mu S i u), 2) = true ∧ S.G u y ∧ ω (S.col u y, 3) = true

/-- A path is given by the rows `(u1, u2, u3)`. -/
abbrev Path (n : ℕ) := Fin n × Fin n × Fin n

noncomputable def qP (δ : Dem S ω) (τ : Path n) : ℝ :=
  (if τ.2.1 ∈ Dm S δ.1.1 then 1 / ((Dm S δ.1.1).card : ℝ) else 0) *
    ((if τ.1 ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 τ.2.1) then
        1 / ((A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 τ.2.1)).card : ℝ) else 0) *
      (if τ.2.2 ∈ (A3 S ω δ.1.1 τ.2.1 (phi S δ.1.1 δ.1.2)).erase τ.1 then
        1 / (((A3 S ω δ.1.1 τ.2.1 (phi S δ.1.1 δ.1.2)).erase τ.1).card : ℝ) else 0))

variable {p B : ℝ} (N : Num n d b p B) (R : Reserves S p B ω)

include N

theorem big_Dm (δ : Dem S ω) : (n : ℝ) / 2 ≤ (Dm S δ.1.1).card := by
  have f : 100000 * hm S δ.1.1 ≤ n := δ.2.1.1
  have c := card_add_card_compl (Dm S δ.1.1)
  rw [Fintype.card_fin] at c
  change (Dm S δ.1.1).card + hm S δ.1.1 = n at c
  have h : n ≤ 2 * (Dm S δ.1.1).card := by omega
  have h' : (n : ℝ) ≤ 2 * (Dm S δ.1.1).card := by exact_mod_cast h
  linarith

theorem p2n_big : (100000000 : ℝ) ≤ p ^ 2 * n := by
  have := N.p2
  have := N.lg
  linarith

include R

theorem big_A1 (δ : Dem S ω) {u2 : Fin n} (h : u2 ∈ Dm S δ.1.1) :
    p ^ 2 * n / 2 ≤ ((A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u2)).card : ℝ) :=
  R.two 0 1 (by decide) δ.1.1 δ.2.1.1 δ.1.2 (mu S δ.1.1 u2)

theorem big_A3 (δ : Dem S ω) (u2 u1 : Fin n) :
    p ^ 2 * n / 3 ≤ (((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1).card : ℝ) := by
  have h : p ^ 2 * n / 2 ≤ ((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).card : ℝ) :=
    R.two 2 3 (by decide) δ.1.1 δ.2.1.1 u2 (phi S δ.1.1 δ.1.2)
  have c : ((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).card : ℝ) - 1 ≤
      (((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1).card : ℝ) := by
    have h := pred_card_le_card_erase (a := u1) (s := A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2))
    have h' : (A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).card ≤
        ((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1).card + 1 := by omega
    have h'' : ((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).card : ℝ) ≤
        ((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1).card + 1 := by exact_mod_cast h'
    linarith
  have := p2n_big N
  linarith

theorem inner3 (δ : Dem S ω) (u2 u1 : Fin n) : ∑ u3, (if u3 ∈ (A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1 then
    1 / (((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1).card : ℝ) else 0) = 1 := by
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div, div_self]
  have := big_A3 S ω N R δ u2 u1
  have := p2n_big N
  linarith

theorem inner1 (δ : Dem S ω) {u2 : Fin n} (h : u2 ∈ Dm S δ.1.1) :
    ∑ u1, (if u1 ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u2) then
      1 / ((A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u2)).card : ℝ) else 0) = 1 := by
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div, div_self]
  have := big_A1 S ω N R δ h
  have := p2n_big N
  linarith

theorem sum_path (f : Path n → ℝ) (δ : Dem S ω) : ∑ τ, qP S ω δ τ * f τ =
    ∑ u2, ∑ u1, ∑ u3, qP S ω δ (u1, u2, u3) * f (u1, u2, u3) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]

omit N R in
theorem pull3 {ι : Type*} [Fintype ι] (a b : ℝ) (f : ι → ℝ) (h : ∑ i, f i = 1) : ∑ i, a * (b * f i) = a * b := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, h, mul_one]

omit N R in
theorem le3 {ι : Type*} [Fintype ι] (a c : ℝ) (f g : ι → ℝ) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (f0 : ∀ i, 0 ≤ f i)
    (gc : ∀ i, g i ≤ c) (s : a ≠ 0 → ∑ i, f i = 1) : ∑ i, a * (f i * g i) ≤ a * c := by
  rw [← Finset.mul_sum]
  by_cases h : a = 0
  · simp [h]
  refine mul_le_mul_of_nonneg_left ?_ a0
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (gc i) (f0 i)).trans ?_
  rw [← Finset.sum_mul, s h, one_mul]

omit N R in
theorem sum_qP (δ : Dem S ω) (u2 : Fin n) : ∑ u1, ∑ u3, qP S ω δ (u1, u2, u3) =
    (if u2 ∈ Dm S δ.1.1 then 1 / ((Dm S δ.1.1).card : ℝ) else 0) *
      ∑ u1, (if u1 ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u2) then
          1 / ((A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u2)).card : ℝ) else 0) *
        ∑ u3, (if u3 ∈ (A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1 then
          1 / (((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1).card : ℝ) else 0) := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u1 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  rfl

theorem law_path : Law (qP S ω) := by
  refine ⟨fun δ τ => ?_, fun δ => ?_⟩
  · unfold qP
    refine mul_nonneg ?_ (mul_nonneg ?_ ?_) <;> split_ifs <;> positivity
  have s := sum_path S ω N R (fun _ => 1) δ
  simp only [mul_one] at s
  rw [s]
  have each : ∀ u2, ∑ u1, ∑ u3, qP S ω δ (u1, u2, u3) =
      if u2 ∈ Dm S δ.1.1 then 1 / ((Dm S δ.1.1).card : ℝ) else 0 := by
    intro u2
    rw [sum_qP]
    by_cases h : u2 ∈ Dm S δ.1.1
    · have e : ∀ u1, ∑ u3, (if u3 ∈ (A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1 then
          1 / (((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1).card : ℝ) else 0) = 1 := fun u1 =>
        inner3 S ω N R δ u2 u1
      simp only [e, mul_one]
      rw [inner1 S ω N R δ h, mul_one]
    · rw [if_neg h, zero_mul]
  rw [sum_congr rfl fun u2 _ => each u2, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div, div_self]
  have := big_Dm S ω N δ
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast N.n1000
  linarith

omit N R in
theorem qP_mk (δ : Dem S ω) (u1 u2 u3 : Fin n) : qP S ω δ (u1, u2, u3) =
    (if u2 ∈ Dm S δ.1.1 then 1 / ((Dm S δ.1.1).card : ℝ) else 0) *
      ((if u1 ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u2) then
          1 / ((A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u2)).card : ℝ) else 0) *
        (if u3 ∈ (A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1 then
          1 / (((A3 S ω δ.1.1 u2 (phi S δ.1.1 δ.1.2)).erase u1).card : ℝ) else 0)) := by
  unfold qP
  rfl

/-! ## Marginal probabilities -/

omit R in
theorem inv_Dm (δ : Dem S ω) (u : Fin n) :
    (if u ∈ Dm S δ.1.1 then 1 / ((Dm S δ.1.1).card : ℝ) else 0) ≤ 2 / n := by
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast N.n1000
  have h := big_Dm S ω N δ
  split_ifs
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · positivity

/-- The probability of an event of one path. -/
noncomputable def P1 (δ : Dem S ω) (A : Path n → Prop) : ℝ := ∑ τ, qP S ω δ τ * if A τ then 1 else 0

omit N R in
theorem P1_eq (δ : Dem S ω) (A : Path n → Prop) [DecidablePred A] :
    P1 S ω δ A = ∑ τ, qP S ω δ τ * if A τ then 1 else 0 := by
  unfold P1
  refine sum_congr rfl fun τ _ => ?_
  congr 1
  split_ifs <;> rfl

theorem pr_u2 (δ : Dem S ω) (u : Fin n) : P1 S ω δ (fun τ => τ.2.1 = u) ≤ 2 / n := by
  rw [P1_eq, sum_path S ω N R]
  dsimp only
  have e : ∀ u2, ∑ u1, ∑ u3, qP S ω δ (u1, u2, u3) * (if u2 = u then (1 : ℝ) else 0) =
      (if u2 = u then 1 else 0) * ∑ u1, ∑ u3, qP S ω δ (u1, u2, u3) := by
    intro u2
    rw [Finset.mul_sum]
    refine sum_congr rfl fun u1 _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun u3 _ => mul_comm _ _
  rw [sum_congr rfl fun u2 _ => e u2]
  rw [sum_eq_single u (fun c _ ne => by rw [if_neg ne, zero_mul]) (fun h => absurd (mem_univ _) h), if_pos rfl,
    one_mul, sum_qP]
  by_cases h : u ∈ Dm S δ.1.1
  · simp only [inner3 S ω N R δ u, mul_one]
    rw [inner1 S ω N R δ h, mul_one]
    exact inv_Dm S ω N δ u
  · rw [if_neg h, zero_mul]; positivity

theorem pr_u1u2 (δ : Dem S ω) (u u' : Fin n) : P1 S ω δ (fun τ => τ.1 = u ∧ τ.2.1 = u') ≤
    if u' ∈ Dm S δ.1.1 ∧ u ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u') then 4 / (p ^ 2 * n ^ 2) else 0 := by
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast N.n1000
  have p2 := p2n_big N
  have val : P1 S ω δ (fun τ => τ.1 = u ∧ τ.2.1 = u') =
      (if u' ∈ Dm S δ.1.1 then 1 / ((Dm S δ.1.1).card : ℝ) else 0) *
        (if u ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u') then
          1 / ((A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u')).card : ℝ) else 0) := by
    rw [P1_eq, sum_path S ω N R]
    dsimp only
    have e : ∀ u2 u1, ∑ u3, qP S ω δ (u1, u2, u3) * (if u1 = u ∧ u2 = u' then (1 : ℝ) else 0) =
        (if u2 = u' then (if u1 = u then ∑ u3, qP S ω δ (u1, u2, u3) else 0) else 0) := by
      intro u2 u1
      by_cases a : u1 = u <;> by_cases c : u2 = u' <;> simp [a, c]
    simp only [e]
    rw [sum_eq_single u' (fun c _ ne => by simp [ne]) (fun h => absurd (mem_univ _) h)]
    simp only [if_true]
    rw [sum_ite_eq' univ u, if_pos (mem_univ _)]
    simp only [qP_mk]
    exact pull3 _ _ _ (inner3 S ω N R δ u' u)
  rw [val]
  by_cases a : u' ∈ Dm S δ.1.1
  swap
  · rw [if_neg a, zero_mul, if_neg (fun h : u' ∈ Dm S δ.1.1 ∧ _ => a h.1)]
  by_cases c : u ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u')
  swap
  · rw [if_neg c, mul_zero, if_neg (fun h : _ ∧ u ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u') => c h.2)]
  have h := big_A1 S ω N R δ a
  have pos : 0 < p ^ 2 * n / 2 := by linarith
  have q : 1 / ((A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 u')).card : ℝ) ≤ 2 / (p ^ 2 * n) := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le pos h) (by linarith)]
    linarith
  have r := inv_Dm S ω N δ u'
  rw [if_pos a] at r
  rw [if_pos a, if_pos c, if_pos ⟨a, c⟩]
  refine (mul_le_mul r q (by positivity) (by positivity)).trans (le_of_eq ?_)
  have := N.p0.ne'
  have : (n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem pr_u2u3 (δ : Dem S ω) (u u' : Fin n) : P1 S ω δ (fun τ => τ.2.1 = u ∧ τ.2.2 = u') ≤
    if u' ∈ A3 S ω δ.1.1 u (phi S δ.1.1 δ.1.2) then 6 / (p ^ 2 * n ^ 2) else 0 := by
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast N.n1000
  have p2 := p2n_big N
  set y := phi S δ.1.1 δ.1.2 with hy
  set bound : ℝ := if u' ∈ A3 S ω δ.1.1 u y then 3 / (p ^ 2 * n) else 0 with hb
  have bound0 : 0 ≤ bound := by
    simp only [hb]; split_ifs
    · exact div_nonneg (by norm_num) (by linarith)
    · exact le_rfl
  have each : ∀ u1, (if u' ∈ (A3 S ω δ.1.1 u y).erase u1 then 1 / (((A3 S ω δ.1.1 u y).erase u1).card : ℝ) else 0) ≤
      bound := by
    intro u1
    split_ifs with h
    · have m := mem_of_mem_erase h
      simp only [hb, if_pos m]
      have c := big_A3 S ω N R δ u u1
      rw [← hy] at c
      have pos : 0 < p ^ 2 * n / 3 := by linarith
      rw [div_le_div_iff₀ (lt_of_lt_of_le pos c) (by linarith)]
      linarith
    · exact bound0
  have val : P1 S ω δ (fun τ => τ.2.1 = u ∧ τ.2.2 = u') ≤
      (if u ∈ Dm S δ.1.1 then 1 / ((Dm S δ.1.1).card : ℝ) else 0) * bound := by
    rw [P1_eq, sum_path S ω N R]
    dsimp only
    have e : ∀ u2 u1, ∑ u3, qP S ω δ (u1, u2, u3) * (if u2 = u ∧ u3 = u' then (1 : ℝ) else 0) =
        (if u2 = u then qP S ω δ (u1, u2, u') else 0) := by
      intro u2 u1
      by_cases a : u2 = u
      · simp only [a, true_and, if_true, mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq' univ u', if_pos (mem_univ _)]
      · simp [a]
    simp only [e]
    rw [sum_eq_single u (fun c _ ne => by simp [ne]) (fun h => absurd (mem_univ _) h)]
    simp only [if_true]
    simp only [qP_mk, ← hy]
    refine le3 _ _ _ _ (by split_ifs <;> positivity) bound0 (fun _ => by split_ifs <;> positivity) each fun h => ?_
    by_cases a : u ∈ Dm S δ.1.1
    · exact inner1 S ω N R δ a
    · exact absurd (if_neg a) h
  refine val.trans ?_
  have r := inv_Dm S ω N δ u
  refine (mul_le_mul_of_nonneg_right r bound0).trans (le_of_eq ?_)
  simp only [hb]
  split_ifs
  · have := N.p0.ne'
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  · rw [mul_zero]

omit N R in
theorem P1_split (δ : Dem S ω) (A : Path n → Prop) (f : Path n → Fin n) :
    P1 S ω δ A = ∑ w, P1 S ω δ (fun τ => A τ ∧ f τ = w) := by
  unfold P1
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases a : A τ <;> simp [a]

theorem pr_u1 (δ : Dem S ω) (u : Fin n) : P1 S ω δ (fun τ => τ.1 = u) ≤ 12 / (p * n) := by
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast N.n1000
  have p0 := N.p0
  rw [P1_split S ω δ _ fun τ => τ.2.1]
  refine (sum_le_sum fun w _ => pr_u1u2 S ω N R δ u w).trans ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have c : ((univ.filter fun w => w ∈ Dm S δ.1.1 ∧ u ∈ A1 S ω δ.1.1 δ.1.2 (mu S δ.1.1 w)).card : ℝ) ≤
      3 * p * n := by
    refine le_trans (Nat.cast_le.2 ?_) (R.rowDeg 1 u)
    refine card_le_card_of_injOn (mu S δ.1.1) (fun w hw => ?_) fun w hw w' hw' e => ?_
    · have h := (mem_filter.1 (mem_filter.1 (mem_coe.1 hw)).2.2).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h.2.2.2.1, h.2.2.2.2⟩)
    · exact mu_inj S _ (mem_coe.2 (mem_filter.1 (mem_coe.1 hw)).2.1) (mem_coe.2 (mem_filter.1 (mem_coe.1 hw')).2.1) e
  have q : (0 : ℝ) ≤ 4 / (p ^ 2 * n ^ 2) := by positivity
  refine (mul_le_mul_of_nonneg_right c q).trans (le_of_eq ?_)
  have := p0.ne'
  have : (n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

end Spectrum.Rep
