module

public import RuskeySavage.Selection.Covariances

@[expose] public section

/-!
# Concentration by revealing negatively correlated bits (the concentration lemma for one rank, second part)

Bits `X_u` of constant sum on the support of a finite weight, whose pairwise covariances stay non positive after
any set of bits has been fixed. Revealing them by decreasing `|a_u|`, one revelation moves the other means by a
total of one, hence `∑ w exp (∑ a_u (X_u - E X_u)) ≤ (∑ w) exp (∑ a_u² / 2)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

variable {V Ω : Type*} [Fintype V] [DecidableEq V]

/-- Hoeffding's lemma for one bit. -/
lemma two_point (p d : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * Real.exp (-p * d) + p * Real.exp ((1 - p) * d) ≤ Real.exp (d ^ 2 / 8) := by
  have h := RuskeySavage.FinProd.finite_hoeffding (α := Bool) (fun b => if b then p else 1 - p)
    (fun b => by split_ifs <;> linarith) (by simp) (fun b => if b then d else 0) (c := |d|)
    (fun a b => by cases a <;> cases b <;> simp) 1
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, mul_zero, add_zero, one_mul,
    one_pow, mul_one, sq_abs, zero_sub] at h
  calc _ = p * Real.exp (d - p * d) + (1 - p) * Real.exp (-(p * d)) := by
        rw [add_comm, show (1 - p) * d = d - p * d by ring, neg_mul]
    _ ≤ _ := h

open Classical in
/-- The weight with the bits outside `U` fixed to the values `β`. -/
noncomputable def cw (w : Ω → ℝ) (X : V → Ω → ℝ) (U : Finset V) (β : V → ℝ) (x : Ω) : ℝ :=
  if ∀ u ∉ U, X u x = β u then w x else 0

theorem reveal {s : Finset Ω} {w : Ω → ℝ} {X : V → Ω → ℝ} {K : ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    (hbit : ∀ u, ∀ x ∈ s, X u x = 0 ∨ X u x = 1) (hsum : ∀ x ∈ s, w x ≠ 0 → ∑ u, X u x = K)
    (hnc : ∀ (U : Finset V) (β : V → ℝ) (u v : V), u ≠ v → wcov s (cw w X U β) (X u) (X v) ≤ 0)
    (a : V → ℝ) :
    ∑ x ∈ s, w x * Real.exp (∑ u, a u * (X u x - (∑ y ∈ s, w y * X u y) / ∑ y ∈ s, w y)) ≤
      (∑ x ∈ s, w x) * Real.exp (∑ u, a u ^ 2 / 2) := by
  classical
  suffices H : ∀ (U : Finset V) (β : V → ℝ),
      ∑ x ∈ s, cw w X U β x * Real.exp (∑ u ∈ U, a u *
          (X u x - (∑ y ∈ s, cw w X U β y * X u y) / ∑ y ∈ s, cw w X U β y)) ≤
        (∑ x ∈ s, cw w X U β x) * Real.exp (∑ u ∈ U, a u ^ 2 / 2) by
    have e : cw w X univ 0 = w := by
      funext x
      exact if_pos fun u hu => absurd (mem_univ u) hu
    simpa only [e] using H univ 0
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro β
    set W := cw w X U β with hW
    have W0 : ∀ x ∈ s, 0 ≤ W x := by
      intro x hx
      simp only [hW, cw]
      split_ifs
      exacts [hw x hx, le_rfl]
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    rcases (sum_nonneg W0).eq_or_lt with hZ | hZ
    · have z : ∀ x ∈ s, W x = 0 := (sum_eq_zero_iff_of_nonneg W0).1 hZ.symm
      rw [sum_eq_zero fun x hx => by rw [z x hx, zero_mul]]
      exact mul_nonneg (sum_nonneg W0) (Real.exp_pos _).le
    obtain ⟨v, hv, hmax⟩ := exists_max_image U (fun u => |a u|) hne
    set U' := U.erase v with hU'
    set Wb : ℝ → Ω → ℝ := fun b => cw w X U' (Function.update β v b) with hWb
    have vU' : v ∉ U' := notMem_erase _ _
    have Wbv : ∀ b x, Wb b x = if X v x = b then W x else 0 := by
      intro b x
      have iff : (∀ u ∉ U', X u x = Function.update β v b u) ↔
          X v x = b ∧ ∀ u ∉ U, X u x = β u := by
        constructor
        · intro h
          refine ⟨by simpa using h v vU', fun u hu => ?_⟩
          have huv : u ≠ v := fun q => hu (q ▸ hv)
          have := h u fun q => hu (mem_of_mem_erase q)
          rwa [Function.update_of_ne huv] at this
        · rintro ⟨h1, h2⟩ u hu
          rcases eq_or_ne u v with rfl | huv
          · simpa using h1
          rw [Function.update_of_ne huv]
          exact h2 u fun q => hu (mem_erase.2 ⟨huv, q⟩)
      simp only [hWb, hW, cw, iff, ite_and]
    have split : ∀ x ∈ s, W x = Wb 0 x + Wb 1 x := by
      intro x hx
      rw [Wbv, Wbv]
      rcases hbit v x hx with h | h <;> simp [h]
    have Wb0 : ∀ b, ∀ x ∈ s, 0 ≤ Wb b x := by
      intro b x hx
      rw [Wbv]
      split_ifs
      exacts [W0 x hx, le_rfl]
    have ssplit : ∀ f : Ω → ℝ, ∑ x ∈ s, W x * f x =
        ∑ x ∈ s, Wb 0 x * f x + ∑ x ∈ s, Wb 1 x * f x := by
      intro f
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => by rw [split x hx, add_mul]
    set Z0 := ∑ x ∈ s, Wb 0 x with hZ0
    set Z1 := ∑ x ∈ s, Wb 1 x with hZ1
    have Z01 : ∑ x ∈ s, W x = Z0 + Z1 := by
      rw [hZ0, hZ1, ← sum_add_distrib]; exact sum_congr rfl split
    have expU' : Real.exp (∑ u ∈ U', a u ^ 2 / 2) ≤ Real.exp (∑ u ∈ U, a u ^ 2 / 2) :=
      Real.exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun _ _ _ => by positivity)
    -- if one of the two values has no mass, the bit is constant
    have const : ∀ b : ℝ, (∀ x ∈ s, W x = Wb b x) →
        ∑ x ∈ s, W x * Real.exp (∑ u ∈ U, a u *
            (X u x - (∑ y ∈ s, W y * X u y) / ∑ y ∈ s, W y)) ≤
          (∑ x ∈ s, W x) * Real.exp (∑ u ∈ U, a u ^ 2 / 2) := by
      intro b h
      have eZ : ∑ y ∈ s, W y = ∑ y ∈ s, Wb b y := sum_congr rfl h
      have eS : ∀ u, ∑ y ∈ s, W y * X u y = ∑ y ∈ s, Wb b y * X u y :=
        fun u => sum_congr rfl fun y hy => by rw [h y hy]
      have Xv : ∀ x ∈ s, W x ≠ 0 → X v x = b := by
        intro x hx hx0
        rw [h x hx, Wbv] at hx0
        by_contra hc
        exact hx0 (if_neg hc)
      have mv : (∑ y ∈ s, W y * X v y) / ∑ y ∈ s, W y = b := by
        have : ∑ y ∈ s, W y * X v y = (∑ y ∈ s, W y) * b := by
          rw [sum_mul]
          refine sum_congr rfl fun y hy => ?_
          rcases eq_or_ne (W y) 0 with q | q
          · rw [q, zero_mul, zero_mul]
          · rw [Xv y hy q]
        rw [this, mul_div_cancel_left₀ _ hZ.ne']
      have := ih U' (erase_ssubset hv) (Function.update β v b)
      change ∑ x ∈ s, Wb b x * Real.exp (∑ u ∈ U', a u *
          (X u x - (∑ y ∈ s, Wb b y * X u y) / ∑ y ∈ s, Wb b y)) ≤
        (∑ x ∈ s, Wb b x) * Real.exp (∑ u ∈ U', a u ^ 2 / 2) at this
      refine le_trans (le_of_eq ?_) (this.trans ?_)
      · refine sum_congr rfl fun x hx => ?_
        rw [← h x hx]
        rcases eq_or_ne (W x) 0 with q | q
        · rw [q, zero_mul, zero_mul]
        congr 2
        rw [← add_sum_erase U _ hv, mv, Xv x hx q, sub_self, mul_zero, zero_add, ← hU']
        exact sum_congr rfl fun u _ => by rw [eS, eZ]
      · rw [eZ]
        exact mul_le_mul_of_nonneg_left expU' (sum_nonneg (Wb0 b))
    rcases (sum_nonneg (Wb0 0)).eq_or_lt with z0 | z0
    · have z := (sum_eq_zero_iff_of_nonneg (Wb0 0)).1 z0.symm
      exact const 1 fun x hx => by rw [split x hx, z x hx, zero_add]
    rcases (sum_nonneg (Wb0 1)).eq_or_lt with z1 | z1
    · have z := (sum_eq_zero_iff_of_nonneg (Wb0 1)).1 z1.symm
      exact const 0 fun x hx => by rw [split x hx, z x hx, add_zero]
    rw [← hZ0] at z0
    rw [← hZ1] at z1
    set p := Z1 / (Z0 + Z1) with hp
    have hZp : 0 < Z0 + Z1 := add_pos z0 z1
    have p0 : 0 ≤ p := div_nonneg z1.le hZp.le
    have p1 : p ≤ 1 := (div_le_one hZp).2 (by linarith)
    set m : V → ℝ := fun u => (∑ y ∈ s, W y * X u y) / ∑ y ∈ s, W y with hm
    set m0 : V → ℝ := fun u => (∑ y ∈ s, Wb 0 y * X u y) / Z0 with hm0
    set m1 : V → ℝ := fun u => (∑ y ∈ s, Wb 1 y * X u y) / Z1 with hm1
    have S0 : ∀ u, ∑ y ∈ s, Wb 0 y * X u y = Z0 * m0 u := fun u => by
      rw [hm0]; exact (mul_div_cancel₀ _ z0.ne').symm
    have S1 : ∀ u, ∑ y ∈ s, Wb 1 y * X u y = Z1 * m1 u := fun u => by
      rw [hm1]; exact (mul_div_cancel₀ _ z1.ne').symm
    have mm : ∀ u, m u = (1 - p) * m0 u + p * m1 u := by
      intro u
      rw [hm]
      simp only
      rw [ssplit, S0, S1, Z01, hp]
      field_simp
      ring
    have SvZ : ∑ y ∈ s, Wb 0 y * X v y = 0 ∧ ∑ y ∈ s, Wb 1 y * X v y = Z1 := by
      constructor
      · refine sum_eq_zero fun y _ => ?_
        rw [Wbv]; split_ifs with q
        · rw [q, mul_zero]
        · rw [zero_mul]
      · rw [hZ1]
        refine sum_congr rfl fun y _ => ?_
        rw [Wbv]; split_ifs with q
        · rw [q, mul_one]
        · rw [zero_mul]
    have mv0 : m0 v = 0 := by rw [hm0]; simp only; rw [SvZ.1, zero_div]
    have mv1 : m1 v = 1 := by rw [hm1]; simp only; rw [SvZ.2, div_self z1.ne']
    -- negative correlation: the other means can only decrease
    have dec : ∀ u ∈ U', m1 u ≤ m0 u := by
      intro u hu
      have huv : u ≠ v := (mem_erase.1 hu).1
      have c := hnc U β v u huv.symm
      rw [← hW] at c
      unfold wcov at c
      have prodv : ∑ y ∈ s, W y * (X v y * X u y) = ∑ y ∈ s, Wb 1 y * X u y := by
        refine sum_congr rfl fun y hy => ?_
        rw [Wbv]
        rcases hbit v y hy with q | q <;> simp [q]
      rw [prodv, ssplit (X v), SvZ.1, SvZ.2, zero_add, ssplit (X u), S0, S1, Z01] at c
      have : Z0 * Z1 * (m1 u - m0 u) ≤ 0 := by
        refine le_trans (le_of_eq ?_) c
        ring
      have := nonpos_of_mul_nonpos_right this (mul_pos z0 z1)
      linarith
    -- the total decrease is one
    have mfix : ∀ (b : ℝ) (Z : ℝ), Z = ∑ x ∈ s, Wb b x → 0 < Z →
        ∑ u, (∑ y ∈ s, Wb b y * X u y) / Z = K := by
      intro b Z hZe hZ0'
      have key : ∑ y ∈ s, Wb b y * ∑ u, X u y = Z * K := by
        rw [hZe, sum_mul]
        refine sum_congr rfl fun y hy => ?_
        rcases eq_or_ne (Wb b y) 0 with q | q
        · rw [q, zero_mul, zero_mul]
        have wy : w y ≠ 0 := by
          intro c
          apply q
          simp [hWb, cw, c]
        rw [hsum y hy wy]
      rw [← sum_div, sum_comm]
      simp_rw [← mul_sum]
      rw [key, mul_div_cancel_left₀ _ hZ0'.ne']
    have out : ∀ u ∉ U, m1 u = m0 u := by
      intro u hu
      have huv : u ≠ v := fun q => hu (q ▸ hv)
      have val : ∀ (b Z : ℝ), Z = ∑ x ∈ s, Wb b x → 0 < Z →
          (∑ y ∈ s, Wb b y * X u y) / Z = β u := by
        intro b Z hZe hZ0'
        have : ∑ y ∈ s, Wb b y * X u y = Z * β u := by
          rw [hZe, sum_mul]
          refine sum_congr rfl fun y _ => ?_
          rcases eq_or_ne (Wb b y) 0 with q | q
          · rw [q, zero_mul, zero_mul]
          have : X u y = β u := by
            rw [Wbv] at q
            split_ifs at q with c
            · simp only [hW, cw] at q
              split_ifs at q with d
              · exact d u hu
              · exact absurd rfl q
            · exact absurd rfl q
          rw [this]
        rw [this, mul_div_cancel_left₀ _ hZ0'.ne']
      rw [hm1, hm0]
      simp only
      rw [val 1 Z1 hZ1 z1, val 0 Z0 hZ0 z0]
    have total : ∑ u ∈ U', (m0 u - m1 u) = 1 := by
      have all : ∑ u, (m0 u - m1 u) = 0 := by
        rw [sum_sub_distrib, hm0, hm1]
        simp only
        rw [mfix 0 Z0 hZ0 z0, mfix 1 Z1 hZ1 z1, sub_self]
      have : ∑ u ∈ U, (m0 u - m1 u) = 0 := by
        rw [← all]
        exact sum_subset (subset_univ U) fun u _ hu => by rw [out u hu, sub_self]
      rw [← add_sum_erase U _ hv, mv0, mv1, ← hU'] at this
      linarith
    set d := a v + ∑ u ∈ U', a u * (m1 u - m0 u) with hd
    have dbound : d ^ 2 / 8 ≤ a v ^ 2 / 2 := by
      have h1 : |∑ u ∈ U', a u * (m1 u - m0 u)| ≤ |a v| := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ u ∈ U', |a u * (m1 u - m0 u)| ≤ ∑ u ∈ U', |a v| * (m0 u - m1 u) := by
              refine sum_le_sum fun u hu => ?_
              rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (dec u hu))]
              exact mul_le_mul_of_nonneg_right (hmax u (mem_of_mem_erase hu))
                (sub_nonneg.2 (dec u hu))
          _ = |a v| := by rw [← mul_sum, total, mul_one]
      have h2 : |d| ≤ 2 * |a v| := by
        rw [hd, two_mul]
        exact (abs_add_le _ _).trans (by linarith)
      have h3 := pow_le_pow_left₀ (abs_nonneg d) h2 2
      rw [sq_abs, mul_pow, sq_abs] at h3
      linarith
    -- one branch
    have branch : ∀ (b c Z : ℝ) (mb : V → ℝ), Z = ∑ x ∈ s, Wb b x →
        mb = (fun u => (∑ y ∈ s, Wb b y * X u y) / Z) →
        (∀ x ∈ s, Wb b x ≠ 0 → ∑ u ∈ U, a u * (X u x - m u) =
          c + ∑ u ∈ U', a u * (X u x - mb u)) →
        ∑ x ∈ s, Wb b x * Real.exp (∑ u ∈ U, a u * (X u x - m u)) ≤
          Z * Real.exp c * Real.exp (∑ u ∈ U', a u ^ 2 / 2) := by
      intro b c Z mb hZe hmb h
      have e : ∑ x ∈ s, Wb b x * Real.exp (∑ u ∈ U, a u * (X u x - m u)) =
          Real.exp c * ∑ x ∈ s, Wb b x * Real.exp (∑ u ∈ U', a u * (X u x - mb u)) := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        rcases eq_or_ne (Wb b x) 0 with q | q
        · rw [q]; ring
        rw [h x hx q, Real.exp_add]; ring
      have := ih U' (erase_ssubset hv) (Function.update β v b)
      change ∑ x ∈ s, Wb b x * Real.exp (∑ u ∈ U', a u *
          (X u x - (∑ y ∈ s, Wb b y * X u y) / ∑ y ∈ s, Wb b y)) ≤
        (∑ x ∈ s, Wb b x) * Real.exp (∑ u ∈ U', a u ^ 2 / 2) at this
      rw [← hZe] at this
      rw [e, hmb, mul_comm Z, mul_assoc]
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    have Xv : ∀ b x, Wb b x ≠ 0 → X v x = b := by
      intro b x q
      rw [Wbv] at q
      by_contra c
      exact q (if_neg c)
    have shift : ∀ (b : ℝ) (mb : V → ℝ), ∀ x, Wb b x ≠ 0 → ∑ u ∈ U, a u * (X u x - m u) =
        (a v * (b - m v) + ∑ u ∈ U', a u * (mb u - m u)) + ∑ u ∈ U', a u * (X u x - mb u) := by
      intro b mb x q
      rw [← add_sum_erase U _ hv, ← hU', Xv b x q, add_assoc, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun u _ => by ring
    have c1 : a v * (1 - m v) + ∑ u ∈ U', a u * (m1 u - m u) = (1 - p) * d := by
      have : ∑ u ∈ U', a u * (m1 u - m u) = (1 - p) * ∑ u ∈ U', a u * (m1 u - m0 u) := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => by rw [mm u]; ring
      rw [this, mm v, mv0, mv1, hd]; ring
    have c0 : a v * (0 - m v) + ∑ u ∈ U', a u * (m0 u - m u) = -p * d := by
      have : ∑ u ∈ U', a u * (m0 u - m u) = -p * ∑ u ∈ U', a u * (m1 u - m0 u) := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => by rw [mm u]; ring
      rw [this, mm v, mv0, mv1, hd]; ring
    have B0 := branch 0 (-p * d) Z0 m0 hZ0 hm0 (fun x _ q => by rw [shift 0 m0 x q, c0])
    have B1 := branch 1 ((1 - p) * d) Z1 m1 hZ1 hm1 (fun x _ q => by rw [shift 1 m1 x q, c1])
    change ∑ x ∈ s, W x * Real.exp (∑ u ∈ U, a u * (X u x - m u)) ≤
      (∑ x ∈ s, W x) * Real.exp (∑ u ∈ U, a u ^ 2 / 2)
    rw [ssplit, Z01]
    refine (add_le_add B0 B1).trans ?_
    have e0 : Z0 = (Z0 + Z1) * (1 - p) := by rw [hp]; field_simp; ring
    have e1 : Z1 = (Z0 + Z1) * p := by rw [hp]; field_simp
    have tp := two_point p d p0 p1
    have fin : Real.exp (d ^ 2 / 8) * Real.exp (∑ u ∈ U', a u ^ 2 / 2) ≤
        Real.exp (∑ u ∈ U, a u ^ 2 / 2) := by
      rw [← Real.exp_add, ← add_sum_erase U (fun u => a u ^ 2 / 2) hv, ← hU']
      exact Real.exp_le_exp.2 (by linarith)
    calc Z0 * Real.exp (-p * d) * Real.exp (∑ u ∈ U', a u ^ 2 / 2) +
          Z1 * Real.exp ((1 - p) * d) * Real.exp (∑ u ∈ U', a u ^ 2 / 2)
        = (Z0 + Z1) * (((1 - p) * Real.exp (-p * d) + p * Real.exp ((1 - p) * d)) *
            Real.exp (∑ u ∈ U', a u ^ 2 / 2)) := by
          linear_combination (Real.exp (-p * d) * Real.exp (∑ u ∈ U', a u ^ 2 / 2)) * e0 +
            (Real.exp ((1 - p) * d) * Real.exp (∑ u ∈ U', a u ^ 2 / 2)) * e1
      _ ≤ (Z0 + Z1) * (Real.exp (d ^ 2 / 8) * Real.exp (∑ u ∈ U', a u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tp (Real.exp_pos _).le) hZp.le
      _ ≤ (Z0 + Z1) * Real.exp (∑ u ∈ U, a u ^ 2 / 2) := mul_le_mul_of_nonneg_left fin hZp.le

end Combined.Draw
