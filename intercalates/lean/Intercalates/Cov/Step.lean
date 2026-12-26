module

public import Intercalates.Cov.Square

@[expose] public section

/-!
# `StepCov` (lemma 11 (b))
-/

namespace Intercalates.Cov

open Finset Equiv Filter
open Intercalates

variable {n : ℕ} {A A' : Finset ℕ} {h : List (Perm (Fin n))}

theorem aA_union (d : Disjoint A A') (t : ℕ) : aA (A ∪ A') t = aA A t + aA A' t := by
  have e : At (A ∪ A') t = At A t ∪ At A' t := by
    unfold At; rw [← filter_or]; exact filter_congr fun _ _ => mem_union
  have d' : Disjoint (At A t) (At A' t) := by
    unfold At
    exact disjoint_left.2 fun x hx hy => disjoint_left.1 d (mem_filter.1 hx).2 (mem_filter.1 hy).2
  unfold aA
  rw [e, card_union_of_disjoint d', Nat.cast_add]

theorem YA_union (d : Disjoint A A') (σ : Perm (Fin n)) : YA (A ∪ A') h σ = YA A h σ + YA A' h σ := by
  have e : At (A ∪ A') h.length = At A h.length ∪ At A' h.length := by
    unfold At; rw [← filter_or]; exact filter_congr fun _ _ => mem_union
  have d' : Disjoint (At A h.length) (At A' h.length) := by
    unfold At
    exact disjoint_left.2 fun x hx hy => disjoint_left.1 d (mem_filter.1 hx).2 (mem_filter.1 hy).2
  unfold YA
  rw [e, sum_union d']

/-- `Var (Y^A_{t+1} | h)`. -/
noncomputable def VY (A : Finset ℕ) (h : List (Perm (Fin n))) : ℝ := ex (hostG h) (fun σ => (YA A h σ - BA A h) ^ 2)

theorem cov_polar (d : Disjoint A A') : ex (hostG h) (fun σ => (YA A h σ - BA A h) * (YA A' h σ - BA A' h)) =
    (VY (A ∪ A') h - VY A h - VY A' h) / 2 := by
  have B : BA (A ∪ A') h = BA A h + BA A' h := by
    unfold BA
    rw [← ex_add]
    exact ex_congr fun σ _ => YA_union d σ
  have e : VY (A ∪ A') h = VY A h + VY A' h +
      2 * ex (hostG h) (fun σ => (YA A h σ - BA A h) * (YA A' h σ - BA A' h)) := by
    unfold VY
    rw [← ex_const_mul, ← ex_add, ← ex_add]
    refine ex_congr fun σ _ => ?_
    rw [YA_union d, B]; ring
  rw [e]; ring

theorem La_linear (j : ℝ) (σ : Perm (Fin n)) :
    La A h j σ = (∑ x, (fun e : Fin n × Fin n => (aA A h.length - cA A h e) / j * if hostG h e.1 e.2 then 1 else 0)
      (x, σ x)) - (∑ e ∈ edges (hostG h), (aA A h.length - cA A h e) / j * (1 / j)) ∨ σ ∉ matchings (hostG h) := by
  by_cases hσ : σ ∈ matchings (hostG h)
  swap
  · exact Or.inr hσ
  left
  have hm : ∀ x, hostG h x (σ x) := by simpa [matchings] using hσ
  have e1' : La A h j σ = 1 / j * ∑ e ∈ edges (hostG h), (aA A h.length - cA A h e) * me j e σ := by
    unfold La; rw [sum_cfg_edges (fun e => me j e σ)]
  have e2' : ∑ e ∈ edges (hostG h), (aA A h.length - cA A h e) * (if σ e.1 = e.2 then (1 : ℝ) else 0) =
      ∑ x, (aA A h.length - cA A h (x, σ x)) := by
    rw [edges, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single (σ x)]
    · simp [hm x]
    · intro y hy
      simp [Ne.symm hy]
  have e3' : ∑ x, (fun e : Fin n × Fin n => (aA A h.length - cA A h e) / j * if hostG h e.1 e.2 then (1 : ℝ) else 0)
      (x, σ x) = 1 / j * ∑ x, (aA A h.length - cA A h (x, σ x)) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by simp [hm x]; ring
  rw [e1', e3', ← e2', mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by unfold me; ring

/-- The variance of the linear part. -/
theorem var_La {C : ℝ} (vb : ∀ (w : Fin n × Fin n → ℝ) (c : ℝ),
      ex (hostG h) (fun σ => ((∑ x, w (x, σ x)) - ex (hostG h) (fun σ => ∑ x, w (x, σ x))) ^ 2) ≤
        C / n * ∑ e ∈ edges (hostG h), (w e - c) ^ 2)
    (ne : (matchings (hostG h)).Nonempty) (j q : ℝ) :
    ex (hostG h) (fun σ => (La A h j σ - ex (hostG h) (La A h j)) ^ 2) ≤
      C / n * ((∑ e ∈ edges (hostG h), ((cA A h e : ℝ) - aA A h.length * q) ^ 2) / j ^ 2) := by
  set w : Fin n × Fin n → ℝ := fun e => (aA A h.length - cA A h e) / j * if hostG h e.1 e.2 then 1 else 0 with hw
  set K := ∑ e ∈ edges (hostG h), (aA A h.length - cA A h e) / j * (1 / j) with hK
  have e : ∀ σ ∈ matchings (hostG h), La A h j σ = (∑ x, w (x, σ x)) - K := by
    intro σ hσ
    rcases La_linear (A := A) (h := h) j σ with r | r
    · exact r
    · exact absurd hσ r
  have m : ex (hostG h) (La A h j) = ex (hostG h) (fun σ => ∑ x, w (x, σ x)) - K := by
    rw [ex_congr e, ex_sub, ex_const ne]
  have v := vb w ((aA A h.length - aA A h.length * q) / j)
  have l : ex (hostG h) (fun σ => (La A h j σ - ex (hostG h) (La A h j)) ^ 2) =
      ex (hostG h) (fun σ => ((∑ x, w (x, σ x)) - ex (hostG h) (fun σ => ∑ x, w (x, σ x))) ^ 2) :=
    ex_congr fun σ hσ => by rw [m, e σ hσ]; ring
  rw [l]
  refine v.trans (le_of_eq ?_)
  rw [sum_div]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have hx' : hostG h x.1 x.2 := by simpa [edges] using hx
  simp only [hw, if_pos hx']
  ring

set_option maxHeartbeats 1600000 in
theorem stepCov : StepCov := by
  intro hMom hVar hReg hCod hOpp hAny
  obtain ⟨Cm₀, n₁, mom⟩ := hMom
  obtain ⟨C4₀, n₂, var⟩ := hVar
  obtain ⟨n₃, big⟩ := bigOf hReg
  obtain ⟨C5₀, n₄, cod⟩ := hCod
  obtain ⟨C9₀, n₅, opp⟩ := hOpp
  obtain ⟨C7₀, n₆, any⟩ := hAny
  set Cm := max Cm₀ 0 with hCm
  set C4 := max C4₀ 0 with hC4
  set C5 := max C5₀ 0 with hC5
  set C9 := max C9₀ 0 with hC9
  set C7 := max C7₀ 0 with hC7
  have Cm0 : 0 ≤ Cm := le_max_right _ _
  have C40 : 0 ≤ C4 := le_max_right _ _
  have C50 : 0 ≤ C5 := le_max_right _ _
  have C90 : 0 ≤ C9 := le_max_right _ _
  have C70 : 0 ≤ C7 := le_max_right _ _
  obtain ⟨n₇, hn₇⟩ := eventually_atTop.1 eventually_tail
  set D := 2 + 20 * C9 + (44 * Cm + 16) + 41 * Cm ^ 2 + (4 + 44 * Cm + 16 + 16 * Cm ^ 2) + 8 * C4 * C5 + (C7 + 1) with hD
  have D0 : 0 ≤ D := by positivity
  -- one set
  have one : ∀ n, max (max (max n₁ n₂) (max n₃ n₄)) (max (max n₅ n₆) n₇) ≤ n → ∀ A : Finset ℕ, ∀ t ≤ n / 1000,
      (qKern n).E t (fun h => |VY A h - aA A t / 2|) [] ≤ D * Rn n := by
    intro n hn A t ht
    have b := big n (by omega)
    have s := sizes_of b ht
    obtain ⟨j0, j1, j2⟩ := s.j
    have nL := s.large
    have n0 : (0 : ℝ) < n := by linarith
    have n1 : (1 : ℝ) ≤ n := by linarith
    have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have tn := s.small
    obtain ⟨R1, RN, -⟩ := Rn_bounds b
    have R0 : 0 ≤ Rn n := by linarith
    set a := aA A t with ha
    have a0 : 0 ≤ a := aA_nonneg _ _
    have at' : a ≤ t := aA_le _ _
    have an : a ≤ n := by linarith
    set j := (n : ℝ) - t with hj
    obtain ⟨⟨v, hv⟩, hEV⟩ := opp n (by omega) A
    set EV := (qKern n).E t (VA A) [] with hEVd
    have vclose : |v t - EV| ≤ C9 * (n : ℝ) ^ ((9 : ℝ) / 5) := by
      rw [abs_sub_comm]
      refine (abs_E_sub_le _ _ _ _).trans ((hv t ht).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have EVclose : |EV - a * (t : ℝ) ^ 2 / 2| ≤ C9 * (a * ((t : ℝ) + 1)) :=
      (hEV t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg a0 (by linarith)))
    have vint : (qKern n).E t (fun h => |VA A h - v t|) [] ≤ C9 * (n : ℝ) ^ ((9 : ℝ) / 5) :=
      (hv t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have p95 : (n : ℝ) ^ ((9 : ℝ) / 5) ≤ (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2]; exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
    have sq_le : Real.sqrt n ≤ Rn n := by
      rw [Real.sqrt_eq_rpow]; unfold Rn
      exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
    have sq1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact n1
    have sqsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt n0.le
    set S : List (Perm (Fin n)) → ℝ := fun h => ∑ e ∈ edges (hostG h), ((cA A h e : ℝ) - a * ((t : ℝ) / n)) ^ 2 with hS
    have S0 : ∀ h, 0 ≤ S h := fun h => sum_nonneg fun _ _ => sq_nonneg _
    have ES : (qKern n).E t S [] ≤ C5 * (n : ℝ) ^ 3 :=
      (cod n (by omega) A t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    set g : List (Perm (Fin n)) → ℝ := fun h =>
      (2 + 4 / (n : ℝ) ^ 2 * (|VA A h - v t| + |v t - EV| + |EV - a * (t : ℝ) ^ 2 / 2|)) +
        ((44 * Cm + 16) * Rn n + 41 * Cm ^ 2 + (4 + 44 * Cm + 16 + 16 * Cm ^ 2) * Real.sqrt n) +
        (1 + Real.sqrt n) * (4 * C4 / (n : ℝ) ^ 3) * S h with hg
    have g0 : ∀ h, 0 ≤ g h := by
      intro h
      have := S0 h
      have := Real.sqrt_nonneg (n : ℝ)
      simp only [hg]
      positivity
    have good : ∀ h : List (Perm (Fin n)), h.length = t → Good n h → |VY A h - a / 2| ≤ g h := by
      intro h len gd
      have host := isHost_of_rect gd.1
      rw [len] at host
      have tn' : 1000 * t ≤ n := by omega
      have ne' : (matchings (hostG h)).Nonempty := matchings_nonempty host (by have := b.large; omega)
      obtain ⟨QQ, EQ, EL⟩ := abs_ex_QQ Cm0 (fun G _ t' h' h'' H hH c I hI k k1 kI => by
        obtain ⟨r1, r2, r3⟩ := mom n (by omega) G t' h' h'' H hH c I hI k k1 kI
        refine ⟨r1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
          fun x => (r2 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
          fun x R hR hRn reg => (r3 x R hR hRn reg).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity))⟩)
        (A := A) b ht len gd
      rw [← hj] at QQ EQ EL
      set c := ((cfg A h).card : ℝ) with hc
      set Q := Qa A h j with hQ
      set L := La A h j with hL
      have cle : c ≤ a * (n : ℝ) ^ 2 := by
        have := card_cfg_le (A := A) (h := h)
        rwa [len] at this
      have cc : c = a * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) + VA A h := by
        have := card_cfg (A := A) gd.1
        rwa [len] at this
      have Ydec : ∀ σ ∈ matchings (hostG h), YA A h σ = c / j ^ 2 + L σ + Q σ := by
        intro σ hσ
        have r := YA_decomp (A := A) (j := j) hσ
        exact r
      have Bdec : BA A h = c / j ^ 2 + ex (hostG h) L + ex (hostG h) Q := by
        unfold BA
        rw [ex_congr Ydec, ex_add, ex_add, ex_const ne']
      have V : VY A h = ex (hostG h) (fun σ => L σ ^ 2) + 2 * ex (hostG h) (fun σ => L σ * Q σ) +
          ex (hostG h) (fun σ => Q σ ^ 2) - (ex (hostG h) L + ex (hostG h) Q) ^ 2 := by
        set m := ex (hostG h) L + ex (hostG h) Q with hm
        have e : ∀ σ ∈ matchings (hostG h), (YA A h σ - BA A h) ^ 2 =
            L σ ^ 2 + 2 * (L σ * Q σ) + Q σ ^ 2 - (2 * m) * (L σ + Q σ) + m ^ 2 := by
          intro σ hσ
          rw [Ydec σ hσ, Bdec, hm]; ring
        unfold VY
        rw [ex_congr e, ex_add, ex_sub, ex_add, ex_add, ex_const_mul, ex_const_mul, ex_add, ex_const ne', ← hm]
        ring
      set EL2 := ex (hostG h) (fun σ => L σ ^ 2) with hEL2
      set ELQ := ex (hostG h) (fun σ => L σ * Q σ) with hELQ
      set EQ2 := ex (hostG h) (fun σ => Q σ ^ 2) with hEQ2
      have EL20 : 0 ≤ EL2 := ex_nonneg fun _ => sq_nonneg _
      have EQ20 : 0 ≤ EQ2 := ex_nonneg fun _ => sq_nonneg _
      have cj : c / j ^ 2 ≤ 4 * n := by
        refine (inv_j_sq s (Nat.cast_nonneg _)).trans ?_
        rw [div_le_iff₀ (pow_pos n0 2)]
        have h1 := mul_le_mul_of_nonneg_right an (sq_nonneg (n : ℝ))
        have e : 4 * (n : ℝ) * (n : ℝ) ^ 2 = 4 * ((n : ℝ) * (n : ℝ) ^ 2) := by ring
        rw [e]; linarith
      have EQ2le : EQ2 ≤ (4 + 44 * Cm + 16) * n := by
        have h1 := (abs_le.1 QQ).2
        have h2 := mul_le_mul_of_nonneg_left RN (show 0 ≤ 44 * Cm + 16 by linarith)
        linarith
      have cross : |2 * ELQ| ≤ Real.sqrt n * EL2 + (4 + 44 * Cm + 16) * Real.sqrt n := by
        have cs := ex_mul_sq_le (G := hostG h) L Q
        rw [← hELQ, ← hEL2, ← hEQ2] at cs
        have h1 : ELQ ^ 2 ≤ EL2 * ((4 + 44 * Cm + 16) * n) := cs.trans (mul_le_mul_of_nonneg_left EQ2le EL20)
        refine abs_le_of_sq_le_sq ?_ ?_
        · have h2 := sq_nonneg (Real.sqrt n * EL2 - (4 + 44 * Cm + 16) * Real.sqrt n)
          have e : (Real.sqrt n * EL2 + (4 + 44 * Cm + 16) * Real.sqrt n) ^ 2 =
              (Real.sqrt n * EL2 - (4 + 44 * Cm + 16) * Real.sqrt n) ^ 2 +
                4 * (EL2 * ((4 + 44 * Cm + 16) * (Real.sqrt n * Real.sqrt n))) := by ring
          rw [e, sqsq]
          nlinarith only [h1, h2]
        · exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) EL20)
            (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      have VL : ex (hostG h) (fun σ => (L σ - ex (hostG h) L) ^ 2) ≤ 4 * C4 / (n : ℝ) ^ 3 * S h := by
        have r := var_La (A := A) (h := h) (C := C4) (fun w c => (var n (by omega) (hostG h) t host tn' w c).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) n0.le)
            (sum_nonneg fun _ _ => sq_nonneg _))) ne' j ((t : ℝ) / n)
        rw [len] at r
        refine r.trans ?_
        have h1 : S h / j ^ 2 ≤ 4 * S h / (n : ℝ) ^ 2 := inv_j_sq s (S0 h)
        refine (mul_le_mul_of_nonneg_left h1 (div_nonneg C40 n0.le)).trans (le_of_eq ?_)
        field_simp
      have EL2le : EL2 ≤ 4 * C4 / (n : ℝ) ^ 3 * S h + 16 * Cm ^ 2 := by
        have e : ex (hostG h) (fun σ => (L σ - ex (hostG h) L) ^ 2) = EL2 - (ex (hostG h) L) ^ 2 := by
          set m := ex (hostG h) L with hm
          have e' : (fun σ => (L σ - m) ^ 2) = fun σ => L σ ^ 2 - (2 * m) * L σ + m ^ 2 := by
            funext σ; ring
          rw [e', ex_add, ex_sub, ex_const_mul, ex_const ne', ← hm, ← hEL2]; ring
        have h1 : (ex (hostG h) L) ^ 2 ≤ 16 * Cm ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) EL 2
          rw [sq_abs] at this
          linarith
        linarith [VL, e]
      have mean2 : (ex (hostG h) L + ex (hostG h) Q) ^ 2 ≤ 25 * Cm ^ 2 := by
        have : |ex (hostG h) L + ex (hostG h) Q| ≤ 5 * Cm := (abs_add_le _ _).trans (by linarith)
        have := pow_le_pow_left₀ (abs_nonneg _) this 2
        rw [sq_abs] at this
        linarith
      have value : |c / j ^ 2 - a / 2| ≤
          2 + 4 / (n : ℝ) ^ 2 * (|VA A h - v t| + |v t - EV| + |EV - a * (t : ℝ) ^ 2 / 2|) := by
        have e : c / j ^ 2 - a / 2 = a * n / (2 * j ^ 2) + (VA A h - a * (t : ℝ) ^ 2 / 2) / j ^ 2 := by
          have j0' : j ≠ 0 := j0.ne'
          rw [cc]
          rw [hj] at j0' ⊢
          field_simp
          ring
        have h1 : |a * n / (2 * j ^ 2)| ≤ 2 := by
          rw [abs_of_nonneg (div_nonneg (mul_nonneg a0 n0.le) (by positivity)),
            div_le_iff₀ (mul_pos two_pos (pow_pos j0 2))]
          have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n / 2) j1 2
          have h3 := mul_le_mul_of_nonneg_right an n0.le
          nlinarith only [h2, h3]
        have h4 : |(VA A h - a * (t : ℝ) ^ 2 / 2) / j ^ 2| ≤
            4 / (n : ℝ) ^ 2 * (|VA A h - v t| + |v t - EV| + |EV - a * (t : ℝ) ^ 2 / 2|) := by
          rw [abs_div, abs_of_pos (pow_pos j0 2)]
          refine (inv_j_sq s (abs_nonneg _)).trans ?_
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
          have e' : VA A h - a * (t : ℝ) ^ 2 / 2 =
              (VA A h - v t) + (v t - EV) + (EV - a * (t : ℝ) ^ 2 / 2) := by ring
          rw [e']; exact abs_add_three _ _ _
        rw [e]; exact (abs_add_le _ _).trans (add_le_add h1 h4)
      have split : VY A h - a / 2 = (c / j ^ 2 - a / 2) + (EQ2 - c / j ^ 2) + EL2 + 2 * ELQ -
          (ex (hostG h) L + ex (hostG h) Q) ^ 2 := by rw [V]; ring
      have m0 := sq_nonneg (ex (hostG h) L + ex (hostG h) Q)
      have key : (1 + Real.sqrt n) * EL2 ≤ (1 + Real.sqrt n) * (4 * C4 / (n : ℝ) ^ 3) * S h +
          16 * Cm ^ 2 + 16 * Cm ^ 2 * Real.sqrt n := by
        have := mul_le_mul_of_nonneg_left EL2le (show 0 ≤ 1 + Real.sqrt n by
          have := Real.sqrt_nonneg (n : ℝ); linarith)
        refine this.trans (le_of_eq (by ring))
      have v' := abs_le.1 value
      have q' := abs_le.1 QQ
      have c' := abs_le.1 cross
      have extra : 16 * Cm ^ 2 * Real.sqrt n ≤ 16 * Cm ^ 2 * Rn n :=
        mul_le_mul_of_nonneg_left sq_le (by positivity)
      have v2 := abs_le.1 value
      have a1 : |VY A h - a / 2| ≤ (2 + 4 / (n : ℝ) ^ 2 * (|VA A h - v t| + |v t - EV| + |EV - a * (t : ℝ) ^ 2 / 2|)) +
          (44 * Cm + 16) * Rn n + EL2 + (Real.sqrt n * EL2 + (4 + 44 * Cm + 16) * Real.sqrt n) + 25 * Cm ^ 2 := by
        rw [split, abs_le]
        constructor <;> linarith only [v2.1, v2.2, q'.1, q'.2, c'.1, c'.2, m0, mean2, EL20]
      simp only [hg]
      linarith only [a1, key]
    have bad : ∀ h : List (Perm (Fin n)), h.length = t → Rect h → |VY A h - a / 2| ≤ (C7 + 1) * n := by
      intro h len hh
      have h1 := any n (by omega) A h hh (by omega)
      have h2 : VY A h ≤ C7 * n := h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n0.le)
      have h3 : 0 ≤ VY A h := ex_nonneg fun _ => sq_nonneg _
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h3, abs_of_nonneg (show 0 ≤ a / 2 by linarith)]
      linarith
    have main := E_good_le b ht _ g ((C7 + 1) * n) (by positivity) g0 good bad
    have Eg : (qKern n).E t g [] = (2 + 4 / (n : ℝ) ^ 2 * ((qKern n).E t (fun h => |VA A h - v t|) [] + |v t - EV| +
        |EV - a * (t : ℝ) ^ 2 / 2|)) + ((44 * Cm + 16) * Rn n + 41 * Cm ^ 2 +
        (4 + 44 * Cm + 16 + 16 * Cm ^ 2) * Real.sqrt n) +
        (1 + Real.sqrt n) * (4 * C4 / (n : ℝ) ^ 3) * (qKern n).E t S [] := by
      rw [hg]
      rw [Schedules.Kern.E_add, Schedules.Kern.E_add, Schedules.Kern.E_add, Schedules.Kern.E_const,
        Schedules.Kern.E_const, Schedules.Kern.E_mul, Schedules.Kern.E_mul, Schedules.Kern.E_add,
        Schedules.Kern.E_add, Schedules.Kern.E_const, Schedules.Kern.E_const]
    have T1 : 4 / (n : ℝ) ^ 2 * ((qKern n).E t (fun h => |VA A h - v t|) [] + |v t - EV| +
        |EV - a * (t : ℝ) ^ 2 / 2|) ≤ 12 * C9 := by
      have h1 := mul_le_mul_of_nonneg_left p95 C90
      have h2 : |EV - a * (t : ℝ) ^ 2 / 2| ≤ C9 * (n : ℝ) ^ 2 := by
        refine EVclose.trans (mul_le_mul_of_nonneg_left ?_ C90)
        rw [sq]; exact mul_le_mul an (by linarith) (by linarith) n0.le
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos n0 2)]
      linarith only [vint, vclose, h1, h2]
    have T2 : (1 + Real.sqrt n) * (4 * C4 / (n : ℝ) ^ 3) * (qKern n).E t S [] ≤ 8 * C4 * C5 * Rn n := by
      have h0 : 0 ≤ (1 + Real.sqrt n) * (4 * C4 / (n : ℝ) ^ 3) :=
        mul_nonneg (by linarith) (div_nonneg (by linarith) (by positivity))
      refine (mul_le_mul_of_nonneg_left ES h0).trans ?_
      have e : (1 + Real.sqrt n) * (4 * C4 / (n : ℝ) ^ 3) * (C5 * (n : ℝ) ^ 3) =
          4 * C4 * C5 * (1 + Real.sqrt n) := by field_simp
      rw [e]
      have h1 : 1 + Real.sqrt n ≤ 2 * Rn n := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * C4 * C5 by positivity)
      linarith only [h2]
    have tail : (C7 + 1) * n * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20)) ≤ C7 + 1 := by
      have h1 := hn₇ n (by omega)
      have h2 : (n : ℝ) * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20)) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (le_self_pow₀ n1 (by norm_num : (5 : ℕ) ≠ 0)) (Real.exp_pos _).le).trans h1
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C7 + 1 by linarith)
      rw [mul_assoc]; linarith only [h3]
    refine main.trans ?_
    rw [Eg]
    have big1 : (4 + 44 * Cm + 16 + 16 * Cm ^ 2) * Real.sqrt n ≤ (4 + 44 * Cm + 16 + 16 * Cm ^ 2) * Rn n :=
      mul_le_mul_of_nonneg_left sq_le (by positivity)
    have r2 : 2 + 12 * C9 + 41 * Cm ^ 2 + (C7 + 1) ≤ (2 + 20 * C9 + 41 * Cm ^ 2 + (C7 + 1)) * Rn n :=
      le_trans (by linarith) (le_mul_of_one_le_right (by positivity) R1)
    have eD : D * Rn n = (2 + 20 * C9 + 41 * Cm ^ 2 + (C7 + 1)) * Rn n + (44 * Cm + 16) * Rn n +
        (4 + 44 * Cm + 16 + 16 * Cm ^ 2) * Rn n + 8 * C4 * C5 * Rn n := by rw [hD]; ring
    rw [eD]
    linarith only [T1, T2, tail, big1, r2]
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = max (max (max n₁ n₂) (max n₃ n₄)) (max (max n₅ n₆) n₇) := ⟨_, rfl⟩
  refine ⟨2 * D, n₀, fun n hn A A' hAA t ht => ?_⟩
  rw [hn₀] at hn
  have b := big n (by omega)
  have R0 : 0 ≤ Rn n := by have := (Rn_bounds b).1; linarith
  have DR : 0 ≤ D * Rn n := mul_nonneg D0 R0
  by_cases e : A = A'
  · subst e
    simp only [if_true]
    have r := one n hn A t ht
    have q : (fun h : List (Perm (Fin n)) => |ex (hostG h) (fun σ => (YA A h σ - BA A h) * (YA A h σ - BA A h)) -
        aA A t / 2|) = fun h => |VY A h - aA A t / 2| := by
      funext h; unfold VY; simp only [sq]
    rw [q]; linarith
  · have d : Disjoint A A' := hAA.resolve_left e
    simp only [if_neg e, sub_zero]
    have pt : ∀ h : List (Perm (Fin n)), |ex (hostG h) (fun σ => (YA A h σ - BA A h) * (YA A' h σ - BA A' h))| ≤
        1 / 2 * (|VY (A ∪ A') h - aA (A ∪ A') t / 2| + |VY A h - aA A t / 2| + |VY A' h - aA A' t / 2|) := by
      intro h
      have q : ex (hostG h) (fun σ => (YA A h σ - BA A h) * (YA A' h σ - BA A' h)) =
          1 / 2 * ((VY (A ∪ A') h - aA (A ∪ A') t / 2) - (VY A h - aA A t / 2) - (VY A' h - aA A' t / 2)) := by
        rw [cov_polar d, aA_union d]; ring
      rw [q, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    refine (Schedules.Kern.E_mono (qKern n) fun h _ => pt h).trans ?_
    rw [Schedules.Kern.E_mul, Schedules.Kern.E_add, Schedules.Kern.E_add]
    have r1 := one n hn (A ∪ A') t ht
    have r2 := one n hn A t ht
    have r3 := one n hn A' t ht
    linarith

end Intercalates.Cov
