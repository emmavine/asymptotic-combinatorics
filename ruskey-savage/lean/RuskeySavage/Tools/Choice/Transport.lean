module

public import RuskeySavage.Tools.Choice.Coloring

@[expose] public section

/-!
# The choice theorem: transport of the defect

`ChoiceSys` bundles the data together with the classes `lab` and the colors `c`. For a color `g` and a
state `ω`:
* `S.T g ω` is the transition matrix, which reads only variables of the other color;
* `S.e g ω` is the signed defect produced by the color `g`;
* `S.x g ω j` is the row vector `e T^j`.
This file contains everything that holds state by state: bounds on `T`, the reversal that bounds the
column sums, and the flow that replaces `e` by `e T^J` (`exists_flow`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

/-! ## Two facts on kernels -/

section Kernel

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Row vector recursion: the entry `(v, u)` of `T^{j+1}`, with the last step isolated. -/
lemma iterP_last (T : α → α → ℝ) (j : ℕ) (v u : α) :
    iterP T (j + 1) (fun w => if w = u then 1 else 0) v =
      ∑ w, iterP T j (fun x => if x = w then 1 else 0) v * T w u := by
  rw [iterP_succ', iterP_eq_sum]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  unfold pstep; simp

/-- Reversal: if `w_u T_{uv} = w_v T_{vu}`, the same holds for the powers. -/
lemma iterP_reverse {T : α → α → ℝ} {w : α → ℝ} (h : ∀ u v, w u * T u v = w v * T v u) (j : ℕ)
    (u z : α) : w u * iterP T j (fun x => if x = z then 1 else 0) u =
      w z * iterP T j (fun x => if x = u then 1 else 0) z := by
  induction j generalizing u with
  | zero => simp only [iterP]; by_cases huz : u = z
            · subst huz; simp
            · rw [if_neg huz, if_neg (Ne.symm huz)]; ring
  | succ j ih =>
    rw [iterP_last T j z u, iterP_succ]
    unfold pstep
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    calc w u * (T u v * iterP T j (fun x => if x = z then 1 else 0) v)
        = (w u * T u v) * iterP T j (fun x => if x = z then 1 else 0) v := by ring
      _ = T v u * (w v * iterP T j (fun x => if x = z then 1 else 0) v) := by rw [h]; ring
      _ = _ := by rw [ih]; ring

end Kernel

/-! ## The system -/

/-- Data of the choice theorem with classes and colors. -/
structure ChoiceSys (n : ℕ) (α Λ : Type) [Fintype α] where
  pos : α → V n
  E : Finset (Sym2 α)
  Y : Sym2 α → ℝ
  Pr : FinProd
  ix : α → Pr.ι
  el : α → Pr.Outcome → ℝ
  cc : Sym2 α → ℝ
  lab : α → Λ
  c : Pr.ι → Bool

namespace ChoiceSys

variable {n : ℕ} {α Λ : Type} [Fintype α] [DecidableEq α] (S : ChoiceSys n α Λ)

/-- Demand `D_v = r_v ℓ_v`. -/
def D (ω : S.Pr.Outcome) (v : α) : ℝ := wdeg S.Y v * S.el v ω

/-- `Z_{uv} = Y_{uv} ℓ_u ℓ_v / c_{uv}`. -/
noncomputable def Z (ω : S.Pr.Outcome) : Sym2 α → ℝ := choiceZ S.Y S.el S.cc ω

open Classical in
/-- `B_v^g`. -/
noncomputable def B (g : Bool) (ω : S.Pr.Outcome) (v : α) : ℝ :=
  ∑ u ∈ univ.filter (Adm S.ix S.lab S.c g v), S.Y s(v, u) * S.el u ω

/-- Denominator `max(B_v^g, r_v / 4)`. -/
noncomputable def den (g : Bool) (ω : S.Pr.Outcome) (v : α) : ℝ := max (S.B g ω v) (wdeg S.Y v / 4)

open Classical in
/-- Transition matrix. -/
noncomputable def T (g : Bool) (ω : S.Pr.Outcome) (v u : α) : ℝ :=
  if Adm S.ix S.lab S.c g v u then S.Y s(v, u) * S.el u ω / S.den g ω v else 0

open Classical in
/-- `∑_{u ∈ g} Y_{vu} (1 - ℓ_u / c_{vu})`. -/
noncomputable def gap (g : Bool) (ω : S.Pr.Outcome) (v : α) : ℝ :=
  ∑ u ∈ univ.filter (fun u => S.c (S.ix u) = g), S.Y s(v, u) * (1 - S.el u ω / S.cc s(v, u))

/-- Signed defect of the color `g`. -/
noncomputable def e (g : Bool) (ω : S.Pr.Outcome) (v : α) : ℝ :=
  sgn (S.pos v) * S.el v ω * S.gap g ω v

/-- The entry `(v, z)` of `T^j`. -/
noncomputable def K (g : Bool) (ω : S.Pr.Outcome) (j : ℕ) (v z : α) : ℝ :=
  iterP (S.T g ω) j (fun x => if x = z then 1 else 0) v

/-- The row vector `e T^j`. -/
noncomputable def x (g : Bool) (ω : S.Pr.Outcome) (j : ℕ) (z : α) : ℝ :=
  ∑ v, S.e g ω v * S.K g ω j v z

/-- Hypotheses on the data and on the crossing edges. -/
structure Hyp (a A C : ℝ) : Prop where
  data : ChoiceData a A C S.pos S.E S.Y S.Pr S.ix S.el S.cc
  cross : ∀ v, ∃ x, ∀ u, s(v, u) ∈ S.E → S.lab u ≠ S.lab v → S.pos u = x

variable {S} {a A C : ℝ}

lemma x_zero (g : Bool) (ω : S.Pr.Outcome) (z : α) : S.x g ω 0 z = S.e g ω z := by
  unfold x K iterP
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', if_pos (mem_univ z)]

lemma x_succ (g : Bool) (ω : S.Pr.Outcome) (j : ℕ) (z : α) :
    S.x g ω (j + 1) z = ∑ v, S.x g ω j v * S.T g ω v z := by
  unfold x K
  simp only [iterP_last, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring

section

variable (hS : S.Hyp a A C) (hn : 1 ≤ n)

include hS hn

lemma r_pos (v : α) : 0 < wdeg S.Y v := cd_deg_pos hS.data hn v

lemma den_pos (g : Bool) (ω : S.Pr.Outcome) (v : α) : 0 < S.den g ω v :=
  lt_of_lt_of_le (by linarith [r_pos hS hn v]) (le_max_right _ _)

lemma T_nonneg (g : Bool) (ω : S.Pr.Outcome) (v u : α) : 0 ≤ S.T g ω v u := by
  unfold T
  split_ifs
  · exact div_nonneg (mul_nonneg (hS.data.weight.nonneg _) (hS.data.el_nonneg u ω))
      (den_pos hS hn g ω v).le
  · exact le_rfl

lemma sum_T (g : Bool) (ω : S.Pr.Outcome) (v : α) :
    ∑ u, S.T g ω v u = S.B g ω v / S.den g ω v := by
  classical
  unfold T B
  rw [← sum_filter, sum_div]

lemma sum_T_le (g : Bool) (ω : S.Pr.Outcome) (v : α) : ∑ u, S.T g ω v u ≤ 1 := by
  rw [sum_T hS hn, div_le_one (den_pos hS hn g ω v)]; exact le_max_left _ _

lemma sum_T_eq {g : Bool} {ω : S.Pr.Outcome} {v : α} (h : wdeg S.Y v / 4 ≤ S.B g ω v) :
    ∑ u, S.T g ω v u = 1 := by
  rw [sum_T hS hn]
  have h1 : S.den g ω v = S.B g ω v := max_eq_left h
  rw [h1, div_self]
  rw [← h1]; exact (den_pos hS hn g ω v).ne'

lemma T_mem {g : Bool} {ω : S.Pr.Outcome} {v u : α} (h : S.T g ω v u ≠ 0) :
    Adm S.ix S.lab S.c g v u ∧ S.Y s(v, u) ≠ 0 ∧ S.el u ω ≠ 0 := by
  unfold T at h
  split_ifs at h with h1
  · exact ⟨h1, fun h2 => h (by rw [h2, zero_mul, zero_div]),
      fun h2 => h (by rw [h2, mul_zero, zero_div])⟩
  · exact absurd rfl h

/-- `T_{vu} ≤ 4 Y_{vu} ℓ_u / r_v`. -/
lemma T_le (g : Bool) (ω : S.Pr.Outcome) (v u : α) :
    S.T g ω v u ≤ 4 * (S.Y s(v, u) * S.el u ω) / wdeg S.Y v := by
  have hr := r_pos hS hn v
  have h0 := mul_nonneg (hS.data.weight.nonneg s(v, u)) (hS.data.el_nonneg u ω)
  unfold T
  split_ifs
  · calc _ ≤ S.Y s(v, u) * S.el u ω / (wdeg S.Y v / 4) :=
          div_le_div_of_nonneg_left h0 (by linarith) (le_max_right _ _)
      _ = _ := by field_simp
  · positivity

/-- `D_v T_{vu} ≤ 4 Z_{vu}`. -/
lemma D_mul_T_le (g : Bool) (ω : S.Pr.Outcome) (v u : α) :
    S.D ω v * S.T g ω v u ≤ 4 * S.Z ω s(v, u) := by
  have hr := r_pos hS hn v
  have hD : 0 ≤ S.D ω v := cd_dem_nonneg hS.data v ω
  by_cases h : S.T g ω v u = 0
  · rw [h, mul_zero]
    exact mul_nonneg (by norm_num) ((cd_Z_weight hS.data ω).nonneg _)
  · obtain ⟨h1, -, -⟩ := T_mem hS hn h
    have hc : S.cc s(v, u) = 1 := cd_cc_eq_one hS.data (Ne.symm h1.2.1)
    unfold Z
    rw [choiceZ_mk, hc, div_one]
    calc S.D ω v * S.T g ω v u ≤ S.D ω v * (4 * (S.Y s(v, u) * S.el u ω) / wdeg S.Y v) :=
          mul_le_mul_of_nonneg_left (T_le hS hn g ω v u) hD
      _ = _ := by unfold D; field_simp

lemma T_adj {g : Bool} {ω : S.Pr.Outcome} {v u : α} (h : S.T g ω v u ≠ 0) :
    (Q n).Adj (S.pos v) (S.pos u) :=
  hS.data.edges v u (cd_mem_of_ne hS.data (T_mem hS hn h).2.1)

open Classical in
lemma T_copies (g : Bool) (ω : S.Pr.Outcome) (v : α) (x : V n) :
    ∑ u ∈ univ.filter (fun u => S.pos u = x), S.T g ω v u ≤ 4 * C * (n : ℝ) ^ (-a) := by
  have hr := r_pos hS hn v
  calc _ ≤ ∑ u ∈ univ.filter (fun u => S.pos u = x), 4 * (n : ℝ) ^ (-a) * (wdeg S.Y u * S.el u ω) := by
        refine sum_le_sum fun u _ => (T_le hS hn g ω v u).trans ?_
        rw [div_le_iff₀ hr]
        have := mul_le_mul_of_nonneg_right (hS.data.quot v u) (hS.data.el_nonneg u ω)
        calc _ ≤ 4 * ((n : ℝ) ^ (-a) * (wdeg S.Y v * wdeg S.Y u) * S.el u ω) := by linarith
          _ = _ := by ring
    _ = 4 * (n : ℝ) ^ (-a) * ∑ u ∈ univ.filter (fun u => S.pos u = x), wdeg S.Y u * S.el u ω := by
        rw [mul_sum]
    _ ≤ 4 * (n : ℝ) ^ (-a) * C :=
        mul_le_mul_of_nonneg_left (by convert hS.data.dem_pos x ω) (by positivity)
    _ = _ := by ring

/-- `max_v (T^J)_{vz} ≤ n^{-L}` (first half of the bounds on the powers of the transition matrix). -/
lemma K_le (hC : 1 ≤ C) (ha : 0 < a) {L : ℝ} (hL : 0 < L) {J : ℕ}
    (hJ : J = ⌊2 * (L + 1) / a⌋₊ + 1) (hnJ : (8 * J * (4 * C)) ^ ((J : ℝ) / 2) ≤ (n : ℝ))
    (g : Bool) (ω : S.Pr.Outcome) (v z : α) : S.K g ω J v z ≤ (n : ℝ) ^ (-L) := by
  have := dispersion_explicit (n := n) (pos := S.pos) (P := S.T g ω) ha hL (by linarith) hJ hnJ
    (T_nonneg hS hn g ω) (sum_T_le hS hn g ω) (fun u v h => T_adj hS hn h)
    (fun u x => by convert T_copies hS hn g ω u x) le_rfl v z
  unfold K; convert this

lemma K_nonneg (g : Bool) (ω : S.Pr.Outcome) (j : ℕ) (v z : α) : 0 ≤ S.K g ω j v z :=
  iterP_nonneg (T_nonneg hS hn g ω) (fun x => by split_ifs <;> norm_num) j v

/-! ### Column sums -/

omit hn in
/-- `B_v^g ≤ C n^A r_v`. -/
lemma B_le (hn : 1 ≤ n) (g : Bool) (ω : S.Pr.Outcome) (v : α) :
    S.B g ω v ≤ C * (n : ℝ) ^ A * wdeg S.Y v := by
  classical
  unfold B
  calc _ ≤ ∑ u, S.Y s(v, u) * S.el u ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun u _ _ => mul_nonneg (hS.data.weight.nonneg _) (hS.data.el_nonneg u ω)
    _ ≤ ∑ u, S.Y s(v, u) * (C * (n : ℝ) ^ A) := sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (cd_el_le hS.data hn u ω) (hS.data.weight.nonneg _)
    _ = _ := by rw [← sum_mul, mul_comm]; rfl

/-- `∑_v (T^{j+1})_{vz} ≤ 4 C² n^{2A+C}` (second half of the bounds on the powers of the transition matrix): the
exponent does not depend on
`j`. -/
lemma sum_K_le (hC : 1 ≤ C) (hA : 0 ≤ A) (g : Bool) (ω : S.Pr.Outcome) (j : ℕ) (z : α) :
    ∑ v, S.K g ω (j + 1) v z ≤ (n : ℝ) ^ C * (4 * C ^ 2 * (n : ℝ) ^ (2 * A)) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- states reached after one step, and the walk restricted to them
  set U : α → Prop := fun u => S.c (S.ix u) ≠ g ∧ S.el u ω ≠ 0 with hU
  set T₀ : α → α → ℝ := fun u v => if U u then S.T g ω u v else 0 with hT₀
  set w : α → ℝ := fun u => S.el u ω * S.den g ω u with hw
  have hTU : ∀ {v u}, S.T g ω v u ≠ 0 → U u := fun h =>
    ⟨(T_mem hS hn h).1.1, (T_mem hS hn h).2.2⟩
  have hrev : ∀ u v, w u * T₀ u v = w v * T₀ v u := by
    -- `w_u T₀_{uv} = ℓ_u Y_{uv} ℓ_v` when both ends are in `U`, `0` otherwise
    have h1 : ∀ u v, w u * T₀ u v =
        if U u ∧ U v ∧ S.ix u ≠ S.ix v ∧ S.lab u = S.lab v then
          S.Y s(u, v) * (S.el u ω * S.el v ω) else 0 := by
      intro u v
      simp only [hT₀, hw]
      by_cases hu : U u
      · rw [if_pos hu]
        by_cases hv : U v ∧ S.ix u ≠ S.ix v ∧ S.lab u = S.lab v
        · rw [if_pos ⟨hu, hv⟩]
          unfold T
          rw [if_pos (show Adm S.ix S.lab S.c g u v from ⟨hv.1.1, Ne.symm hv.2.1, hv.2.2.symm⟩)]
          have := (den_pos hS hn g ω u).ne'
          field_simp
        · rw [if_neg fun h => hv h.2]
          have : S.T g ω u v = 0 := by
            by_contra hne
            obtain ⟨h2, -, h3⟩ := T_mem hS hn hne
            exact hv ⟨⟨h2.1, h3⟩, Ne.symm h2.2.1, h2.2.2.symm⟩
          rw [this, mul_zero]
      · rw [if_neg hu, if_neg fun h => hu h.1, mul_zero]
    intro u v
    rw [h1, h1]
    by_cases h2 : U u ∧ U v ∧ S.ix u ≠ S.ix v ∧ S.lab u = S.lab v
    · rw [if_pos h2, if_pos ⟨h2.2.1, h2.1, Ne.symm h2.2.2.1, h2.2.2.2.symm⟩, Sym2.eq_swap]; ring
    · rw [if_neg h2, if_neg fun h3 => h2 ⟨h3.2.1, h3.1, Ne.symm h3.2.2.1, h3.2.2.2.symm⟩]
  have hT₀0 : ∀ u v, 0 ≤ T₀ u v := fun u v => by
    simp only [hT₀]; split_ifs <;> [exact T_nonneg hS hn g ω u v; exact le_rfl]
  have hT₀1 : ∀ u, ∑ v, T₀ u v ≤ 1 := fun u => by
    simp only [hT₀]
    by_cases hu : U u
    · simp only [if_pos hu]; exact sum_T_le hS hn g ω u
    · simp only [if_neg hu, sum_const_zero]; exact zero_le_one
  -- on `U` the two walks agree
  have hagree : ∀ k u, U u → S.K g ω k u z = iterP T₀ k (fun x => if x = z then 1 else 0) u := by
    intro k
    unfold K
    induction k with
    | zero => exact fun u _ => rfl
    | succ k ih =>
      intro u hu
      rw [iterP_succ, iterP_succ]
      refine sum_congr rfl fun v _ => ?_
      have h1 : T₀ u v = S.T g ω u v := by simp only [hT₀, if_pos hu]
      rw [h1]
      by_cases hv : S.T g ω u v = 0
      · rw [hv, zero_mul, zero_mul]
      · rw [ih v (hTU hv)]
  -- the weights are polynomially bounded
  have hCA : 1 ≤ C * (n : ℝ) ^ A := by
    have := Real.one_le_rpow hn1 hA; nlinarith
  have hwz : w z ≤ C ^ 2 * (n : ℝ) ^ A := by
    have h1 : S.den g ω z ≤ C * (n : ℝ) ^ A * wdeg S.Y z := by
      refine max_le (B_le hS hn g ω z) ?_
      have := r_pos hS hn z; nlinarith
    calc w z ≤ S.el z ω * (C * (n : ℝ) ^ A * wdeg S.Y z) :=
          mul_le_mul_of_nonneg_left h1 (hS.data.el_nonneg z ω)
      _ = C * (n : ℝ) ^ A * (wdeg S.Y z * S.el z ω) := by ring
      _ ≤ C * (n : ℝ) ^ A * C := mul_le_mul_of_nonneg_left (cd_dem_le hS.data z ω) (by linarith)
      _ = _ := by ring
  have hwu : ∀ u, U u → (n : ℝ) ^ (-A) / 4 ≤ w u := fun u hu => by
    have h1 : wdeg S.Y u * S.el u ω ≠ 0 := mul_ne_zero (r_pos hS hn u).ne' hu.2
    have h2 := (hS.data.dem_low u ω).resolve_left h1
    calc (n : ℝ) ^ (-A) / 4 ≤ S.el u ω * (wdeg S.Y u / 4) := by linarith
      _ ≤ w u := mul_le_mul_of_nonneg_left (le_max_right _ _) (hS.data.el_nonneg u ω)
  have hK0 : ∀ u, U u → S.K g ω j u z ≤
      4 * C ^ 2 * (n : ℝ) ^ (2 * A) * iterP T₀ j (fun x => if x = u then 1 else 0) z := fun u hu => by
    have h1 := iterP_reverse hrev j u z
    rw [← hagree j u hu] at h1
    have h2 : 0 ≤ iterP T₀ j (fun x => if x = u then 1 else 0) z :=
      iterP_nonneg hT₀0 (fun x => by split_ifs <;> norm_num) j z
    have h3 : (n : ℝ) ^ (-A) / 4 * S.K g ω j u z ≤
        C ^ 2 * (n : ℝ) ^ A * iterP T₀ j (fun x => if x = u then 1 else 0) z :=
      (mul_le_mul_of_nonneg_right (hwu u hu) (K_nonneg hS hn g ω j u z)).trans
        (h1.le.trans (mul_le_mul_of_nonneg_right hwz h2))
    have h4 : (n : ℝ) ^ A * (n : ℝ) ^ (-A) = 1 := by
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    have h5 : (n : ℝ) ^ (2 * A) = (n : ℝ) ^ A * (n : ℝ) ^ A := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    calc S.K g ω j u z = 4 * (n : ℝ) ^ A * ((n : ℝ) ^ (-A) / 4 * S.K g ω j u z) := by
          rw [show 4 * (n : ℝ) ^ A * ((n : ℝ) ^ (-A) / 4 * S.K g ω j u z) =
            ((n : ℝ) ^ A * (n : ℝ) ^ (-A)) * S.K g ω j u z by ring, h4, one_mul]
      _ ≤ 4 * (n : ℝ) ^ A * (C ^ 2 * (n : ℝ) ^ A *
            iterP T₀ j (fun x => if x = u then 1 else 0) z) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [h5]; ring
  have hrow : ∑ u, iterP T₀ j (fun x => if x = u then 1 else 0) z ≤ 1 := by
    have h1 : ∑ u, iterP T₀ j (fun x => if x = u then 1 else 0) z = iterP T₀ j (fun _ => 1) z := by
      rw [iterP_eq_sum]; exact sum_congr rfl fun u _ => by rw [mul_one]
    rw [h1]
    exact (le_abs_self _).trans (abs_iterP_le hT₀0 hT₀1 zero_le_one (fun _ => by simp) j z)
  -- the first step costs at most the degree
  have hcol : ∀ u, ∑ v, S.T g ω v u ≤ (n : ℝ) ^ C := fun u => by
    calc ∑ v, S.T g ω v u ≤ ∑ v, if v ∈ gnbr S.E u then (1 : ℝ) else 0 := sum_le_sum fun v _ => by
          by_cases h : S.T g ω v u = 0
          · rw [h]; split_ifs <;> norm_num
          · rw [if_pos (mem_gnbr.2 (by
              rw [Sym2.eq_swap]; exact cd_mem_of_ne hS.data (T_mem hS hn h).2.1))]
            exact (single_le_sum (f := fun u => S.T g ω v u) (fun u _ => T_nonneg hS hn g ω v u)
              (mem_univ u)).trans (sum_T_le hS hn g ω v)
      _ = (gnbr S.E u).card := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := (Nat.cast_le.2 (card_gnbr_le S.E u)).trans (hS.data.degree u)
  have hstep : ∀ v, S.K g ω (j + 1) v z = ∑ u, S.T g ω v u * S.K g ω j u z := fun v => rfl
  simp only [hstep]
  rw [sum_comm]
  have hM : 0 ≤ 4 * C ^ 2 * (n : ℝ) ^ (2 * A) := by positivity
  calc ∑ u, ∑ v, S.T g ω v u * S.K g ω j u z
      ≤ ∑ u, (n : ℝ) ^ C * (4 * C ^ 2 * (n : ℝ) ^ (2 * A) *
          iterP T₀ j (fun x => if x = u then 1 else 0) z) := sum_le_sum fun u _ => by
        have h2 : 0 ≤ iterP T₀ j (fun x => if x = u then 1 else 0) z :=
          iterP_nonneg hT₀0 (fun x => by split_ifs <;> norm_num) j z
        rw [← sum_mul]
        by_cases hu : U u
        · exact mul_le_mul (hcol u) (hK0 u hu) (K_nonneg hS hn g ω j u z) (by positivity)
        · have : ∑ v, S.T g ω v u = 0 := sum_eq_zero fun v _ => by
            by_contra hne; exact hu (hTU hne)
          rw [this, zero_mul]; positivity
    _ = (n : ℝ) ^ C * (4 * C ^ 2 * (n : ℝ) ^ (2 * A)) *
          ∑ u, iterP T₀ j (fun x => if x = u then 1 else 0) z := by
        rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
    _ ≤ (n : ℝ) ^ C * (4 * C ^ 2 * (n : ℝ) ^ (2 * A)) * 1 :=
        mul_le_mul_of_nonneg_left hrow (by positivity)
    _ = _ := mul_one _

/-! ### The flow -/

/-- `|(e T^j)_v| ≤ 8^j δ D_v`, if `|e_v| ≤ δ D_v` and `deg Z ≤ 2 D`. -/
lemma abs_x_le {g : Bool} {ω : S.Pr.Outcome} {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ v, |S.e g ω v| ≤ δ * S.D ω v) (hdeg : ∀ v, wdeg (S.Z ω) v ≤ 2 * S.D ω v) (j : ℕ) (v : α) :
    |S.x g ω j v| ≤ 8 ^ j * δ * S.D ω v := by
  induction j generalizing v with
  | zero => rw [x_zero, pow_zero, one_mul]; exact he v
  | succ j ih =>
    rw [x_succ]
    calc |∑ u, S.x g ω j u * S.T g ω u v| ≤ ∑ u, |S.x g ω j u * S.T g ω u v| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, 8 ^ j * δ * (4 * S.Z ω s(v, u)) := sum_le_sum fun u _ => by
          rw [abs_mul, abs_of_nonneg (T_nonneg hS hn g ω u v)]
          calc |S.x g ω j u| * S.T g ω u v ≤ 8 ^ j * δ * S.D ω u * S.T g ω u v :=
                mul_le_mul_of_nonneg_right (ih u) (T_nonneg hS hn g ω u v)
            _ = 8 ^ j * δ * (S.D ω u * S.T g ω u v) := by ring
            _ ≤ 8 ^ j * δ * (4 * S.Z ω s(u, v)) :=
                mul_le_mul_of_nonneg_left (D_mul_T_le hS hn g ω u v) (by positivity)
            _ = _ := by rw [Sym2.eq_swap]
      _ = 8 ^ j * δ * 4 * wdeg (S.Z ω) v := by
          unfold wdeg; rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
      _ ≤ 8 ^ j * δ * 4 * (2 * S.D ω v) := mul_le_mul_of_nonneg_left (hdeg v) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- **The flow** of the article: antisymmetric, carried by the horizontal edges, of divergence
`e - e T^J`, and small with respect to `Z`. -/
lemma exists_flow {g : Bool} {ω : S.Pr.Outcome} {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ v, |S.e g ω v| ≤ δ * S.D ω v) (hdeg : ∀ v, wdeg (S.Z ω) v ≤ 2 * S.D ω v)
    (hB : ∀ v, wdeg S.Y v / 4 ≤ S.B g ω v) (J : ℕ) :
    ∃ Φ : α → α → ℝ, (∀ v u, Φ v u = -Φ u v) ∧
      (∀ v u, |Φ v u| ≤ J * (8 ^ (J + 1) * δ) * S.Z ω s(v, u)) ∧
      (∀ v u, S.lab u ≠ S.lab v → Φ v u = 0) ∧
      ∀ v, ∑ u, Φ v u = S.e g ω v - S.x g ω J v := by
  have hZ := (cd_Z_weight hS.data ω).nonneg
  refine ⟨fun v u => ∑ j ∈ range J, (S.x g ω j v * S.T g ω v u - S.x g ω j u * S.T g ω u v),
    fun v u => ?_, fun v u => ?_, fun v u huv => ?_, fun v => ?_⟩
  · rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
  · have h1 : ∀ j ∈ range J, |S.x g ω j v * S.T g ω v u - S.x g ω j u * S.T g ω u v| ≤
        8 ^ (J + 1) * δ * S.Z ω s(v, u) := by
      intro j hj
      have h2 : ∀ p q, |S.x g ω j p * S.T g ω p q| ≤ 8 ^ j * δ * (4 * S.Z ω s(p, q)) := fun p q => by
        rw [abs_mul, abs_of_nonneg (T_nonneg hS hn g ω p q)]
        calc _ ≤ 8 ^ j * δ * S.D ω p * S.T g ω p q :=
              mul_le_mul_of_nonneg_right (abs_x_le hS hn hδ he hdeg j p) (T_nonneg hS hn g ω p q)
          _ = 8 ^ j * δ * (S.D ω p * S.T g ω p q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (D_mul_T_le hS hn g ω p q) (by positivity)
      have h3 := h2 u v
      rw [Sym2.eq_swap] at h3
      have h4 : (8 : ℝ) ^ (j + 1) ≤ 8 ^ (J + 1) :=
        pow_le_pow_right₀ (by norm_num) (by have := mem_range.1 hj; omega)
      calc _ ≤ |S.x g ω j v * S.T g ω v u| + |S.x g ω j u * S.T g ω u v| := abs_sub _ _
        _ ≤ 8 ^ (j + 1) * δ * S.Z ω s(v, u) := by rw [pow_succ]; linarith [h2 v u]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hδ) (hZ _)
    calc _ ≤ ∑ j ∈ range J, |S.x g ω j v * S.T g ω v u - S.x g ω j u * S.T g ω u v| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range J, 8 ^ (J + 1) * δ * S.Z ω s(v, u) := sum_le_sum h1
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  · have h1 : S.T g ω v u = 0 := by
      by_contra hne; exact huv (T_mem hS hn hne).1.2.2
    have h2 : S.T g ω u v = 0 := by
      by_contra hne; exact huv (T_mem hS hn hne).1.2.2.symm
    exact sum_eq_zero fun j _ => by rw [h1, h2]; ring
  · rw [sum_comm]
    have h1 : ∀ j, ∑ u, (S.x g ω j v * S.T g ω v u - S.x g ω j u * S.T g ω u v) =
        S.x g ω j v - S.x g ω (j + 1) v := fun j => by
      rw [sum_sub_distrib, ← mul_sum, sum_T_eq hS hn (hB v), mul_one, x_succ]
    simp only [h1]
    rw [sum_range_sub', x_zero]

end

end ChoiceSys

end Combined.Proofs
