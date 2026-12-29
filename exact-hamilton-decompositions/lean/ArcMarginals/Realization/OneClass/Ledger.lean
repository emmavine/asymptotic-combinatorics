module

public import ArcMarginals.Realization.OneClass.LevelSystem
public import ArcMarginals.Realization.Reduction.Main

@[expose] public section

/-!
# The assembled network applied to a level system: law, density and arc marginals
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClass

open Finset Filter Topology Realization.Reduction

section One

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A site is touched by the repair with probability at most `2 n^{-M}`. -/
lemma touched_prob {R : Finset (ι × ι)} {Ps : ι → ι → ℝ} {n : ℕ} {M sx εn : ℝ} {μ : Equiv.Perm ι → ℝ}
    {J : Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ} (rep : RepairOK R Ps n M sx εn μ J)
    (hJ : ∑ x, J x = 1) (hn : 1 ≤ n) (M0 : 0 ≤ M) (s0 : 0 ≤ sx) (u : ι) :
    prob J (fun x => u ∈ x.2.2) ≤ 2 * (n : ℝ) ^ (-M) := by
  classical
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  set c : ℝ := (n : ℝ) ^ (-sx) with hc
  have c0 : 0 < c := Real.rpow_pos_of_pos n0 _
  have c1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos nR (by linarith)
  set t : ℝ := (n : ℝ) ^ (-M) with ht
  have t0 : 0 ≤ t := Real.rpow_nonneg n0.le _
  have t1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos nR (by linarith)
  have h := rep.touched (fun x => if x = u then c else 0) (fun x => by
    split_ifs
    exacts [⟨c0.le, le_rfl⟩, ⟨le_rfl, c0.le⟩])
  have e1 : ∀ T : Finset ι, ∏ x ∈ T, (1 + if x = u then c else 0) = 1 + if u ∈ T then c else 0 := by
    intro T
    have : ∀ x, (1 + if x = u then c else 0) = if x = u then 1 + c else 1 := by
      intro x; split_ifs <;> simp
    simp only [this, prod_ite_eq']
    split_ifs <;> simp
  simp only [e1, sum_ite_eq', mem_univ, if_true, ← ht] at h
  have e2 : ∑ x, J x * (1 + if u ∈ x.2.2 then c else 0) = 1 + c * prob J (fun x => u ∈ x.2.2) := by
    have h1 : ∀ x : Equiv.Perm ι × Equiv.Perm ι × Finset ι, J x * (1 + if u ∈ x.2.2 then c else 0)
        = J x + c * (if u ∈ x.2.2 then J x else 0) := by
      intro x; split_ifs <;> ring
    simp only [h1, sum_add_distrib, ← mul_sum, hJ]
    congr 2
    unfold prob
    exact sum_congr rfl fun x _ => by congr
  rw [e2] at h
  have tc : |t * c| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg t0 c0.le)]
    exact mul_le_one₀ t1 c0.le c1
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_le tc)).2
  rw [abs_of_nonneg (mul_nonneg t0 c0.le)] at h2
  have h3 : c * prob J (fun x => u ∈ x.2.2) ≤ c * (2 * t) := by linarith
  exact le_of_mul_le_mul_left h3 c0

/-- What `StepSystem` provides for one outcome of the network. -/
structure Outcome (R : Finset (ι × ι)) (P Ps : ι → ι → ℝ) (n : ℕ) (M sx εn : ℝ) (μ : Equiv.Perm ι → ℝ)
    (J : Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ) (H : Equiv.Perm ι → Equiv.Perm ι) : Prop where
  exits_card : ((exits R).card : ℝ) ≤ Fintype.card ι * (n : ℝ) ^ (-M)
  nonneg : ∀ x y, 0 ≤ Ps x y
  close : ∀ x y, x ∉ exits R → y ∉ entries R → |Ps x y - P x y| ≤ εn * P x y
  prod : ProductLawOK R Ps εn μ
  rep : RepairOK R Ps n M sx εn μ J
  circuit : ∀ h₀ h₁ T, J (h₀, h₁, T) ≠ 0 → IsCircuit (H h₁) ∧ (∀ x, P x (H h₁ x) ≠ 0) ∧
    ∀ x, x ∉ exits R → H h₁ x = h₁ x

variable {R : Finset (ι × ι)} {P Ps : ι → ι → ℝ} {n : ℕ} {M sx εn : ℝ} {μ : Equiv.Perm ι → ℝ}
  {J : Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ} {H : Equiv.Perm ι → Equiv.Perm ι}

lemma Outcome.mass (o : Outcome R P Ps n M sx εn μ J H) (E : Equiv.Perm ι → Prop) :
    prob J (fun x => E x.1) = prob μ E := by
  classical
  unfold prob
  have h : ∀ x : Equiv.Perm ι × Equiv.Perm ι × Finset ι, (if E x.1 then J x else 0)
      = ∑ h, if E h then (if x.1 = h then J x else 0) else 0 := by
    intro x
    rw [sum_eq_single x.1 (fun b _ hb => by simp [Ne.symm hb]) (fun c => absurd (mem_univ _) c)]
    simp
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases c : E g
  · simp only [if_pos c]
    rw [← o.rep.initial g]
    unfold prob
    exact sum_congr rfl fun x _ => by congr
  · simp [c]

lemma Outcome.total (o : Outcome R P Ps n M sx εn μ J H) : ∑ x, J x = 1 := by
  have h := o.mass (fun _ => True)
  unfold prob at h
  simp only [if_true] at h
  rw [h, o.prod.sum_one]

/-- The arc `u → v` in the circuit, at a site that is not a landmark. -/
lemma Outcome.marginal (o : Outcome R P Ps n M sx εn μ J H) (hn : 1 ≤ n) (M0 : 0 ≤ M) (s0 : 0 ≤ sx)
    (e0 : 0 ≤ εn) {u : ι} (hu : u ∉ exits R) (v : ι) :
    |prob J (fun x => H x.2.1 u = v) - Ps u v| ≤ εn * Ps u v + 2 * (n : ℝ) ^ (-M) := by
  classical
  have agree : ∀ x, J x ≠ 0 → u ∉ x.2.2 → H x.2.1 u = x.1 u := by
    intro x hx hT
    rw [(o.circuit x.1 x.2.1 x.2.2 hx).2.2 u hu, (o.rep.supp x hx).2.2.2.1 u hT]
  have diff : |prob J (fun x => H x.2.1 u = v) - prob J (fun x => x.1 u = v)|
      ≤ prob J (fun x => u ∈ x.2.2) := by
    unfold prob
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    beta_reduce
    rcases eq_or_ne (J x) 0 with h0 | h0
    · simp [h0]
    have J0 := o.rep.nonneg x
    by_cases hT : u ∈ x.2.2
    · rw [if_pos hT]
      split_ifs <;> simp [abs_of_nonneg J0, J0]
    · rw [agree x h0 hT, sub_self, abs_zero, if_neg hT]
  have first := o.prod.marginal u hu v
  rw [← o.mass (fun h => h u = v)] at first
  have t := touched_prob o.rep o.total hn M0 s0 u
  have tri := abs_sub_le (prob J (fun x => H x.2.1 u = v)) (prob J (fun x => x.1 u = v)) (Ps u v)
  linarith

/-- Probability of one circuit. -/
lemma Outcome.density (o : Outcome R P Ps n M sx εn μ J H) (hP : ∀ x y, 0 ≤ P x y) (e0 : 0 ≤ εn)
    {f : ℝ} (f0 : 0 < f) (f1 : f ≤ 1) (floor : ∀ x y, P x y ≠ 0 → f ≤ P x y) (σ : Equiv.Perm ι) :
    prob J (fun x => H x.2.1 = σ) ≤ Real.exp ((1 + 3 * εn) * Fintype.card ι
      + (Fintype.card ι * (n : ℝ) ^ (-M)) * (-Real.log f)) * ∏ x, P x (σ x) := by
  classical
  have prodP : 0 ≤ ∏ x, P x (σ x) := prod_nonneg fun x _ => hP _ _
  by_cases ex : ∃ x, J x ≠ 0 ∧ H x.2.1 = σ
  swap
  · have z : prob J (fun x => H x.2.1 = σ) = 0 := by
      unfold prob
      refine sum_eq_zero fun x _ => ?_
      split_ifs with c
      · by_contra h
        exact ex ⟨x, h, c⟩
      · rfl
    rw [z]
    exact mul_nonneg (Real.exp_pos _).le prodP
  obtain ⟨x₀, J₀, H₀⟩ := ex
  set g := x₀.2.1 with hg
  have same : ∀ x, J x ≠ 0 → H x.2.1 = σ → x.2.1 = g := by
    intro x hx hσ
    refine Equiv.ext fun y => ?_
    by_cases hy : y ∈ exits R
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      rw [(o.rep.supp x hx).1 p hp, (o.rep.supp x₀ J₀).1 p hp]
    · rw [← (o.circuit x.1 x.2.1 x.2.2 hx).2.2 y hy, hσ, ← H₀]
      exact (o.circuit x₀.1 x₀.2.1 x₀.2.2 J₀).2.2 y hy
  have le1 : prob J (fun x => H x.2.1 = σ) ≤ prob J (fun x => x.2.1 = g) := by
    unfold prob
    refine sum_le_sum fun x _ => ?_
    by_cases c : H x.2.1 = σ
    · rcases eq_or_ne (J x) 0 with h0 | h0
      · simp [h0]
      · rw [if_pos c, if_pos (same x h0 c)]
    · rw [if_neg c]
      split_ifs <;> first | exact le_rfl | exact o.rep.nonneg x
  have gσ : ∀ y, y ∉ exits R → g y = σ y := by
    intro y hy
    rw [← H₀]
    exact ((o.circuit x₀.1 x₀.2.1 x₀.2.2 J₀).2.2 y hy).symm
  set F := univ \ exits R with hF
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have FN : (F.card : ℝ) ≤ N := by rw [hN]; exact_mod_cast card_le_univ F
  have N0 : 0 ≤ N := by positivity
  -- the free arcs
  have entry : ∀ y ∈ F, g y ∉ entries R := by
    intro y hy
    have hy' := (mem_sdiff.1 hy).2
    intro c
    obtain ⟨p, hp, e⟩ := mem_image.1 c
    have h1 : g p.1 = g y := by rw [← e]; exact (o.rep.supp x₀ J₀).1 p hp
    exact hy' (mem_image.2 ⟨p, hp, g.injective h1⟩)
  have freeP : ∀ y ∈ F, Ps y (g y) ≤ Real.exp εn * P y (σ y) := by
    intro y hy
    have hy' := (mem_sdiff.1 hy).2
    have h := (abs_le.1 (o.close y (g y) hy' (entry y hy))).2
    rw [← gσ y hy']
    have h2 : Ps y (g y) ≤ (εn + 1) * P y (g y) := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hP _ _))
  have prodF : ∏ y ∈ F, Ps y (g y) ≤ Real.exp (εn * N) * ∏ y ∈ F, P y (σ y) := by
    refine (Finset.prod_le_prod₀ (fun y _ => o.nonneg _ _) freeP).trans ?_
    rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (prod_nonneg fun y _ => hP _ _)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left FN e0
  -- the landmark arcs cost at most `f` each
  have Pσ : ∀ y, f ≤ P y (σ y) := by
    intro y
    refine floor _ _ ?_
    rw [← H₀]
    exact (o.circuit x₀.1 x₀.2.1 x₀.2.2 J₀).2.1 y
  have lm : ∏ y ∈ F, P y (σ y) ≤ Real.exp ((N * (n : ℝ) ^ (-M)) * (-Real.log f)) * ∏ y, P y (σ y) := by
    have split : (∏ y ∈ F, P y (σ y)) * (∏ y ∈ exits R, P y (σ y)) = ∏ y, P y (σ y) :=
      prod_sdiff (subset_univ _)
    have low : f ^ (exits R).card ≤ ∏ y ∈ exits R, P y (σ y) := by
      rw [← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => f0.le) fun y _ => Pσ y
    have logf : 0 ≤ -Real.log f := neg_nonneg.2 (Real.log_nonpos f0.le f1)
    have one : 1 ≤ Real.exp ((N * (n : ℝ) ^ (-M)) * (-Real.log f)) * f ^ (exits R).card := by
      have e : f ^ (exits R).card = Real.exp ((exits R).card * Real.log f) := by
        rw [Real.exp_nat_mul, Real.exp_log f0]
      rw [e, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_right o.exits_card logf
      rw [← hN] at this
      linarith
    have F0 : 0 ≤ ∏ y ∈ F, P y (σ y) := prod_nonneg fun _ _ => hP _ _
    rw [← split]
    calc ∏ y ∈ F, P y (σ y) = 1 * ∏ y ∈ F, P y (σ y) := (one_mul _).symm
      _ ≤ (Real.exp ((N * (n : ℝ) ^ (-M)) * (-Real.log f)) * f ^ (exits R).card) * ∏ y ∈ F, P y (σ y) :=
          mul_le_mul_of_nonneg_right one F0
      _ = Real.exp ((N * (n : ℝ) ^ (-M)) * (-Real.log f)) * ((∏ y ∈ F, P y (σ y)) * f ^ (exits R).card) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low F0) (Real.exp_pos _).le
  have mud : μ g ≤ Real.exp ((1 + εn) * N) * ∏ y ∈ F, Ps y (g y) := by
    refine (o.prod.density g).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (prod_nonneg fun _ _ => o.nonneg _ _))
    exact mul_le_mul_of_nonneg_left FN (by linarith)
  refine le1.trans ((o.rep.density g).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mud.trans (mul_le_mul_of_nonneg_left
    (prodF.trans (mul_le_mul_of_nonneg_left lm (Real.exp_pos _).le)) (Real.exp_pos _).le))
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  simp only [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end One

/-! ## The mixture over the network -/

/-- What the end uses of the law of the circuit on the pieces. -/
structure PieceLaw {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ι → ℝ) (η τ : ℝ)
    (ν : Equiv.Perm ι → ℝ) : Prop where
  law : CircuitLaw P ν
  /-- arc marginals -/
  marginal : ∀ u v, |marg ν u v - P u v| ≤ η * P u v + τ
  /-- density -/
  density : ∀ σ, ν σ ≤ Real.exp ((1 + η) * Fintype.card ι) * ∏ x, P x (σ x)

theorem system_law {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Type} [Fintype Ω] {q : Ω → ℝ}
    {R : Ω → Finset (ι × ι)} {P : ι → ι → ℝ} {Ps : Ω → ι → ι → ℝ} {μ : Ω → Equiv.Perm ι → ℝ}
    {J : Ω → Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ} {H : Ω → Equiv.Perm ι → Equiv.Perm ι}
    {n : ℕ} {M sx εn f : ℝ} (hn : 1 ≤ n) (M0 : 0 ≤ M) (s0 : 0 ≤ sx) (e0 : 0 ≤ εn) (e1 : εn ≤ 1)
    (hP : ∀ x y, 0 ≤ P x y) (P1 : ∀ x y, P x y ≤ 1) (f0 : 0 < f) (f1 : f ≤ 1)
    (floor : ∀ x y, P x y ≠ 0 → f ≤ P x y)
    (q0 : ∀ ω, 0 ≤ q ω) (q1 : ∑ ω, q ω = 1)
    (hit : ∀ x, prob q (fun ω => x ∈ touchedBy (R ω)) ≤ (n : ℝ) ^ (-M))
    (o : ∀ ω, q ω ≠ 0 → Outcome (R ω) P (Ps ω) n M sx εn (μ ω) (J ω) (H ω)) :
    ∃ ν, PieceLaw P (3 * εn + (n : ℝ) ^ (-M) * (-Real.log f)) (4 * (n : ℝ) ^ (-M)) ν := by
  classical
  set ν : Equiv.Perm ι → ℝ := fun σ => ∑ ω, q ω * prob (J ω) (fun x => H ω x.2.1 = σ) with hν
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have t0 : 0 ≤ (n : ℝ) ^ (-M) := Real.rpow_nonneg (by linarith) _
  have logf : 0 ≤ -Real.log f := neg_nonneg.2 (Real.log_nonpos f0.le f1)
  have mix : ∀ E : Equiv.Perm ι → Prop, prob ν E = ∑ ω, q ω * prob (J ω) (fun x => E (H ω x.2.1)) := by
    intro E
    have h : ∀ ω, prob (J ω) (fun x => E (H ω x.2.1))
        = ∑ σ, if E σ then prob (J ω) (fun x => H ω x.2.1 = σ) else 0 := by
      intro ω
      unfold prob
      have h1 : ∀ x, (if E (H ω x.2.1) then J ω x else 0)
          = ∑ σ, if E σ then (if H ω x.2.1 = σ then J ω x else 0) else 0 := by
        intro x
        rw [sum_eq_single (H ω x.2.1) (fun b _ hb => by simp [Ne.symm hb])
          (fun c => absurd (mem_univ _) c)]
        simp
      simp only [h1]
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      split_ifs
      · exact sum_congr rfl fun x _ => by congr
      · exact sum_const_zero
    have h2 : ∀ ω, q ω * prob (J ω) (fun x => E (H ω x.2.1))
        = ∑ σ, q ω * (if E σ then prob (J ω) (fun x => H ω x.2.1 = σ) else 0) := by
      intro ω
      rw [h ω, mul_sum]
    refine Eq.trans ?_ (sum_congr rfl fun ω _ => (h2 ω).symm)
    rw [sum_comm]
    change (∑ σ, if E σ then ν σ else 0) = _
    refine sum_congr rfl fun σ _ => ?_
    split_ifs
    · rfl
    · simp
  have J0 : ∀ ω (E : Equiv.Perm ι × Equiv.Perm ι × Finset ι → Prop), q ω ≠ 0 →
      0 ≤ prob (J ω) E ∧ prob (J ω) E ≤ 1 := by
    intro ω E h
    have := (o ω h).rep.nonneg
    unfold prob
    constructor
    · exact sum_nonneg fun x _ => by split_ifs <;> first | exact this x | exact le_rfl
    · rw [← (o ω h).total]
      exact sum_le_sum fun x _ => by split_ifs <;> first | exact le_rfl | exact this x
  have νnn : ∀ σ, 0 ≤ ν σ := by
    intro σ
    refine sum_nonneg fun ω _ => ?_
    rcases eq_or_ne (q ω) 0 with h | h
    · simp [h]
    · exact mul_nonneg (q0 ω) (J0 ω _ h).1
  have total : ∑ σ, ν σ = 1 := by
    have h := mix (fun _ => True)
    unfold prob at h
    simp only [if_true] at h
    rw [h, ← q1]
    refine sum_congr rfl fun ω _ => ?_
    rcases eq_or_ne (q ω) 0 with h0 | h0
    · simp [h0]
    · rw [(o ω h0).total, mul_one]
  refine ⟨ν, ⟨⟨νnn, total, fun σ h => ?_⟩, fun u v => ?_, fun σ => ?_⟩⟩
  · obtain ⟨ω, -, hω⟩ := exists_ne_zero_of_sum_ne_zero h
    have hq : q ω ≠ 0 := left_ne_zero_of_mul hω
    have hp := right_ne_zero_of_mul hω
    unfold prob at hp
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hp
    split_ifs at hx with c
    · have := (o ω hq).circuit x.1 x.2.1 x.2.2 hx
      rw [c] at this
      exact ⟨this.1, this.2.1⟩
    · exact absurd rfl hx
  · have P0 := hP u v
    have bound : ∀ ω, q ω ≠ 0 → |prob (J ω) (fun x => H ω x.2.1 u = v) - P u v|
        ≤ (3 * εn * P u v + 2 * (n : ℝ) ^ (-M))
          + if u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω) then 1 else 0 := by
      intro ω h
      have p01 := J0 ω (fun x => H ω x.2.1 u = v) h
      have base : 0 ≤ 3 * εn * P u v + 2 * (n : ℝ) ^ (-M) :=
        add_nonneg (mul_nonneg (by linarith) P0) (by linarith)
      split_ifs with c
      · have : |prob (J ω) (fun x => H ω x.2.1 u = v) - P u v| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [p01.1, p01.2, P1 u v]
        linarith
      push Not at c
      have hu : u ∉ exits (R ω) := fun hu => c.1 (mem_union_left _ hu)
      have hv : v ∉ entries (R ω) := fun hv => c.2 (mem_union_right _ hv)
      have m := (o ω h).marginal hn M0 s0 e0 hu v
      have cl := (o ω h).close u v hu hv
      have cl' := (abs_le.1 cl).2
      have Ps0 := (o ω h).nonneg u v
      have tri := abs_sub_le (prob (J ω) (fun x => H ω x.2.1 u = v)) (Ps ω u v) (P u v)
      have h2 : Ps ω u v ≤ 2 * P u v := by
        have := mul_le_mul_of_nonneg_right e1 P0
        linarith
      have h1 := mul_le_mul_of_nonneg_left h2 e0
      linarith
    have hitu : prob q (fun ω => u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω)) ≤ 2 * (n : ℝ) ^ (-M) := by
      have : prob q (fun ω => u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω))
          ≤ prob q (fun ω => u ∈ touchedBy (R ω)) + prob q (fun ω => v ∈ touchedBy (R ω)) := by
        unfold prob
        rw [← sum_add_distrib]
        refine sum_le_sum fun ω _ => ?_
        have := q0 ω
        by_cases c1 : u ∈ touchedBy (R ω) <;> by_cases c2 : v ∈ touchedBy (R ω) <;> simp [c1, c2, this]
      linarith [hit u, hit v]
    have e : marg ν u v - P u v = ∑ ω, q ω * (prob (J ω) (fun x => H ω x.2.1 u = v) - P u v) := by
      unfold marg
      rw [mix (fun h => h u = v)]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, q1, one_mul]
    have each : ∀ ω, |q ω * (prob (J ω) (fun x => H ω x.2.1 u = v) - P u v)|
        ≤ q ω * (3 * εn * P u v + 2 * (n : ℝ) ^ (-M))
          + (if u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω) then q ω else 0) := by
      intro ω
      rw [abs_mul, abs_of_nonneg (q0 ω)]
      rcases eq_or_ne (q ω) 0 with h0 | h0
      · simp [h0]
      refine (mul_le_mul_of_nonneg_left (bound ω h0) (q0 ω)).trans (le_of_eq ?_)
      rw [mul_add, mul_ite, mul_one, mul_zero]
    have sumb := (abs_sum_le_sum_abs (fun ω => q ω * (prob (J ω) (fun x => H ω x.2.1 u = v) - P u v))
      univ).trans (sum_le_sum fun ω _ => each ω)
    rw [sum_add_distrib, ← sum_mul, q1, one_mul, ← e] at sumb
    have h5 : 0 ≤ (n : ℝ) ^ (-M) * (-Real.log f) * P u v := mul_nonneg (mul_nonneg t0 logf) P0
    have h6 : ∑ ω, (if u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω) then q ω else 0)
        ≤ 2 * (n : ℝ) ^ (-M) := by
      unfold prob at hitu
      exact le_trans (le_of_eq (sum_congr rfl fun x _ => by congr)) hitu
    linarith
  · have h : ∀ ω, q ω ≠ 0 → prob (J ω) (fun x => H ω x.2.1 = σ)
        ≤ Real.exp ((1 + (3 * εn + (n : ℝ) ^ (-M) * (-Real.log f))) * Fintype.card ι) * ∏ x, P x (σ x) := by
      intro ω hω
      refine ((o ω hω).density hP e0 f0 f1 floor σ).trans (le_of_eq ?_)
      congr 2
      ring
    refine le_trans (sum_le_sum (g := fun ω => q ω *
      (Real.exp ((1 + (3 * εn + (n : ℝ) ^ (-M) * (-Real.log f))) * Fintype.card ι) * ∏ x, P x (σ x)))
      fun ω _ => ?_) (le_of_eq (by rw [← sum_mul, q1, one_mul]))
    rcases eq_or_ne (q ω) 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (h ω h0) (q0 ω)

end Realization.OneClass
