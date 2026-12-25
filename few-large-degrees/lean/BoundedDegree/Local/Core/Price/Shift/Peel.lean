module

public import BoundedDegree.Local.Core.Price.Shift.Poly

@[expose] public section

/-!
# Base bound, non-vanishing and the cost of changing sites
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open BoundedDegree.Local.Core.Poly
open Finset Complex MeasureTheory Filter
open scoped Real Topology Classical

noncomputable section

variable {N : ℕ} {F : Fam2 N} {κ M K u α : ℝ} {j : ℕ}

lemma prod_Bs (c : Cond F κ M K u α j) (i0 : Fin N) (X : Finset (Fin N)) (n : Fin N → ℕ) {δ : ℝ}
    (δ0 : 0 < δ) {Q : Fin N → Fin N → ℂ} (hQ : Op δ Q) (δu : 9 * δ ≤ u ^ 2) (y : Fin N × Fin 2 → ℝ) :
    ∏ v ∈ X, (Cs κ M K * (n v).factorial * u ^ (3 - n v) * Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2))
      ≤ (∏ v ∈ X, Cs κ M K * (n v).factorial * u ^ (3 - n v))
          * Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
  have u0 := c.u0
  have C30 : 0 ≤ Cs κ M K := le_trans zero_le_one (Cs_pos c i0)
  rw [prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => by positivity)
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [← sum_div, ← sum_div, div_le_iff₀ (by positivity)]
  have h1 := (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => sq_nonneg _).trans
    (norm_wr_sq X δ0 hQ y)
  have s0 : 0 ≤ ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := sum_nonneg fun _ _ => by positivity
  have := mul_le_mul_of_nonneg_right δu s0
  nlinarith

lemma base_le (c : Cond F κ M K u α j) (i0 : Fin N) {δ : ℝ} (δ0 : 0 < δ) (δu : 9 * δ ≤ u ^ 2)
    (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) (Q : Fin N → Fin N → ℂ)
    (sym : ∀ u v, Q u v = Q v u) (hQ : Op δ Q) (θ : Sym2 (Fin N) → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    (H : Finset (Sym2 (Fin N))) (hH : ∀ e ∈ H, ∀ w ∈ e, w ∈ X) (hi : Inv X n H) :
    ‖Tz F X n Q θ H‖ ≤ (α * (u ^ 6)⁻¹) ^ H.card
        * ∏ v ∈ X, (4 * Real.exp 1 * Cs κ M K) * (n v).factorial * u ^ (3 - n v) := by
  have u0 := c.u0
  have u1 := c.u1
  set β := α * (u ^ 6)⁻¹ with hβdef
  have α0 : 0 ≤ α := c.edge.α0
  have β0 : 0 ≤ β := by positivity
  have C30 : 0 ≤ Cs κ M K := le_trans zero_le_one (Cs_pos c i0)
  set P := ∏ v ∈ X, Cs κ M K * (n v).factorial * u ^ (3 - n v) with hP
  have P0 : 0 ≤ P := prod_nonneg fun _ _ => by positivity
  rw [represent c δ0 δu X n n0 Q sym hQ θ H]
  set E := F.G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ X) with hE
  have term : ∀ H' ∈ E.powerset,
      ‖∫ y, (∫ s, FF F X n δ Q (Mf F θ H H') y s ∂(Measure.pi fun _ => mu)) ∂(πy N)‖
        ≤ β ^ H.card * β ^ H'.card * (P * 4 ^ X.card) := by
    intro H' hH'
    rw [mem_powerset] at hH'
    set W : Finset (Fin N) := univ.filter fun v => ∃ e ∈ H ∪ H', v ∈ e with hW
    have inX : ∀ e ∈ H ∪ H', ∀ w ∈ e, w ∈ X := by
      intro e he w hw
      rcases mem_union.1 he with he | he
      · exact hH e he w hw
      · exact (mem_filter.1 (hH' he)).2 w hw
    have WX : W ⊆ X := by
      intro v hv'
      obtain ⟨e, he, m⟩ := (mem_filter.1 hv').2
      exact inX e he v m
    have Wc : W.card ≤ 2 * (H.card + H'.card) := by
      have sub : W ⊆ (H ∪ H').biUnion fun e => univ.filter fun v => v ∈ e := by
        intro v hv'
        obtain ⟨e, he, m⟩ := (mem_filter.1 hv').2
        exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, m⟩⟩
      have two : ∀ e : Sym2 (Fin N), (univ.filter fun v => v ∈ e).card ≤ 2 := by
        intro e
        induction e using Sym2.ind with
        | _ p q =>
          refine (card_le_card (t := {p, q}) fun v hv' => ?_).trans card_le_two
          have := Sym2.mem_iff.1 (mem_filter.1 hv').2
          simpa using this
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      refine (sum_le_sum fun e _ => two e).trans ?_
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_union_le _ _)
    have dep : ∀ s s' : Fin N → ℝ × ℝ, (∀ v ∈ W, s v = s' v) → Mf F θ H H' s = Mf F θ H H' s' := by
      intro s s' hs
      have r : ∀ e ∈ H ∪ H', F.R e s = F.R e s' := fun e he =>
        c.edge.dep e s s' fun v m => hs v (mem_filter.2 ⟨mem_univ _, e, he, m⟩)
      have p1 : ∏ e ∈ H, F.R e s = ∏ e ∈ H, F.R e s' :=
        prod_congr rfl fun e he => r e (mem_union_left _ he)
      have p2 : ∏ e ∈ H', (θ e : ℂ) * F.R e s = ∏ e ∈ H', (θ e : ℂ) * F.R e s' :=
        prod_congr rfl fun e he => by rw [r e (mem_union_right _ he)]
      unfold Mf
      rw [p1, p2]
    have hi' : ∀ v ∈ X, v ∉ W → 1 ≤ n v := by
      intro v vX vW
      rcases hi v vX with cc | ⟨e, he, m⟩
      · exact cc
      · exact absurd (mem_filter.2 ⟨mem_univ _, e, mem_union_left _ he, m⟩) vW
    have uW : α ^ (H.card + H'.card) * ((u ^ 3)⁻¹) ^ W.card ≤ β ^ H.card * β ^ H'.card := by
      have h1 : (1:ℝ) ≤ (u ^ 3)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ u0.le u1)
      have h2 : ((u ^ 3)⁻¹) ^ W.card ≤ ((u ^ 6)⁻¹) ^ (H.card + H'.card) := by
        refine (pow_le_pow_right₀ h1 Wc).trans (le_of_eq ?_)
        rw [pow_mul]
        congr 1
        rw [inv_pow, ← pow_mul]
      refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg α0 _)).trans (le_of_eq ?_)
      rw [← mul_pow, ← hβdef, pow_add]
    have inner : ∀ y, ‖∫ s, FF F X n δ Q (Mf F θ H H') y s ∂(Measure.pi fun _ => mu)‖
        ≤ β ^ H.card * β ^ H'.card * P
          * Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
      intro y
      refine (norm_FF_le c X n n0 δ Q W WX _ dep (Mf_le c hθ H H') hi' y i0).trans ?_
      have q := prod_Bs c i0 X n δ0 hQ δu y
      refine (mul_le_mul uW q (prod_nonneg fun _ _ => by positivity)
        (by positivity)).trans (le_of_eq ?_)
      rw [hP]; ring
    obtain ⟨ie, be⟩ := int_exp_sq_pi X
    refine (norm_integral_le_of_norm_le (ie.const_mul (β ^ H.card * β ^ H'.card * P))
      (Eventually.of_forall inner)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left be (by positivity)).trans (le_of_eq (by ring))
  refine (norm_sum_le _ _).trans ((sum_le_sum term).trans ?_)
  have su : ∑ H' ∈ E.powerset, β ^ H'.card = (1 + β) ^ E.card := by
    rw [add_comm, ← sum_pow_mul_eq_add_pow β 1 E]
    exact sum_congr rfl fun _ _ => by rw [one_pow, mul_one]
  have cardE : E.card ≤ j * X.card := by
    have sub : E ⊆ X.biUnion fun v => F.G.incidenceFinset v := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_filter.1 he
      induction e using Sym2.ind with
      | _ p q =>
        refine mem_biUnion.2 ⟨p, he2 p (Sym2.mem_mk_left _ _), ?_⟩
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨SimpleGraph.mem_edgeFinset.1 he1, Sym2.mem_mk_left _ _⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    simp only [SimpleGraph.card_incidenceFinset_eq_degree]
    refine (sum_le_sum fun v _ => c.edge.deg v).trans (le_of_eq ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
  have ex : (1 + β) ^ E.card ≤ Real.exp 1 ^ X.card := by
    have h1 : 1 + β ≤ Real.exp β := by rw [add_comm]; exact Real.add_one_le_exp β
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have cc : (E.card : ℝ) ≤ j * X.card := by exact_mod_cast cardE
    have := mul_le_mul_of_nonneg_right cc β0
    have hβ : (j:ℝ) * β ≤ 1 := c.β
    have := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg (α := ℝ) X.card)
    nlinarith
  have e1 : ∑ H' ∈ E.powerset, β ^ H.card * β ^ H'.card * (P * 4 ^ X.card)
      = β ^ H.card * (P * 4 ^ X.card) * (1 + β) ^ E.card := by
    rw [← su, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have e2 : ∏ v ∈ X, (4 * Real.exp 1 * Cs κ M K) * (n v).factorial * u ^ (3 - n v)
      = P * 4 ^ X.card * Real.exp 1 ^ X.card := by
    rw [hP, ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  rw [e1, e2]
  refine (mul_le_mul_of_nonneg_left ex (mul_nonneg (pow_nonneg β0 _) (by positivity))).trans
    (le_of_eq (by ring))

/-- The one-point cluster. -/
lemma single_le (c : Cond F κ M K u α j) (i0 : Fin N) {δ : ℝ} (δ0 : 0 < δ) (δu : 9 * δ ≤ u ^ 2)
    (Q : Fin N → Fin N → ℂ) (sym : ∀ u v, Q u v = Q v u) (hQ : Op δ Q) (x0 : Fin N) :
    ‖Tz F {x0} 0 Q 1 ∅ - 1‖ ≤ 4 * Cs κ M K * u ^ 3 := by
  have u0 := c.u0
  have C30 : 0 ≤ Cs κ M K := le_trans zero_le_one (Cs_pos c i0)
  rw [represent c δ0 δu {x0} 0 (fun _ _ => rfl) Q sym hQ 1 ∅]
  have E0 : F.G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ ({x0} : Finset (Fin N))) = ∅ := by
    refine eq_empty_of_forall_notMem fun e he' => ?_
    obtain ⟨he, cc⟩ := mem_filter.1 he'
    induction e using Sym2.ind with
    | _ p q =>
      have h1 := mem_singleton.1 (cc p (Sym2.mem_mk_left _ _))
      have h2 := mem_singleton.1 (cc q (Sym2.mem_mk_right _ _))
      rw [SimpleGraph.mem_edgeFinset] at he
      exact he.ne (h1.trans h2.symm)
  rw [E0, powerset_empty, sum_singleton]
  have M1 : Mf F 1 ∅ ∅ = fun _ => 1 := by
    funext s; simp [Mf]
  have inner : ∀ y, ∫ s, FF F {x0} 0 δ Q (Mf F 1 ∅ ∅) y s ∂(Measure.pi fun _ => mu)
      = Fs (F.ρ x0) (F.ζ x0) 0 (wr {x0} δ Q y x0) := by
    intro y
    simp only [FF, M1, mul_one, Pi.zero_apply]
    rw [integral_fintype_prod_eq_prod (fun v => hvs F v 0 (wr {x0} δ Q y v)) (μ := fun _ => mu)]
    refine prod_eq_single x0 (fun v _ hv' => ?_) (fun cc => absurd (mem_univ _) cc)
    rw [wr_out {x0} δ Q y (by simpa using hv'), F00 c]
  simp only [inner]
  set f : ℂ → ℂ := Fs (F.ρ x0) (F.ζ x0) 0 with hf
  have bd : ∀ y, ‖f (wr {x0} δ Q y x0) - 1‖
      ≤ Cs κ M K * u ^ 3 * Real.exp (∑ u ∈ {x0}, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
    intro y
    have h1 := norm_fs c x0 0 (wr {x0} δ Q y x0)
    simp only [if_true, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero] at h1
    have h2 := prod_Bs c i0 {x0} 0 δ0 hQ δu y
    simp only [prod_singleton, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero] at h2
    exact h1.trans h2
  obtain ⟨ie, be⟩ := int_exp_sq_pi ({x0} : Finset (Fin N))
  have iff : Integrable (fun y => f (wr {x0} δ Q y x0)) (πy N) := by
    have m : AEStronglyMeasurable (fun y => f (wr {x0} δ Q y x0) - 1) (πy N) :=
      (((c.good x0).toBase.differentiable 0).continuous.comp (continuous_wr {x0} δ Q x0)
        |>.sub continuous_const).aestronglyMeasurable
    have i1 := (ie.const_mul (Cs κ M K * u ^ 3)).mono' m (Eventually.of_forall bd)
    have := i1.add (integrable_const (1:ℂ))
    exact this.congr (Eventually.of_forall fun y => by simp)
  have e : (∫ y, f (wr {x0} δ Q y x0) ∂(πy N)) - 1 = ∫ y, (f (wr {x0} δ Q y x0) - 1) ∂(πy N) := by
    rw [integral_sub iff (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  refine (norm_integral_le_of_norm_le (ie.const_mul _) (Eventually.of_forall bd)).trans ?_
  rw [integral_const_mul]
  rw [card_singleton, pow_one] at be
  refine (mul_le_mul_of_nonneg_left be (by positivity)).trans (le_of_eq (by ring))

/-! ## Non-vanishing -/

/-- The smallness constant. -/
def C4 (κ M K : ℝ) : ℝ := 4 * Real.exp 1 * Cs κ M K

def Wb (κ M K : ℝ) : ℝ := 40 * (C4 κ M K + C4 κ M K ^ 2 * (Real.exp 4 + Real.exp 2))
  + 40 * C4 κ M K * Real.exp 3

structure Sm2 (Q : Fin N → Fin N → ℂ) (δ q : ℝ) : Prop where
  sym : ∀ u v, Q u v = Q v u
  op : Op δ Q
  row : ∀ u, ∑ v, ‖Q u v‖ ≤ q

lemma Zf_empty (c : Cond F κ M K u α j) (Q : Fin N → Fin N → ℂ) : Zf F Q ∅ = 1 := by
  unfold Zf Tz
  have e : ∀ s : Fin N → ℝ × ℝ, fT F ∅ 0 Q 1 ∅ s = ∏ v, F.ρ v (s v) := by
    intro s
    have E0 : F.G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ (∅ : Finset (Fin N))) = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      have cc := (mem_filter.1 he).2
      induction e using Sym2.ind with
      | _ p q => exact Finset.notMem_empty p (cc p (Sym2.mem_mk_left _ _))
    unfold fT
    rw [E0]
    simp
  simp only [e]
  rw [integral_fintype_prod_eq_prod F.ρ (μ := fun _ => mu)]
  exact prod_eq_one fun v _ => (c.good v).one

/-- The gas is small. -/
lemma small_Z (c : Cond F κ M K u α j) (i0 : Fin N) {δ q : ℝ} (δ0 : 0 < δ) (δk : δ ≤ κ)
    (δu : 9 * δ ≤ u ^ 2) {Q : Fin N → Fin N → ℂ} (hQ : Sm2 Q δ q) (q1 : 1 ≤ q)
    (hW : Wb κ M K * (q * u) ≤ 1) : Small (wz (Zf F Q)) univ := by
  have u0 := c.u0
  have u1 := c.u1
  set D := Dsys F c.good c.edge c.κ0 i0 with hD
  have C30 : 0 ≤ Cs κ M K := le_trans zero_le_one (Cs_pos c i0)
  have C31 := Cs_pos c i0
  set C := C4 κ M K with hC
  have C1 : 1 ≤ C := by
    rw [hC]; unfold C4
    have := Real.one_le_exp (zero_le_one' ℝ)
    have := mul_le_mul this C31 zero_le_one (Real.exp_pos 1).le
    linarith
  have C0 : 0 ≤ C := zero_le_one.trans C1
  have q0 : 0 ≤ q := zero_le_one.trans q1
  have P1 : 0 ≤ C ^ 2 * (Real.exp 4 + Real.exp 2) := by positivity
  have P2 : 0 ≤ C * Real.exp 3 := by positivity
  set W := Wb κ M K with hWdef
  have We : W = 40 * (C + C ^ 2 * (Real.exp 4 + Real.exp 2)) + 40 * C * Real.exp 3 := rfl
  have W40 : 40 ≤ W := by rw [We]; nlinarith
  have qu0 : 0 ≤ q * u := mul_nonneg q0 u0.le
  have qu : q * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ W by linarith) qu0
    linarith
  set β := α * (u ^ 6)⁻¹ with hβ
  have β0 : 0 ≤ β := by
    have := c.edge.α0
    positivity
  have jβ : (j:ℝ) * β ≤ 1 := c.β
  have jβ0 : 0 ≤ (j:ℝ) * β := mul_nonneg (Nat.cast_nonneg _) β0
  have uq : u ≤ q * u := le_mul_of_one_le_left u0.le q1
  have u3 : u ^ 3 ≤ q * u := (pow_le_of_le_one u0.le u1 (by norm_num)).trans uq
  set Φ : ℕ → ℝ := fun n => C * n.factorial * u ^ (3 - n) with hΦ
  have Φ0' : ∀ n, 0 ≤ Φ n := fun n => by simp only [hΦ]; positivity
  have Φ00 : Φ 0 = C * u ^ 3 := by simp [hΦ]
  have Φ11 : Φ 1 = C * u ^ 2 := by simp [hΦ]
  -- the two numerical facts
  have num : (C + C ^ 2 * (Real.exp 4 + Real.exp 2)) * (q * u) ≤ 1 / 40
      ∧ C * Real.exp 3 * (q * u) ≤ 1 / 40 := by
    have a : (40 * (C + C ^ 2 * (Real.exp 4 + Real.exp 2))) * (q * u) ≤ W * (q * u) :=
      mul_le_mul_of_nonneg_right (by rw [We]; nlinarith) qu0
    have b : (40 * C * Real.exp 3) * (q * u) ≤ W * (q * u) :=
      mul_le_mul_of_nonneg_right (by rw [We]; nlinarith) qu0
    constructor <;> linarith
  have e13 : Real.exp 1 ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
  have T : ∀ X n Q' θ H, Op δ Q' → (∀ e, 0 ≤ θ e ∧ θ e ≤ 1) → D.T X n Q' θ H = Tz F X n Q' θ H :=
    fun X n Q' θ H h1 h2 => Dsys_T F c.good c.edge c.κ0 i0 δ0.le δk X n Q' h1 θ h2 H
  have loc : Loc D := fun e y z hyz => c.edge.dep e _ _ fun v hv => by rw [hyz v hv]
  have one : ∀ e : Sym2 (Fin N), 0 ≤ (1 : Sym2 (Fin N) → ℝ) e ∧ (1 : Sym2 (Fin N) → ℝ) e ≤ 1 :=
    fun e => ⟨zero_le_one, le_rfl⟩
  have hb : Bounds D Q δ Φ u⁻¹ q β j := by
    refine { Φ0 := Φ0', a0 := inv_nonneg.2 u0.le, q0 := q0, β0 := β0, step := ?_, row := hQ.row,
             deg := ?_, base := ?_, small := ?_ }
    · intro n
      have key : u ^ (3 - (n + 1)) ≤ u⁻¹ * u ^ (3 - n) := by
        rw [inv_mul_eq_div, le_div_iff₀ u0, ← pow_succ]
        exact pow_le_pow_of_le_one u0.le u1 (by omega)
      have := mul_le_mul_of_nonneg_left key
        (show 0 ≤ C * ((n:ℝ) + 1) * n.factorial by positivity)
      simp only [hΦ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      linarith
    · intro y
      show (univ.filter fun v => F.G.Adj y v).card ≤ j
      refine le_trans (le_of_eq ?_) (c.edge.deg y)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    · intro X n Q' θ' H lam hv hi
      rw [T X n Q' θ' H hv.op hv.th]
      exact base_le c i0 δ0 δu X n hv.n0 Q' hv.sym hv.op θ' hv.th H hv.hH hi
    · have e1 : 2 * q * u⁻¹ * Φ 1 * Real.exp 3 = 2 * (C * Real.exp 3 * (q * u)) := by
        rw [Φ11]
        have := u0.ne'
        field_simp
      have e2 : 2 * (j:ℝ) * β * Φ 0 * Real.exp 1 = 2 * (((j:ℝ) * β) * (C * Real.exp 1 * u ^ 3)) := by
        rw [Φ00]; ring
      rw [e1, e2]
      have a1 : C * Real.exp 1 * u ^ 3 ≤ C * Real.exp 3 * (q * u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e13 C0) u3 (by positivity) P2
      have a2 := mul_le_mul jβ a1 (by positivity) zero_le_one
      have := num.2
      linarith
  refine small_wz D loc δ0.le δk hQ.sym hQ.op (Zf F Q)
    (fun A => T A 0 Q 1 ∅ hQ.op one) (Zf_empty c Q) hb (fun y => ?_) ?_
  · rw [T {y} 0 Q 1 ∅ hQ.op one]
    refine (single_le c i0 δ0 δu Q hQ.sym hQ.op y).trans ?_
    rw [Φ00, hC]
    unfold C4
    have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have := mul_le_mul_of_nonneg_right this (mul_nonneg C30 (pow_nonneg u0.le 3))
    linarith
  · have e1 : q * u⁻¹ * Φ 1 * Φ 0 * Real.exp 4 = (C ^ 2 * Real.exp 4) * ((q * u) * u ^ 3) := by
      rw [Φ11, Φ00]
      have := u0.ne'
      field_simp
    have e2 : (j:ℝ) * β * Φ 0 ^ 2 * Real.exp 2 = ((j:ℝ) * β) * ((C ^ 2 * Real.exp 2) * u ^ 6) := by
      rw [Φ00]; ring
    rw [e1, e2, Φ00]
    have b1 : (q * u) * u ^ 3 ≤ q * u := mul_le_of_le_one_right qu0 (pow_le_one₀ u0.le u1)
    have b2 : u ^ 6 ≤ q * u := (pow_le_of_le_one u0.le u1 (by norm_num)).trans uq
    have c1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ C ^ 2 * Real.exp 4 by positivity)
    have c2 := mul_le_mul jβ (mul_le_mul_of_nonneg_left b2 (show 0 ≤ C ^ 2 * Real.exp 2 by positivity))
      (by positivity) zero_le_one
    have c3 := mul_le_mul_of_nonneg_left u3 C0
    have := num.1
    have e : (C + C ^ 2 * (Real.exp 4 + Real.exp 2)) * (q * u)
        = C * (q * u) + C ^ 2 * Real.exp 4 * (q * u) + C ^ 2 * Real.exp 2 * (q * u) := by ring
    have : 0 ≤ C * (q * u) := mul_nonneg C0 qu0
    linarith

/-! ## Changing sites -/

structure Hyp (F : Fam2 N) (κ M K u α : ℝ) (j : ℕ) (Q : Fin N → Fin N → ℂ) (δ q : ℝ) : Prop where
  c : Cond F κ M K u α j
  δ0 : 0 < δ
  δk : δ ≤ κ
  δu : 9 * δ ≤ u ^ 2
  Q : Sm2 Q δ q
  q1 : 1 ≤ q
  W : Wb κ M K * (q * u) ≤ 1

variable {Q : Fin N → Fin N → ℂ} {δ q : ℝ}

lemma Zf_ne (h : Hyp F κ M K u α j Q δ q) (i0 : Fin N) (A : Finset (Fin N)) : Zf F Q A ≠ 0 := by
  have s := small_Z h.c i0 h.δ0 h.δk h.δu h.Q h.q1 h.W
  have := (gas_ratio _ _ s A (subset_univ _)).1
  rwa [gas_wz _ (Zf_empty h.c Q)] at this

lemma Zf_erase (h : Hyp F κ M K u α j Q δ q) (i0 : Fin N) (A : Finset (Fin N)) {x : Fin N} (hx : x ∈ A) :
    ‖Zf F Q (A.erase x)‖ ≤ 2 * ‖Zf F Q A‖ ∧ ‖Zf F Q A‖ ≤ 2 * ‖Zf F Q (A.erase x)‖ := by
  have s := small_Z h.c i0 h.δ0 h.δk h.δu h.Q h.q1 h.W
  have r := (gas_ratio _ _ s A (subset_univ _)).2 x hx
  have g : ∀ B, gas (wz (Zf F Q)) B = Zf F Q B := gas_wz _ (Zf_empty h.c Q)
  rw [g, g] at r
  refine ⟨r.2, ?_⟩
  have n0 := Zf_ne h i0 (A.erase x)
  have e : ‖Zf F Q A / Zf F Q (A.erase x)‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' (Zf F Q A / Zf F Q (A.erase x)) 1
    rw [norm_one] at this
    linarith [r.1]
  rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 n0)] at e

lemma Zf_sdiff (h : Hyp F κ M K u α j Q δ q) (i0 : Fin N) (T : Finset (Fin N)) :
    ‖Zf F Q (univ \ T)‖ ≤ 2 ^ T.card * ‖Zf F Q univ‖ ∧
      ‖Zf F Q univ‖ ≤ 2 ^ T.card * ‖Zf F Q (univ \ T)‖ := by
  induction T using Finset.induction with
  | empty => simp
  | insert x T hx ih =>
    have hxm : x ∈ univ \ T := mem_sdiff.2 ⟨mem_univ _, hx⟩
    have e := Zf_erase h i0 (univ \ T) hxm
    rw [sdiff_insert, card_insert_of_notMem hx, pow_succ]
    constructor
    · refine e.1.trans ?_
      have := mul_le_mul_of_nonneg_left ih.1 (zero_le_two)
      linarith
    · refine ih.2.trans ?_
      have := mul_le_mul_of_nonneg_left e.2 (pow_nonneg (zero_le_two) T.card)
      linarith

/-- The partition function on `A` only sees the sites of `A`. -/
lemma Zf_agree (c : Cond F κ M K u α j) (c' : ∀ v, Good ((ρ' : Fin N → ℝ × ℝ → ℂ) v) (F.ζ v) κ M K u)
    (Q : Fin N → Fin N → ℂ) (A : Finset (Fin N)) (e : ∀ v ∈ A, ρ' v = F.ρ v) :
    Zf { F with ρ := ρ' } Q A = Zf F Q A := by
  obtain ⟨G, hG⟩ : ∃ G : (Fin N → ℝ × ℝ) → ℂ, G = fun s =>
    (∏ v ∈ A, F.ζ v (s v) ^ (0:ℕ))
      * cexp ((1 / 2) * ∑ u ∈ A, ∑ v ∈ A, Q u v * F.ζ u (s u) * F.ζ v (s v))
      * ∏ e ∈ F.G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ A), (1 + ((1:ℝ) : ℂ) * F.R e s) := ⟨_, rfl⟩
  have dep : ∀ x y : Fin N → ℝ × ℝ, (∀ v, v ∈ A → x v = y v) → G x = G y := by
    intro x y hxy
    simp only [hG]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · exact prod_congr rfl fun v hv => by rw [hxy v hv]
    · refine congrArg cexp (congrArg _ (sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_))
      rw [hxy a ha, hxy b hb]
    · refine prod_congr rfl fun e he => ?_
      rw [c.edge.dep e x y fun v hv => hxy v ((mem_filter.1 he).2 v hv)]
  have f : ∀ (r : Fin N → ℝ × ℝ → ℂ) (s : Fin N → ℝ × ℝ),
      fT { F with ρ := r } A 0 Q 1 ∅ s = (∏ v, r v (s v)) * G s := by
    intro r s
    simp only [fT, hG, Pi.zero_apply, prod_empty, mul_one, Pi.one_apply]
    ring
  have f0 : ∀ s, fT F A 0 Q 1 ∅ s = (∏ v, F.ρ v (s v)) * G s := fun s => f F.ρ s
  have e1 : Zf { F with ρ := ρ' } Q A = ∫ s, (∏ v, ρ' v (s v)) * G s ∂(Measure.pi fun _ => mu) :=
    integral_congr_ae (Eventually.of_forall (f ρ'))
  have e2 : Zf F Q A = ∫ s, (∏ v, F.ρ v (s v)) * G s ∂(Measure.pi fun _ => mu) :=
    integral_congr_ae (Eventually.of_forall f0)
  have s1 := split_integral mu ρ' (fun v => v ∈ A) (0, 0) G (fun _ => 1) dep (fun _ _ _ => rfl)
  have s2 := split_integral mu F.ρ (fun v => v ∈ A) (0, 0) G (fun _ => 1) dep (fun _ _ _ => rfl)
  simp only [mul_one] at s1 s2
  rw [e1, e2, s1, s2]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) rfl
    rw [e i i.2]
  · rw [integral_fintype_prod_eq_prod (fun i : {v // ¬v ∈ A} => ρ' i) (μ := fun _ => mu),
      integral_fintype_prod_eq_prod (fun i : {v // ¬v ∈ A} => F.ρ i) (μ := fun _ => mu)]
    rw [prod_eq_one fun (i : {v // ¬v ∈ A}) _ => (c' i.1).one,
      prod_eq_one fun (i : {v // ¬v ∈ A}) _ => (c.good i.1).one]

/-- **The cost of changing the sites of `T`.** -/
lemma change (h : Hyp F κ M K u α j Q δ q) (i0 : Fin N) (ρ' : Fin N → ℝ × ℝ → ℂ)
    (c' : ∀ v, Good (ρ' v) (F.ζ v) κ M K u) (T : Finset (Fin N)) (e : ∀ v ∉ T, ρ' v = F.ρ v) :
    ‖Zf { F with ρ := ρ' } Q univ‖ ≤ 4 ^ T.card * ‖Zf F Q univ‖ := by
  have h' : Hyp { F with ρ := ρ' } κ M K u α j Q δ q :=
    { h with c := { h.c with good := c' } }
  have a := (Zf_sdiff h' i0 T).2
  have b := (Zf_sdiff h i0 T).1
  rw [Zf_agree h.c c' Q (univ \ T) fun v hv => e v (mem_sdiff.1 hv).2] at a
  refine a.trans ?_
  have := mul_le_mul_of_nonneg_left b (pow_nonneg (zero_le_two) T.card)
  refine this.trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_pow]
  norm_num

end

end BoundedDegree.Local.Core.Shift
