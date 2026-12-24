module

public import DenseHost.Blocks.Plan

@[expose] public section

/-!
# `Section5` from the steps of `Plan.lean`
-/

namespace DenseHost.Blocks

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

/-! ## Multiplicative closeness -/

/-- `x = y e^{±ε}`. -/
def Cl (ε x y : ℝ) : Prop := y * Real.exp (-ε) ≤ x ∧ x ≤ y * Real.exp ε

lemma Cl.trans {ε ε' x y z : ℝ} (h : Cl ε x y) (h' : Cl ε' y z) : Cl (ε + ε') x z := by
  constructor
  · rw [show -(ε + ε') = -ε' + -ε by ring, Real.exp_add, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h'.1 (Real.exp_pos _).le).trans h.1
  · rw [show ε + ε' = ε' + ε by ring, Real.exp_add, ← mul_assoc]
    exact h.2.trans (mul_le_mul_of_nonneg_right h'.2 (Real.exp_pos _).le)

lemma Cl.mul {ε ε' x y x' y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (h : Cl ε x y) (h' : Cl ε' x' y') :
    Cl (ε + ε') (x * x') (y * y') := by
  have e0 := Real.exp_pos (-ε)
  have e1 := Real.exp_pos (-ε')
  have hx : 0 ≤ x := le_trans (by positivity) h.1
  have hx' : 0 ≤ x' := le_trans (by positivity) h'.1
  constructor
  · rw [show -(ε + ε') = -ε + -ε' by ring, Real.exp_add]
    calc y * y' * (Real.exp (-ε) * Real.exp (-ε')) = (y * Real.exp (-ε)) * (y' * Real.exp (-ε')) := by ring
      _ ≤ x * x' := mul_le_mul h.1 h'.1 (by positivity) hx
  · rw [Real.exp_add]
    calc x * x' ≤ (y * Real.exp ε) * (y' * Real.exp ε') := mul_le_mul h.2 h'.2 hx' (by positivity)
      _ = y * y' * (Real.exp ε * Real.exp ε') := by ring

lemma Cl.pow {ε x y : ℝ} (hy : 0 ≤ y) (h : Cl ε x y) (k : ℕ) : Cl (k * ε) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simp [Cl]
  | succ k ih =>
    have := ih.mul (pow_nonneg hy k) hy h
    rw [pow_succ, pow_succ]
    convert this using 1
    push_cast; ring

lemma Cl.mono {ε ε' x y : ℝ} (hy : 0 ≤ y) (h : Cl ε x y) (he : ε ≤ ε') : Cl ε' x y :=
  ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hy).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 he) hy)⟩

lemma Cl.exp {a b ε : ℝ} (h : |a - b| ≤ ε) : Cl ε (Real.exp a) (Real.exp b) := by
  rw [abs_le] at h
  constructor
  · rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  · rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

lemma Cl.of_abs {ε x y : ℝ} (hy : 0 ≤ y) (he : 0 ≤ ε) (h2 : ε ≤ 1 / 2) (h : |x - y| ≤ ε * y) : Cl (2 * ε) x y := by
  rw [abs_le] at h
  have h1 := Real.add_one_le_exp (2 * ε)
  have h3 : Real.exp (-(2 * ε)) ≤ 1 - ε := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ h1
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h3 hy]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hy]

lemma Cl.of_div {ε x y : ℝ} (hy : 0 < y) (he : 0 ≤ ε) (h2 : ε ≤ 1 / 2) (h : |x / y - 1| ≤ ε) : Cl (2 * ε) x y := by
  refine Cl.of_abs hy.le he h2 ?_
  have : x - y = (x / y - 1) * y := by field_simp
  rw [this, abs_mul, abs_of_pos hy]
  exact mul_le_mul_of_nonneg_right h hy.le

lemma Cl.div_sub {ε x y : ℝ} (hy : 0 < y) (he : 0 ≤ ε) (h1 : ε ≤ 1) (h : Cl ε x y) : |x / y - 1| ≤ 2 * ε := by
  have h3 := Real.abs_exp_sub_one_le (x := ε) (by rwa [abs_of_nonneg he])
  have h4 := Real.abs_exp_sub_one_le (x := -ε) (by rwa [abs_neg, abs_of_nonneg he])
  rw [abs_neg, abs_of_nonneg he, abs_le] at h4
  rw [abs_of_nonneg he, abs_le] at h3
  have a1 : Real.exp (-ε) ≤ x / y := by rw [le_div_iff₀ hy]; linarith [h.1]
  have a2 : x / y ≤ Real.exp ε := by rw [div_le_iff₀ hy]; linarith [h.2]
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-! ## Elementary facts on the parameters -/

lemma Tn_ge_one {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) : 1 ≤ Tn δ n :=
  Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * n)) (by positivity)

lemma pp_pos {c₀ δ : ℝ} (hc : 0 < c₀) {n g : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin (2 * n))} (h : IsHost c₀ δ G g) :
    0 < pp n g := by
  have := (host_degree hc hn h).1
  unfold pp
  have h2 : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have h3 : (0 : ℝ) < g := by exact_mod_cast this
  positivity

lemma card_matchings_eq (n : ℕ) : ((matchings (2 * n)).card : ℝ) = ((2 * n - 1).doubleFactorial : ℝ) := by
  have h : (matchings (2 * n)).card = (2 * n - 1).doubleFactorial := by
    rw [← SmallBlocks.mOn_univ, Common.card_mOn, if_pos (by simp), card_univ, Fintype.card_fin]
  exact_mod_cast h

lemma gaussW_nonneg {N k : ℕ} (σ : Fin N → Perm (Fin k)) : 0 ≤ gaussW σ := by
  rw [← SmallBlocks.card_Om_cells]; positivity

lemma Ik_pos {N k : ℕ} (hN : Even N) : 0 < Ik N k := by
  have h : 0 < gaussW (fun _ : Fin N => (1 : Perm (Fin k))) := by
    unfold gaussW
    refine prod_pos fun i _ => prod_pos fun j _ => ?_
    have e : Even (cell (fun _ : Fin N => (1 : Perm (Fin k))) i j).card := by
      by_cases h : i = j
      · simp [cell, h, hN]
      · simp [cell, h]
    rw [if_pos e]
    exact_mod_cast Nat.doubleFactorial_pos _
  exact h.trans_le (single_le_sum (f := gaussW) (fun σ _ => gaussW_nonneg σ) (mem_univ _))

/-- The final computation for `S_k`. -/
lemma sum_arith {η ε E W X T T' Z1 : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1 / 100) (ηε : η ≤ ε / 100) (E0 : 0 < E)
    (WX : 0 ≤ W * X) (T0' : 0 ≤ T') (b1 : T' ≤ (1 + η) * (W * X)) (b2 : (1 - 2 * η) * (W * X) ≤ T')
    (h1 : E * T' * Real.exp (-(3 * η)) ≤ T) (h2 : T ≤ E * T' * Real.exp (3 * η)) (hA0 : 0 ≤ Z1)
    (hA : Z1 ≤ η * (E * (W * X))) : |T + Z1 - W * (X * E)| ≤ ε * (W * (X * E)) := by
  have e3 : W * (X * E) = E * (W * X) := by ring
  rw [e3]
  generalize W * X = Y at *
  have x1 : Real.exp (3 * η) ≤ 1 + 6 * η := by
    have := Real.abs_exp_sub_one_le (x := 3 * η) (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 * η)] at this
    linarith [(abs_le.1 this).2]
  have x2 : 1 - 3 * η ≤ Real.exp (-(3 * η)) := by linarith [Real.add_one_le_exp (-(3 * η))]
  have EY : 0 ≤ E * Y := by positivity
  have ηη : η * η ≤ η * (1 / 100) := mul_le_mul_of_nonneg_left η1 η0
  have u1 : T ≤ (1 + 9 * η) * (E * Y) := by
    calc T ≤ E * T' * Real.exp (3 * η) := h2
      _ ≤ E * ((1 + η) * Y) * (1 + 6 * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left b1 E0.le) x1 (Real.exp_pos _).le (by positivity)
      _ = (1 + 7 * η + 6 * (η * η)) * (E * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) EY
  have u2 : (1 - 5 * η) * (E * Y) ≤ T := by
    calc (1 - 5 * η) * (E * Y) ≤ (1 - 5 * η + 6 * (η * η)) * (E * Y) :=
          mul_le_mul_of_nonneg_right (by nlinarith) EY
      _ = E * ((1 - 2 * η) * Y) * (1 - 3 * η) := by ring
      _ ≤ E * T' * Real.exp (-(3 * η)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left b2 E0.le) x2 (by linarith) (by positivity)
      _ ≤ T := h1
  rw [abs_le]
  have : 10 * η * (E * Y) ≤ ε * (E * Y) := mul_le_mul_of_nonneg_right (by linarith) EY
  have : 0 ≤ η * (E * Y) := by positivity
  constructor <;> linarith

/-- **`Section5` from the steps.** -/
theorem section5_of_steps (h1 : StepOne) (h2 : StepPerm) (h3 : StepTyp) (h4 : StepSimple) (h5 : StepLam) (h6 : StepBij) :
    Section5 := by
  intro c₀ hc δ hδ hδ' ε hε
  set η : ℝ := min (ε / 100) (1 / 100) with hη
  have η0 : 0 < η := lt_min (by positivity) (by norm_num)
  have ηε : η ≤ ε / 100 := min_le_left _ _
  have η1 : η ≤ 1 / 100 := min_le_right _ _
  obtain ⟨n1, h1⟩ := h1 c₀ hc δ hδ hδ' η η0
  obtain ⟨n2, h2⟩ := h2 c₀ hc δ hδ hδ' η η0
  obtain ⟨n3, h3⟩ := h3 c₀ hc δ hδ hδ' η η0
  obtain ⟨n4, h4⟩ := h4 c₀ hc δ hδ hδ' η η0
  obtain ⟨n5, h5⟩ := h5 c₀ hc δ hδ hδ' η η0
  refine ⟨n1 + n2 + n3 + n4 + n5 + 1, 3, fun n hn g G hG k hk hkT => ?_⟩
  have hn0 : 0 < n := by omega
  have p0 := pp_pos hc hn0 hG
  have hT : (1 : ℝ) ≤ Tn δ n := Tn_ge_one hδ hn0
  have h1k := h1 n (by omega) g G hG k hk hkT
  have h11 := h1 n (by omega) g G hG 1 le_rfl (by push_cast; linarith)
  have h2 := h2 n (by omega) g G hG k hk hkT
  have h3 := h3 n (by omega) g G hG k hk hkT
  have h4 := h4 n (by omega) g G hG k hk hkT
  obtain ⟨⟨tF, lF⟩, tU, lU⟩ := h5 n (by omega) g G hG k hk hkT
  obtain ⟨b1, b2, b3, b4⟩ := h6 (2 * n) k G
  dsimp only at h1k h11 h2 h3 h4 ⊢
  have hp : (g : ℝ) / (2 * n : ℕ) = pp n g := rfl
  rw [hp]
  set p := pp n g with hpdef
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have eT : η / Tn δ n ≤ η := div_le_self η0.le hT
  have eT0 : 0 ≤ η / Tn δ n := by positivity
  refine ⟨?_, ?_, fun hk3 => ?_⟩
  · -- `C_k`
    set A : ℝ := ((2 * n * 1 - 1).doubleFactorial : ℝ) * p ^ (n * 1) * Real.exp (1 / 4 + 1 / (4 * p)) with hA
    have A0 : 0 < A := by
      have : (0 : ℝ) < ((2 * n * 1 - 1).doubleFactorial : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
      positivity
    have c1 := (Cl.of_div A0 eT0 (by linarith) h11).pow A0.le k
    have c2 := Cl.of_abs (by positivity) η0.le (by linarith) (h4 (Fin k) (fun a => a.2) tF)
    have c3 : Cl η (Real.exp (-Lam G p fun a : Pl (2 * n) k => a.2)) (Real.exp (-(k * (k - 1) / (4 * p)))) :=
      Cl.exp (by rw [neg_sub_neg, abs_sub_comm]; exact lF)
    rw [b4] at c2
    push_cast at c2
    have c4 := c2.trans (c3.mul (Real.exp_pos _).le (pow_nonneg A0.le k) c1)
    rw [← b1] at c4
    have e1 : Real.exp (-(k * (k - 1) / (4 * p))) * A ^ k = ((matchings (2 * n)).card : ℝ) ^ k * p ^ (n * k) *
        Real.exp (k / 4 + k / (2 * p) - k ^ 2 / (4 * p)) := by
      rw [hA, mul_pow, mul_pow, card_matchings_eq, mul_one, mul_one, ← pow_mul, ← Real.exp_nat_mul]
      rw [show (k : ℝ) / 4 + k / (2 * p) - k ^ 2 / (4 * p) = -(k * (k - 1) / (4 * p)) + k * (1 / 4 + 1 / (4 * p)) by
        field_simp; ring, Real.exp_add]
      ring
    rw [e1] at c4
    have hkT' : (k : ℝ) * (2 * (η / Tn δ n)) ≤ 4 * η := by
      have : (k : ℝ) * (2 * (η / Tn δ n)) ≤ 2 * Tn δ n * (2 * (η / Tn δ n)) :=
        mul_le_mul_of_nonneg_right hkT (by positivity)
      refine this.trans (le_of_eq ?_)
      have : Tn δ n ≠ 0 := by positivity
      field_simp
      ring
    have m0 : (0 : ℝ) < (matchings (2 * n)).card := by
      rw [card_matchings_eq]; exact_mod_cast Nat.doubleFactorial_pos _
    refine (Cl.div_sub (ε := 7 * η) (by positivity) (by positivity) (by linarith)
      (c4.mono (by positivity) (by linarith))).trans (by linarith)
  · -- `N_k`
    set A : ℝ := ((2 * n * k - 1).doubleFactorial : ℝ) * p ^ (n * k) * Real.exp (1 / 4 + 1 / (4 * p)) with hA
    have D0 : (0 : ℝ) < ((2 * n * k - 1).doubleFactorial : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
    have A0 : 0 < A := by positivity
    have c1 := Cl.of_div A0 eT0 (by linarith) h1k
    have c2 := Cl.of_abs (by positivity) η0.le (by linarith) (h4 Unit (fun _ => ()) tU)
    have c3 : Cl η (Real.exp (-Lam G p fun _ : Pl (2 * n) k => ())) (Real.exp (-(((k : ℝ) - 1) ^ 2 / (4 * p)))) :=
      Cl.exp (by rw [neg_sub_neg, abs_sub_comm]; exact lU)
    have c4 := c2.trans (c3.mul (Real.exp_pos _).le A0.le c1)
    rw [← b2] at c4
    have F0 : (0 : ℝ) < (k.factorial : ℝ) ^ (2 * n) := by positivity
    have e2 : ((factors G k).card : ℝ) / (((2 * n * k - 1).doubleFactorial : ℝ) / (k.factorial : ℝ) ^ (2 * n) *
        p ^ (n * k) * Real.exp (1 / 4 + 1 / (4 * p) - (k - 1) ^ 2 / (4 * p))) =
        (((factors G k).card * k.factorial ^ (2 * n) : ℕ) : ℝ) / (Real.exp (-(((k : ℝ) - 1) ^ 2 / (4 * p))) * A) := by
      rw [hA, sub_eq_add_neg (1 / 4 + 1 / (4 * p)) ((k - 1 : ℝ) ^ 2 / (4 * p)), Real.exp_add (1 / 4 + 1 / (4 * p))]
      push_cast
      field_simp
    rw [e2]
    refine (Cl.div_sub (ε := 7 * η) (by positivity) (by positivity) (by linarith)
      (c4.mono (by positivity) (by linarith))).trans (by linarith)
  · -- `S_k`
    have h2 := h2 hk3
    have h3 := h3 hk3
    have I0 : 0 < Ik (2 * n) k := Ik_pos (by simp)
    set W : ℝ := Ik (2 * n) k * p ^ (n * k) with hW
    have W0 : 0 < W := by positivity
    set X : ℝ := Real.exp (k / (2 * p)) with hX
    have X1 : 1 ≤ X := Real.one_le_exp (by positivity)
    set E : ℝ := Real.exp (-((k : ℝ) ^ 2 / (4 * p))) with hE
    have E0 : 0 < E := Real.exp_pos _
    have E1 : E ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ (k : ℝ) ^ 2 / (4 * p) := by positivity
                                                 linarith)
    set Ty : Finset (Fin (2 * n) → Perm (Fin k)) := univ.filter fun σ => TypState δ n g G η σ with hTy
    set At : Finset (Fin (2 * n) → Perm (Fin k)) := univ.filter fun σ => ¬ TypState δ n g G η σ with hAt
    set P : (Fin (2 * n) → Perm (Fin k)) → ℝ := fun σ => ((pms G (labP σ)).card : ℝ) with hP
    set s : (Fin (2 * n) → Perm (Fin k)) → ℝ := fun σ => (((pms G (labP σ)).filter Simple).card : ℝ) with hs
    have sP : ∀ σ, s σ ≤ P σ := fun σ => by simp only [hs, hP]; exact_mod_cast card_filter_le _ _
    have s0 : ∀ σ, 0 ≤ s σ := fun σ => Nat.cast_nonneg _
    have hS : ((∑ F ∈ factors G k, (Col k F : ℝ) ^ 2)) = ∑ σ ∈ Ty, s σ + ∑ σ ∈ At, s σ := by
      rw [hTy, hAt, sum_filter_add_sum_filter_not]
      have := congrArg (Nat.cast : ℕ → ℝ) b3
      push_cast at this
      simpa only [hs] using this
    have hQ : ∑ σ, P σ = ∑ σ ∈ Ty, P σ + ∑ σ ∈ At, P σ := by
      rw [hTy, hAt, sum_filter_add_sum_filter_not]
    have hA1 : ∑ σ ∈ At, s σ ≤ η * E * W := (sum_le_sum fun σ _ => sP σ).trans h3
    have hA2 : ∑ σ ∈ At, P σ ≤ η * E * W := h3
    have hA0 : 0 ≤ ∑ σ ∈ At, s σ := sum_nonneg fun σ _ => s0 σ
    have hA0' : 0 ≤ ∑ σ ∈ At, P σ := sum_nonneg fun σ _ => Nat.cast_nonneg _
    have hT : Cl (3 * η) (∑ σ ∈ Ty, s σ) (E * ∑ σ ∈ Ty, P σ) := by
      have hc1 : ∀ σ ∈ Ty, Cl (3 * η) (s σ) (E * P σ) := fun σ hσ => by
        obtain ⟨t1, t2⟩ := (mem_filter.1 hσ).2
        have c2 := Cl.of_abs (by positivity) η0.le (by linarith) (h4 _ (labP σ) t1)
        have c3 : Cl η (Real.exp (-Lam G p (labP σ))) E := Cl.exp (by rw [neg_sub_neg, abs_sub_comm]; exact t2)
        have c4 : Cl 0 (P σ) (P σ) := by constructor <;> simp
        exact (c2.trans (c3.mul E0.le (Nat.cast_nonneg _) c4)).mono (by positivity) (by linarith)
      constructor
      · rw [mul_sum, sum_mul]; exact sum_le_sum fun σ hσ => (hc1 σ hσ).1
      · rw [mul_sum, sum_mul]; exact sum_le_sum fun σ hσ => (hc1 σ hσ).2
    have hY : |(∑ σ, P σ) / (W * X) - 1| ≤ η := h2
    have WX : 0 < W * X := by positivity
    have hY' : |∑ σ, P σ - W * X| ≤ η * (W * X) := by
      have : ∑ σ, P σ - W * X = ((∑ σ, P σ) / (W * X) - 1) * (W * X) := by field_simp
      rw [this, abs_mul, abs_of_pos WX]
      exact mul_le_mul_of_nonneg_right hY WX.le
    rw [abs_le] at hY'
    have eX : Real.exp (k / (2 * p) - k ^ 2 / (4 * p)) = X * E := by rw [sub_eq_add_neg, Real.exp_add]
    rw [eX, hS, div_sub_one (by positivity), abs_div, abs_of_pos (show 0 < W * (X * E) by positivity),
      div_le_iff₀ (by positivity)]
    have WY : W ≤ W * X := le_mul_of_one_le_right W0.le X1
    have a3 : η * E * W ≤ η * (E * (W * X)) := by
      have := mul_le_mul_of_nonneg_left WY (by positivity : 0 ≤ η * E)
      linarith [this, mul_assoc η E (W * X)]
    have a4 : η * E * W ≤ η * (W * X) := by
      have : E * W ≤ 1 * (W * X) := mul_le_mul E1 WY W0.le zero_le_one
      have := mul_le_mul_of_nonneg_left this η0.le
      linarith [mul_assoc η E W]
    have b1 : ∑ σ ∈ Ty, P σ ≤ (1 + η) * (W * X) := by linarith [hY'.2]
    have b2 : (1 - 2 * η) * (W * X) ≤ ∑ σ ∈ Ty, P σ := by linarith [hY'.1]
    exact sum_arith η0.le η1 ηε E0 WX.le (sum_nonneg fun σ _ => Nat.cast_nonneg _) b1 b2 hT.1 hT.2 hA0 (hA1.trans a3)

end

end DenseHost.Blocks
