module

public import RuskeySavage.Statements.Tools
public import RuskeySavage.Tools.ConditionalLocalLemma

@[expose] public section

/-!
# Concentration, simultaneous tests, averages after dispersion

* `prob_le_two_exp`: bounded differences, with any upper bound `V > 0` for `∑ c_i²`;
* `toolTests`: the lemma on admissible tests; `testFamily_sum`: its last assertion (union of two admissible families);
* `toolMean`: the lemma on averages, and `mean_explicit` for a given `n`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

/-! ## Concentration -/

/-- **The bounded-differences inequality**, with an upper bound `V > 0` for `∑ c_i²`. -/
theorem prob_le_two_exp (P : FinProd) {f : P.Outcome → ℝ} {c : P.ι → ℝ} (h : P.BoundedDiff f c)
    {V t : ℝ} (hV : 0 < V) (hc : ∑ i, c i ^ 2 ≤ V) (ht : 0 < t) :
    P.prob (fun ω => t ≤ |f ω - P.expect f|) ≤ 2 * Real.exp (-(2 * t ^ 2 / V)) := by
  set r := 4 * t / V with hr
  have hr0 : 0 ≤ r := by positivity
  have hd : P.DependsOn f ↑(univ : Finset P.ι) :=
    fun ω η he => congrArg f (funext fun i => he i (mem_univ i))
  have hb := (P.two_tails f t r hr0).trans
    (add_le_add (P.mgf_bound h hd r) (P.mgf_bound h hd (-r)))
  rw [neg_sq, ← two_mul] at hb
  have h1 : (∑ i, c i ^ 2) * r ^ 2 / 8 ≤ -(2 * t ^ 2 / V) + r * t := by
    calc (∑ i, c i ^ 2) * r ^ 2 / 8 ≤ V * r ^ 2 / 8 := by gcongr
      _ = -(2 * t ^ 2 / V) + r * t := by rw [hr]; field_simp; ring
  have h2 : P.prob (fun ω => t ≤ |f ω - P.expect f|) * Real.exp (r * t) ≤
      2 * Real.exp (-(2 * t ^ 2 / V)) * Real.exp (r * t) := by
    rw [mul_assoc, ← Real.exp_add]
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) two_pos.le)
  exact le_of_mul_le_mul_right h2 (Real.exp_pos _)

lemma expect_sum (P : FinProd) {α : Type*} (s : Finset α) (f : α → P.Outcome → ℝ) :
    P.expect (fun ω => ∑ v ∈ s, f v ω) = ∑ v ∈ s, P.expect (f v) := by
  unfold FinProd.expect
  simp only [mul_sum]
  exact sum_comm

lemma expect_smul (P : FinProd) (c : ℝ) (f : P.Outcome → ℝ) :
    P.expect (fun ω => c * f ω) = c * P.expect f := by
  unfold FinProd.expect
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => by ring

lemma abs_expect_le (P : FinProd) {f : P.Outcome → ℝ} {m : ℝ} (h : ∀ ω, |f ω| ≤ m) :
    |P.expect f| ≤ m := by
  unfold FinProd.expect
  calc |∑ ω, P.weight ω * f ω| ≤ ∑ ω, |P.weight ω * f ω| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, P.weight ω * m := sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (P.weight_nonneg ω)]
        exact mul_le_mul_of_nonneg_left (h ω) (P.weight_nonneg ω)
    _ = m := by rw [← sum_mul, P.sum_weight, one_mul]

open Classical in
/-- **The lemma on averages**, for a given `n ≥ 8`. The mean of `ξ_v` vanishes except for at most `n^C`
indices. -/
theorem mean_explicit {n : ℕ} (hn : 8 ≤ n) {C p : ℝ} (hC : 0 < C) (hp : 0 < p) (P : FinProd)
    {α : Type*} [Fintype α] (ξ : α → P.Outcome → ℝ) (I : α → Finset P.ι) (K : α → ℝ)
    (hξ : ∀ v ω, |ξ v ω| ≤ (n : ℝ) ^ C) (hdep : ∀ v, P.DependsOn (ξ v) (I v))
    (hI : ∀ v, ((I v).card : ℝ) ≤ (n : ℝ) ^ C)
    (hmult : ∀ i, ((univ.filter fun v => i ∈ I v).card : ℝ) ≤ (n : ℝ) ^ C)
    (hmean : ((univ.filter fun v => P.expect (ξ v) ≠ 0).card : ℝ) ≤ (n : ℝ) ^ C)
    (hK1 : ∑ v, |K v| ≤ (n : ℝ) ^ C) (hK : ∀ v, |K v| ≤ (n : ℝ) ^ (-(5 * C) - 2 * p - 5)) :
    P.prob (fun ω => (n : ℝ) ^ (-p) < |∑ v, K v * ξ v ω|) ≤ 2 * Real.exp (-(n : ℝ) ^ 2) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  set M₀ : ℝ := (n : ℝ) ^ C with hM₀
  set κ : ℝ := (n : ℝ) ^ (-(5 * C) - 2 * p - 5) with hκ
  have hM0 : 0 < M₀ := Real.rpow_pos_of_pos hn0 _
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hn0 _
  set F : P.Outcome → ℝ := fun ω => ∑ v, K v * ξ v ω with hF
  -- the mean
  have hEF : |P.expect F| ≤ (n : ℝ) ^ (-p) / 2 := by
    have h1 : P.expect F = ∑ v, K v * P.expect (ξ v) := by
      rw [hF, expect_sum]; exact sum_congr rfl fun v _ => expect_smul P _ _
    have h2 : |P.expect F| ≤ κ * M₀ * M₀ := by
      rw [h1]
      calc |∑ v, K v * P.expect (ξ v)| ≤ ∑ v, |K v * P.expect (ξ v)| := abs_sum_le_sum_abs _ _
        _ = ∑ v ∈ univ.filter (fun v => P.expect (ξ v) ≠ 0), |K v * P.expect (ξ v)| := by
            rw [sum_filter]
            refine sum_congr rfl fun v _ => ?_
            split_ifs with hv
            · rfl
            · rw [not_not.1 hv, mul_zero, abs_zero]
        _ ≤ ∑ _v ∈ univ.filter (fun v => P.expect (ξ v) ≠ 0), κ * M₀ := sum_le_sum fun v _ => by
            rw [abs_mul]
            exact mul_le_mul (hK v) (abs_expect_le P (hξ v)) (abs_nonneg _) hκ0.le
        _ = (univ.filter fun v => P.expect (ξ v) ≠ 0).card * (κ * M₀) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ M₀ * (κ * M₀) := mul_le_mul_of_nonneg_right hmean (by positivity)
        _ = κ * M₀ * M₀ := by ring
    refine h2.trans ?_
    have h3 : κ * M₀ * M₀ = (n : ℝ) ^ (-(3 * C) - 2 * p - 5) := by
      rw [hκ, hM₀, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
    have h4 : (n : ℝ) ^ (-(3 * C) - 2 * p - 5) ≤ (n : ℝ) ^ (-p - 1) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h5 : (n : ℝ) ^ (-p - 1) = (n : ℝ) ^ (-p) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1
    have h6 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]; exact one_div_le_one_div_of_le two_pos (by linarith)
    rw [h3]
    refine h4.trans ?_
    rw [h5, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  -- bounded differences
  set c : P.ι → ℝ := fun i => ∑ v, (if i ∈ I v then |K v| * (2 * M₀) else 0) with hc
  have hbd : P.BoundedDiff F c := by
    intro i ω η he
    simp only [hF]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    split_ifs with hiv
    · rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := abs_sub (ξ v ω) (ξ v η)
      linarith [hξ v ω, hξ v η]
    · rw [hdep v ω η fun k hk => he k fun hki => hiv (hki ▸ hk), sub_self, abs_zero]
  have hc0 : ∀ i, 0 ≤ c i := fun i => sum_nonneg fun v _ => by split_ifs <;> positivity
  have hcsum : ∑ i, c i ≤ 2 * M₀ * M₀ * M₀ := by
    simp only [hc]
    rw [sum_comm]
    calc ∑ v, ∑ i, (if i ∈ I v then |K v| * (2 * M₀) else 0)
        = ∑ v, (I v).card * (|K v| * (2 * M₀)) := sum_congr rfl fun v _ => by
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ v, M₀ * (|K v| * (2 * M₀)) := sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_right (hI v) (by positivity)
      _ = 2 * M₀ * M₀ * ∑ v, |K v| := by rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
      _ ≤ 2 * M₀ * M₀ * M₀ := mul_le_mul_of_nonneg_left hK1 (by positivity)
  have hcmax : ∀ i, c i ≤ 2 * M₀ * M₀ * κ := fun i => by
    simp only [hc]
    rw [← sum_filter]
    calc ∑ v ∈ univ.filter (fun v => i ∈ I v), |K v| * (2 * M₀)
        ≤ ∑ _v ∈ univ.filter (fun v => i ∈ I v), κ * (2 * M₀) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hK v) (by positivity)
      _ = (univ.filter fun v => i ∈ I v).card * (κ * (2 * M₀)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M₀ * (κ * (2 * M₀)) := mul_le_mul_of_nonneg_right (hmult i) (by positivity)
      _ = 2 * M₀ * M₀ * κ := by ring
  set V : ℝ := 4 * (n : ℝ) ^ (-(2 * p) - 5) with hV
  have hV0 : 0 < V := by positivity
  have hcV : ∑ i, c i ^ 2 ≤ V := by
    calc ∑ i, c i ^ 2 ≤ ∑ i, 2 * M₀ * M₀ * κ * c i := sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hcmax i) (hc0 i)
      _ = 2 * M₀ * M₀ * κ * ∑ i, c i := by rw [mul_sum]
      _ ≤ 2 * M₀ * M₀ * κ * (2 * M₀ * M₀ * M₀) :=
          mul_le_mul_of_nonneg_left hcsum (by positivity)
      _ = 4 * (M₀ * M₀ * M₀ * M₀ * M₀ * κ) := by ring
      _ = V := by
          rw [hV, hM₀, hκ, ← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0,
            ← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 2; ring
  have ht : 0 < (n : ℝ) ^ (-p) / 2 := by positivity
  refine (P.prob_mono fun ω hω => ?_).trans ((prob_le_two_exp P hbd hV0 hcV ht).trans ?_)
  · have h1 : |F ω| ≤ |F ω - P.expect F| + |P.expect F| := by
      have := abs_add_le (F ω - P.expect F) (P.expect F)
      rwa [sub_add_cancel] at this
    have h2 : (n : ℝ) ^ (-p) < |F ω| := hω
    linarith
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) two_pos.le
    have h1 : 2 * ((n : ℝ) ^ (-p) / 2) ^ 2 / V = (n : ℝ) ^ (5 : ℕ) / 8 := by
      have h2 : ((n : ℝ) ^ (-p)) ^ 2 = (n : ℝ) ^ (5 : ℕ) * (n : ℝ) ^ (-(2 * p) - 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n : ℝ) 5,
          ← Real.rpow_add hn0]
        congr 1; push_cast; ring
      have h3 : (n : ℝ) ^ (-(2 * p) - 5) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      rw [hV, div_pow, h2]; field_simp; ring
    rw [h1, le_div_iff₀ (by norm_num)]
    have h4 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    calc (n : ℝ) ^ 2 * 8 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (n : ℝ) ^ 5 := by ring

/-! ## Simultaneous tests -/

/-- Bernoulli: `(1 - x)^k ≥ 1/2` if `k x ≤ 1/2`. -/
lemma half_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) {k : ℕ} (h : k * x ≤ 1 / 2) :
    1 / 2 ≤ (1 - x) ^ k := by
  have := one_add_mul_le_pow (show -2 ≤ -x by linarith) k
  rw [← sub_eq_add_neg] at this
  linarith

/-- The lemma on admissible tests once the numerical conditions hold: `q = exp(-(log n)²)`, `D = n^C`. -/
theorem tests_core (P : FinProd) {τ : Type} [Fintype τ] (bad : τ → P.Outcome → Prop)
    (I : τ → Finset P.ι) (loc : τ → Prop) (Mt : τ → ℝ) {q D δ : ℝ} (hq : 0 < q) (hD : 1 ≤ D)
    (hsmall : 8 * D ^ 3 * q ≤ 1) (hdep : ∀ t, P.DependsOn (bad t) (I t))
    (hloc : ∀ t, loc t → ((I t).card : ℝ) ≤ D ∧ P.prob (bad t) ≤ q)
    (hmult : ∀ i, (Nat.card {t // loc t ∧ i ∈ I t} : ℝ) ≤ D)
    (hglob : ∀ t, ¬ loc t → 0 ≤ Mt t ∧ ((I t).card : ℝ) ≤ Mt t * D ∧
      P.prob (bad t) ≤ Real.exp (-(Mt t / D)))
    (hδ : ∀ t, ¬ loc t → Real.exp (-(Mt t / D) / 2) ≤ δ)
    (hcount : (Nat.card {t // ¬ loc t} : ℝ) * δ < 1) : ∃ ω, ∀ t, ¬ bad t ω := by
  classical
  let T := {t // loc t}
  let A : T → P.Outcome → Prop := fun t => bad t.1
  let dep : T → Finset P.ι := fun t => I t.1
  have hD0 : 0 < D := by linarith
  have hDq : D * D * q ≤ 1 / 8 := by nlinarith [mul_pos (mul_pos hD0 hD0) hq]
  have hq8 : q ≤ 1 / 8 := by nlinarith [mul_pos hD0 hq, mul_pos (mul_pos hD0 hD0) hq]
  -- a set of variables of size `s` meets at most `s D` local tests
  have hmeet : ∀ S : Finset P.ι,
      ((univ.filter fun e : T => ¬ Disjoint S (dep e)).card : ℝ) ≤ S.card * D := by
    intro S
    have h1 : (univ.filter fun e : T => ¬ Disjoint S (dep e)) ⊆
        S.biUnion fun i => univ.filter fun e : T => i ∈ dep e := by
      intro e he
      obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.1 (mem_filter.1 he).2
      exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, hi'⟩⟩
    have h2 : ∀ i, ((univ.filter fun e : T => i ∈ dep e).card : ℝ) ≤ D := fun i => by
      refine le_trans (le_of_eq ?_) (hmult i)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      refine card_bij (fun e _ => e.1) (fun e he => ?_) (fun e _ e' _ h => Subtype.ext h)
        fun t ht => ?_
      · exact mem_filter.2 ⟨mem_univ _, e.2, (mem_filter.1 he).2⟩
      · obtain ⟨h3, h4⟩ := (mem_filter.1 ht).2
        exact ⟨⟨t, h3⟩, mem_filter.2 ⟨mem_univ _, h4⟩, rfl⟩
    calc ((univ.filter fun e : T => ¬ Disjoint S (dep e)).card : ℝ)
        ≤ ∑ i ∈ S, ((univ.filter fun e : T => i ∈ dep e).card : ℝ) := by
          exact_mod_cast (card_le_card h1).trans card_biUnion_le
      _ ≤ ∑ _i ∈ S, D := sum_le_sum fun i _ => h2 i
      _ = S.card * D := by rw [sum_const, nsmul_eq_mul]
  have hx : ∀ e : T, (fun _ : T => 2 * q) e ∈ Set.Ico (0 : ℝ) 1 := fun _ =>
    ⟨by positivity, by linarith⟩
  have hp : ∀ e : T, P.prob (A e) ≤ 2 * q * ∏ f ∈ LocalLemma.neighbors P dep e, (1 - 2 * q) := by
    intro e
    rw [prod_const]
    have h1 : ((LocalLemma.neighbors P dep e).card : ℝ) ≤ D * D := by
      have h2 : LocalLemma.neighbors P dep e ⊆ univ.filter fun f : T => ¬ Disjoint (dep e) (dep f) :=
        fun f hf => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hf).2.2⟩
      have h3 : ((LocalLemma.neighbors P dep e).card : ℝ) ≤
          (univ.filter fun f : T => ¬ Disjoint (dep e) (dep f)).card := by
        exact_mod_cast card_le_card h2
      exact (h3.trans (hmeet _)).trans
        (mul_le_mul_of_nonneg_right (hloc e.1 e.2).1 hD0.le)
    have h4 := half_le_one_sub_pow (x := 2 * q) (by linarith)
      (k := (LocalLemma.neighbors P dep e).card) (by nlinarith)
    have h5 := (hloc e.1 e.2).2
    calc P.prob (A e) ≤ q := h5
      _ = 2 * q * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hG := localLemma_pos P A dep (fun e => hdep e.1) (fun _ => 2 * q) hx hp
  set G := P.prob fun ω => ∀ e, ¬ A e ω with hGdef
  -- each global test has small conditional probability
  have hcond : ∀ t, ¬ loc t → P.prob (fun ω => bad t ω ∧ ∀ e, ¬ A e ω) ≤ δ * G := by
    intro t ht
    obtain ⟨hM0, hMI, hMp⟩ := hglob t ht
    refine (localLemma_cond P A dep (fun e => hdep e.1) (fun _ => 2 * q) hx hp (bad t) (I t)
      (hdep t)).trans (mul_le_mul_of_nonneg_right ?_ hG.le)
    rw [prod_const]
    set k := (univ.filter fun e : T => ¬ Disjoint (I t) (dep e)).card with hk
    have hkM : (k : ℝ) ≤ Mt t * D * D :=
      (hmeet (I t)).trans (mul_le_mul_of_nonneg_right hMI hD0.le)
    have h1 : (1 - 2 * q)⁻¹ ≤ Real.exp (4 * q) := by
      rw [inv_le_comm₀ (by linarith) (Real.exp_pos _), ← Real.exp_neg]
      -- `exp(-4q) ≤ 1 - 2q` for `0 ≤ q ≤ 1/8`
      have h2 := Real.add_one_le_exp (4 * q)
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity) h2).trans ?_
      rw [inv_le_comm₀ (by positivity) (by linarith), ← one_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : ((1 - 2 * q)⁻¹) ^ k ≤ Real.exp (Mt t / D / 2) := by
      refine (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 k).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      calc (k : ℝ) * (4 * q) ≤ Mt t * D * D * (4 * q) :=
            mul_le_mul_of_nonneg_right hkM (by positivity)
        _ = Mt t / D / 2 * (8 * D ^ 3 * q) := by field_simp; ring
        _ ≤ Mt t / D / 2 * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = _ := mul_one _
    calc P.prob (bad t) * ((1 - 2 * q)⁻¹) ^ k
        ≤ Real.exp (-(Mt t / D)) * Real.exp (Mt t / D / 2) :=
          mul_le_mul hMp h3 (pow_nonneg (inv_nonneg.2 (by linarith)) _) (Real.exp_pos _).le
      _ = Real.exp (-(Mt t / D) / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ δ := hδ t ht
  -- union bound over the global tests
  by_contra hcon
  push Not at hcon
  have hcover : G ≤ ∑ t ∈ univ.filter (fun t => ¬ loc t),
      P.prob (fun ω => bad t ω ∧ ∀ e, ¬ A e ω) := by
    rw [hGdef]
    simp only [P.prob_eq]
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    have h0 : ∀ t ∈ univ.filter (fun t => ¬ loc t),
        0 ≤ if (bad t ω ∧ ∀ e, ¬ A e ω) then P.weight ω else 0 := fun t _ => by
      split_ifs <;> [exact P.weight_nonneg ω; exact le_rfl]
    split_ifs with hω
    · obtain ⟨t, ht⟩ := hcon ω
      have htl : ¬ loc t := fun h => hω ⟨t, h⟩ ht
      refine le_trans ?_ (single_le_sum h0 (mem_filter.2 ⟨mem_univ t, htl⟩))
      rw [if_pos ⟨ht, hω⟩]
    · exact sum_nonneg h0
  have h1 : G ≤ (Nat.card {t // ¬ loc t} : ℝ) * δ * G := by
    refine (hcover.trans (sum_le_sum fun t ht => hcond t (mem_filter.1 ht).2)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype, mul_assoc]
  nlinarith

/-- `8 n^{3C} exp(-(log n)²) ≤ 1` as soon as `log n ≥ 3C + 3`. -/
lemma tests_numeric {C x : ℝ} (hC : 0 ≤ C) (hx : 0 < x) (hL : 3 * C + 3 ≤ Real.log x) :
    8 * (x ^ C) ^ 3 * Real.exp (-(Real.log x) ^ 2) ≤ 1 := by
  set L := Real.log x with hLdef
  have h1 : (x ^ C) ^ 3 = Real.exp (3 * C * L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.rpow_def_of_pos hx]
    congr 1; push_cast; ring
  have h2 : 3 * C * L + -L ^ 2 ≤ -9 := by nlinarith
  have h3 : (8 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
  rw [h1, mul_assoc, ← Real.exp_add]
  calc 8 * Real.exp (3 * C * L + -L ^ 2) ≤ Real.exp 9 * Real.exp (-9) :=
        mul_le_mul h3 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; norm_num

open Classical in
/-- **The lemma on admissible tests**, last assertion: the union of two admissible families of exponent `C` on the same
variables is admissible of exponent `C + 1`, for `n ≥ 2`. -/
theorem testFamily_sum {C : ℝ} {n : ℕ} (hn : 2 ≤ n) {P : FinProd} {τ₁ τ₂ : Type} [Fintype τ₁]
    [Fintype τ₂] {bad₁ : τ₁ → P.Outcome → Prop} {bad₂ : τ₂ → P.Outcome → Prop}
    (h₁ : TestFamily C n P bad₁) (h₂ : TestFamily C n P bad₂) :
    TestFamily (C + 1) n P (Sum.elim bad₁ bad₂) := by
  obtain ⟨I₁, loc₁, M₁, a1, b1, c1, d1, e1⟩ := h₁.exists_data
  obtain ⟨I₂, loc₂, M₂, a2, b2, c2, d2, e2⟩ := h₂.exists_data
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hle : (n : ℝ) ^ C ≤ (n : ℝ) ^ (C + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hle' : (n : ℝ) ^ (-(C + 1)) ≤ (n : ℝ) ^ (-C) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hdouble : (n : ℝ) ^ C + (n : ℝ) ^ C ≤ (n : ℝ) ^ (C + 1) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
    have : 0 < (n : ℝ) ^ C := Real.rpow_pos_of_pos hn0 _
    nlinarith
  have hsum : ∀ (p : τ₁ ⊕ τ₂ → Prop), ((univ.filter p).card : ℝ) =
      (univ.filter fun t => p (Sum.inl t)).card + (univ.filter fun t => p (Sum.inr t)).card := by
    intro p
    rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
    push_cast; rfl
  have hglob : ∀ {M c q : ℝ}, (2 : ℝ) ^ (freeExp * (n : ℝ)) * (n : ℝ) ^ (-C) ≤ M ∧ c ≤ M * (n : ℝ) ^ C ∧
      q ≤ Real.exp (-M * (n : ℝ) ^ (-C)) →
      (2 : ℝ) ^ (freeExp * (n : ℝ)) * (n : ℝ) ^ (-(C + 1)) ≤ M ∧ c ≤ M * (n : ℝ) ^ (C + 1) ∧
        q ≤ Real.exp (-M * (n : ℝ) ^ (-(C + 1))) := by
    intro M c q ⟨h1, h2, h3⟩
    have hM : 0 ≤ M := le_trans (by positivity) h1
    refine ⟨(mul_le_mul_of_nonneg_left hle' (by positivity)).trans h1,
      h2.trans (mul_le_mul_of_nonneg_left hle hM), h3.trans (Real.exp_le_exp.2 ?_)⟩
    have := mul_le_mul_of_nonneg_left hle' hM
    linarith
  refine ⟨Sum.elim I₁ I₂, Sum.elim loc₁ loc₂, Sum.elim M₁ M₂, ?_, ?_, fun i => ?_, ?_, ?_⟩
  · rintro (t | t) <;> [exact a1 t; exact a2 t]
  · rintro (t | t) ht
    · exact ⟨(b1 t ht).1.trans hle, (b1 t ht).2⟩
    · exact ⟨(b2 t ht).1.trans hle, (b2 t ht).2⟩
  · refine le_trans (le_of_eq ?_) ((add_le_add (c1 i) (c2 i)).trans hdouble)
    convert hsum fun t => Sum.elim loc₁ loc₂ t ∧ i ∈ Sum.elim I₁ I₂ t using 6 <;> exact Iff.rfl
  · refine le_trans (le_of_eq ?_) ((add_le_add d1 d2).trans hdouble)
    convert hsum fun t => ¬ Sum.elim loc₁ loc₂ t using 6 <;> exact Iff.rfl
  · rintro (t | t) ht <;> [exact hglob (e1 t ht); exact hglob (e2 t ht)]

end Combined.Proofs

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology Proofs

/-- **The lemma on averages** as stated in `RuskeySavage/Statements/Tools`; `n ≥ 8` suffices. -/
theorem toolMean : ToolMean := by
  intro C p hC hp
  refine ⟨8, fun n hn Pr α _ _ ξ I K h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  classical
  refine mean_explicit hn hC hp Pr ξ I K h1 h2 h3 (fun i => by convert h4 i) ?_ h6 h7
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h5
  convert h5

/-- **The lemma on admissible tests** as stated in `RuskeySavage/Statements/Tools`. -/
theorem toolTests : ToolTests := by
  intro C hC
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : 0 < Real.log 2 * freeExp := log_free_pos
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * C) (Real.log 2 * freeExp) hb).comp hcast
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hcast.eventually_ge_atTop (Real.exp (3 * C + 3)))).and (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn Pr τ _ bad hfam => ?_⟩
  obtain ⟨⟨h2, h3⟩, hn1⟩ := hn₀ n hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨I, loc, Mt, a, b, c, d, e⟩ := hfam.exists_data
  classical
  set D : ℝ := (n : ℝ) ^ C with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hn0 _
  have hD1 : 1 ≤ D := Real.one_le_rpow hn1' (by linarith)
  have hDinv : (n : ℝ) ^ (-C) = D⁻¹ := Real.rpow_neg hn0.le C
  set X : ℝ := (2 : ℝ) ^ (freeExp * (n : ℝ)) with hX
  have hX0 : 0 < X := by positivity
  have hXexp : X = Real.exp (Real.log 2 * freeExp * n) := by
    rw [hX, Real.rpow_def_of_pos two_pos]; congr 1; ring
  -- `2 D³ < X`
  have hXD : 2 * D ^ 3 < X := by
    have e1 : (n : ℝ) ^ (3 * C) = D ^ 3 := by
      rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    have h4 : D ^ 3 * Real.exp (-(Real.log 2 * freeExp * n)) < 1 / 2 := by
      have := h2
      simp only [Function.comp_apply, e1, neg_mul] at this
      exact this
    rw [Real.exp_neg, ← hXexp, ← div_eq_mul_inv, div_lt_iff₀ hX0] at h4
    linarith
  refine tests_core Pr bad I loc Mt (q := Real.exp (-(Real.log n) ^ 2)) (D := D)
    (δ := Real.exp (-(X / D / D) / 2)) (Real.exp_pos _) hD1
    (tests_numeric (by linarith) hn0 ((Real.le_log_iff_exp_le hn0).2 h3)) a b (fun i => ?_)
    (fun t ht => ?_) (fun t ht => ?_) ?_
  · refine le_trans (le_of_eq ?_) (c i)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · obtain ⟨e1, e2, e3⟩ := e t ht
    rw [hDinv] at e1 e3
    refine ⟨le_trans (by positivity) e1, e2, e3.trans_eq ?_⟩
    rw [neg_mul, ← div_eq_mul_inv]
  · obtain ⟨e1, -, -⟩ := e t ht
    rw [hDinv, ← div_eq_mul_inv] at e1
    refine Real.exp_le_exp.2 ?_
    have : X / D / D ≤ Mt t / D := div_le_div_of_nonneg_right e1 hD0.le
    linarith
  · have h5 : (Nat.card {t // ¬ loc t} : ℝ) ≤ D := by
      refine le_trans (le_of_eq ?_) d
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h6 : D < Real.exp (X / D / D / 2) := by
      have h7 : D ≤ X / D / D / 2 := by
        rw [le_div_iff₀ two_pos, le_div_iff₀ hD0, le_div_iff₀ hD0]
        nlinarith
      linarith [Real.add_one_le_exp (X / D / D / 2)]
    have h8 : -(X / D / D) / 2 = -(X / D / D / 2) := by ring
    rw [h8, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact h5.trans_lt h6

end Combined
