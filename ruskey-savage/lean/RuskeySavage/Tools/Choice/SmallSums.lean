module

public import RuskeySavage.Tools.AdmissibleTests

@[expose] public section

/-!
# Small positive terms, and conditioning by the local lemma

* `small_sums`: the lemma on small positive terms;
* `expect_cond_le`, `expect_prod_cond_le`: conditioning by the success event of the local lemma.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset RuskeySavage

variable (P : FinProd)

/-! ## Elementary facts -/

lemma expect_mono {f g : P.Outcome → ℝ} (h : ∀ ω, f ω ≤ g ω) : P.expect f ≤ P.expect g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.weight_nonneg ω)

lemma expect_nonneg {f : P.Outcome → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ P.expect f :=
  sum_nonneg fun ω _ => mul_nonneg (P.weight_nonneg ω) (h ω)

lemma expect_add (f g : P.Outcome → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  unfold FinProd.expect; rw [← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring

lemma expect_sub (f g : P.Outcome → ℝ) :
    P.expect (fun ω => f ω - g ω) = P.expect f - P.expect g := by
  unfold FinProd.expect; rw [← sum_sub_distrib]; exact sum_congr rfl fun ω _ => by ring

lemma expect_prod (S : Finset P.ι) (f : P.ι → P.Outcome → ℝ)
    (hf : ∀ i ∈ S, P.DependsOn (f i) {i}) :
    P.expect (fun ω => ∏ i ∈ S, f i ω) = ∏ i ∈ S, P.expect (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using P.expect_const 1
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    rw [← ih fun k hk => hf k (mem_insert_of_mem hk)]
    refine P.expect_independent (S := {i}) (T := S) ?_ ?_ (by simpa using hi)
    · simpa using hf i (mem_insert_self i S)
    · intro ω η he
      exact prod_congr rfl fun k hk => hf k (mem_insert_of_mem hk) ω η fun l hl => by
        rw [Set.mem_singleton_iff.1 hl]; exact he k (mem_coe.2 hk)

/-- Exponential Markov inequality. -/
lemma prob_le_exp {A : P.Outcome → Prop} {g : P.Outcome → ℝ} {c : ℝ} (h : ∀ ω, A ω → c ≤ g ω) :
    P.prob A ≤ Real.exp (-c) * P.expect (fun ω => Real.exp (g ω)) := by
  classical
  rw [P.prob_eq_expect, ← expect_smul]
  refine expect_mono P fun ω => ?_
  split_ifs with hA
  · rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [h ω hA])
  · positivity

/-- Laplace transform of a sum of independent terms in `[0, h]`. -/
lemma mgf_le (S : Finset P.ι) (f : P.ι → P.Outcome → ℝ) (hf : ∀ i ∈ S, P.DependsOn (f i) {i}) {h : ℝ}
    (hh : 0 < h) (h0 : ∀ i ∈ S, ∀ ω, 0 ≤ f i ω) (h1 : ∀ i ∈ S, ∀ ω, f i ω ≤ h) (t : ℝ) :
    P.expect (fun ω => Real.exp (t * ∑ i ∈ S, f i ω)) ≤
      Real.exp ((∑ i ∈ S, P.expect (f i)) * ((Real.exp (t * h) - 1) / h)) := by
  have e1 : ∀ ω, Real.exp (t * ∑ i ∈ S, f i ω) = ∏ i ∈ S, Real.exp (t * f i ω) := fun ω => by
    rw [mul_sum, Real.exp_sum]
  simp only [e1]
  rw [expect_prod P S (fun i ω => Real.exp (t * f i ω)) fun i hi ω η he => by
    simp only [hf i hi ω η he], sum_mul, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => expect_nonneg P fun ω => (Real.exp_pos _).le) fun i hi => ?_
  set κ := (Real.exp (t * h) - 1) / h with hκ
  have h2 : ∀ ω, Real.exp (t * f i ω) ≤ 1 + κ * f i ω := fun ω => by
    -- convexity of `x ↦ exp (t x)` on `[0, h]`
    have hx0 := h0 i hi ω
    have hx1 := h1 i hi ω
    set x := f i ω
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * h))
      (show 0 ≤ 1 - x / h by rw [sub_nonneg, div_le_one hh]; exact hx1)
      (show 0 ≤ x / h by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    have e2 : x / h * (t * h) = t * x := by field_simp
    rw [e2] at hc
    refine hc.trans (le_of_eq ?_)
    rw [hκ]; field_simp; ring
  calc P.expect (fun ω => Real.exp (t * f i ω)) ≤ P.expect (fun ω => 1 + κ * f i ω) :=
        expect_mono P h2
    _ = 1 + κ * P.expect (f i) := by rw [expect_add, P.expect_const, expect_smul]
    _ ≤ Real.exp (P.expect (f i) * κ) := by
        linarith [Real.add_one_le_exp (P.expect (f i) * κ)]

lemma exp_sub_one_sub_le {z : ℝ} (hz : |z| ≤ 1 / 2) : Real.exp z - 1 - z ≤ z ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := z) (by linarith)
  exact (le_abs_self _).trans h

/-- **The lemma on small positive terms**: a sum of independent terms in `[0, h]` with mean at most one. -/
theorem small_sums (S : Finset P.ι) (f : P.ι → P.Outcome → ℝ)
    (hf : ∀ i ∈ S, P.DependsOn (f i) {i}) {h : ℝ} (hh : 0 < h) (h0 : ∀ i ∈ S, ∀ ω, 0 ≤ f i ω)
    (h1 : ∀ i ∈ S, ∀ ω, f i ω ≤ h) (hμ : ∑ i ∈ S, P.expect (f i) ≤ 1) {u : ℝ} (hu : 0 < u)
    (hu1 : u ≤ 1) :
    P.prob (fun ω => u < |∑ i ∈ S, f i ω - ∑ i ∈ S, P.expect (f i)|) ≤
      2 * Real.exp (-(u ^ 2 / (4 * h))) := by
  classical
  set μ := ∑ i ∈ S, P.expect (f i) with hμdef
  have hμ0 : 0 ≤ μ := sum_nonneg fun i hi => expect_nonneg P (h0 i hi)
  -- both tails, for `t = ± u / (2h)`
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      P.prob (fun ω => u ≤ s * (∑ i ∈ S, f i ω - μ)) ≤ Real.exp (-(u ^ 2 / (4 * h))) := by
    intro s hs
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    set t := s * (u / (2 * h)) with ht
    have h2 := prob_le_exp P (A := fun ω => u ≤ s * (∑ i ∈ S, f i ω - μ))
      (g := fun ω => t * ∑ i ∈ S, f i ω) (c := u / (2 * h) * u + t * μ) fun ω hω => by
        have := mul_le_mul_of_nonneg_left hω (show 0 ≤ u / (2 * h) by positivity)
        rw [ht]; linarith
    refine h2.trans ?_
    refine (mul_le_mul_of_nonneg_left (mgf_le P S f hf hh h0 h1 t) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, ← hμdef]
    set z := t * h with hz
    have hz1 : z = s * (u / 2) := by rw [hz, ht]; field_simp
    have hzabs : |z| ≤ 1 / 2 := by
      rw [hz1, abs_mul, hsabs, one_mul, abs_of_pos (by positivity)]; linarith
    have h3 := exp_sub_one_sub_le hzabs
    have h4 : z ^ 2 = u ^ 2 / 4 := by rw [hz1, mul_pow, hs2]; ring
    have h5 : t = z / h := by rw [hz]; field_simp
    have h6 : μ * ((Real.exp z - 1) / h) - t * μ ≤ u ^ 2 / (4 * h) := by
      have : μ * ((Real.exp z - 1) / h) - t * μ = μ * ((Real.exp z - 1 - z) / h) := by
        rw [h5]; ring
      rw [this]
      calc μ * ((Real.exp z - 1 - z) / h) ≤ μ * (z ^ 2 / h) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hh.le) hμ0
        _ ≤ 1 * (z ^ 2 / h) := mul_le_mul_of_nonneg_right hμ (by positivity)
        _ = u ^ 2 / (4 * h) := by rw [h4]; field_simp
    have h7 : u / (2 * h) * u = 2 * (u ^ 2 / (4 * h)) := by field_simp; ring
    rw [h7]; linarith
  have h8 : P.prob (fun ω => u < |∑ i ∈ S, f i ω - μ|) ≤
      P.prob (fun ω => u ≤ 1 * (∑ i ∈ S, f i ω - μ)) +
        P.prob (fun ω => u ≤ -1 * (∑ i ∈ S, f i ω - μ)) := by
    rw [P.prob_eq_expect, P.prob_eq_expect, P.prob_eq_expect, ← expect_add]
    refine expect_mono P fun ω => ?_
    have a1 : (0 : ℝ) ≤ if u ≤ 1 * (∑ i ∈ S, f i ω - μ) then 1 else 0 := by
      split_ifs <;> norm_num
    have a2 : (0 : ℝ) ≤ if u ≤ -1 * (∑ i ∈ S, f i ω - μ) then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases hω : u < |∑ i ∈ S, f i ω - μ|
    · rw [if_pos hω]
      rcases lt_abs.1 hω with h9 | h9
      · rw [if_pos (by linarith)]; linarith
      · rw [if_pos (show u ≤ -1 * (∑ i ∈ S, f i ω - μ) by linarith)]; linarith
    · rw [if_neg hω]; linarith
  linarith [key 1 (Or.inl rfl), key (-1) (Or.inr rfl)]

/-! ## The Chernoff bound -/

/-! ## The moment bound of the local lemma -/

section LLL

variable {T : Type} [Fintype T] [DecidableEq T] (A : T → P.Outcome → Prop) (dep : T → Finset P.ι)

open Classical in
/-- The conditional form of the local lemma for a nonnegative function instead of an event: conditioning on "no `A_e`
occurs" costs at
most the product of the `(1 - x_e)⁻¹` over the `e` that share a variable with `f`. -/
theorem expect_cond_le (ha : ∀ e, P.DependsOn (A e) (dep e)) (x : T → ℝ)
    (hx : ∀ e, x e ∈ Set.Ico (0 : ℝ) 1)
    (hp : ∀ e, P.prob (A e) ≤ x e * ∏ f ∈ LocalLemma.neighbors P dep e, (1 - x f))
    (f : P.Outcome → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (S : Finset P.ι) (hf : P.DependsOn f S) :
    P.expect (fun ω => if ∀ e, ¬ A e ω then f ω else 0) ≤
      P.expect f * (∏ e ∈ univ.filter (fun e => ¬ Disjoint S (dep e)), (1 - x e)⁻¹) *
        P.prob (fun ω => ∀ e, ¬ A e ω) := by
  set R := (univ : Finset P.Outcome).image f with hR
  set Δ := (∏ e ∈ univ.filter (fun e => ¬ Disjoint S (dep e)), (1 - x e)⁻¹) with hΔ
  set G := P.prob (fun ω => ∀ e, ¬ A e ω) with hG
  have hlayer : ∀ ω, ∑ c ∈ R, (if f ω = c then c else 0) = f ω := fun ω => by
    rw [sum_ite_eq, if_pos (mem_image_of_mem f (mem_univ ω))]
  have h1 : P.expect (fun ω => if ∀ e, ¬ A e ω then f ω else 0) =
      ∑ c ∈ R, c * P.prob (fun ω => f ω = c ∧ ∀ e, ¬ A e ω) := by
    have : ∀ c, c * P.prob (fun ω => f ω = c ∧ ∀ e, ¬ A e ω) =
        P.expect (fun ω => c * if (f ω = c ∧ ∀ e, ¬ A e ω) then 1 else 0) := fun c => by
      rw [P.prob_eq_expect, expect_smul]
    simp only [this]
    rw [← expect_sum]
    refine P.expect_congr fun ω => ?_
    by_cases hω : ∀ e, ¬ A e ω
    · rw [if_pos hω]
      refine (hlayer ω).symm.trans (sum_congr rfl fun c _ => ?_)
      by_cases hc : f ω = c
      · rw [if_pos hc, if_pos ⟨hc, hω⟩, mul_one]
      · rw [if_neg hc, if_neg fun h => hc h.1, mul_zero]
    · rw [if_neg hω]
      exact (sum_eq_zero fun c _ => by rw [if_neg fun h => hω h.2, mul_zero]).symm
  have h2 : P.expect f = ∑ c ∈ R, c * P.prob (fun ω => f ω = c) := by
    have : ∀ c, c * P.prob (fun ω => f ω = c) =
        P.expect (fun ω => if f ω = c then c else 0) := fun c => by
      rw [P.prob_eq_expect, ← expect_smul]
      exact P.expect_congr fun ω => by split_ifs <;> simp
    simp only [this]
    rw [← expect_sum]
    exact (P.expect_congr hlayer).symm
  rw [h1, h2, sum_mul, sum_mul]
  refine sum_le_sum fun c hc => ?_
  have hc0 : 0 ≤ c := by obtain ⟨ω, -, rfl⟩ := mem_image.1 hc; exact hf0 ω
  have h3 := localLemma_cond P A dep ha x hx hp (fun ω => f ω = c) S fun ω η he => by
    simp only [hf ω η he]
  calc c * P.prob (fun ω => f ω = c ∧ ∀ e, ¬ A e ω)
      ≤ c * (P.prob (fun ω => f ω = c) * Δ * G) := mul_le_mul_of_nonneg_left (by convert h3) hc0
    _ = _ := by ring

open Classical in
/-- **The moment bound of the local lemma**: `E[∏ (1 + Z_i) | 𝒢] ≤ E ∏ (1 + Δ_i Z_i)`, written as
`E[1_𝒢 ∏ (1 + Z_i)] ≤ E[∏ (1 + Δ_i Z_i)] Pr(𝒢)`. `S i` is the set of variables read by `Z_i`, and `Δ_i` the
product of the `(1 - x_e)⁻¹` over the events sharing a variable with `S i`. -/
theorem expect_prod_cond_le (ha : ∀ e, P.DependsOn (A e) (dep e)) (x : T → ℝ)
    (hx : ∀ e, x e ∈ Set.Ico (0 : ℝ) 1)
    (hp : ∀ e, P.prob (A e) ≤ x e * ∏ f ∈ LocalLemma.neighbors P dep e, (1 - x f))
    {I : Type*} (s : Finset I) (Z : I → P.Outcome → ℝ) (hZ0 : ∀ i ω, 0 ≤ Z i ω)
    (S : I → Finset P.ι) (hZ : ∀ i, P.DependsOn (Z i) (S i)) :
    P.expect (fun ω => if ∀ e, ¬ A e ω then ∏ i ∈ s, (1 + Z i ω) else 0) ≤
      P.expect (fun ω => ∏ i ∈ s,
        (1 + (∏ e ∈ univ.filter (fun e => ¬ Disjoint (S i) (dep e)), (1 - x e)⁻¹) * Z i ω)) *
        P.prob (fun ω => ∀ e, ¬ A e ω) := by
  set Δ : I → ℝ := fun i => ∏ e ∈ univ.filter (fun e => ¬ Disjoint (S i) (dep e)), (1 - x e)⁻¹ with hΔ
  set G := P.prob (fun ω => ∀ e, ¬ A e ω) with hG
  have hG0 : 0 ≤ G := P.prob_nonneg _
  have hinv : ∀ e, 1 ≤ (1 - x e)⁻¹ := fun e =>
    (one_le_inv₀ (sub_pos.2 (hx e).2)).2 (by linarith [(hx e).1])
  have hexp : ∀ (c : I → ℝ) ω, ∏ i ∈ s, (1 + c i * Z i ω) =
      ∑ J ∈ s.powerset, (∏ i ∈ J, c i) * ∏ i ∈ J, Z i ω := fun c ω => by
    rw [prod_one_add]; exact sum_congr rfl fun J _ => prod_mul_distrib
  have h1 : P.expect (fun ω => if ∀ e, ¬ A e ω then ∏ i ∈ s, (1 + Z i ω) else 0) =
      ∑ J ∈ s.powerset, P.expect (fun ω => if ∀ e, ¬ A e ω then ∏ i ∈ J, Z i ω else 0) := by
    rw [← expect_sum]
    refine P.expect_congr fun ω => ?_
    split_ifs
    · have := hexp (fun _ => 1) ω
      simpa using this
    · simp
  have h2 : P.expect (fun ω => ∏ i ∈ s, (1 + Δ i * Z i ω)) =
      ∑ J ∈ s.powerset, (∏ i ∈ J, Δ i) * P.expect (fun ω => ∏ i ∈ J, Z i ω) := by
    simp only [hexp Δ]
    rw [expect_sum]
    exact sum_congr rfl fun J _ => expect_smul P _ _
  -- the factor of a union is at most the product of the factors
  have h4 : ∀ J : Finset I, (∏ e ∈ univ.filter (fun e => ¬ Disjoint (J.biUnion S) (dep e)), (1 - x e)⁻¹) ≤
      ∏ i ∈ J, Δ i := fun J => by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      rw [prod_insert hi]
      have hsub : (univ.filter fun e => ¬ Disjoint ((insert i J).biUnion S) (dep e)) ⊆
          (univ.filter fun e => ¬ Disjoint (S i) (dep e)) ∪
            univ.filter fun e => ¬ Disjoint (J.biUnion S) (dep e) := by
        intro e he
        have h5 := (mem_filter.1 he).2
        rw [biUnion_insert, disjoint_union_left, not_and_or] at h5
        exact h5.elim (fun h6 => mem_union_left _ (mem_filter.2 ⟨mem_univ _, h6⟩))
          fun h6 => mem_union_right _ (mem_filter.2 ⟨mem_univ _, h6⟩)
      have hone : ∀ U : Finset T, 1 ≤ ∏ e ∈ U, (1 - x e)⁻¹ := fun U =>
        one_le_prod₀ fun e _ => hinv e
      set U := univ.filter fun e => ¬ Disjoint (S i) (dep e)
      set U' := univ.filter fun e => ¬ Disjoint (J.biUnion S) (dep e)
      calc _ ≤ ∏ e ∈ U ∪ U', (1 - x e)⁻¹ :=
            prod_le_prod_of_subset_of_one_le₀ hsub (fun e _ => (zero_le_one.trans (hinv e)))
              fun e _ _ => hinv e
        _ ≤ (∏ e ∈ U, (1 - x e)⁻¹) * ∏ e ∈ U', (1 - x e)⁻¹ := by
            rw [← prod_union_inter]
            exact le_mul_of_one_le_right (zero_le_one.trans (hone _)) (hone _)
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (zero_le_one.trans (hone _))
  rw [h1, h2, sum_mul]
  refine sum_le_sum fun J _ => ?_
  have h3 := expect_cond_le P A dep ha x hx hp (fun ω => ∏ i ∈ J, Z i ω)
    (fun ω => prod_nonneg fun i _ => hZ0 i ω) (J.biUnion S) fun ω η he =>
      prod_congr rfl fun i hi => hZ i ω η fun k hk =>
        he k (mem_coe.2 (mem_biUnion.2 ⟨i, hi, mem_coe.1 hk⟩))
  have h5 : 0 ≤ P.expect (fun ω => ∏ i ∈ J, Z i ω) :=
    expect_nonneg P fun ω => prod_nonneg fun i _ => hZ0 i ω
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ hG0)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h4 J) h5

end LLL

end Combined.Proofs
