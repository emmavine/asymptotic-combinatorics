module

public import RandomAssignment.Basic
public import RandomAssignment.Prices

/-!
# A law of large numbers for all prices at the centres (Lemma 4.6)

Symmetrisation by exchanging the costs of a random set of left vertices; the number of
price patterns is bounded by the Sauer–Shelah lemma instead of a count of the faces of a
hyperplane arrangement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped ENNReal

namespace RandomAssignment

/-! ## Counting patterns -/

/-- Sets of the form `{x | t x ≤ φ x f}`, with `φ x` linear on a space of dimension `k`,
shatter no set of more than `k` points. -/
lemma card_le_of_shatters {X W : Type*} [Fintype X] [DecidableEq X] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (φ : X → W →ₗ[ℝ] ℝ) (t : X → ℝ)
    (A : Finset (Finset X))
    (hA : ∀ B ∈ A, ∃ f : W, ∀ x, x ∈ B ↔ t x ≤ φ x f)
    (s : Finset X) (hs : A.Shatters s) : s.card ≤ Module.finrank ℝ W := by
  classical
  by_contra hlt
  have hnli : ¬ LinearIndependent ℝ fun x : s => φ x := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe, show Module.finrank ℝ (W →ₗ[ℝ] ℝ) = Module.finrank ℝ W from
      Subspace.dual_finrank_eq] at this
    exact hlt this
  obtain ⟨g, hg, x₀, hx₀⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have key : ∀ g : s → ℝ, ∑ x : s, g x • φ x = 0 → (∃ x, g x < 0) → False := by
    intro g hg ⟨y, hy⟩
    have pattern : ∀ P : X → Prop, ∃ f : W, ∀ x : s, (P x → t x ≤ φ x f) ∧
        (¬ P x → φ x f < t x) := by
      intro P
      obtain ⟨B, hB, hsB⟩ := hs (filter_subset P s)
      obtain ⟨f, hf⟩ := hA B hB
      refine ⟨f, fun x => ?_⟩
      have h1 : (x:X) ∈ B ↔ P x := by
        have h2 : (x:X) ∈ s ∩ B ↔ (x:X) ∈ s.filter P := by rw [hsB]
        rw [Finset.mem_inter, Finset.mem_filter] at h2
        simpa [x.2] using h2
      rw [← h1, hf]
      exact ⟨id, not_le.1⟩
    have hzero : ∀ f : W, ∑ x : s, g x * φ x f = 0 := by
      intro f
      have := LinearMap.congr_fun hg f
      simpa using this
    have hg' : ∀ x : X, True := fun _ => trivial
    set pos : X → Prop := fun x => ∃ h : x ∈ s, 0 < g ⟨x, h⟩ with hpos
    set neg : X → Prop := fun x => ∃ h : x ∈ s, g ⟨x, h⟩ < 0 with hneg
    obtain ⟨f₁, h₁⟩ := pattern pos
    obtain ⟨f₂, h₂⟩ := pattern neg
    have hp : ∀ x : s, pos x ↔ 0 < g x := fun x =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
    have hn : ∀ x : s, neg x ↔ g x < 0 := fun x =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
    have a : ∑ x : s, g x * t x < ∑ x : s, g x * φ x f₁ := by
      refine sum_lt_sum (fun x _ => ?_) ⟨y, mem_univ _, ?_⟩
      · rcases lt_trichotomy (g x) 0 with h | h | h
        · have := (h₁ x).2 (by rw [hp]; exact not_lt.2 h.le)
          exact (mul_le_mul_of_nonpos_left this.le h.le)
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left ((h₁ x).1 ((hp x).2 h)) h.le
      · have := (h₁ y).2 (by rw [hp]; exact not_lt.2 hy.le)
        exact mul_lt_mul_of_neg_left this hy
    have b : ∑ x : s, g x * φ x f₂ ≤ ∑ x : s, g x * t x := by
      refine sum_le_sum fun x _ => ?_
      rcases lt_trichotomy (g x) 0 with h | h | h
      · exact mul_le_mul_of_nonpos_left ((h₂ x).1 ((hn x).2 h)) h.le
      · rw [h, zero_mul, zero_mul]
      · have := (h₂ x).2 (by rw [hn]; exact not_lt.2 h.le)
        exact mul_le_mul_of_nonneg_left this.le h.le
    rw [hzero] at a b
    linarith
  rcases lt_or_gt_of_ne hx₀ with h | h
  · exact key g hg ⟨x₀, h⟩
  · refine key (fun x => -g x) ?_ ⟨x₀, neg_lt_zero.2 h⟩
    have hneg : ∑ x : s, (-g x) • φ x.1 = -∑ x : s, g x • φ x.1 := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_congr _ _ fun x => by module
    rw [hneg, hg, neg_zero]

lemma sum_choose_le (M k : ℕ) (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∑ j ∈ Finset.Iic k, (M.choose j : ℝ) ≤ rexp (k * -Real.log x + M * x) := by
  have h1 : (∑ j ∈ Finset.Iic k, (M.choose j : ℝ)) * x ^ k ≤ (x + 1) ^ M := by
    rw [sum_mul, add_pow]
    have h2 : ∀ j ∈ Finset.Iic k, (M.choose j : ℝ) * x ^ k
        ≤ x ^ j * 1 ^ (M - j) * M.choose j := by
      intro j hj
      rw [one_pow, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.le hx1 (Finset.mem_Iic.1 hj))
        (Nat.cast_nonneg _)
    refine (sum_le_sum h2).trans ?_
    have h3 : ∀ j ∈ Finset.Iic k, j ∉ range (M+1) → x ^ j * 1 ^ (M - j) * (M.choose j : ℝ) = 0 := by
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    rw [← sum_filter_of_ne (p := fun j => j ∈ range (M+1)) fun j hj h => by
      by_contra hc; exact h (h3 j hj hc)]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.1 hj).2)
      fun j _ _ => by positivity
  have h4 : (x + 1) ^ M ≤ rexp (M * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) M
  have h5 : x ^ k = rexp (-(k * -Real.log x)) := by
    rw [show -(k * -Real.log x) = k * Real.log x by ring, Real.exp_nat_mul, Real.exp_log hx]
  have h6 := h1.trans h4
  rw [h5, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at h6
  rwa [add_comm] at h6

/-! ## Exchanging rows -/

/-- Uniform measure on the choices of the rows to exchange. -/
noncomputable def coin (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ => uniformOn (Set.univ : Set Bool)

instance (n : ℕ) : IsProbabilityMeasure (coin n) := by unfold coin; infer_instance

lemma coin_real_singleton (n : ℕ) (s : Fin n → Bool) : (coin n).real {s} = (1/2) ^ n := by
  unfold coin
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have : ∀ i : Fin n, (uniformOn (Set.univ : Set Bool) {s i}).toReal = 1/2 := by
    intro i
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool, ENNReal.toReal_div]
    simp
  rw [prod_congr rfl fun i _ => this i, prod_const, card_univ, Fintype.card_fin]

lemma integral_coin (n : ℕ) (g : (Fin n → Bool) → ℝ) :
    ∫ s, g s ∂coin n = (1/2) ^ n * ∑ s, g s := by
  rw [integral_fintype (f := g) .of_finite, mul_sum]
  exact sum_congr rfl fun s _ => by rw [coin_real_singleton, smul_eq_mul]

/-- A function which is odd under complementation and changes by at most `c` when one row
is exchanged is rarely large. -/
lemma coin_odd_tail {n : ℕ} (hn : 0 < n) (Z : (Fin n → Bool) → ℝ)
    (hodd : ∀ s, Z (fun i => !s i) = -Z s) (c : ℝ) (hc : 0 < c) (hbd : BoundedDiff Z c)
    (a : ℝ) (ha : 0 ≤ a) :
    (coin n).real {s | a ≤ |Z s|} ≤ 2 * rexp (-(2 * a ^ 2) / (n * c ^ 2)) := by
  have hmean : ∫ s, Z s ∂coin n = 0 := by
    rw [integral_coin]
    have h1 : ∑ s, Z s = ∑ s : Fin n → Bool, Z (fun i => !s i) := by
      have hinv : Function.Involutive fun (s : Fin n → Bool) i => !s i := fun s => by
        funext i; simp
      exact (Equiv.sum_comp hinv.toPerm Z).symm
    rw [sum_congr rfl fun s _ => hodd s, sum_neg_distrib] at h1
    have : ∑ s, Z s = 0 := by linarith
    rw [this, mul_zero]
  have tail : ∀ Y : (Fin n → Bool) → ℝ, BoundedDiff Y c → ∫ s, Y s ∂coin n = 0 →
      (coin n).real {s | a ≤ Y s} ≤ rexp (-(2 * a ^ 2) / (n * c ^ 2)) := by
    intro Y hY hY0
    have := mcdiarmid (N := n) (α := fun _ => Bool)
      (fun _ => uniformOn (Set.univ : Set Bool)) Y (.of_discrete) c hc hn hY a ha
    change (coin n).real {x | a ≤ Y x - ∫ y, Y y ∂coin n} ≤ _ at this
    simpa only [hY0, sub_zero] using this
  have h1 := tail Z hbd hmean
  have h2 := tail (fun s => -Z s) (fun i x y h => by
    rw [neg_sub_neg, abs_sub_comm]; exact hbd i x y h) (by rw [integral_neg, hmean, neg_zero])
  have hsub : {s | a ≤ |Z s|} ⊆ {s | a ≤ Z s} ∪ {s | a ≤ -Z s} := fun s hs => by
    rcases le_abs.1 (show a ≤ |Z s| from hs) with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  linarith

variable {n : ℕ}

/-- Take the rows in `s` from the other copy. -/
def mix (s : Fin n → Bool) (x : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) :
    (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) :=
  (fun e => if s e.1 then x.2 e else x.1 e, fun e => if s e.1 then x.1 e else x.2 e)

lemma measurePreserving_mix (s : Fin n → Bool) :
    MeasurePreserving (mix s) ((costLaw n).prod (costLaw n)) ((costLaw n).prod (costLaw n)) := by
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n × Fin n)
    (fun _ => expMeasure 1) (fun _ => expMeasure 1)
  have hs : MeasurePreserving (fun (z : Fin n × Fin n → ℝ × ℝ) (e : Fin n × Fin n) =>
        (if s e.1 then Prod.swap else id) (z e))
      (Measure.pi fun _ => (expMeasure 1).prod (expMeasure 1))
      (Measure.pi fun _ => (expMeasure 1).prod (expMeasure 1)) := by
    refine measurePreserving_pi _ _ fun e => ?_
    split_ifs
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have := (h.comp hs).comp (h.symm _)
  unfold costLaw
  convert this using 1
  funext x
  refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;>
    by_cases hi : s e.1 <;>
    simp [mix, Function.comp, MeasurableEquiv.arrowProdEquivProdArrow,
      Equiv.arrowProdEquivProdArrow, hi]

/-! ## The supremum over the prices -/

/-- `sup_{q ∈ Q} |⟨v, q⟩|`. -/
noncomputable def supPair {ι : Type*} [Fintype ι] (Q : Set (ι → ℝ)) (v : ι → ℝ) : ℝ :=
  ⨆ q : Q, |∑ e, v e * q.1 e|

section SupPair

variable {ι : Type*} [Fintype ι] {Q : Set (ι → ℝ)} {T : ℝ}

lemma pair_le (hQ : ∀ q ∈ Q, ∀ e, |q e| ≤ T) (v : ι → ℝ) {q : ι → ℝ} (hq : q ∈ Q) :
    |∑ e, v e * q e| ≤ T * ∑ e, |v e| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hQ q hq e) (abs_nonneg _)

lemma bddAbove_pair (hQ : ∀ q ∈ Q, ∀ e, |q e| ≤ T) (v : ι → ℝ) :
    BddAbove (Set.range fun q : Q => |∑ e, v e * q.1 e|) :=
  ⟨T * ∑ e, |v e|, by rintro _ ⟨q, rfl⟩; exact pair_le hQ v q.2⟩

lemma le_supPair (hQ : ∀ q ∈ Q, ∀ e, |q e| ≤ T) (v : ι → ℝ) {q : ι → ℝ} (hq : q ∈ Q) :
    |∑ e, v e * q e| ≤ supPair Q v :=
  le_ciSup (bddAbove_pair hQ v) ⟨q, hq⟩

lemma supPair_le (hne : Q.Nonempty) (v : ι → ℝ) (B : ℝ) (h : ∀ q ∈ Q, |∑ e, v e * q e| ≤ B) :
    supPair Q v ≤ B := by
  have := hne.to_subtype
  exact ciSup_le fun q => h q.1 q.2

lemma supPair_nonneg (v : ι → ℝ) : 0 ≤ supPair Q v :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma supPair_sub_le (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, ∀ e, |q e| ≤ T) (v v' : ι → ℝ) :
    supPair Q v ≤ supPair Q v' + T * ∑ e, |v e - v' e| := by
  refine supPair_le hne v _ fun q hq => ?_
  have h1 : ∑ e, v e * q e = ∑ e, v' e * q e + ∑ e, (v e - v' e) * q e := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring
  rw [h1]
  exact (abs_add_le _ _).trans (add_le_add (le_supPair hQ v' hq)
    (pair_le hQ (fun e => v e - v' e) hq))

lemma continuous_supPair (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, ∀ e, |q e| ≤ T) :
    Continuous (supPair Q) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  have h0 : Tendsto (fun v' : ι → ℝ => T * ∑ e, |v' e - v e|) (nhds v) (nhds 0) := by
    have : Continuous fun v' : ι → ℝ => T * ∑ e, |v' e - v e| := by fun_prop
    simpa using this.tendsto v
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun v' => ?_) h0)
  rw [Real.dist_eq, abs_le]
  have h1 := supPair_sub_le hne hQ v' v
  have h2 := supPair_sub_le hne hQ v v'
  simp_rw [abs_sub_comm (v _)] at h2
  constructor <;> linarith

end SupPair

lemma clip_abs_le {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : |clip T t| ≤ T :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Two numbers on the same side of all the points `-T + i δ` have close truncations. -/
lemma clip_close {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (N : ℕ) (hN : N * δ = 2 * T) (a b : ℝ)
    (h : ∀ i : Fin (N+1), (-T + i * δ ≤ a ↔ -T + i * δ ≤ b)) : |clip T a - clip T b| ≤ δ := by
  have key : ∀ a b : ℝ, (∀ i : Fin (N+1), -T + i * δ ≤ a → -T + i * δ ≤ b) →
      clip T a - clip T b ≤ δ := by
    intro a b h
    by_cases ha : -T ≤ clip T a ∧ a < -T
    · have h1 : clip T a = -T := by
        unfold clip
        exact max_eq_left ((min_le_right _ _).trans ha.2.le)
      have h2 : -T ≤ clip T b := le_max_left _ _
      linarith
    have ha' : -T ≤ a := by
      by_contra hc
      exact ha ⟨le_max_left _ _, not_le.1 hc⟩
    set x := min a T with hx
    have hxT : -T ≤ x := le_min ha' (by linarith)
    set i := ⌊(x + T) / δ⌋₊ with hi
    have hi0 : 0 ≤ (x + T) / δ := div_nonneg (by linarith) hδ.le
    have hiN : i ≤ N := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hδ, hN]
      have := min_le_right a T
      linarith
    have h1 : (i:ℝ) * δ ≤ x + T := (le_div_iff₀ hδ).1 (Nat.floor_le hi0)
    have h2 : x + T < (i + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
    have h3 := h ⟨i, by omega⟩ (by
      change -T + i * δ ≤ a
      have := min_le_left a T
      linarith)
    change -T + i * δ ≤ b at h3
    have h4 : clip T a = x := by
      unfold clip
      rw [min_comm, ← hx]
      exact max_eq_right hxT
    have h5 : -T + i * δ ≤ clip T b := by
      have h6 : -T + i * δ ≤ min T b := by
        refine le_min ?_ h3
        have := min_le_right a T
        linarith
      exact h6.trans (le_max_right _ _)
    linarith
  rw [abs_le]
  have h1 := key a b fun i => (h i).1
  have h2 := key b a fun i => (h i).2
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- Lemma 4.6. -/
theorem centreTest : CentreTestStatement := by
  classical
  intro Δ lam T u hΔ hlam hT hu
  set Δ' := Δ + 1 with hΔ'
  have hΔ'0 : 0 < Δ' := by linarith
  -- mesh of the truncation
  set N : ℕ := ⌈64 * T / u⌉₊ + 1 with hNdef
  have hN0 : 0 < N := Nat.succ_pos _
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  set δ : ℝ := 2 * T / N with hδdef
  have hδ0 : 0 < δ := by positivity
  have hNδ : N * δ = 2 * T := by rw [hδdef]; field_simp
  have hδu : 2 * δ ≤ u / 16 := by
    have h1 : 64 * T / u ≤ N := by
      rw [hNdef]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    rw [div_le_iff₀ hu] at h1
    have h2 : 2 * δ = 4 * T / N := by rw [hδdef]; ring
    rw [h2, div_le_iff₀ hNr]
    linarith
  -- number of open edges
  set C : ℝ := 64 * lam * T / u with hCdef
  have hC0 : 0 < C := by positivity
  set γ : ℝ := u ^ 2 / (1024 * T ^ 2 * Δ' ^ 2) with hγdef
  have hγ0 : 0 < γ := by positivity
  set M₁ : ℝ := C * (N+1) with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  set x : ℝ := min (γ / (2 * M₁)) 1 with hxdef
  have hx0 : 0 < x := lt_min (by positivity) one_pos
  have hx1 : x ≤ 1 := min_le_right _ _
  have hxM : M₁ * x ≤ γ / 2 := by
    have h1 := min_le_left (γ / (2 * M₁)) 1
    rw [← hxdef, le_div_iff₀ (by positivity)] at h1
    linarith
  set lx : ℝ := -Real.log x + 1 with hlx
  have hlx0 : 0 < lx := by
    have := Real.log_nonpos hx0.le hx1
    linarith
  set κ : ℝ := γ / (2 * lx) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκx : κ * -Real.log x ≤ γ / 2 := by
    have h1 : κ * lx = γ / 2 := by rw [hκdef]; field_simp
    have h2 : κ * -Real.log x ≤ κ * lx := mul_le_mul_of_nonneg_left (by linarith) hκ0.le
    linarith
  set c : ℝ := u ^ 2 / (2 * T ^ 2 * Δ' ^ 2) with hcdef
  have hc0 : 0 < c := by positivity
  set d₁ := ⌈Real.log (64 * T / u) / γ⌉₊
  refine ⟨κ, u / (4 * T), c, d₁ + 1, hκ0, by positivity, hc0, ?_⟩
  intro n d E hd hdn hE m hm α hα0 hα1 hmean cen hcen
  have hd0 : 0 < d := by omega
  have hn : 0 < n := hd0.trans_le hdn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  set q : (V n → ℝ) → Fin n × Fin n → ℝ := fun f e =>
    if e ∈ E then clip T (grad (f ∘ cen) e) else 0 with hq
  set Q : Set (Fin n × Fin n → ℝ) := Set.range q with hQdef
  have hQne : Q.Nonempty := Set.range_nonempty q
  have hQT : ∀ g ∈ Q, ∀ e, |g e| ≤ T := by
    rintro _ ⟨f, rfl⟩ e
    simp only [hq]
    split_ifs
    · exact clip_abs_le hT.le _
    · simpa using hT.le
  have hmmeas : ∀ e, Measurable fun w => m w e := fun e =>
    (measurable_pi_apply e).comp hm.measurable
  have hmint : ∀ e, Integrable (fun w => m w e) (costLaw n) := fun e =>
    integrable_of_abs_le (hmmeas e) 1 fun w => by
      rw [abs_of_nonneg ((hm.matching w).nonneg e)]
      exact (single_le_sum (f := fun j => m w (e.1, j)) (fun _ _ => (hm.matching w).nonneg _)
        (Finset.mem_univ e.2)).trans ((hm.matching w).row e.1)
  have hsize : ∀ w, ∑ e, |m w e| ≤ n := by
    intro w
    rw [sum_congr rfl fun e _ => abs_of_nonneg ((hm.matching w).nonneg e), Fintype.sum_prod_type]
    exact (sum_le_sum fun i _ => (hm.matching w).row i).trans (by simp)
  set mbar : Fin n × Fin n → ℝ := fun e => ∫ w, m w e ∂costLaw n with hmbar
  set Sg : (Fin n × Fin n → ℝ) → ℝ := fun w => supPair Q (fun e => m w e - mbar e) with hSg
  have hSgm : Measurable Sg :=
    (continuous_supPair hQne hQT).measurable.comp
      (measurable_pi_iff.2 fun e =>
      (by have := hmmeas e; fun_prop : Measurable fun w => m w e - mbar e))
  set G : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) → ℝ :=
    fun y => supPair Q (fun e => m y.1 e - m y.2 e) with hG
  have hGm : Measurable G :=
    (continuous_supPair hQne hQT).measurable.comp
      (measurable_pi_iff.2 fun e =>
        (by have := hmmeas e; fun_prop :
          Measurable fun y : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) => m y.1 e - m y.2 e))
  have hGle : ∀ y, G y ≤ 2 * T * n := by
    intro y
    refine supPair_le hQne _ _ fun g hg => (pair_le hQT _ hg).trans ?_
    have h1 : ∑ e, |m y.1 e - m y.2 e| ≤ ∑ e, |m y.1 e| + ∑ e, |m y.2 e| := by
      rw [← sum_add_distrib]; exact sum_le_sum fun e _ => abs_sub _ _
    have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add (hsize y.1) (hsize y.2))) hT.le
    linarith
  have hG0 : ∀ y, 0 ≤ G y := fun y => supPair_nonneg _
  set μ2 := (costLaw n).prod (costLaw n) with hμ2
  have hGi : ∀ s, Integrable (fun y => G (mix s y)) μ2 := fun s =>
    integrable_of_abs_le (hGm.comp (measurePreserving_mix s).measurable) (2 * T * n) fun y => by
      rw [abs_of_nonneg (hG0 _)]; exact hGle _
  have hGi' : Integrable G μ2 := integrable_of_abs_le hGm (2 * T * n) fun y => by
    rw [abs_of_nonneg (hG0 _)]; exact hGle _
  -- symmetrisation
  have hsym : ∫ w, Sg w ∂costLaw n ≤ ∫ y, G y ∂μ2 := by
    have hpt : ∀ w, Sg w ≤ ∫ w', G (w, w') ∂costLaw n := by
      intro w
      have hGw : Integrable (fun w' => G (w, w')) (costLaw n) :=
        integrable_of_abs_le (hGm.comp measurable_prodMk_left) (2 * T * n) fun w' => by
          rw [abs_of_nonneg (hG0 _)]; exact hGle _
      refine supPair_le hQne _ _ fun g hg => ?_
      have hi : ∀ e, Integrable (fun w' => (m w e - m w' e) * g e) (costLaw n) := fun e =>
        ((integrable_const (m w e)).sub (hmint e)).mul_const (g e)
      have h1 : ∑ e, (m w e - mbar e) * g e
          = ∫ w', ∑ e, (m w e - m w' e) * g e ∂costLaw n := by
        rw [integral_finsetSum _ fun e _ => hi e]
        refine sum_congr rfl fun e _ => ?_
        rw [integral_mul_const, integral_sub (integrable_const (m w e)) (hmint e)]
        simp [hmbar]
      rw [h1]
      refine abs_integral_le_integral_abs.trans (integral_mono
        (integrable_finsetSum _ fun e _ => hi e).abs hGw fun w' => ?_)
      exact le_supPair hQT (fun e => m w e - m w' e) hg
    have hSgi : Integrable Sg (costLaw n) := by
      refine integrable_of_abs_le hSgm (T * ∑ _e : Fin n × Fin n, 2) fun w => ?_
      rw [abs_of_nonneg (show 0 ≤ Sg w from supPair_nonneg _)]
      refine supPair_le hQne _ _ fun g hg => (pair_le hQT _ hg).trans ?_
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) hT.le
      have h1 : ∀ w, |m w e| ≤ 1 := fun w => by
        rw [abs_of_nonneg ((hm.matching w).nonneg e)]
        exact (single_le_sum (f := fun j => m w (e.1, j)) (fun _ _ => (hm.matching w).nonneg _)
          (Finset.mem_univ e.2)).trans ((hm.matching w).row e.1)
      have h2 : |mbar e| ≤ 1 := by
        have := norm_integral_le_of_norm_le_const (μ := costLaw n) (C := 1)
          (ae_of_all _ fun w => show ‖m w e‖ ≤ 1 by simpa using h1 w)
        simpa [hmbar] using this
      exact (abs_sub _ _).trans (by linarith [h1 w])
    rw [hμ2, integral_prod _ hGi']
    exact integral_mono hSgi hGi'.integral_prod_left hpt
  -- the edges open in one of the two copies
  set Ay : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) → Finset (Fin n × Fin n) :=
    fun y => {e ∈ E | (d:ℝ) * y.1 e ≤ lam ∨ (d:ℝ) * y.2 e ≤ lam} with hAy
  set bad : Set ((Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) := {y | C * n < (Ay y).card}
  have hind : ∀ e : Fin n × Fin n, MeasurableSet
      {y : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) |
        (d:ℝ) * y.1 e ≤ lam ∨ (d:ℝ) * y.2 e ≤ lam} := fun e =>
    (measurableSet_le (((measurable_pi_apply e).comp measurable_fst).const_mul _)
      measurable_const).union
    (measurableSet_le (((measurable_pi_apply e).comp measurable_snd).const_mul _)
      measurable_const)
  have hcardm : Measurable fun y => ((Ay y).card : ℝ) := by
    have : (fun y => ((Ay y).card : ℝ)) = fun y => ∑ e ∈ E,
        ({y : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) |
          (d:ℝ) * y.1 e ≤ lam ∨ (d:ℝ) * y.2 e ≤ lam}).indicator 1 y := by
      funext y
      simp only [hAy, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun e _ => by simp [Set.indicator_apply]
    rw [this]
    exact Finset.measurable_sum _ fun e _ => measurable_const.indicator (hind e)
  have hbadm : MeasurableSet bad := measurableSet_lt measurable_const hcardm
  have hbad : μ2.real bad ≤ 2 * lam / C := by
    have hopen : ∀ e : Fin n × Fin n, (costLaw n).real {w | (d:ℝ) * w e ≤ lam} ≤ lam / d := by
      intro e
      have h : MeasurePreserving (Function.eval e) (costLaw n) (expMeasure 1) :=
        measurePreserving_eval (fun _ : Fin n × Fin n => expMeasure 1) e
      have h1 : {w : Fin n × Fin n → ℝ | (d:ℝ) * w e ≤ lam}
          = Function.eval e ⁻¹' Set.Iic (lam / d) := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iic, Function.eval]
        rw [le_div_iff₀ hd', mul_comm]
      rw [h1, measureReal_def, h.measure_preimage measurableSet_Iic.nullMeasurableSet,
        ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq one_pos,
        if_pos (by positivity)]
      have := Real.add_one_le_exp (-(1 * (lam / d)))
      linarith
    have hE1 : ∫ y, ((Ay y).card : ℝ) ∂μ2 ≤ 2 * lam * n := by
      have : (fun y => ((Ay y).card : ℝ)) = fun y => ∑ e ∈ E,
          ({y : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) |
            (d:ℝ) * y.1 e ≤ lam ∨ (d:ℝ) * y.2 e ≤ lam}).indicator 1 y := by
        funext y
        simp only [hAy, card_filter, Nat.cast_sum]
        exact sum_congr rfl fun e _ => by simp [Set.indicator_apply]
      have hi : ∀ e ∈ E, Integrable (({y : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) |
          (d:ℝ) * y.1 e ≤ lam ∨ (d:ℝ) * y.2 e ≤ lam}).indicator
            (1 : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) → ℝ)) μ2 := fun e _ =>
        (integrable_const 1).indicator (hind e)
      rw [this, integral_finsetSum _ hi]
      have h2 : ∀ e ∈ E, ∫ y, ({y : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) |
          (d:ℝ) * y.1 e ≤ lam ∨ (d:ℝ) * y.2 e ≤ lam}).indicator
            (1 : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) → ℝ) y ∂μ2 ≤ 2 * (lam / d) := by
        intro e _
        rw [integral_indicator_one (hind e)]
        have h3 : {y : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) |
            (d:ℝ) * y.1 e ≤ lam ∨ (d:ℝ) * y.2 e ≤ lam}
            ⊆ ({w : Fin n × Fin n → ℝ | (d:ℝ) * w e ≤ lam} ×ˢ Set.univ)
              ∪ (Set.univ ×ˢ {w : Fin n × Fin n → ℝ | (d:ℝ) * w e ≤ lam}) := by
          rintro y (h | h)
          · exact Or.inl ⟨h, trivial⟩
          · exact Or.inr ⟨trivial, h⟩
        refine (measureReal_mono h3 (measure_ne_top _ _)).trans
          ((measureReal_union_le _ _).trans ?_)
        rw [hμ2, measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one, one_mul,
          two_mul]
        exact add_le_add (hopen e) (hopen e)
      refine (sum_le_sum h2).trans_eq ?_
      have h4 := sum_edges_left hE fun _ => (1:ℝ)
      rw [sum_const, nsmul_eq_mul, mul_one, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h4
      rw [sum_const, nsmul_eq_mul, h4]
      field_simp
    have hci : Integrable (fun y => ((Ay y).card : ℝ)) μ2 := by
      refine integrable_of_abs_le hcardm (E.card) fun y => ?_
      rw [Nat.abs_cast]
      exact_mod_cast card_filter_le _ _
    have h0 : 0 ≤ᵐ[μ2] fun y => ((Ay y).card : ℝ) := ae_of_all _ fun y => Nat.cast_nonneg _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg h0 hci (C * n)
    have h5 : μ2.real bad ≤ μ2.real {y | C * n ≤ (Ay y).card} :=
      measureReal_mono (fun y hy => le_of_lt (show C * n < (Ay y).card from hy)) (measure_ne_top _ _)
    have h6 := (mul_le_mul_of_nonneg_left h5 (show 0 ≤ C * n by positivity)).trans
      (hmarkov.trans hE1)
    rw [le_div_iff₀ hC0]
    have h7 : (μ2.real bad * C) * n ≤ (2 * lam) * n := by linarith
    exact le_of_mul_le_mul_right h7 hnr
  -- for a fixed pair of copies, average over the exchanges
  set τ := rexp (-γ * n) with hτ
  have havg : ∀ y, (1/2 : ℝ) ^ n * ∑ s : Fin n → Bool, G (mix s y)
      ≤ (u / 16 + u / 16) * n + 4 * T * n * τ + 2 * T * n * bad.indicator 1 y := by
    intro y
    have hhalf : (1/2 : ℝ) ^ n * ∑ _s : Fin n → Bool, (1:ℝ) = 1 := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num
    have hτ0 : 0 ≤ 4 * T * n * τ := by positivity
    have hmain : 0 ≤ (u / 16 + u / 16) * n := by positivity
    by_cases hy : y ∈ bad
    · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
      have h1 : (1/2 : ℝ) ^ n * ∑ s : Fin n → Bool, G (mix s y)
          ≤ (1/2 : ℝ) ^ n * ∑ _s : Fin n → Bool, 2 * T * n :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hGle _) (by positivity)
      have h2 : (1/2 : ℝ) ^ n * ∑ _s : Fin n → Bool, 2 * T * n = 2 * T * n := by
        have : ∀ _s : Fin n → Bool, 2 * T * (n:ℝ) = (2 * T * n) * 1 := fun _ => by ring
        rw [sum_congr rfl fun s _ => this s, ← mul_sum, mul_left_comm, hhalf, mul_one]
      linarith
    rw [Set.indicator_of_notMem hy, mul_zero, add_zero]
    have hAcard : ((Ay y).card : ℝ) ≤ C * n := not_lt.1 hy
    -- representatives of the patterns
    set A := Ay y with hA
    set I : Finset (V n) := Finset.univ.image cen with hI
    set X := {e // e ∈ A} × Fin (N+1)
    set φ : X → (I → ℝ) →ₗ[ℝ] ℝ := fun z =>
      LinearMap.proj ⟨cen (.inl z.1.1.1), (Finset.mem_image_of_mem cen (Finset.mem_univ _) : _ ∈ I)⟩
        - LinearMap.proj ⟨cen (.inr z.1.1.2), (Finset.mem_image_of_mem cen (Finset.mem_univ _) : _ ∈ I)⟩
    set th : X → ℝ := fun z => -T + (z.2 : ℕ) * δ
    set pat : (I → ℝ) → Finset X := fun g =>
      {z | th z ≤ φ z g}
    set res : (V n → ℝ) → (I → ℝ) := fun f v => f v.1
    set Pats : Finset (Finset X) := {B | ∃ f : V n → ℝ, pat (res f) = B} with hPats
    have hex : ∀ B ∈ Pats, ∃ f : V n → ℝ, pat (res f) = B := fun B hB =>
      (Finset.mem_filter.1 hB).2
    choose! rep hrep using hex
    have hφ : ∀ (f : V n → ℝ) (z : X), φ z (res f) = grad (f ∘ cen) z.1.1 := fun f z => rfl
    have hPcard : (Pats.card : ℝ) ≤ rexp (γ * n) := by
      have hvc : Pats.vcDim ≤ I.card := by
        refine Finset.sup_le fun s hs => ?_
        have := card_le_of_shatters φ th Pats (fun B hB => ?_) s (Finset.mem_shatterer.1 hs)
        · rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
        obtain ⟨f, hf⟩ := (Finset.mem_filter.1 hB).2
        refine ⟨res f, fun z => ?_⟩
        rw [← hf]
        simp [pat]
      have h1 : Pats.card ≤ ∑ j ∈ Finset.Iic Pats.vcDim, (Fintype.card X).choose j :=
        (Finset.card_le_card_shatterer _).trans Finset.card_shatterer_le_sum_vcDim
      have h2 : (Pats.card : ℝ)
          ≤ ∑ j ∈ Finset.Iic Pats.vcDim, ((Fintype.card X).choose j : ℝ) := by
        exact_mod_cast h1
      refine h2.trans ((sum_choose_le _ _ x hx0 hx1).trans (Real.exp_le_exp.2 ?_))
      have h3 : (Pats.vcDim : ℝ) ≤ κ * n := (Nat.cast_le.2 hvc).trans hcen
      have h4 : (Fintype.card X : ℝ) ≤ M₁ * n := by
        have : (Fintype.card X : ℝ) = A.card * (N+1) := by
          simp [X, Fintype.card_prod, Fintype.card_coe]
        rw [this, hM₁]
        have := mul_le_mul_of_nonneg_right hAcard (show (0:ℝ) ≤ N+1 by positivity)
        linarith
      have h5 : 0 ≤ -Real.log x := neg_nonneg.2 (Real.log_nonpos hx0.le hx1)
      have h6 := mul_le_mul_of_nonneg_right h3 h5
      have h7 := mul_le_mul_of_nonneg_right h4 hx0.le
      have h8 := mul_le_mul_of_nonneg_right hκx hnr.le
      have h9 := mul_le_mul_of_nonneg_right hxM hnr.le
      linarith
    set Z : Finset X → (Fin n → Bool) → ℝ := fun B s =>
      ∑ e, (m (mix s y).1 e - m (mix s y).2 e) * q (rep B) e
    set a : ℝ := u * n / 16 with ha
    have ha0 : 0 ≤ a := by positivity
    have hZtail : ∀ B ∈ Pats, (coin n).real {s | a ≤ |Z B s|} ≤ 2 * rexp (-(2 * γ) * n) := by
      intro B _
      have hodd : ∀ s, Z B (fun i => !s i) = -Z B s := by
        intro s
        have h1 : mix (fun i => !s i) y = ((mix s y).2, (mix s y).1) := by
          refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;>
            cases h : s e.1 <;> simp [mix, h]
        simp only [Z, h1]
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun e _ => by ring
      have hbd : BoundedDiff (Z B) (2 * T * Δ') := by
        intro i s s' hs
        have hrow : ∀ e : Fin n × Fin n, e.1 ≠ i → (mix s y).1 e = (mix s' y).1 e ∧
            (mix s y).2 e = (mix s' y).2 e := by
          intro e he
          simp [mix, hs e.1 he]
        have h1 := hm.stable i (mix s y).1 (mix s' y).1 fun e he => (hrow e he).1
        have h2 := hm.stable i (mix s y).2 (mix s' y).2 fun e he => (hrow e he).2
        have h3 : Z B s - Z B s' = ∑ e, ((m (mix s y).1 e - m (mix s' y).1 e)
            - (m (mix s y).2 e - m (mix s' y).2 e)) * q (rep B) e := by
          simp only [Z]
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun e _ => by ring
        rw [h3]
        refine (pair_le hQT _ ⟨_, rfl⟩).trans ?_
        have h4 : ∑ e, |(m (mix s y).1 e - m (mix s' y).1 e)
            - (m (mix s y).2 e - m (mix s' y).2 e)| ≤ Δ + Δ := by
          refine (sum_le_sum fun e _ => abs_sub _ _).trans ?_
          rw [sum_add_distrib]
          exact add_le_add h1 h2
        have := mul_le_mul_of_nonneg_left h4 hT.le
        rw [hΔ']
        linarith
      refine (coin_odd_tail hn (Z B) hodd _ (by positivity) hbd a ha0).trans_eq ?_
      congr 2
      rw [ha, hγdef]
      field_simp
      ring
    set W : Set (Fin n → Bool) := ⋃ B ∈ Pats, {s | a ≤ |Z B s|}
    have hW : (coin n).real W ≤ 2 * τ := by
      refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum hZtail).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hPcard (by positivity)).trans_eq ?_
      rw [hτ, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have hGs : ∀ s, G (mix s y) ≤ (a + 2 * δ * n) + 2 * T * n * W.indicator 1 s := by
      intro s
      have hind : 0 ≤ W.indicator (1 : (Fin n → Bool) → ℝ) s :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases hsW : s ∈ W
      · rw [Set.indicator_of_mem hsW, Pi.one_apply, mul_one]
        have h1 := hGle (mix s y)
        have h2 : 0 ≤ 2 * δ * n := by positivity
        linarith
      rw [Set.indicator_of_notMem hsW, mul_zero, add_zero]
      refine supPair_le hQne _ _ ?_
      rintro _ ⟨f, rfl⟩
      set B := pat (res f) with hB
      have hBP : B ∈ Pats := Finset.mem_filter.2 ⟨Finset.mem_univ _, f, rfl⟩
      have h1 : |Z B s| < a := not_le.1 fun hc => hsW (Set.mem_iUnion₂.2 ⟨B, hBP, hc⟩)
      have hsupp : ∀ (w : Fin n × Fin n → ℝ), (∀ e, w e = y.1 e ∨ w e = y.2 e) → ∀ e,
          |m w e * (q f e - q (rep B) e)| ≤ m w e * δ := by
        intro w hw e
        by_cases h0 : m w e = 0
        · simp [h0]
        have heE : e ∈ E := by
          by_contra hc
          exact h0 ((hm.matching w).support e hc)
        have heA : e ∈ A := by
          refine Finset.mem_filter.2 ⟨heE, ?_⟩
          have h2 := hm.isOpen w e h0
          rcases hw e with h | h <;> rw [h] at h2
          · exact Or.inl h2
          · exact Or.inr h2
        rw [abs_mul, abs_of_nonneg ((hm.matching w).nonneg e)]
        refine mul_le_mul_of_nonneg_left ?_ ((hm.matching w).nonneg e)
        simp only [hq, if_pos heE]
        refine clip_close hT hδ0 N hNδ _ _ fun i => ?_
        have h3 : ((⟨e, heA⟩, i) : X) ∈ pat (res f) ↔ ((⟨e, heA⟩, i) : X) ∈ pat (res (rep B)) := by
          rw [hrep B hBP]
        simpa [pat, th, hφ] using h3
      have hw1 : ∀ e, (mix s y).1 e = y.1 e ∨ (mix s y).1 e = y.2 e := by
        intro e; simp only [mix]; split_ifs <;> tauto
      have hw2 : ∀ e, (mix s y).2 e = y.1 e ∨ (mix s y).2 e = y.2 e := by
        intro e; simp only [mix]; split_ifs <;> tauto
      have h4 : |∑ e, (m (mix s y).1 e - m (mix s y).2 e) * (q f e - q (rep B) e)|
          ≤ 2 * δ * n := by
        have h5 : ∀ e, |(m (mix s y).1 e - m (mix s y).2 e) * (q f e - q (rep B) e)|
            ≤ m (mix s y).1 e * δ + m (mix s y).2 e * δ := by
          intro e
          rw [sub_mul]
          exact (abs_sub _ _).trans (add_le_add (hsupp _ hw1 e) (hsupp _ hw2 e))
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => h5 e).trans ?_)
        rw [sum_add_distrib, ← sum_mul, ← sum_mul]
        have h6 : ∀ w, ∑ e, m w e ≤ n := fun w =>
          (sum_le_sum fun e _ => le_abs_self _).trans (hsize w)
        have h7 := mul_le_mul_of_nonneg_right (add_le_add (h6 (mix s y).1) (h6 (mix s y).2)) hδ0.le
        linarith
      have h8 : ∑ e, (m (mix s y).1 e - m (mix s y).2 e) * q f e
          = Z B s + ∑ e, (m (mix s y).1 e - m (mix s y).2 e) * (q f e - q (rep B) e) := by
        simp only [Z]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring
      rw [h8]
      exact (abs_add_le _ _).trans (add_le_add h1.le h4)
    have h1 : ∫ s, G (mix s y) ∂coin n
        ≤ ∫ s, ((a + 2 * δ * n) + 2 * T * n * W.indicator 1 s) ∂coin n :=
      integral_mono .of_finite .of_finite hGs
    rw [integral_coin, integral_add .of_finite .of_finite, integral_const_mul,
      integral_indicator_one (.of_discrete)] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * T * n by positivity)
    have h3 := mul_le_mul_of_nonneg_right hδu hnr.le
    rw [ha]
    linarith
  -- the mean of the supremum
  have hτu : τ ≤ u / (64 * T) := by
    have h1 : Real.log (64 * T / u) / γ ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show d₁ ≤ n by omega))
    rw [div_le_iff₀ hγ0] at h1
    have h2 : 64 * T / u ≤ rexp (γ * n) := by
      calc 64 * T / u = rexp (Real.log (64 * T / u)) := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h3 : τ = (rexp (γ * n))⁻¹ := by rw [hτ, ← Real.exp_neg, neg_mul]
    rw [h3]
    refine (inv_anti₀ (by positivity) h2).trans_eq ?_
    rw [inv_div]
  have hEG : ∫ y, G y ∂μ2 ≤ u / 4 * n := by
    have h1 : ∫ y, G y ∂μ2 = ∫ y, (1/2 : ℝ) ^ n * ∑ s : Fin n → Bool, G (mix s y) ∂μ2 := by
      rw [integral_const_mul, integral_finsetSum _ fun s _ => hGi s]
      have h2 : ∀ s : Fin n → Bool, ∫ y, G (mix s y) ∂μ2 = ∫ y, G y ∂μ2 := by
        intro s
        have hmp := measurePreserving_mix (n := n) s
        rw [← integral_map hmp.measurable.aemeasurable hGm.aestronglyMeasurable, hmp.map_eq]
      rw [sum_congr rfl fun s _ => h2 s, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
      norm_num
    have hbi : Integrable (bad.indicator (1 : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) → ℝ)) μ2 :=
      (integrable_const 1).indicator hbadm
    have h3 : ∫ y, (1/2 : ℝ) ^ n * ∑ s : Fin n → Bool, G (mix s y) ∂μ2
        ≤ ∫ y, ((u / 16 + u / 16) * n + 4 * T * n * τ + 2 * T * n * bad.indicator 1 y) ∂μ2 :=
      integral_mono ((integrable_finsetSum _ fun s _ => hGi s).const_mul _)
        ((integrable_const _).add (hbi.const_mul _)) havg
    rw [integral_add (integrable_const _) (hbi.const_mul _),
      integral_const_mul (2 * T * (n:ℝ)), integral_indicator_one hbadm] at h3
    simp only [integral_const, probReal_univ, one_smul] at h3
    rw [h1]
    refine h3.trans ?_
    have h4 : 4 * T * n * τ ≤ u / 16 * n := by
      refine (mul_le_mul_of_nonneg_left hτu (by positivity)).trans_eq ?_
      field_simp; ring
    have h5 : 2 * T * n * μ2.real bad ≤ u / 16 * n := by
      refine (mul_le_mul_of_nonneg_left hbad (by positivity)).trans_eq ?_
      rw [hCdef]; field_simp; ring
    linarith
  -- concentration of the supremum
  have hbd : ∀ (i : Fin n) (w w' : Fin n × Fin n → ℝ), (∀ e, e.1 ≠ i → w e = w' e) →
      |Sg w - Sg w'| ≤ T * Δ' := by
    intro i w w' h
    have key : ∀ a b : Fin n × Fin n → ℝ, ∑ e, |m a e - m b e| ≤ Δ →
        Sg a - Sg b ≤ T * Δ' := by
      intro a b hab
      have h1 := supPair_sub_le hQne hQT (fun e => m a e - mbar e) (fun e => m b e - mbar e)
      simp only [sub_sub_sub_cancel_right] at h1
      have h2 : T * ∑ e, |m a e - m b e| ≤ T * Δ' :=
        mul_le_mul_of_nonneg_left (by linarith) hT.le
      simp only [hSg]
      linarith
    have h1 := key w w' (hm.stable i w w' h)
    have h2 := key w' w (hm.stable i w' w fun e he => (h e he).symm)
    rw [abs_le]; constructor <;> linarith
  have hconc := mcdiarmid_rows hn Sg hSgm (T * Δ') (by positivity) hbd (u / 2 * n) (by positivity)
  have hsub : {w | ∃ f : V n → ℝ, u * n <
        |∑ e ∈ E, (m w e - α / d) * clip T (grad (f ∘ cen) e)|}
      ⊆ {w | u / 2 * n ≤ Sg w - ∫ y, Sg y ∂costLaw n} := by
    rintro w ⟨f, hf⟩
    have h1 : ∑ e ∈ E, (m w e - α / d) * clip T (grad (f ∘ cen) e)
        = ∑ e, (m w e - mbar e) * q f e + ∑ e ∈ E, (mbar e - α / d) * q f e := by
      have h2 : ∑ e, (m w e - mbar e) * q f e = ∑ e ∈ E, (m w e - mbar e) * q f e := by
        refine (sum_subset (subset_univ E) fun e _ he => ?_).symm
        simp only [hq, if_neg he, mul_zero]
      rw [h2, ← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      simp only [hq, if_pos he]; ring
    have h3 : |∑ e ∈ E, (mbar e - α / d) * q f e| ≤ u / 4 * n := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h4 : ∀ e ∈ E, |(mbar e - α / d) * q f e| ≤ |mbar e - α / d| * T := by
        intro e _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hQT _ ⟨f, rfl⟩ e) (abs_nonneg _)
      refine (sum_le_sum h4).trans ?_
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right hmean hT.le).trans_eq ?_
      field_simp
    have h5 : |∑ e, (m w e - mbar e) * q f e| ≤ Sg w :=
      le_supPair hQT (fun e => m w e - mbar e) ⟨f, rfl⟩
    have h6 : u * n < Sg w + u / 4 * n := by
      rw [h1] at hf
      exact hf.trans_le ((abs_add_le _ _).trans (add_le_add h5 h3))
    have h7 := hsym.trans hEG
    change u / 2 * n ≤ Sg w - ∫ y, Sg y ∂costLaw n
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.trans_eq ?_)
  congr 1
  rw [hcdef]
  field_simp

end RandomAssignment
