module

public import TwoFactorizations.ZeroDiscExpansion

/-!
# The identity: proof of `IdentityStep`
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter Polynomial PowerSeries Matrix
open OneFactorizations (regs Ymat)
open OneFactorizations.ClusterExpansion (haf Qf sz ex fct ind E mom gs en beta Bd conv Adm2 beta_add beta_nonneg
  summable_weights2 haf_bound haf_smul mom_en mom_gauss adm2_of_bound gs_bound en_bound bd_of_norm mk_conv
  dmk_gs)
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-! ## The moment in `s` -/

lemma gaussMoment_add (p q : ℂ[X]) : gaussMoment (p + q) = gaussMoment p + gaussMoment q :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by ring)

lemma gaussMoment_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    gaussMoment (∑ i ∈ s, f i) = ∑ i ∈ s, gaussMoment (f i) := by
  induction s using Finset.induction with
  | empty => simp [gaussMoment]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, gaussMoment_add, ih]

lemma gaussMoment_C_mul_X_pow (c : ℂ) (k : ℕ) :
    gaussMoment (Polynomial.C c * Polynomial.X ^ k) = c * ((2 * k - 1).doubleFactorial : ℂ) := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.sum_monomial_index _ _ (by simp)

/-! ## The polynomial `Q` -/

/-- The exponent vectors with entries `≤ 2` on `V` and `0` elsewhere. -/
def pts (V : Finset (Fin N)) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun a => if a ∈ V then range 3 else {0}

/-- The number of sites of `V` with exponent `k`. -/
def cnt (V : Finset (Fin N)) (n : Fin N → ℕ) (k : ℕ) : ℕ := (V.filter fun a => n a = k).card

def Qv (W : Fin N → Fin N → ℂ) (V : Finset (Fin N)) : ℂ[X] :=
  ∑ n ∈ pts V, Polynomial.C (haf W n * (1 / 2) ^ cnt V n 0 * (1 / 2) ^ cnt V n 2) *
    ((Polynomial.X - 1) ^ cnt V n 0 * Polynomial.X ^ (cnt V n 1 / 2))

lemma mem_pts {V : Finset (Fin N)} {n : Fin N → ℕ} :
    n ∈ pts V ↔ (∀ a ∈ V, n a < 3) ∧ ∀ a ∉ V, n a = 0 := by
  unfold pts
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have := h a; rwa [if_pos ha, mem_range] at this
    · have := h a; rwa [if_neg ha, mem_singleton] at this
  · rintro ⟨h1, h2⟩ a
    split_ifs with ha
    · exact mem_range.2 (h1 a ha)
    · exact mem_singleton.2 (h2 a ha)

lemma card_eq_cnt {V : Finset (Fin N)} {n : Fin N → ℕ} (h : n ∈ pts V) :
    V.card = cnt V n 0 + cnt V n 1 + cnt V n 2 ∧ sz n = cnt V n 1 + 2 * cnt V n 2 := by
  rw [mem_pts] at h
  have h1 : ∀ a ∈ V, (1 : ℕ) = (if n a = 0 then 1 else 0) + (if n a = 1 then 1 else 0) +
      (if n a = 2 then 1 else 0) := by
    intro a ha
    have := h.1 a ha
    split_ifs <;> omega
  have h2 : ∀ a ∈ V, n a = (if n a = 1 then 1 else 0) + 2 * (if n a = 2 then 1 else 0) := by
    intro a ha
    have := h.1 a ha
    split_ifs <;> omega
  unfold cnt
  simp only [card_filter]
  refine ⟨?_, ?_⟩
  · rw [card_eq_sum_ones, sum_congr rfl h1, sum_add_distrib, sum_add_distrib]
  · have e : sz n = ∑ a ∈ V, n a := by
      unfold sz
      exact (sum_subset (subset_univ V) fun a _ ha => h.2 a ha).symm
    rw [e, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl h2

lemma haf_odd (W : Fin N → Fin N → ℂ) {n : Fin N → ℕ} (h : ¬sz n % 2 = 0) : haf W n = 0 := by
  rw [haf, if_neg h]

/-- The inner sum of `sum_twoFactors` is the moment of `Qv`. -/
lemma sum_half_eq_gaussMoment (A0 : Fin N → Fin N → ℂ) (V : Finset (Fin N)) :
    ∑ A ∈ V.powerset, (-(1 / 2) : ℂ) ^ A.card *
        (haf (fun a b => A0 a b + 1) (two (V \ A)) / 2 ^ (V \ A).card) = gaussMoment (Qv A0 V) := by
  set F : Finset (Fin N) → (Fin N → ℕ) → ℂ := fun A n => haf A0 n * (1 / 2) ^ cnt V n 0 *
    (1 / 2) ^ cnt V n 2 * ((-1) ^ A.card * ((2 * (cnt V n 0 - A.card + cnt V n 1 / 2) - 1).doubleFactorial : ℂ))
    with hF
  set Z : (Fin N → ℕ) → Finset (Fin N) := fun n => V.filter fun a => n a = 0 with hZ
  -- the moment of `Qv`
  have hR : gaussMoment (Qv A0 V) = ∑ n ∈ pts V, ∑ A ∈ (Z n).powerset, F A n := by
    unfold Qv
    rw [gaussMoment_sum]
    refine sum_congr rfl fun n _ => ?_
    have hz : (Z n).card = cnt V n 0 := rfl
    have e : ((Polynomial.X : ℂ[X]) - 1) ^ cnt V n 0 =
        ∑ A ∈ (Z n).powerset, Polynomial.C ((-1) ^ A.card) * Polynomial.X ^ (cnt V n 0 - A.card) := by
      rw [← hz, ← prod_const, show (∏ _a ∈ Z n, ((Polynomial.X : ℂ[X]) - 1)) =
        ∏ _a ∈ Z n, (-1 + Polynomial.X) from prod_congr rfl fun _ _ => by ring, prod_add]
      refine sum_congr rfl fun A hA => ?_
      rw [prod_const, prod_const, card_sdiff_of_subset (mem_powerset.1 hA), map_pow, map_neg, map_one]
    rw [e, sum_mul, mul_sum, gaussMoment_sum]
    refine sum_congr rfl fun A _ => ?_
    have h2 : Polynomial.C (haf A0 n * (1 / 2) ^ cnt V n 0 * (1 / 2) ^ cnt V n 2) *
        (Polynomial.C ((-1) ^ A.card) * Polynomial.X ^ (cnt V n 0 - A.card) *
          Polynomial.X ^ (cnt V n 1 / 2)) =
        Polynomial.C (haf A0 n * (1 / 2) ^ cnt V n 0 * (1 / 2) ^ cnt V n 2 * (-1) ^ A.card) *
          Polynomial.X ^ (cnt V n 0 - A.card + cnt V n 1 / 2) := by
      rw [map_mul (Polynomial.C) (haf A0 n * (1 / 2) ^ cnt V n 0 * (1 / 2) ^ cnt V n 2), pow_add]
      ring
    rw [h2, gaussMoment_C_mul_X_pow, hF]
    ring
  -- the other side
  have hL : ∀ A ∈ V.powerset, (-(1 / 2) : ℂ) ^ A.card *
      (haf (fun a b => A0 a b + 1) (two (V \ A)) / 2 ^ (V \ A).card) =
      ∑ n ∈ (pts V).filter (fun n => A ⊆ Z n), F A n := by
    intro A hA
    rw [mem_powerset] at hA
    have hset : Fintype.piFinset (fun a => range (two (V \ A) a + 1)) =
        (pts V).filter (fun n => A ⊆ Z n) := by
      ext n
      rw [Fintype.mem_piFinset, mem_filter, mem_pts]
      simp only [mem_range, two]
      constructor
      · intro h
        refine ⟨⟨fun a _ => ?_, fun a ha => ?_⟩, fun a ha => ?_⟩
        · have := h a; split_ifs at this <;> omega
        · have := h a
          rw [if_neg (fun hc => ha (Finset.mem_sdiff.1 hc).1)] at this
          omega
        · have := h a
          rw [if_neg (fun hc => (Finset.mem_sdiff.1 hc).2 ha)] at this
          exact mem_filter.2 ⟨hA ha, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩ a
        split_ifs with ha
        · exact h1 a (Finset.mem_sdiff.1 ha).1
        · by_cases haV : a ∈ V
          · have haA : a ∈ A := by
              by_contra hc
              exact ha (Finset.mem_sdiff.2 ⟨haV, hc⟩)
            have := (mem_filter.1 (h3 haA)).2
            omega
          · have := h2 a haV; omega
    rw [haf_add, hset, sum_div, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_filter] at hn
    obtain ⟨hn, hAZ⟩ := hn
    obtain ⟨hc, hs⟩ := card_eq_cnt hn
    have hn' := mem_pts.1 hn
    have hAz : A.card ≤ cnt V n 0 := card_le_card hAZ
    -- the binomial coefficients
    have hch : ∏ a, ((two (V \ A) a).choose (n a) : ℂ) = 2 ^ cnt V n 1 := by
      have h1 : ∀ a, ((two (V \ A) a).choose (n a) : ℂ) = if a ∈ V.filter (fun a => n a = 1) then 2 else 1 := by
        intro a
        unfold two
        by_cases ha : a ∈ V \ A
        · rw [if_pos ha]
          rw [Finset.mem_sdiff] at ha
          have := hn'.1 a ha.1
          have h3 : n a = 0 ∨ n a = 1 ∨ n a = 2 := by omega
          rcases h3 with h | h | h <;> simp [h, ha.1]
        · have h0 : n a = 0 := by
            by_cases haV : a ∈ V
            · have haA : a ∈ A := by
                by_contra hc'
                exact ha (Finset.mem_sdiff.2 ⟨haV, hc'⟩)
              exact (mem_filter.1 (hAZ haA)).2
            · exact hn'.2 a haV
          rw [if_neg ha, h0, if_neg (by simp [h0])]
          simp
      rw [prod_congr rfl fun a _ => h1 a, prod_ite_mem, univ_inter, prod_const]
      rfl
    by_cases hpar : sz n % 2 = 0
    swap
    · rw [haf_odd A0 hpar, hF]
      simp [haf_odd A0 hpar]
    have hcard : (V \ A).card = (cnt V n 0 - A.card) + cnt V n 1 + cnt V n 2 := by
      rw [card_sdiff_of_subset hA]; omega
    have hsz : sz (two (V \ A) - n) = 2 * (cnt V n 0 - A.card + cnt V n 1 / 2) := by
      have h1 : sz (two (V \ A) - n) + sz n = sz (two (V \ A)) := by
        unfold sz
        rw [← sum_add_distrib]
        refine sum_congr rfl fun a _ => ?_
        have h2 : n a ≤ two (V \ A) a := by
          have h3 : n ∈ Fintype.piFinset (fun a => range (two (V \ A) a + 1)) := by
            rw [hset]; exact mem_filter.2 ⟨hn, hAZ⟩
          have := mem_range.1 (Fintype.mem_piFinset.1 h3 a)
          omega
        simp only [Pi.sub_apply]; omega
      rw [sz_two, hcard] at h1
      omega
    have hD : haf (fun _ _ : Fin N => (1 : ℂ)) (two (V \ A) - n) =
        ((2 * (cnt V n 0 - A.card + cnt V n 1 / 2) - 1).doubleFactorial : ℂ) := by
      rw [haf_one, hsz, dfm, if_pos (by omega)]
    rw [hD, hch, hF, hcard]
    dsimp only
    have h0 : cnt V n 0 = (cnt V n 0 - A.card) + A.card := by omega
    set z' := cnt V n 0 - A.card with hz'
    rw [h0, pow_add (1 / 2 : ℂ), pow_add, pow_add]
    have e1 : (-(1 / 2) : ℂ) ^ A.card = (-1) ^ A.card * (1 / 2) ^ A.card := by
      rw [← mul_pow]; congr 1; ring
    rw [e1]
    simp only [div_pow, one_pow]
    field_simp
  rw [sum_congr rfl hL, hR]
  refine sum_comm' fun A n => ?_
  rw [mem_filter, mem_powerset, mem_powerset]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.1.trans (filter_subset _ _), h.2, h.1⟩⟩

/-! ## The value of `Qv` -/

/-- The site function `1 + w + (x-1)/(4x) w²`. -/
def qc (x : ℂ) : ℕ → ℂ := fun m => if m = 0 then 1 else if m = 1 then 1 else if m = 2 then (x - 1) / (4 * x) else 0

def dlt : ℕ → ℂ := Pi.single 0 1

def phiq (x : ℂ) (V : Finset (Fin N)) : Fin N → ℕ → ℂ := fun a => if a ∈ V then qc x else dlt

lemma E_phiq (W : Fin N → Fin N → ℂ) (x : ℂ) (V : Finset (Fin N)) :
    E W (phiq x V) = ∑ n ∈ pts V, (∏ a, phiq x V a (n a)) * haf W n := by
  refine tsum_eq_sum fun n hn => ?_
  have : ∃ a, phiq x V a (n a) = 0 := by
    by_contra h
    push Not at h
    refine hn (mem_pts.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
    · have := h a
      simp only [phiq, if_pos ha, qc] at this
      split_ifs at this with h0 h1 h2 <;> first | omega | exact absurd rfl this
    · have := h a
      simp only [phiq, if_neg ha, dlt] at this
      by_contra h0
      exact this (Pi.single_eq_of_ne h0 _)
  obtain ⟨a, ha⟩ := this
  rw [prod_eq_zero (mem_univ a) ha, zero_mul]

lemma prod_phiq {x : ℂ} {V : Finset (Fin N)} {n : Fin N → ℕ} (h : n ∈ pts V) :
    ∏ a, phiq x V a (n a) = ((x - 1) / (4 * x)) ^ cnt V n 2 := by
  have h' := mem_pts.1 h
  have : ∀ a, phiq x V a (n a) = if a ∈ V.filter (fun a => n a = 2) then (x - 1) / (4 * x) else 1 := by
    intro a
    unfold phiq
    by_cases ha : a ∈ V
    · have := h'.1 a ha
      have h3 : n a = 0 ∨ n a = 1 ∨ n a = 2 := by omega
      rcases h3 with h3 | h3 | h3 <;> simp [ha, h3, qc]
    · rw [if_neg ha, h'.2 a ha, if_neg (by simp [ha])]
      simp [dlt]
  rw [prod_congr rfl fun a _ => this a, prod_ite_mem, univ_inter, prod_const]
  rfl

lemma eval_Qv (B : Fin N → Fin N → ℂ) (x : ℂ) (hx : x ≠ 0) (hx1 : x - 1 ≠ 0) (V : Finset (Fin N)) :
    (Qv B V).eval x = ((x - 1) / 2) ^ V.card * E (fun a b => 4 * x / (x - 1) ^ 2 * B a b) (phiq x V) := by
  rw [E_phiq, mul_sum]
  unfold Qv
  rw [eval_finsetSum]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hc, hs⟩ := card_eq_cnt hn
  rw [prod_phiq hn, haf_smul]
  simp only [eval_mul, Polynomial.eval_C, eval_pow, eval_sub, Polynomial.eval_X, eval_one]
  by_cases hpar : sz n % 2 = 0
  swap
  · rw [haf_odd B hpar]; ring
  obtain ⟨h, hh⟩ : ∃ h, cnt V n 1 = 2 * h := ⟨cnt V n 1 / 2, by omega⟩
  have e1 : sz n / 2 = h + cnt V n 2 := by omega
  have e2 : cnt V n 1 / 2 = h := by omega
  rw [e1, e2, hc, hh]
  set z := cnt V n 0
  set w := cnt V n 2
  have k1 : ((x - 1) / 2) ^ (2 * h) * (4 * x / (x - 1) ^ 2) ^ h = x ^ h := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp
    ring
  have k2 : ((x - 1) / 2) ^ w * (4 * x / (x - 1) ^ 2) ^ w * ((x - 1) / (4 * x)) ^ w = (1 / 2) ^ w := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  have k3 : (x - 1) ^ z * (1 / 2) ^ z = ((x - 1) / 2) ^ z := by
    rw [← mul_pow]; congr 1; ring
  rw [pow_add, pow_add, pow_add]
  linear_combination (haf B n * (1 / 2) ^ w * x ^ h) * k3 -
    (((x - 1) / 2) ^ z * haf B n * (((x - 1) / 2) ^ w * (4 * x / (x - 1) ^ 2) ^ w *
      ((x - 1) / (4 * x)) ^ w)) * k1 - (((x - 1) / 2) ^ z * haf B n * x ^ h) * k2

/-! ## The tilt -/

/-- `E_conv` with site functions which depend on the site. -/
lemma E_conv_sites {W : Fin N → Fin N → ℂ} {δ ρ : ℝ} (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (f : Fin N → ℕ → ℂ) (w : ℕ → ℂ) (hf : ∀ a, Adm2 ρ (f a))
    (hw : Adm2 ρ w) :
    E W (fun a => conv (f a) w) = ∑' n : Fin N → ℕ, (∏ a, f a (n a)) * mom W w n := by
  set F : (Fin N → ℕ) × (Fin N → ℕ) → ℂ :=
    fun x => (∏ a, f a (x.1 a)) * ((∏ a, w (x.2 a)) * haf W (x.1 + x.2)) with hF
  have hs : Summable F := OneFactorizations.ClusterExpansion.summable_pair hδ hW hρ (f := f)
    (w := fun _ => w) hf (fun _ => hw)
  have h1 : ∑' x, F x = ∑' n : Fin N → ℕ, (∏ a, f a (n a)) * mom W w n := by
    rw [hs.tsum_prod]
    refine tsum_congr fun n => ?_
    unfold mom
    rw [← tsum_mul_left]
  rw [← h1]
  unfold E
  set A : (Fin N → ℕ) → Finset ((Fin N → ℕ) × (Fin N → ℕ)) :=
    fun m => Fintype.piFinset (fun a => antidiagonal (m a)) |>.image
      fun q => (fun a => (q a).1, fun a => (q a).2) with hA
  have hmem : ∀ m x, x ∈ A m ↔ x.1 + x.2 = m := by
    intro m x
    simp only [hA, mem_image, Fintype.mem_piFinset, HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact funext hq
    · intro h
      exact ⟨fun a => (x.1 a, x.2 a), fun a => congrFun h a, rfl⟩
  rw [OneFactorizations.ClusterExpansion.tsum_fibres (fun x => x.1 + x.2) F hs A hmem]
  refine tsum_congr fun m => ?_
  unfold conv
  rw [prod_univ_sum, hA]
  dsimp only
  rw [sum_image, sum_mul]
  · refine sum_congr rfl fun q hq => ?_
    have h : (fun a => (q a).1) + (fun a => (q a).2) = m := by
      funext a
      exact HasAntidiagonal.mem_antidiagonal.1 (Fintype.mem_piFinset.1 hq a)
    simp only [hF, h, prod_mul_distrib]
    ring
  · intro q _ q' _ h
    funext a
    exact Prod.ext (congrFun (congrArg Prod.fst h) a) (congrFun (congrArg Prod.snd h) a)

/-- A sequence with `‖f m‖ ≤ A B^m / √m!`. -/
def Gev (A B : ℝ) (f : ℕ → ℂ) : Prop := ∀ m, ‖f m‖ ≤ A * B ^ m / Real.sqrt m.factorial

lemma Gev.adm2 {A B ρ : ℝ} {f : ℕ → ℂ} (h : Gev A B f) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (h1 : 2 * (ρ * B) < 1) :
    Adm2 ρ f := by
  have hA : 0 ≤ A := by
    have h0 := (norm_nonneg _).trans (h 0)
    simpa using h0
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (mul_nonneg (norm_nonneg _)
    (beta_nonneg hρ _)) (by positivity)) (fun m => ?_)
    ((summable_geometric_of_lt_one (by positivity) h1).mul_left A)
  have hs : Real.sqrt m.factorial ≠ 0 := by
    have : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    exact (Real.sqrt_pos.2 this).ne'
  unfold beta
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h m)
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ _))) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow]; field_simp

lemma hseq_bound {l : ℂ} (hl : ‖l‖ ≤ 1) : Gev 1 2 (hseq l) := by
  have key : ∀ m, ‖hseq l m‖ ≤ 1 * 2 ^ m / Real.sqrt m.factorial ∧
      ‖hseq l (m + 1)‖ ≤ 1 * 2 ^ (m + 1) / Real.sqrt (m + 1).factorial := by
    intro m
    induction m with
    | zero => constructor <;> simp [hseq]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      set b := (1 : ℝ) * 2 ^ m / Real.sqrt m.factorial with hb
      have hb0 : 0 ≤ b := by positivity
      set p := Real.sqrt ((m : ℝ) + 1) with hp
      set q := Real.sqrt ((m : ℝ) + 2) with hq
      have hp0 : 0 < p := Real.sqrt_pos.2 (by positivity)
      have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
      have hp2 : p * p = m + 1 := Real.mul_self_sqrt (by positivity)
      have hq2 : q * q = m + 2 := Real.mul_self_sqrt (by positivity)
      have hf : (0 : ℝ) < Real.sqrt m.factorial := by
        have : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
        exact Real.sqrt_pos.2 this
      have h1 : Real.sqrt (m + 1).factorial = p * Real.sqrt m.factorial := by
        rw [hp, ← Real.sqrt_mul (by positivity), Nat.factorial_succ]; push_cast; rfl
      have h2 : Real.sqrt (m + 1 + 1).factorial = q * p * Real.sqrt m.factorial := by
        rw [mul_assoc, ← h1, hq, ← Real.sqrt_mul (by positivity), Nat.factorial_succ (m + 1)]
        congr 1; push_cast; ring
      have e1 : 1 * 2 ^ (m + 1) / Real.sqrt (m + 1).factorial = 2 * b / p := by
        rw [h1, hb, pow_succ]; field_simp
      have e2 : 1 * 2 ^ (m + 1 + 1) / Real.sqrt (m + 1 + 1).factorial = 4 * b / (q * p) := by
        rw [h2, hb, pow_succ, pow_succ]; field_simp; ring
      have hn : ‖(m : ℂ) + 2‖ = q * q := by
        rw [hq2]; exact_mod_cast Complex.norm_natCast (m + 2)
      rw [e2, hseq, norm_div, hn]
      have h3 : ‖-hseq l (m + 1) + l * hseq l m‖ ≤ 2 * b / p + b := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_neg, ← e1]; exact ih.2
        · rw [norm_mul]
          exact (mul_le_mul hl ih.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
      have h4 : (2 * b / p + b) * (q * p) = b * q * (2 + p) := by field_simp
      rw [h4]
      have h5 : 2 + p ≤ 4 * q := by
        have hpq : p ≤ q := Real.sqrt_le_sqrt (by linarith)
        have h1q : 1 ≤ q := Real.one_le_sqrt.2 (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
        linarith
      have := mul_le_mul_of_nonneg_left h5 (mul_nonneg hb0 hq0.le)
      linear_combination this
  exact fun m => (key m).1

lemma Gev.mono {A A' B B' : ℝ} {f : ℕ → ℂ} (h : Gev A B f) (hA : A ≤ A') (hB : B ≤ B') (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) : Gev A' B' f := fun m =>
  (h m).trans (div_le_div_of_nonneg_right (mul_le_mul hA (pow_le_pow_left₀ hB0 hB m) (by positivity)
    (hA0.trans hA)) (Real.sqrt_nonneg _))

/-- Product with a polynomial of degree two. -/
def quad (c : ℂ) : ℕ → ℂ := fun m => if m = 0 then 1 else if m = 1 then 1 else if m = 2 then c else 0

lemma conv_quad (c : ℂ) (f : ℕ → ℂ) (m : ℕ) : conv (quad c) f m =
    f m + (if 1 ≤ m then f (m - 1) else 0) + if 2 ≤ m then c * f (m - 2) else 0 := by
  unfold conv
  rw [Nat.sum_antidiagonal_eq_sum_range_succ fun i j => quad c i * f j]
  rcases m with _ | _ | m
  · simp [quad]
  · simp [quad, sum_range_succ]
  · have h : ∑ k ∈ range (m + 1 + 1).succ, quad c k * f (m + 1 + 1 - k) =
        ∑ k ∈ range 3, quad c k * f (m + 1 + 1 - k) := by
      refine (sum_subset (range_mono (by omega)) fun k _ hk => ?_).symm
      rw [mem_range, not_lt] at hk
      rw [quad, if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
    rw [h]
    simp [sum_range_succ, quad]

lemma Gev.conv_quad {A B : ℝ} {f : ℕ → ℂ} {c : ℂ} (h : Gev A B f) (hB : 1 ≤ B) (hc : ‖c‖ ≤ 1) :
    Gev (3 * A) (2 * B) (conv (quad c) f) := by
  intro m
  have hA : 0 ≤ A := by
    have h0 := (norm_nonneg _).trans (h 0)
    simpa using h0
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  set T := A * (2 * B) ^ m / Real.sqrt m.factorial with hT
  have hsm : (0 : ℝ) < Real.sqrt m.factorial := by
    have : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    exact Real.sqrt_pos.2 this
  have key : ∀ k, k ≤ m → k ≤ 2 → ‖f (m - k)‖ ≤ T := by
    intro k hk hk2
    refine (h (m - k)).trans ?_
    have hfk : (m.factorial : ℝ) ≤ (m - k).factorial * (2 ^ m) ^ 2 := by
      have h1 : m.factorial ≤ (m - k).factorial * (2 ^ m) ^ 2 := by
        rw [← Nat.factorial_mul_descFactorial hk]
        refine Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow m k).trans ?_)
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · have : k = 0 := by omega
          simp [this, h0]
        · exact (Nat.pow_le_pow_right h0 hk2).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
      exact_mod_cast h1
    have hsk : Real.sqrt m.factorial ≤ Real.sqrt (m - k).factorial * 2 ^ m := by
      refine (Real.sqrt_le_sqrt hfk).trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    have hsmk : (0 : ℝ) < Real.sqrt (m - k).factorial := by
      have : (0 : ℝ) < (m - k).factorial := by exact_mod_cast (m - k).factorial_pos
      exact Real.sqrt_pos.2 this
    rw [hT, div_le_div_iff₀ hsmk hsm, mul_pow]
    have h7 : B ^ (m - k) ≤ B ^ m := pow_le_pow_right₀ hB (Nat.sub_le _ _)
    have h8 := mul_le_mul (mul_le_mul_of_nonneg_left h7 hA) hsk hsm.le (mul_nonneg hA (pow_nonneg hB0 _))
    refine h8.trans_eq ?_
    ring
  have hT0 : 0 ≤ T := by positivity
  rw [TwoFactorizations.conv_quad]
  have e : 3 * A * (2 * B) ^ m / Real.sqrt m.factorial = T + T + T := by rw [hT]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · simpa using key 0 (Nat.zero_le _) (Nat.zero_le _)
  · split_ifs with h1
    · exact key 1 h1 one_le_two
    · simpa using hT0
  · split_ifs with h1
    · rw [norm_mul]
      exact (mul_le_mul hc (key 2 h1 le_rfl) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa using hT0

lemma useq_eq (x : ℂ) : useq x = conv (quad ((1 - x⁻¹) / 4)) (hseq (lam x)) := by
  funext m
  rw [conv_quad]
  rcases m with _ | _ | m
  · simp [useq, hseq]
  · simp [useq]
  · simp [useq]

lemma mk_hseq_mul (l r : ℂ) (hr : r ^ 2 = l) :
    PowerSeries.mk (hseq l) * PowerSeries.mk (fun k => gs k * r ^ k) = PowerSeries.mk en := by
  have dH : d⁄dX (PowerSeries.mk (hseq l)) =
      (PowerSeries.C l * PowerSeries.X - 1) * PowerSeries.mk (hseq l) := by
    ext m
    rw [PowerSeries.coeff_derivative, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rcases m with _ | m
    · simp [hseq]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, hseq]
      have : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
      have e : ((m + 1 : ℕ) : ℂ) + 1 = (m : ℂ) + 2 := by push_cast; ring
      rw [e, div_mul_cancel₀ _ this]; ring
  have dG : d⁄dX (PowerSeries.mk fun k => gs k * r ^ k) =
      -(PowerSeries.C l * (PowerSeries.X * PowerSeries.mk fun k => gs k * r ^ k)) := by
    ext m
    rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rcases m with _ | m
    · simp [gs]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, gs, ← hr]
      have : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
      have e : ((m + 1 : ℕ) : ℂ) + 1 = (m : ℂ) + 2 := by push_cast; ring
      rw [e, div_mul_eq_mul_div, div_mul_cancel₀ _ this]; ring
  set y := PowerSeries.mk (hseq l) * PowerSeries.mk (fun k => gs k * r ^ k) with hy
  have hd : d⁄dX y = -y := by
    rw [hy, Derivation.leibniz, dH, dG, smul_eq_mul, smul_eq_mul]
    ring
  ext m
  rw [PowerSeries.coeff_mk]
  induction m with
  | zero => simp [hy, en, hseq, gs, PowerSeries.coeff_mul]
  | succ m ih =>
    have h := congrArg (PowerSeries.coeff m) hd
    rw [PowerSeries.coeff_derivative, map_neg, ih] at h
    have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [← eq_div_iff h1] at h
    rw [h, en, en, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

lemma conv_scale (f g : ℕ → ℂ) (r : ℂ) (m : ℕ) :
    conv (fun k => f k / r ^ k) (fun k => g k / r ^ k) m = conv f g m / r ^ m := by
  unfold conv
  rw [sum_div]
  refine sum_congr rfl fun q hq => ?_
  rw [← HasAntidiagonal.mem_antidiagonal.1 hq, pow_add]
  ring

lemma conv_hseq_gs (l r : ℂ) (hr : r ^ 2 = l) (hr0 : r ≠ 0) (f : ℕ → ℂ) :
    conv (fun m => conv f (hseq l) m / r ^ m) gs = fun m => conv f en m / r ^ m := by
  have h : conv (conv f (hseq l)) (fun k => gs k * r ^ k) = conv f en := by
    have h1 : PowerSeries.mk (conv (conv f (hseq l)) fun k => gs k * r ^ k) =
        PowerSeries.mk (conv f en) := by
      rw [mk_conv, mk_conv, mk_conv, mul_assoc, mk_hseq_mul l r hr]
    funext m
    simpa using congrArg (PowerSeries.coeff m) h1
  have e : gs = fun k => (gs k * r ^ k) / r ^ k := by
    funext k
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hr0)]
  funext m
  conv_lhs => rw [e]
  rw [conv_scale, h]

end

end TwoFactorizations
