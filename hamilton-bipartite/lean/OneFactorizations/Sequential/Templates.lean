module

public import OneFactorizations.Sequential.Cycle

@[expose] public section

/-!
# The comparison of the Taylor polynomials

`Templates` states that the Taylor polynomial is a combination of subgraph counts; it is proved in
`Cumulants/Templates.lean`. Here it is used.
-/

namespace OneFactorizations.Sequential

open Finset Filter Equiv OneFactorizations
open scoped Classical Topology

noncomputable section

/-- The Taylor polynomial of degree `L` of `log W_G`, evaluated at `1` (as in `ZeroFree`). -/
def Ptaylor (L n j : ℕ) (G : SimpleGraph (Fin (2 * n))) : ℝ :=
  ∑ i ∈ Icc 1 L, iteratedDeriv i
    (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial

/-- On `j`-regular graphs the Taylor polynomial is a constant plus a finite
combination of injective counts of graphs containing a cycle, with coefficients
`O(N^(1-χ) j^(-e))` (`χ` components, `e` edges). -/
def Templates : Prop :=
  ∀ L : ℕ, ∃ (K : ℕ) (v : Fin K → ℕ) (F : ∀ i, SimpleGraph (Fin (v i))),
    (∀ i, Nonempty (Cyc (F i))) ∧
    (∀ i, v i + 1 ≤ (F i).edgeFinset.card + Nat.card (F i).ConnectedComponent) ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n → ∃ (κ : ℝ) (c : Fin K → ℝ),
      (∀ i, |c i| * ((2 * n : ℕ) : ℝ) ^ Nat.card (F i).ConnectedComponent *
          (j : ℝ) ^ (F i).edgeFinset.card ≤ C * (2 * n : ℕ)) ∧
      ∀ G ∈ regs (2 * n) j, Ptaylor L n j G = κ + ∑ i, c i * inj (F i) G

/-- The comparison of the two averages of the Taylor polynomial. -/
def TaylorComparison : Prop :=
  ∀ L : ℕ, ∃ (U : Finset Word) (C : ℝ), (∀ w ∈ U, w.Admissible) ∧ 0 ≤ C ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ T ∈ facts (2 * n) (dg n),
      ∑ j ∈ Ioc (bsize n) (dg n),
          (avgSub j T (Ptaylor L n j) - Emu (2 * n) j (Ptaylor L n j)) ≤
        ε + C / bsize n * ∑ w ∈ U, Xw w T

/-! ## The two main terms -/

lemma prod_one_sub (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ t ∈ s, 0 ≤ a t) (h1 : ∀ t ∈ s, a t ≤ 1) :
    |∏ t ∈ s, (1 - a t) - (1 - ∑ t ∈ s, a t)| ≤ (∑ t ∈ s, a t) ^ 2 := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have ih' := ih (fun t ht => h0 t (mem_insert_of_mem ht)) (fun t ht => h1 t (mem_insert_of_mem ht))
    have hx0 := h0 x (mem_insert_self _ _)
    have hx1 := h1 x (mem_insert_self _ _)
    have hS : 0 ≤ ∑ t ∈ s, a t := sum_nonneg fun t ht => h0 t (mem_insert_of_mem ht)
    rw [prod_insert hx, sum_insert hx]
    set P := ∏ t ∈ s, (1 - a t)
    set S := ∑ t ∈ s, a t
    have e : (1 - a x) * P - (1 - (a x + S)) = (P - (1 - S)) * (1 - a x) + S * a x := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hx1), abs_of_nonneg (mul_nonneg hS hx0)]
    have h2 := mul_le_mul ih' (show 1 - a x ≤ 1 by linarith) (sub_nonneg.2 hx1) (sq_nonneg S)
    nlinarith [sq_nonneg (a x), mul_nonneg hS hx0]

lemma sum_range_choose_two (i : ℕ) : ∑ t ∈ range i, (t : ℝ) = (i.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `Δ_i = p^i ∏_{t < i} (1 - t δ d / (d - t))`. -/
lemma Del_eq_prod {d j : ℕ} (hd : 0 < d) (hj : 0 < j) : ∀ i ≤ j, j ≤ d →
    Del d j i = ((j : ℝ) / d) ^ i *
      ∏ t ∈ range i, (1 - (t : ℝ) * (1 / j - 1 / d) * d / ((d : ℝ) - t)) := by
  intro i
  induction i with
  | zero => intro _ _; simp [Del]
  | succ i ih =>
    intro hi hjd
    have h1 : (i : ℝ) < d := by exact_mod_cast (by omega : i < d)
    have h2 : (d : ℝ) - i ≠ 0 := by linarith
    have h3 : (d : ℝ) ≠ 0 := by positivity
    have h4 : (j : ℝ) ≠ 0 := by positivity
    rw [Del_succ d j i (by omega) (by omega), ih (by omega) hjd, prod_range_succ, pow_succ]
    have e : ((j : ℝ) - i) / ((d : ℝ) - i)
        = (j : ℝ) / d * (1 - (i : ℝ) * (1 / j - 1 / d) * d / ((d : ℝ) - i)) := by
      field_simp
      ring
    rw [e]; ring

/-- Expansion of `Δ_i / p^i`. -/
lemma Del_expand {d j e i : ℕ} (he : 1 ≤ e) (hi : i ≤ e) (hje : 2 * e + 4 ≤ j) (hjd : j ≤ d) :
    ∃ r : ℝ, Del d j i = ((j : ℝ) / d) ^ i * r ∧ 0 ≤ r ∧ r ≤ 1 ∧
      |r - (1 - (i.choose 2 : ℝ) * (1 / j - 1 / d))| ≤ 6 * (e : ℝ) ^ 4 / (j : ℝ) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hj0 : 0 < j := by omega
  set δ : ℝ := 1 / j - 1 / d with hδ
  set a : ℕ → ℝ := fun t => (t : ℝ) * δ * d / ((d : ℝ) - t) with ha
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hdr : (j : ℝ) ≤ d := by exact_mod_cast hjd
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd0
  have hjer : 2 * (e : ℝ) + 4 ≤ j := by exact_mod_cast hje
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (one_div_le_one_div_of_le hjr hdr)
  have hδj : δ ≤ 1 / j := by
    have : (0 : ℝ) ≤ 1 / d := by positivity
    linarith
  have hat : ∀ t ∈ range i, 0 ≤ a t ∧ a t ≤ 2 * e / j ∧ |a t - t * δ| ≤ 2 * (e : ℝ) ^ 2 / j ^ 2 := by
    intro t ht
    rw [mem_range] at ht
    have hte : (t : ℝ) ≤ e := by exact_mod_cast (by omega : t ≤ e)
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hdt : (d : ℝ) / 2 ≤ (d : ℝ) - t := by linarith
    have hdt0 : (0 : ℝ) < (d : ℝ) - t := by linarith
    have hq : (d : ℝ) / ((d : ℝ) - t) ≤ 2 := by rw [div_le_iff₀ hdt0]; linarith
    have hq0 : (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) - t) := by positivity
    have e1 : a t = t * δ * ((d : ℝ) / ((d : ℝ) - t)) := by simp only [ha]; ring
    have htδ : (t : ℝ) * δ ≤ e * (1 / j) := mul_le_mul hte hδj hδ0 (by positivity)
    refine ⟨by rw [e1]; exact mul_nonneg (mul_nonneg ht0 hδ0) hq0, ?_, ?_⟩
    · rw [e1]
      refine (mul_le_mul htδ hq hq0 (by positivity)).trans_eq ?_
      ring
    · have e2 : a t - t * δ = t * δ * (t / ((d : ℝ) - t)) := by
        simp only [ha]; field_simp; ring
      rw [e2, abs_of_nonneg (mul_nonneg (mul_nonneg ht0 hδ0) (div_nonneg ht0 hdt0.le))]
      have h5 : (t : ℝ) / ((d : ℝ) - t) ≤ 2 * e / j := by
        rw [div_le_div_iff₀ hdt0 hjr]
        have h6 := mul_le_mul hte hdr hjr.le (by positivity : (0:ℝ) ≤ e)
        have h7 := mul_le_mul_of_nonneg_left hdt (by positivity : (0:ℝ) ≤ 2 * e)
        linarith
      refine (mul_le_mul htδ h5 (div_nonneg ht0 hdt0.le) (by positivity)).trans_eq ?_
      field_simp
  have h2ej : 2 * (e : ℝ) / j ≤ 1 := by rw [div_le_one hjr]; linarith
  have hS0 : 0 ≤ ∑ t ∈ range i, a t := sum_nonneg fun t ht => (hat t ht).1
  have hir : (i : ℝ) ≤ e := by exact_mod_cast hi
  have hS : ∑ t ∈ range i, a t ≤ 2 * (e : ℝ) ^ 2 / j := by
    refine (sum_le_sum fun t ht => (hat t ht).2.1).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hir (by positivity)).trans_eq ?_
    ring
  refine ⟨∏ t ∈ range i, (1 - a t), Del_eq_prod hd0 hj0 i (by omega) hjd, ?_, ?_, ?_⟩
  · exact prod_nonneg fun t ht => sub_nonneg.2 ((hat t ht).2.1.trans h2ej)
  · refine prod_le_one₀ (fun t ht => sub_nonneg.2 ((hat t ht).2.1.trans h2ej)) fun t ht => ?_
    linarith [(hat t ht).1]
  · have h1 := prod_one_sub (range i) a (fun t ht => (hat t ht).1)
      (fun t ht => (hat t ht).2.1.trans h2ej)
    have h2 : |∑ t ∈ range i, a t - (i.choose 2 : ℝ) * δ| ≤ 2 * (e : ℝ) ^ 3 / j ^ 2 := by
      rw [← sum_range_choose_two, sum_mul, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t ht => (hat t ht).2.2).trans ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hir (by positivity)).trans_eq ?_
      ring
    have h3 : (∑ t ∈ range i, a t) ^ 2 ≤ 4 * (e : ℝ) ^ 4 / j ^ 2 := by
      refine (pow_le_pow_left₀ hS0 hS 2).trans_eq ?_
      ring
    have h4 : 2 * (e : ℝ) ^ 3 / j ^ 2 ≤ 2 * (e : ℝ) ^ 4 / j ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := pow_le_pow_right₀ her (show 3 ≤ 4 by norm_num)
      linarith
    have h5 : 6 * (e : ℝ) ^ 4 / j ^ 2 = 4 * (e : ℝ) ^ 4 / j ^ 2 + 2 * (e : ℝ) ^ 4 / j ^ 2 := by
      ring
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

/-- The two main terms of the colour computation agree with the expansion under `μ_j`. -/
lemma main_terms {d j e : ℕ} (he : 1 ≤ e) (hje : 2 * e + 4 ≤ j) (hjd : j ≤ d) {D ι : ℝ}
    (hD : 0 ≤ D) (hDe : D ≤ (e : ℝ) ^ 2) (hDι : D + ι = (e.choose 2 : ℝ)) :
    |Del d j e + D / ((d : ℝ) - 2) * (Del d j (e - 1) - Del d j e) -
        ((j : ℝ) / d) ^ e * (1 - ι * (1 / j - 1 / d))| ≤
      29 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * ((j : ℝ) / d) ^ e := by
  obtain ⟨r, hr, hr0, hr1, hrb⟩ := Del_expand (i := e) he le_rfl hje hjd
  obtain ⟨r', hr', hr0', hr1', hrb'⟩ := Del_expand (i := e - 1) he (Nat.sub_le _ _) hje hjd
  have hj0 : 0 < j := by omega
  set δ : ℝ := 1 / j - 1 / d with hδ
  set p : ℝ := (j : ℝ) / d with hp
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hdr : (j : ℝ) ≤ d := by exact_mod_cast hjd
  have hdp : (0 : ℝ) < d := lt_of_lt_of_le hjr hdr
  have hjer : 2 * (e : ℝ) + 4 ≤ j := by exact_mod_cast hje
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hp0 : 0 < p := div_pos hjr hdp
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (one_div_le_one_div_of_le hjr hdr)
  have hδj : δ ≤ 1 / j := by
    have : (0 : ℝ) ≤ 1 / d := by positivity
    linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hde : (0 : ℝ) < (d : ℝ) - e + 1 := by linarith
  set q : ℝ := (d : ℝ) ^ 2 / (((d : ℝ) - e + 1) * ((d : ℝ) - 2)) with hq
  have hsecond : (Del d j (e - 1) - Del d j e) / ((d : ℝ) - 2) = p ^ e * (δ * r' * q) := by
    have h1 := Del_succ d j (e - 1) (by omega) (by omega)
    rw [show e - 1 + 1 = e by omega, Nat.cast_sub he, Nat.cast_one] at h1
    have h2 : (d : ℝ) - ((e : ℝ) - 1) = (d : ℝ) - e + 1 := by ring
    have hpow : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
    rw [h1, hr', h2, hpow, hq, hδ, hp]
    have h3 : (j : ℝ) ≠ 0 := hjr.ne'
    have h4 : (d : ℝ) ≠ 0 := hdp.ne'
    have h5 := hde.ne'
    have h6 := hd2.ne'
    field_simp
    ring
  have hq1 : |q - 1| ≤ 8 * ((e : ℝ) + 1) / d := by
    have hden : (d : ℝ) / 2 * ((d : ℝ) / 2) ≤ ((d : ℝ) - e + 1) * ((d : ℝ) - 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) hde.le
    have e1 : q - 1 = ((d : ℝ) * ((e : ℝ) + 1) - 2 * e + 2) /
        (((d : ℝ) - e + 1) * ((d : ℝ) - 2)) := by
      rw [hq, div_sub_one (mul_pos hde hd2).ne']
      congr 1
      ring
    have hde' : (e : ℝ) ≤ d := by linarith
    have hnum : 0 ≤ (d : ℝ) * ((e : ℝ) + 1) - 2 * e + 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ d by linarith)
        (show (0:ℝ) ≤ e by positivity)]
    rw [e1, abs_of_nonneg (div_nonneg hnum (mul_pos hde hd2).le), div_le_div_iff₀ (mul_pos hde hd2) hdp]
    have h2 : (d : ℝ) * ((e : ℝ) + 1) - 2 * e + 2 ≤ 2 * d * ((e : ℝ) + 1) := by
      nlinarith [mul_nonneg hdp.le (show (0:ℝ) ≤ e by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 hdp.le
    have h4 := mul_le_mul_of_nonneg_left hden (show (0:ℝ) ≤ 8 * ((e : ℝ) + 1) by positivity)
    nlinarith
  have hrq : |r' * q - 1| ≤ 23 * (e : ℝ) ^ 4 / j := by
    have h1 : |r' - 1| ≤ 7 * (e : ℝ) ^ 4 / j := by
      have hc : (((e - 1).choose 2 : ℕ) : ℝ) ≤ (e : ℝ) ^ 2 := by
        exact_mod_cast (Nat.choose_le_pow (e - 1) 2).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
      have h2 : ((e - 1).choose 2 : ℝ) * δ ≤ (e : ℝ) ^ 4 / j := by
        refine (mul_le_mul hc hδj hδ0 (by positivity)).trans ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ her (by norm_num)) hjr.le
      have h3 : 6 * (e : ℝ) ^ 4 / j ^ 2 ≤ 6 * (e : ℝ) ^ 4 / j := by
        refine div_le_div_of_nonneg_left (by positivity) hjr ?_
        nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ j by linarith) hjr.le]
      have h4 : 7 * (e : ℝ) ^ 4 / j = 6 * (e : ℝ) ^ 4 / j + (e : ℝ) ^ 4 / j := by ring
      have h5 : 0 ≤ ((e - 1).choose 2 : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
      have h6 : 0 ≤ (e : ℝ) ^ 4 / j := by positivity
      rw [abs_le] at hrb' ⊢
      constructor <;> linarith
    have h7 : |r' * (q - 1)| ≤ 16 * (e : ℝ) ^ 4 / j := by
      rw [abs_mul, abs_of_nonneg hr0']
      refine (mul_le_of_le_one_left (abs_nonneg _) hr1').trans (hq1.trans ?_)
      have h8 : 8 * ((e : ℝ) + 1) ≤ 16 * (e : ℝ) ^ 4 := by
        have := pow_le_pow_right₀ her (show 1 ≤ 4 by norm_num)
        rw [pow_one] at this
        linarith
      exact (div_le_div_of_nonneg_right h8 hdp.le).trans
        (div_le_div_of_nonneg_left (by positivity) hjr hdr)
    have e1 : r' * q - 1 = (r' - 1) + r' * (q - 1) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add h1 h7).trans_eq ?_)
    ring
  have hfirst : Del d j e = p ^ e * r := hr
  have e1 : Del d j e + D / ((d : ℝ) - 2) * (Del d j (e - 1) - Del d j e) -
        p ^ e * (1 - ι * δ) =
      p ^ e * ((r - (1 - (e.choose 2 : ℝ) * δ)) + D * δ * (r' * q - 1)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, hsecond, hfirst, ← hDι]
    ring
  rw [e1, abs_mul, abs_of_pos (pow_pos hp0 _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos hp0 _).le
  have h9 : |D * δ * (r' * q - 1)| ≤ 23 * (e : ℝ) ^ 6 / j ^ 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hD hδ0)]
    refine (mul_le_mul (mul_le_mul hDe hδj hδ0 (by positivity)) hrq (abs_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  have h10 : 6 * (e : ℝ) ^ 4 / j ^ 2 ≤ 6 * (e : ℝ) ^ 6 / j ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := pow_le_pow_right₀ her (show 4 ≤ 6 by norm_num)
    linarith
  have h11 : 29 * (e : ℝ) ^ 6 / j ^ 2 = 6 * (e : ℝ) ^ 6 / j ^ 2 + 23 * (e : ℝ) ^ 6 / j ^ 2 := by
    ring
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## One graph of the family -/

variable {v : ℕ} (F : SimpleGraph (Fin v))

/-- The admissible words attached to the patterns of the cycle `γ`. -/
def Uw (γ : Cyc F) : Finset Word :=
  ((range (F.edgeFinset.card - 1)).biUnion fun ν =>
    (univ : Finset (F.edgeFinset → Fin ν)).image (word γ)).filter Word.Admissible

def npat : ℕ := ∑ ν ∈ range (F.edgeFinset.card - 1), Fintype.card (F.edgeFinset → Fin ν)

set_option maxHeartbeats 1000000 in
lemma per_graph (γ : Cyc F) (hF : v + 1 ≤ F.edgeFinset.card + Nat.card F.ConnectedComponent)
    (inc : InclusionExpansion) {C0 : ℝ} (hC0 : 0 ≤ C0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
      ∀ T ∈ facts (2 * n) (dg n), ∀ c : ℝ,
        |c| * ((2 * n : ℕ) : ℝ) ^ Nat.card F.ConnectedComponent *
          (j : ℝ) ^ F.edgeFinset.card ≤ C0 * (2 * n : ℕ) →
        |c| * |avgSub j T (inj F) - Emu (2 * n) j (inj F)| ≤
          D * (((j : ℝ) ^ 2)⁻¹ * (1 + ∑ w ∈ Uw F γ, Xw w T)
            + ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨CI, hI⟩ := inc v F
  set e := F.edgeFinset.card with he
  set χ := Nat.card F.ConnectedComponent with hχ
  have he1 : 1 ≤ e := card_pos.2 ⟨_, (cedge γ ⟨0, by have := γ.hm; omega⟩).2⟩
  have hχ1 : 1 ≤ χ := by
    have : Nonempty F.ConnectedComponent :=
      ⟨F.connectedComponentMk (γ.γ ⟨0, by have := γ.hm; omega⟩)⟩
    exact Nat.card_pos
  set A : ℝ := C0 * 2 ^ e * (29 * (e : ℝ) ^ 6 + max CI 0) with hA
  set B : ℝ := C0 * (1 + (e : ℝ) ^ 2) * (2 * npat F + npat F) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [hI, tendsto_bsize.eventually_ge_atTop (2 * e + 2 * γ.m + 4),
    eventually_gt_atTop 0] with n hn hb hn0
  intro j hbj hjd
  set d := dg n with hd
  intro T hT c hc
  have : NeZero (dg n) := ⟨by unfold dg; omega⟩
  have hTp : IsPartial T := mem_facts.1 hT
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fac (2 * n) (dg n), Φ.T = T :=
    ⟨⟨T, hTp, fun x y h => exists_colour hTp h⟩, rfl⟩
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hNdef
  set p : ℝ := (j : ℝ) / d with hp
  have hje : 2 * e + 4 ≤ j := by omega
  have hdN : 2 * n = d + 1 := by change 2 * n = (2 * n - 1) + 1; omega
  have hN4 : 4 ≤ 2 * n := by omega
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hj0 : (0 : ℝ) < j := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hN0 : (0 : ℝ) < N := by rw [hNdef]; exact_mod_cast (by omega : 0 < 2 * n)
  have hNd : (N : ℝ) = d + 1 := by rw [hNdef, hdN]; push_cast; ring
  have hN1 : 1 ≤ N := by rw [hNd]; linarith
  have hp0 : 0 < p := div_pos hj0 hd0
  have hpd : pdens n j = p := rfl
  have hιD : (Dpairs F).card / 2 + ∑ x, ((F.degree x).choose 2 : ℝ) = (e.choose 2 : ℝ) := by
    have h := card_Dpairs F
    rw [Nat.cast_choose_two, he]
    linarith
  set ι : ℝ := ∑ x, ((F.degree x).choose 2 : ℝ) with hι
  set cnt : ℝ := (Fintype.card (Fin v ↪ Fin (2 * n)) : ℝ) with hcnt
  have hcntN : cnt ≤ N ^ v := by
    rw [hcnt, hNdef, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  set err : ℝ := ((j : ℝ) ^ 2)⁻¹ + N ^ (-(3 / 2 : ℝ)) with herr
  have herr0 : 0 ≤ err := by positivity
  -- the two sides
  set M : ℝ := Del d j e + ((Dpairs F).card : ℝ) / 2 / (((2 * n : ℕ) : ℝ) - 3) *
    (Del d j (e - 1) - Del d j e) with hM
  have h1 : avgSub j T (inj F) = cnt * M + ∑ φ : Fin v ↪ Fin (2 * n), brk Φ F j φ := by
    have h := avgSub_inj_decomp Φ F hjd hN4
    rw [hΦ] at h
    exact h
  have h2 : |cnt * M - cnt * (p ^ e * (1 - ι * (1 / j - 1 / d)))| ≤
      cnt * (29 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hcnt0]
    refine mul_le_mul_of_nonneg_left ?_ hcnt0
    have hDle : ((Dpairs F).card : ℝ) / 2 ≤ (e : ℝ) ^ 2 := by
      have : (Dpairs F).card ≤ e * e := by
        refine (card_filter_le _ _).trans ?_
        rw [offDiag_card, ← he]; omega
      have h' : ((Dpairs F).card : ℝ) ≤ (e : ℝ) ^ 2 := by rw [sq]; exact_mod_cast this
      linarith [sq_nonneg (e : ℝ)]
    have h3 : ((2 * n : ℕ) : ℝ) - 3 = (d : ℝ) - 2 := by rw [← hNdef, hNd]; ring
    rw [hM, h3]
    exact main_terms he1 hje hjd (by positivity) hDle hιD
  have h3 : |Emu (2 * n) j (inj F) - cnt * (p ^ e * (1 - ι * (1 / j - 1 / d)))| ≤
      cnt * (max CI 0 * err * p ^ e) := by
    have e1 : cnt * (p ^ e * (1 - ι * (1 / j - 1 / d)))
        = ∑ _φ : Fin v ↪ Fin (2 * n), p ^ e * (1 - ι * (1 / j - 1 / d)) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [Emu_inj, e1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e2 : cnt * (max CI 0 * err * p ^ e)
        = ∑ _φ : Fin v ↪ Fin (2 * n), max CI 0 * err * p ^ e := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [e2]
    refine sum_le_sum fun φ _ => ?_
    have h := hn j hbj hjd φ
    rw [hpd] at h
    have hpe := pow_pos hp0 e
    set E := Emu (2 * n) j (fun G => if F.map φ ≤ G then 1 else 0) with hE
    have e3 : E - p ^ e * (1 - ι * (1 / j - 1 / d))
        = (E / p ^ e - (1 - ι * (1 / j - 1 / d))) * p ^ e := by
      rw [sub_mul, div_mul_cancel₀ _ hpe.ne', mul_comm (p ^ e)]
    rw [e3, abs_mul, abs_of_pos hpe]
    refine mul_le_mul_of_nonneg_right (h.trans ?_) hpe.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) herr0
  -- the bracket
  set SX : ℝ := ∑ w ∈ Uw F γ, Xw w T with hSX
  have hSX0 : 0 ≤ SX := sum_nonneg fun w _ => Xw_nonneg _ _
  have h4 : |∑ φ : Fin v ↪ Fin (2 * n), brk Φ F j φ| ≤
      (1 + (e : ℝ) ^ 2) * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2) * ((2 * npat F + npat F) * (1 + SX))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h5 : ∑ φ : Fin v ↪ Fin (2 * n), |brk Φ F j φ| ≤ (1 + (e : ℝ) ^ 2) *
        ∑ ν ∈ range (e - 1),
          ((univ.filter fun φ : Fin v ↪ Fin (2 * n) => (used Φ F φ).card = ν).card : ℝ) * p ^ ν := by
      rw [mul_sum]
      have e1 : ∀ ν, (1 + (e : ℝ) ^ 2) *
          (((univ.filter fun φ : Fin v ↪ Fin (2 * n) => (used Φ F φ).card = ν).card : ℝ) * p ^ ν)
          = ∑ φ : Fin v ↪ Fin (2 * n),
            if (used Φ F φ).card = ν then (1 + (e : ℝ) ^ 2) * p ^ ν else 0 := by
        intro ν
        rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
      simp only [e1]
      rw [sum_comm]
      refine sum_le_sum fun φ _ => ?_
      rw [sum_ite_eq (range (e - 1))]
      refine (abs_brk_le Φ F hjd φ).trans ?_
      rw [← he]
      by_cases h : (used Φ F φ).card + 2 ≤ e
      · rw [if_pos h, if_pos (mem_range.2 (by omega))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Del_le_pow hjd (by omega) _ ?_
        exact (card_le_univ _).trans_eq (Fintype.card_fin _)
      · rw [if_neg h, if_neg (fun h' => h (by rw [mem_range] at h'; omega))]
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h6 : ∀ ν ∈ range (e - 1),
        ((univ.filter fun φ : Fin v ↪ Fin (2 * n) => (used Φ F φ).card = ν).card : ℝ) * p ^ ν ≤
          N ^ (χ - 1) * (j : ℝ) ^ (e - 2) *
            ((Fintype.card (F.edgeFinset → Fin ν) : ℝ) * (2 + SX)) := by
      intro ν hν
      rw [mem_range] at hν
      have hνd : ν ≤ d := by omega
      have h7 := card_used_le γ Φ hνd
      rw [← hχ, ← hNdef, hΦ] at h7
      have h8 : ∑ π ∈ univ.filter (fun π : F.edgeFinset → Fin ν => Proper γ π), Xw (word γ π) T
          ≤ (Fintype.card (F.edgeFinset → Fin ν) : ℝ) * (2 + SX) := by
        have h9 : ∀ π ∈ univ.filter (fun π : F.edgeFinset → Fin ν => Proper γ π),
            Xw (word γ π) T ≤ 2 + SX := by
          intro π hπ
          have hpr := (mem_filter.1 hπ).2
          by_cases ha : (word γ π).Admissible
          · have : Xw (word γ π) T ≤ SX := by
              refine single_le_sum (f := fun w => Xw w T) (fun w _ => Xw_nonneg _ _) ?_
              refine mem_filter.2 ⟨mem_biUnion.2 ⟨ν, mem_range.2 (by rw [← he]; omega),
                mem_image_of_mem _ (mem_univ π)⟩, ha⟩
            exact le_add_of_nonneg_of_le zero_le_two this
          · have := Xw_le_two hTp (word γ π) hdN γ.hm (word_adj γ π hpr) (word_surj γ π) ha
              (word_letters_le γ π) (by change 2 * γ.m + 1 ≤ d; omega)
            exact le_add_of_le_of_nonneg this hSX0
        refine (sum_le_card_nsmul _ _ _ h9).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_filter_le _ _
      have h10 : (d : ℝ) ^ ν * p ^ ν = (j : ℝ) ^ ν := by
        rw [← mul_pow, hp, mul_div_cancel₀ _ hd0.ne']
      have h11 : (j : ℝ) ^ ν ≤ (j : ℝ) ^ (e - 2) := pow_le_pow_right₀ hjr (by omega)
      refine (mul_le_mul_of_nonneg_right (h7.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
        (pow_nonneg hp0.le ν)).trans ?_
      have e1 : (d : ℝ) ^ ν * N ^ (χ - 1) * ((Fintype.card (F.edgeFinset → Fin ν) : ℝ) * (2 + SX))
          * p ^ ν = N ^ (χ - 1) * (j : ℝ) ^ ν *
            ((Fintype.card (F.edgeFinset → Fin ν) : ℝ) * (2 + SX)) := by
        rw [← h10]; ring
      rw [e1]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11 (by positivity))
        (by positivity)
    refine (sum_le_sum h6).trans ?_
    rw [← mul_sum, ← sum_mul]
    have e1 : ∑ ν ∈ range (e - 1), (Fintype.card (F.edgeFinset → Fin ν) : ℝ) = (npat F : ℝ) := by
      unfold npat; rw [Nat.cast_sum]
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (0 : ℝ) ≤ npat F := Nat.cast_nonneg _
    nlinarith [mul_nonneg this hSX0]
  -- collect
  have h12 : |avgSub j T (inj F) - Emu (2 * n) j (inj F)| ≤
      cnt * p ^ e * ((29 * (e : ℝ) ^ 6 + max CI 0) * err) +
        (1 + (e : ℝ) ^ 2) * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2) *
          ((2 * npat F + npat F) * (1 + SX))) := by
    have h13 : cnt * (29 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 * p ^ e) + cnt * (max CI 0 * err * p ^ e)
        ≤ cnt * p ^ e * ((29 * (e : ℝ) ^ 6 + max CI 0) * err) := by
      have h14 : 29 * (e : ℝ) ^ 6 / (j : ℝ) ^ 2 ≤ 29 * (e : ℝ) ^ 6 * err := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_add_of_nonneg_right (by positivity)
      have h15 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h14 (pow_nonneg hp0.le e)) hcnt0
      linarith
    rw [h1]
    rw [abs_le] at h2 h3 h4 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  -- the coefficient
  have hc' : |c| ≤ C0 * N / (N ^ χ * (j : ℝ) ^ e) := by
    rw [le_div_iff₀ (by positivity), ← mul_assoc]; exact hc
  have hNχ : N ^ χ = N ^ (χ - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel hχ1]
  have hc'' : |c| * (N ^ (χ - 1) * (j : ℝ) ^ e) ≤ C0 := by
    rw [hNχ] at hc
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) hc) hN0
    ring
  have h16 : |c| * (cnt * p ^ e) ≤ C0 * 2 ^ e := by
    have h17 : p ^ e * (N ^ e) ≤ (j : ℝ) ^ e * 2 ^ e := by
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg hp0.le hN0.le) ?_ e
      rw [hp, div_mul_eq_mul_div, div_le_iff₀ hd0]
      have : N ≤ 2 * d := by rw [hNd]; have : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
                             linarith
      nlinarith [mul_le_mul_of_nonneg_left this hj0.le]
    have h18 : N ^ v ≤ N ^ (χ - 1) * N ^ e := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hN1 (by omega)
    have h19 : cnt * p ^ e ≤ N ^ (χ - 1) * (j : ℝ) ^ e * 2 ^ e := by
      refine (mul_le_mul_of_nonneg_right (hcntN.trans h18) (pow_nonneg hp0.le e)).trans ?_
      have e1 : N ^ (χ - 1) * N ^ e * p ^ e = N ^ (χ - 1) * (p ^ e * N ^ e) := by ring
      rw [e1, mul_assoc]
      exact mul_le_mul_of_nonneg_left h17 (by positivity)
    refine (mul_le_mul_of_nonneg_left h19 (abs_nonneg c)).trans ?_
    have e2 : |c| * (N ^ (χ - 1) * (j : ℝ) ^ e * 2 ^ e)
        = |c| * (N ^ (χ - 1) * (j : ℝ) ^ e) * 2 ^ e := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right hc'' (by positivity)
  have h20 : |c| * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2)) ≤ C0 * ((j : ℝ) ^ 2)⁻¹ := by
    rcases Nat.lt_or_ge e 2 with h | h
    · -- impossible: a cycle has at least two distinct edges
      exfalso
      have hm := γ.hm
      have h0 : 0 < γ.m := by omega
      have h1' : 1 < γ.m := by omega
      have : cedge γ ⟨0, h0⟩ ≠ cedge γ ⟨1, h1'⟩ := by
        intro h'
        have h'' := congrArg Subtype.val h'
        have r0 : finRotate γ.m ⟨0, h0⟩ = ⟨1, h1'⟩ :=
          Fin.ext (by rw [rot_val]; exact Nat.mod_eq_of_lt h1')
        have r1 : finRotate γ.m ⟨1, h1'⟩ = ⟨2, by omega⟩ :=
          Fin.ext (by rw [rot_val]; exact Nat.mod_eq_of_lt (by omega : 2 < γ.m))
        simp only [cedge, r0, r1] at h''
        rcases Sym2.eq_iff.1 h'' with ⟨k, -⟩ | ⟨k, -⟩
        · exact absurd (Fin.mk.inj (γ.γ.injective k)) (by omega)
        · exact absurd (Fin.mk.inj (γ.γ.injective k)) (by omega)
      have := Fintype.one_lt_card_iff.2 ⟨_, _, this⟩
      rw [Fintype.card_coe, ← he] at this
      omega
    have e2 : (j : ℝ) ^ (e - 2) = (j : ℝ) ^ e * ((j : ℝ) ^ 2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel h]
    rw [e2, ← mul_assoc (N ^ (χ - 1)), ← mul_assoc |c|]
    exact mul_le_mul_of_nonneg_right hc'' (by positivity)
  refine (mul_le_mul_of_nonneg_left h12 (abs_nonneg c)).trans ?_
  have h21 : |c| * (cnt * p ^ e * ((29 * (e : ℝ) ^ 6 + max CI 0) * err)) ≤ A * err := by
    have := mul_le_mul_of_nonneg_right h16
      (show 0 ≤ (29 * (e : ℝ) ^ 6 + max CI 0) * err by positivity)
    rw [hA]
    linarith
  have h22 : |c| * ((1 + (e : ℝ) ^ 2) * (N ^ (χ - 1) * (j : ℝ) ^ (e - 2) *
      ((2 * npat F + npat F) * (1 + SX)))) ≤ B * (((j : ℝ) ^ 2)⁻¹ * (1 + SX)) := by
    have := mul_le_mul_of_nonneg_right h20
      (show 0 ≤ (1 + (e : ℝ) ^ 2) * ((2 * npat F + npat F) * (1 + SX)) by positivity)
    rw [hB]
    linarith
  rw [mul_add]
  refine (add_le_add h21 h22).trans ?_
  rw [herr]
  have h23 : 0 ≤ N ^ (-(3 / 2 : ℝ)) := by positivity
  have h24 : 0 ≤ ((j : ℝ) ^ 2)⁻¹ := by positivity
  have h25 := mul_nonneg hA0 (mul_nonneg h24 hSX0)
  have h26 := mul_nonneg hB0 h23
  nlinarith

/-! ## All the graphs, summed over the degrees -/

lemma colourGraphOn_regs {N d j : ℕ} {T : Fin d → Perm (Fin N)} (hT : IsPartial T)
    {S : Finset (Fin d)} (hS : S.card = j) : colourGraphOn T S ∈ regs N j := by
  rw [regs, mem_filter]
  refine ⟨mem_univ _, fun v => ?_⟩
  have e : univ.filter ((colourGraphOn T S).Adj v) = S.image fun i => T i v := by
    ext w
    rw [mem_filter, mem_image, colourGraphOn_adj hT]
    simp
  refine (congrArg card (show _ = S.image (fun i => T i v) from ?_)).trans ?_
  · convert e
  rw [card_image_of_injective, hS]
  intro a b h
  by_contra hab
  exact hT.2 hab v h

lemma sum_inv_sq {b d : ℕ} (hb : 0 < b) (hbd : b ≤ d) :
    ∑ j ∈ Ioc b d, ((j : ℝ) ^ 2)⁻¹ ≤ (b : ℝ)⁻¹ := by
  refine (sum_Ioc_inv_sq_le_sub (α := ℝ) hb.ne' hbd).trans ?_
  have : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  linarith

theorem taylorComparison (inc : InclusionExpansion) (tpl : Templates) : TaylorComparison := by
  intro L
  obtain ⟨K, v, F, hcyc, hF, C0, hC⟩ := tpl L
  have γ : ∀ i, Cyc (F i) := fun i => Classical.choice (hcyc i)
  have hpg := fun i => per_graph (F i) (γ i) (hF i) inc (le_max_right C0 0)
  choose D hD0 hD using hpg
  set U : Finset Word := univ.biUnion fun i => Uw (F i) (γ i) with hU
  set C : ℝ := ∑ i, D i with hCdef
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => hD0 i
  refine ⟨U, C, ?_, hC0, ?_⟩
  · intro w hw
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hw
    exact (mem_filter.1 hi).2
  intro ε hε
  have hN : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have hsmall : Tendsto (fun n => C / (bsize n : ℝ) + C * ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => C / (bsize n : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp tendsto_bsize).const_div_atTop _
    have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp hN).const_mul C
    simpa using h1.add h2
  filter_upwards [hC, eventually_all.2 hD, hsmall.eventually_le_const hε,
    tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hn hDn hsm hb hn0
  intro T hT
  have hTp : IsPartial T := mem_facts.1 hT
  set b := bsize n with hbdef
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hNdef
  set X : ℝ := ∑ w ∈ U, Xw w T with hX
  have hX0 : 0 ≤ X := sum_nonneg fun w _ => Xw_nonneg _ _
  have hbd : b ≤ dg n := bsize_le_dg hn0
  have hN0 : (0 : ℝ) < N := by rw [hNdef]; exact_mod_cast (by omega : 0 < 2 * n)
  have hstep : ∀ j ∈ Ioc b (dg n),
      avgSub j T (Ptaylor L n j) - Emu (2 * n) j (Ptaylor L n j) ≤
        C * (((j : ℝ) ^ 2)⁻¹ * (1 + X) + N ^ (-(3 / 2 : ℝ))) := by
    intro j hj
    rw [mem_Ioc] at hj
    obtain ⟨κ, c, hc, hP⟩ := hn j hj.1.le hj.2
    have hcard : (0 : ℝ) < (powersetCard j (univ : Finset (Fin (dg n)))).card := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hj.2
    have hR : (0 : ℝ) < (regs (2 * n) j).card := by
      have h := zbar_pos hn0 (j := j) (by omega) hj.2
      rcases Nat.eq_zero_or_pos (regs (2 * n) j).card with h0 | h0
      · unfold zbar Emu at h
        rw [h0, Nat.cast_zero, div_zero] at h
        exact absurd h (lt_irrefl _)
      · exact_mod_cast h0
    have h1 : avgSub j T (Ptaylor L n j) = κ + ∑ i, c i * avgSub j T (inj (F i)) := by
      have h : ∀ S ∈ powersetCard j (univ : Finset (Fin (dg n))),
          Ptaylor L n j (colourGraphOn T S) = κ + ∑ i, c i * inj (F i) (colourGraphOn T S) :=
        fun S hS => hP _ (colourGraphOn_regs hTp (mem_powersetCard.1 hS).2)
      unfold avgSub
      rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hcard.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    have h2 : Emu (2 * n) j (Ptaylor L n j) = κ + ∑ i, c i * Emu (2 * n) j (inj (F i)) := by
      unfold Emu
      rw [sum_congr rfl hP, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hR.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [h1, h2, add_sub_add_left_eq_sub, ← sum_sub_distrib, hCdef, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hci : |c i| * N ^ Nat.card (F i).ConnectedComponent * (j : ℝ) ^ (F i).edgeFinset.card
        ≤ max C0 0 * N :=
      (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le)
    have h3 := hDn i j hj.1.le hj.2 T hT (c i) hci
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) (by positivity)) le_rfl) (hD0 i))
    refine sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => Xw_nonneg _ _
    exact subset_biUnion_of_mem (fun i => Uw (F i) (γ i)) (mem_univ i)
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have h4 := sum_inv_sq (b := b) (d := dg n) (by omega) hbd
  have h5 : ((dg n - b : ℕ) : ℝ) * N ^ (-(3 / 2 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) := by
    have h6 : ((dg n - b : ℕ) : ℝ) ≤ N := by
      rw [hNdef]; exact_mod_cast (by unfold dg; omega : dg n - b ≤ 2 * n)
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq ?_
    conv_lhs => arg 1; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]; norm_num
  have h7 := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1 + X)) h5) hC0
  refine h7.trans ?_
  have e1 : C * ((b : ℝ)⁻¹ * (1 + X) + N ^ (-(1 / 2 : ℝ)))
      = (C / (b : ℝ) + C * N ^ (-(1 / 2 : ℝ))) + C / b * X := by ring
  rw [e1]
  exact add_le_add hsm le_rfl

end

end OneFactorizations.Sequential
