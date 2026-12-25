module

public import LargeDegrees.Hypotheses
public import BoundedDegree.Local.Cleaning.Degrees
public import OneFactorizations.Inclusion.Tail

@[expose] public section

/-!
# The spectral norm of a uniform regular graph (Lemma 5.1, at the threshold `√N log N`)

Binomial random graph of density `p = s/(N-1)`. The quadratic form of `A - pJ` at one vector `x` has a Gaussian tail
(Hoeffding: `tail_one`); a net of precision `N⁻²` and size `(3N²)^N` replaces all the unit vectors at the cost of `3`
(`round_quad`); the comparison `BoundedDegree.Local.regs_le_Gnp` with the uniform regular graph costs `N^(N+2)`, for every
`s ≤ N - 1`. The entropy factors are `e^{O(N log N)}`, negligible against `e^{-c N log² N}`.
From `OneFactorizations.Inclusion.Tail`: `hoeffding`, `bform`, `coef`, `net`.
-/

namespace LargeDegrees.RandomTail

open Finset BoundedDegree Spectral
open BoundedDegree.Local (Ed Gnp regs_le_Gnp)
open OneFactorizations.Inclusion (D wt hoeffding bform coef bform_eq sum_coef_sq net card_net round_net abs_entry_le)
open scoped Classical

noncomputable section

variable {N : ℕ}

lemma D_eq_Ed (N : ℕ) : D N = Ed N := by
  ext e
  simp [D, Ed, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top]

lemma quad_ite (H : SimpleGraph (Fin N)) (x : Fin N → ℝ) :
    quad H x = ∑ u, ∑ v, (if H.Adj u v then 1 else 0) * (x u * x v) := by
  simp only [quad, SimpleGraph.adjMatrix_apply]

/-- Union bound. -/
lemma sum_biUnion_le' {α β : Type*} [DecidableEq β] (M : Finset α) (F : α → Finset β) (w : β → ℝ)
    (hw : ∀ b, 0 ≤ w b) : ∑ b ∈ M.biUnion F, w b ≤ ∑ a ∈ M, ∑ b ∈ F a, w b := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert a M ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h2 := sum_union_inter (s₁ := F a) (s₂ := M.biUnion F) (f := w)
    have h3 : 0 ≤ ∑ b ∈ F a ∩ M.biUnion F, w b := sum_nonneg fun b _ => hw b
    linarith

/-- On the vectors of sum zero, `xᵀ A x = xᵀ (A - pJ) x`. -/
lemma quad_eq_bform {E : Finset (Sym2 (Fin N))} (hE : E ⊆ D N) (p : ℝ) (g : Fin N → ℝ) (hg : ∑ v, g v = 0) :
    quad (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) g = bform p g g E := by
  have h1 : quad (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) g
      = ∑ u, ∑ v, (g u * g v * ((if s(u, v) ∈ E then 1 else 0) - p) + p * (g u * g v)) := by
    rw [quad_ite]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : s(u, v) ∈ E
    · have hne : u ≠ v := by
        rintro rfl
        exact (mem_filter.1 (hE h)).2 rfl
      have hadj : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Adj u v :=
        (SimpleGraph.fromEdgeSet_adj _).2 ⟨by exact_mod_cast h, hne⟩
      rw [if_pos hadj, if_pos h]; ring
    · have hadj : ¬(SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Adj u v := fun c =>
        h (by exact_mod_cast ((SimpleGraph.fromEdgeSet_adj _).1 c).1)
      rw [if_neg hadj, if_neg h]; ring
  have h2 : ∑ u, ∑ v, p * (g u * g v) = 0 := by
    simp only [← mul_sum, hg, mul_zero, sum_const_zero]
  rw [h1]
  simp only [sum_add_distrib]
  rw [h2, add_zero]
  rfl

lemma quad_smul (G : SimpleGraph (Fin N)) (c : ℝ) (g : Fin N → ℝ) : quad G (fun v => c * g v) = c ^ 2 * quad G g := by
  unfold quad
  simp only [mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-! ## Rounding -/

lemma round_quad (hN : 2 ≤ N) (g : Fin N → ℝ) (hg : ∑ a, g a ^ 2 ≤ 1) :
    ∃ x ∈ net N, ∑ a, x a ^ 2 ≤ 1 + 3 / N ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ S : Finset (Sym2 (Fin N)), |bform p g g S| ≤ |bform p x x S| + 3 := by
  obtain ⟨x, hx, hc⟩ := round_net hN g hg
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set δ : ℝ := 1 / (N : ℝ) ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have g1 : ∀ a, |g a| ≤ 1 := fun a => by
    have : g a ^ 2 ≤ 1 :=
      (single_le_sum (f := fun a => g a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans hg
    exact (sq_le_one_iff_abs_le_one _).1 this
  have x1 : ∀ a, |x a| ≤ 5 / 4 := fun a => by
    have := abs_add_le (x a - g a) (g a)
    rw [sub_add_cancel] at this
    linarith [hc a, g1 a]
  refine ⟨x, hx, ?_, fun p hp0 hp1 S => ?_⟩
  · have h1 : ∀ a ∈ univ, x a ^ 2 ≤ g a ^ 2 + 3 * δ := by
      intro a _
      have e : x a ^ 2 = g a ^ 2 + 2 * (g a * (x a - g a)) + (x a - g a) ^ 2 := by ring
      have h2 : g a * (x a - g a) ≤ δ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        calc |g a| * |x a - g a| ≤ 1 * δ := mul_le_mul (g1 a) (hc a) (abs_nonneg _) zero_le_one
          _ = δ := one_mul _
      have h3 : (x a - g a) ^ 2 ≤ δ := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (hc a) 2
        nlinarith
      rw [e]; linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (N : ℝ) * (3 * δ) = 3 / N := by rw [hδ]; field_simp
    linarith
  · have h1 : bform p g g S - bform p x x S
        = ∑ a, ∑ b, (g a * g b - x a * x b) * ((if s(a, b) ∈ S then 1 else 0) - p) := by
      unfold bform
      simp only [← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    have h2 : |bform p g g S - bform p x x S| ≤ ∑ _a : Fin N, ∑ _b : Fin N, 3 * δ := by
      rw [h1]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun b _ => ?_))
      rw [abs_mul]
      have h3 := abs_entry_le hp0 hp1 (s(a, b) ∈ S)
      have h4 : |g a * g b - x a * x b| ≤ 3 * δ := by
        have e : g a * g b - x a * x b = -(g a * (x b - g b)) + -(x b * (x a - g a)) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_neg, abs_mul, abs_mul]
        have k1 := mul_le_mul (g1 a) (hc b) (abs_nonneg _) zero_le_one
        have k2 := mul_le_mul (x1 b) (hc a) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 4)
        linarith
      calc _ ≤ 3 * δ * 1 := mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    have h5 : ∑ _a : Fin N, ∑ _b : Fin N, 3 * δ = 3 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hδ]; field_simp
    rw [h5] at h2
    have h6 := abs_add_le (bform p g g S - bform p x x S) (bform p x x S)
    rw [sub_add_cancel] at h6
    linarith

/-- A large form on the vectors of sum zero gives a large form at a point of the net. -/
lemma exists_net (hN : 2 ≤ N) {E : Finset (Sym2 (Fin N))} (hE : E ⊆ D N) {p T : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ¬ SpecBound (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) T) :
    ∃ x ∈ (net N).filter (fun x => ∑ a, x a ^ 2 ≤ 1 + 3 / (N : ℝ)), T - 3 < |bform p x x E| := by
  unfold SpecBound at h
  push Not at h
  obtain ⟨g, hg0, hg⟩ := h
  set S := ∑ v, g v ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hSp : 0 < S := by
    rcases hS0.eq_or_lt with h0 | h0
    · exfalso
      have hz : ∀ v, g v = 0 := fun v => by
        have := (sum_eq_zero_iff_of_nonneg fun w (_ : w ∈ univ) => sq_nonneg (g w)).1 h0.symm v (mem_univ v)
        exact (pow_eq_zero_iff two_ne_zero).1 this
      have : quad (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) g = 0 := by simp [quad, hz]
      rw [this, ← h0] at hg
      simp at hg
    · exact h0
  have hsq : (√S)⁻¹ ^ 2 = S⁻¹ := by rw [inv_pow, Real.sq_sqrt hS0]
  have k1 : ∑ v, (√S)⁻¹ * g v = 0 := by rw [← mul_sum, hg0, mul_zero]
  have k2 : ∑ v, ((√S)⁻¹ * g v) ^ 2 ≤ 1 := by
    simp only [mul_pow, ← mul_sum, hsq]
    rw [← hS, inv_mul_cancel₀ hSp.ne']
  obtain ⟨x, hx, hx1, hx2⟩ := round_quad hN (fun v => (√S)⁻¹ * g v) k2
  refine ⟨x, mem_filter.2 ⟨hx, hx1⟩, ?_⟩
  have h1 := hx2 p hp0 hp1 E
  rw [← quad_eq_bform hE p _ k1, quad_smul, hsq, abs_mul, abs_of_nonneg (inv_nonneg.2 hS0)] at h1
  have h2 : T < S⁻¹ * |quad (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) g| := by
    rw [lt_inv_mul_iff₀ hSp, mul_comm]; exact hg
  linarith

/-! ## The tail at one vector -/

lemma wt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Sym2 (Fin N))) : 0 ≤ wt N p S := by
  have : 0 ≤ 1 - p := by linarith
  unfold wt; positivity

lemma tail_one {p a v : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (hv : 0 < v) {x : Fin N → ℝ}
    (hx : ∑ i, x i ^ 2 ≤ v) :
    ∑ S ∈ (D N).powerset.filter (fun S => a + v < |bform p x x S|), wt N p S
      ≤ 2 * Real.exp (-(a ^ 2 / (4 * v ^ 2))) := by
  set l : ℝ := a / (2 * v ^ 2) with hl
  have l0 : 0 ≤ l := by positivity
  have hX0 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set dev : Finset (Sym2 (Fin N)) → ℝ := fun S => (∑ e ∈ S, coef x x e) - p * ∑ e ∈ D N, coef x x e with hdev
  have hmgf : ∀ t : ℝ, t ^ 2 = l ^ 2 →
      ∑ S ∈ (D N).powerset, wt N p S * Real.exp (t * dev S) ≤ Real.exp (l ^ 2 * v ^ 2) := by
    intro t ht
    have h := hoeffding (N := N) hp0 hp1 (fun e => t * coef x x e)
    simp only [← mul_sum] at h
    have e : ∀ S : Finset (Sym2 (Fin N)), t * ∑ e ∈ S, coef x x e - p * (t * ∑ e ∈ D N, coef x x e) = t * dev S :=
      fun S => by simp only [hdev]; ring
    simp only [e] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    simp only [mul_pow, ← mul_sum, ht]
    have h1 := sum_coef_sq x x
    have h2 : (∑ i, x i ^ 2) * ∑ i, x i ^ 2 ≤ v * v := mul_le_mul hx hx hX0 hv.le
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 two_pos.le)) (sq_nonneg l)
    linarith
  have hA := hmgf l rfl
  have hB := hmgf (-l) (by ring)
  have mk : ∀ S ∈ (D N).powerset.filter (fun S => a + v < |bform p x x S|),
      wt N p S ≤ (wt N p S * Real.exp (l * dev S) + wt N p S * Real.exp (-l * dev S)) * Real.exp (-(l * a)) := by
    intro S hS
    rw [mem_filter, mem_powerset] at hS
    have h1 := bform_eq p x x hS.1
    have h2 : |bform p x x S| ≤ v + |dev S| := by
      rw [h1]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      have : ∑ i, x i * x i = ∑ i, x i ^ 2 := sum_congr rfl fun i _ => (sq (x i)).symm
      rw [this, abs_mul, abs_neg, abs_of_nonneg hp0, abs_of_nonneg hX0]
      exact (mul_le_of_le_one_left hX0 hp1).trans hx
    have h3 : a ≤ |dev S| := by linarith [hS.2]
    have h4 : Real.exp (l * a) ≤ Real.exp (l * dev S) + Real.exp (-l * dev S) := by
      have h5 := mul_le_mul_of_nonneg_left h3 l0
      have p1 := Real.exp_pos (l * dev S)
      have p2 := Real.exp_pos (-l * dev S)
      rcases abs_cases (dev S) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at h5
        linarith [Real.exp_le_exp.2 h5]
      · rw [h] at h5
        have : l * a ≤ -l * dev S := by linarith
        linarith [Real.exp_le_exp.2 this]
    rw [← mul_add, mul_assoc]
    refine le_mul_of_one_le_right (wt_nonneg hp0 hp1 S) ?_
    rw [Real.exp_neg]
    rw [← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact h4
  refine (sum_le_sum mk).trans ?_
  rw [← sum_mul]
  have h4 := sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun S => a + v < |bform p x x S|) (D N).powerset)
    (f := fun S => wt N p S * Real.exp (l * dev S) + wt N p S * Real.exp (-l * dev S))
    (fun S _ _ => add_nonneg (mul_nonneg (wt_nonneg hp0 hp1 S) (Real.exp_pos _).le)
      (mul_nonneg (wt_nonneg hp0 hp1 S) (Real.exp_pos _).le))
  have h5 := h4.trans (sum_add_distrib.trans_le (add_le_add hA hB))
  refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← two_mul, mul_assoc, ← Real.exp_add]
  congr 2
  rw [hl]; field_simp; ring

/-! ## The binomial graph, then the regular graph -/

lemma Gnp_tail (hN : 2 ≤ N) {p T : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hT : 4 + 3 / (N : ℝ) ≤ T) :
    Gnp N p (fun E : Finset (Sym2 (Fin N)) => ¬ SpecBound (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) T)
      ≤ (3 * (N : ℝ) ^ 2) ^ N * (2 * Real.exp (-((T - 4 - 3 / N) ^ 2 / (4 * (1 + 3 / (N : ℝ)) ^ 2)))) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set v : ℝ := 1 + 3 / N with hv
  have hv0 : 0 < v := by positivity
  set a : ℝ := T - 4 - 3 / N with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hav : a + v = T - 3 := by rw [ha, hv]; ring
  set M := (net N).filter (fun x => ∑ i, x i ^ 2 ≤ 1 + 3 / (N : ℝ)) with hM
  unfold Gnp
  rw [← D_eq_Ed]
  have hsub : (D N).powerset.filter (fun E : Finset (Sym2 (Fin N)) => ¬ SpecBound (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) T)
      ⊆ M.biUnion fun x => (D N).powerset.filter (fun S => a + v < |bform p x x S|) := by
    intro E hE
    rw [mem_filter, mem_powerset] at hE
    obtain ⟨x, hx, h⟩ := exists_net hN hE.1 hp0 hp1 hE.2
    exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_powerset.2 hE.1, by rw [hav]; exact h⟩⟩
  have hw : ∀ S : Finset (Sym2 (Fin N)), p ^ S.card * (1 - p) ^ ((D N).card - S.card) = wt N p S := fun _ => rfl
  simp only [hw]
  have h0 := sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0 hp1 S
  refine le_trans (le_trans (le_of_eq ?_) h0) ?_
  · exact sum_congr (by congr) fun _ _ => rfl
  refine (sum_biUnion_le' M _ _ fun S => wt_nonneg hp0 hp1 S).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun x hx => tail_one hp0 hp1 ha0 hv0 (mem_filter.1 hx).2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (card_net (N := N) (by omega))
  exact_mod_cast card_filter_le _ _

end

end LargeDegrees.RandomTail

namespace LargeDegrees

open Finset BoundedDegree Spectral RandomTail Filter
open BoundedDegree.Local (Ed Gnp regs_le_Gnp)
open scoped Classical

/-- **Lemma 5.1** of the article, at the threshold `√N log N`. -/
theorem spectralTail : SpectralTail := by
  have hlog : ∀ᶠ N : ℕ in atTop, (60 : ℝ) ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 60
  obtain ⟨N₀, h0⟩ := eventually_atTop.1 (hlog.and (eventually_ge_atTop 300))
  refine ⟨N₀, fun N hN s hs he => ?_⟩
  obtain ⟨hL, h300⟩ := h0 N hN
  have hN' : (300 : ℝ) ≤ N := by exact_mod_cast h300
  have N0 : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  set T := specT N with hT
  have hTe : T = Real.sqrt N * L := rfl
  have hsq : (17 : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  have hT1 : 1020 ≤ T := by rw [hTe]; nlinarith
  have hT2 : T ^ 2 = N * L ^ 2 := by rw [hTe, mul_pow, Real.sq_sqrt N0.le]
  have h3N : 3 / (N : ℝ) ≤ 1 / 100 := by rw [div_le_div_iff₀ N0 (by norm_num)]; linarith
  have h3N0 : 0 ≤ 3 / (N : ℝ) := by positivity
  set p : ℝ := (s : ℝ) / ((N - 1 : ℕ) : ℝ) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hs) (Nat.cast_nonneg _)
  have h1 := regs_le_Gnp (N := N) (by omega) hs he (fun H => ¬ SpecBound H T)
  have h2 := Gnp_tail (N := N) (T := T) (by omega) hp0 hp1 (by linarith)
  rw [← hp] at h1
  -- the exponent
  have h3 : 24 / 100 * (N * L ^ 2) ≤ (T - 4 - 3 / N) ^ 2 / (4 * (1 + 3 / (N : ℝ)) ^ 2) := by
    rw [← hT2, le_div_iff₀ (by positivity)]
    have k1 : (99 / 100 * T) ^ 2 ≤ (T - 4 - 3 / N) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have k2 : (1 + 3 / (N : ℝ)) ^ 2 ≤ (101 / 100) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have k3 := mul_le_mul_of_nonneg_left k2 (sq_nonneg T)
    nlinarith [sq_nonneg T]
  have e1 : (N : ℝ) ^ (N + 2) = Real.exp ((N + 2) * L) := by
    rw [hLdef, ← Real.exp_log (pow_pos N0 (N + 2)), Real.log_pow]; push_cast; rfl
  have e2 : (3 * (N : ℝ) ^ 2) ^ N ≤ Real.exp (N * (2 + 2 * L)) := by
    have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have k : 3 * (N : ℝ) ^ 2 ≤ Real.exp (2 + 2 * L) := by
      rw [Real.exp_add, show 2 * L = ((2 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hLdef, Real.exp_log N0]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) k N
  have e3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (N : ℝ) ^ (N + 2) * ((3 * (N : ℝ) ^ 2) ^ N *
      (2 * Real.exp (-((T - 4 - 3 / N) ^ 2 / (4 * (1 + 3 / (N : ℝ)) ^ 2))))) ≤ Real.exp (-(N * L ^ 2 / 8)) := by
    calc _ ≤ Real.exp ((N + 2) * L) * (Real.exp (N * (2 + 2 * L)) * (Real.exp 1 *
            Real.exp (-(24 / 100 * (N * L ^ 2))))) := by
          rw [e1]; gcongr
      _ = Real.exp ((N + 2) * L + (N * (2 + 2 * L) + (1 + -(24 / 100 * (N * L ^ 2))))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have k1 : 60 * (N * L) ≤ N * L ^ 2 := by nlinarith [mul_pos N0 (show 0 < L by linarith)]
          have k2 : 60 * (N : ℝ) ≤ N * L := by nlinarith
          have k3 : 300 * L ≤ N * L := by nlinarith
          nlinarith
  calc (((regs N s).filter fun H => ¬ SpecBound H T).card : ℝ)
      ≤ (N : ℝ) ^ (N + 2) * (regs N s).card * Gnp N p
          (fun E : Finset (Sym2 (Fin N)) => ¬ SpecBound (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) T) := by convert h1
    _ ≤ (N : ℝ) ^ (N + 2) * (regs N s).card * ((3 * (N : ℝ) ^ 2) ^ N *
          (2 * Real.exp (-((T - 4 - 3 / N) ^ 2 / (4 * (1 + 3 / (N : ℝ)) ^ 2))))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (N : ℝ) ^ (N + 2) * ((3 * (N : ℝ) ^ 2) ^ N *
          (2 * Real.exp (-((T - 4 - 3 / N) ^ 2 / (4 * (1 + 3 / (N : ℝ)) ^ 2))))) * (regs N s).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)

end LargeDegrees
