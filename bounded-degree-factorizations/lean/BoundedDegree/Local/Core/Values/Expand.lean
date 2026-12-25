module

public import BoundedDegree.Local.Core.Defs
public import BoundedDegree.Local.Cumulants.Main

@[expose] public section

/-!
# The coefficients of `log Ŵ_C`: weights of the links which meet `S` are set to zero
-/

namespace BoundedDegree.Local.Core

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

/-- The weight of a link of `G[C]`. -/
def wS (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (l : Bool × Fin N × Fin N) : ℂ :=
  if l.2.1 ∈ S ∨ l.2.2 ∈ S then 0 else wt G j l

lemma int_dens00 (p : ℝ) : ∫ y, dens p 0 0 y ∂arc = 1 := by
  unfold dens theta arc
  simp only [pow_zero, mul_one, Nat.choose_self, Nat.cast_one, Nat.sub_self]
  rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity),
    sub_zero, Complex.real_smul]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma cd0 (S : Finset (Fin N)) {j a : ℕ} (p0 : (0 : ℝ) ≤ a / j) (p2 : (a : ℝ) / j < 1 / 2) (v : Fin N) :
    Continuous (d0 S j a v) := by
  have key : ∀ d h : ℕ, Continuous (dens (a / j) d h) := by
    intro d h
    unfold dens
    refine Continuous.div_const (Continuous.mul ?_ ((continuous_circ.inv₀ circ_ne_zero).pow _)) _
    exact (by unfold denom; exact continuous_const.add (continuous_const.mul continuous_circ) :
      Continuous fun φ => denom (a / j) (circ φ)).pow _
  unfold d0
  split_ifs <;> exact key _ _

variable (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) {j a : ℕ}

set_option maxHeartbeats 2000000 in
lemma hasSum_WhatS (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : psi j a x ≠ 0) (t : ℂ) :
    HasSum (fun n => t ^ n / n.factorial * Ecoef (Ml j a x) (wS G S j) n) (WhatS G S j a x t) := by
  set X : (Fin N → ℝ) → Fin N → ℂ := fun φ v => xiS S j a φ v with hX
  set D : (Fin N → ℝ) → ℂ := fun φ => (∏ v, d0 S j a v (φ v)) * exp (x * ∑ v, X φ v) with hD
  have cX : ∀ v, Continuous fun φ => X φ v := by
    intro v
    simp only [hX, xiS]
    split_ifs
    · exact continuous_const
    · exact continuous_xiv hp2 v
  have p0 : (0 : ℝ) ≤ a / j := by positivity
  have cD : Continuous D := by
    refine Continuous.mul (continuous_finsetProd _ fun v _ =>
      (cd0 S p0 hp2 v).comp (continuous_apply v)) (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun v _ => cX v)))
  have cwx : ∀ l, Continuous fun φ => wx (GC G S) j (X φ) l := fun l =>
    continuous_const.mul ((cX _).mul (cX _))
  have cPn : ∀ n, Continuous fun φ => Pn (GC G S) j (X φ) n := by
    intro n
    refine continuous_finsetSum _ fun f _ => ?_
    by_cases hf : OK f
    · simp only [if_pos hf]
      exact continuous_finsetProd _ fun i _ => cwx _
    · simp only [if_neg hf]
      exact continuous_const
  set K : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Icc 0 (2 * π) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hae : ∀ᵐ φ ∂(Measure.pi fun _ : Fin N => arc), φ ∈ K := by
    have : ∀ᵐ y ∂arc, y ∈ Set.Icc 0 (2 * π) := by
      unfold arc
      exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy => Set.Ioc_subset_Icc_self hy
    have h := Filter.eventually_all.2 fun i : Fin N =>
      (MeasureTheory.Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => arc) (i := i)).eventually this
    exact h.mono fun φ hφ => Set.mem_univ_pi.2 hφ
  have cS : Continuous fun φ => ∑ l : Bool × Fin N × Fin N, ‖wx (GC G S) j (X φ) l‖ :=
    continuous_finsetSum _ fun l _ => (cwx l).norm
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn cS.continuousOn
  obtain ⟨MD, hMD⟩ := hKc.exists_bound_of_continuousOn cD.continuousOn
  have hPn : ∀ n, ∀ φ ∈ K, ‖Pn (GC G S) j (X φ) n‖ ≤ |C| ^ n := by
    intro n φ hφ
    have h1 : ‖Pn (GC G S) j (X φ) n‖ ≤ ∑ f : Fin n → Bool × Fin N × Fin N, ∏ i, ‖wx (GC G S) j (X φ) (f i)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
      split_ifs
      · rw [norm_prod]
      · rw [norm_zero]
        exact prod_nonneg fun _ _ => norm_nonneg _
    rw [← Fintype.sum_pow (fun l => ‖wx (GC G S) j (X φ) l‖) n] at h1
    refine h1.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) ?_ n)
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC φ hφ).trans (le_abs_self _))
  have hsum : HasSum (fun n => ∫ φ, D φ * (t ^ n / n.factorial * Pn (GC G S) j (X φ) n)
        ∂(Measure.pi fun _ => arc)) (WS G S j a (d0 S j a) t x) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n _ => |MD| * ((‖t‖ * |C|) ^ n / n.factorial)) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact (cD.mul (continuous_const.mul (cPn n))).aestronglyMeasurable
    · refine hae.mono fun φ hφ => ?_
      rw [norm_mul (D φ), norm_mul (t ^ n / (n.factorial : ℂ)), norm_div, norm_pow, Complex.norm_natCast]
      refine mul_le_mul ((hMD φ hφ).trans (le_abs_self _)) ?_ (by positivity) (abs_nonneg _)
      rw [mul_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPn n φ hφ) (by positivity))
        (by positivity)
    · exact Filter.Eventually.of_forall fun _ => (Real.summable_pow_div_factorial _).mul_left _
    · simp only [tsum_mul_left]
      exact integrable_const _
    · refine Filter.Eventually.of_forall fun φ => ?_
      have h := (hasSum_Pn (GC G S) j (X φ) t).mul_left (D φ)
      have e : WSf G S j a (d0 S j a) t x φ = D φ * (exp (-(t / (2 * N)) * (∑ v, X φ v) ^ 2)
          * ∏ e ∈ (GC G S).edgeFinset, (1 + t * edgeW (X φ) e / j)) := by
        have e2 : exp (x * (∑ v, X φ v) - t / (2 * N) * (∑ v, X φ v) ^ 2)
            = exp (x * ∑ v, X φ v) * exp (-(t / (2 * N)) * (∑ v, X φ v) ^ 2) := by
          rw [← Complex.exp_add]; congr 1; ring
        simp only [WSf, hD, hX] at e2 ⊢
        rw [e2]; ring
      rw [e]
      exact h
  have hterm : ∀ n, ∫ φ, D φ * (t ^ n / n.factorial * Pn (GC G S) j (X φ) n) ∂(Measure.pi fun _ => arc)
      = psi j a x ^ Sᶜ.card * (t ^ n / n.factorial * Ecoef (Ml j a x) (wS G S j) n) := by
    intro n
    have h1 : ∫ φ, D φ * Pn (GC G S) j (X φ) n ∂(Measure.pi fun _ => arc)
        = psi j a x ^ Sᶜ.card * Ecoef (Ml j a x) (wS G S j) n := by
      have hi : ∀ f : Fin n → Bool × Fin N × Fin N,
          Integrable (fun φ => D φ * if OK f then ∏ i, wx (GC G S) j (X φ) (f i) else 0)
            (Measure.pi fun _ => arc) := by
        intro f
        have cf : Continuous fun φ => D φ * if OK f then ∏ i, wx (GC G S) j (X φ) (f i) else 0 := by
          refine cD.mul ?_
          split_ifs
          · exact continuous_finsetProd _ fun i _ => cwx _
          · exact continuous_const
        obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn cf.continuousOn
        exact Integrable.of_bound cf.aestronglyMeasurable B (hae.mono fun φ hφ => hB φ hφ)
      simp only [Pn, mul_sum]
      rw [integral_finsetSum _ fun f _ => hi f, Ecoef, mul_sum]
      refine sum_congr rfl fun f _ => ?_
      have hMf : Mf (Ml j a x) f univ = if OK f then
          ∏ v, mu j a x ((degs (Multiset.map Sum.inl (univ.val.map f))).count v) else 0 := by
        unfold Mf Ml momS OK
        congr!
      rw [hMf]
      by_cases hf : OK f
      · simp only [if_pos hf]
        set d : Fin N → ℕ := fun v => (degs (Multiset.map Sum.inl (univ.val.map f))).count v with hd
        have hwx : ∀ φ i, wx (GC G S) j (X φ) (f i)
            = wS G S j (f i) * (X φ (f i).2.1 * X φ (f i).2.2) := by
          intro φ i
          unfold wx wS
          split_ifs with h
          · have : X φ (f i).2.1 * X φ (f i).2.2 = 0 := by
              rcases h with h | h <;> simp [hX, xiS, h]
            rw [this, mul_zero, mul_zero]
          · rw [not_or] at h
            have : wt (GC G S) j (f i) = wt G j (f i) := by
              have hA : (GC G S).Adj (f i).2.1 (f i).2.2 ↔ G.Adj (f i).2.1 (f i).2.2 :=
                ⟨fun g => g.1, fun g => ⟨g, h.1, h.2⟩⟩
              unfold wt
              simp only [hA]
            rw [this]
        by_cases hz : ∏ i, wS G S j (f i) = 0
        · have : ∀ φ, D φ * ∏ i, wx (GC G S) j (X φ) (f i) = 0 := by
            intro φ
            simp only [hwx φ, prod_mul_distrib (f := fun i => wS G S j (f i)), hz, zero_mul, mul_zero]
          simp only [this, integral_zero, hz, zero_mul, mul_zero]
        have hav : ∀ i, (f i).2.1 ∉ S ∧ (f i).2.2 ∉ S := by
          intro i
          have := (prod_ne_zero_iff.1 hz) i (mem_univ _)
          unfold wS at this
          split_ifs at this with h
          · exact absurd rfl this
          · exact not_or.1 h
        have hd0 : ∀ v ∈ S, d v = 0 := by
          intro v hv
          simp only [hd]
          refine Multiset.count_eq_zero.2 fun hmem => ?_
          simp only [degs, Multiset.map_map, Multiset.bind_map, Multiset.mem_bind] at hmem
          obtain ⟨i, -, hi⟩ := hmem
          simp only [Function.comp, vtx] at hi
          rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
          rcases hi with rfl | rfl
          exacts [(hav i).1 hv, (hav i).2 hv]
        have hmono : ∀ φ, D φ * ∏ i, wx (GC G S) j (X φ) (f i)
            = (∏ i, wS G S j (f i)) * ∏ v, (d0 S j a v (φ v) * exp (x * X φ v) * X φ v ^ d v) := by
          intro φ
          have h2 : ∏ i, (X φ (f i).2.1 * X φ (f i).2.2) = ∏ v, X φ v ^ d v := by
            rw [hd, ← prod_map_count, degs, Multiset.map_map, Multiset.bind_map,
              Multiset.map_bind, Multiset.prod_bind, prod_eq_multiset_prod]
            congr 1
            refine Multiset.map_congr rfl fun i _ => ?_
            simp [vtx]
          simp only [hwx φ, prod_mul_distrib (f := fun i => wS G S j (f i)), h2, hD]
          rw [prod_mul_distrib, prod_mul_distrib, mul_sum, Complex.exp_sum]
          ring
        simp only [hmono]
        simp only [hX, xiS]
        rw [integral_const_mul, integral_fintype_prod_eq_prod
          (fun v (y : ℝ) => d0 S j a v y * exp (x * (if v ∈ S then 0 else xi (a / j) j (circ y)))
            * (if v ∈ S then 0 else xi (a / j) j (circ y)) ^ d v)]
        have each : ∀ v, ∫ y, d0 S j a v y * exp (x * (if v ∈ S then 0 else xi (a / j) j (circ y)))
            * (if v ∈ S then 0 else xi (a / j) j (circ y)) ^ d v ∂arc
              = (if v ∈ S then 1 else psi j a x) * mu j a x (d v) := by
          intro v
          by_cases hv : v ∈ S
          · simp only [if_pos hv, hd0 v hv, mu_zero hψ, mul_zero, Complex.exp_zero, mul_one, pow_zero, d0]
            exact int_dens00 _
          · simp only [if_neg hv, d0]
            rw [mu, mul_div_cancel₀ _ hψ, momx]
        rw [prod_congr rfl fun v _ => each v, prod_mul_distrib]
        have : ∏ v : Fin N, (if v ∈ S then 1 else psi j a x) = psi j a x ^ Sᶜ.card := by
          rw [prod_ite, prod_const_one, one_mul, prod_const]
          congr 2
          ext v; simp
        rw [this]
        ring
      · simp [if_neg hf]
    have e : ∀ φ, D φ * (t ^ n / n.factorial * Pn (GC G S) j (X φ) n)
        = t ^ n / n.factorial * (D φ * Pn (GC G S) j (X φ) n) := fun φ => by ring
    simp only [e]
    rw [integral_const_mul, h1]
    ring
  simp only [hterm] at hsum
  have h0 : psi j a x ^ Sᶜ.card ≠ 0 := pow_ne_zero _ hψ
  have := hsum.mul_left (psi j a x ^ Sᶜ.card)⁻¹
  simp only [inv_mul_cancel_left₀ h0] at this
  rwa [WhatS, div_eq_inv_mul]

lemma StruncS_eq (L : ℕ) (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : psi j a x ≠ 0) :
    StruncS L G S j a x = Sᶜ.card * log (psi j a x)
      + ∑ n ∈ range L, Kcoef (Ml j a x) (wS G S j) (n + 1) / ((n + 1).factorial : ℂ) := by
  unfold StruncS
  obtain ⟨hE, hc⟩ := deriv_of_hasSum (WhatS G S j a x) _ (hasSum_WhatS G S hp2 hψ)
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [iteratedDeriv_log (Ml_zero hψ) (wS G S j) (WhatS G S j a x) hE hc]

end

end BoundedDegree.Local.Core
