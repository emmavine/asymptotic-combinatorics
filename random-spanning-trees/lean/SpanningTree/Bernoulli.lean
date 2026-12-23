module

public import Mathlib

/-!
# Independent open edges

`Ex t Φ` is the expectation of `Φ S` when every edge belongs to `S` with probability `t`,
independently.  We prove the conditioning formula, Russo's formula, and the decay lemma which
replaces the exponential clocks of the article.
-/

@[expose] public section

open Finset
open scoped Classical

namespace SpanningTree

variable {E : Type*} [Fintype E]

/-- Bernoulli weight of the set `S` of open edges, relative to the edge set `F`. -/
noncomputable def wt (F : Finset E) (t : ℝ) (S : Finset E) : ℝ :=
  ∏ e ∈ F, if e ∈ S then t else 1 - t

/-- Expectation of `Φ S` for a Bernoulli(`t`) random set of edges. -/
noncomputable def Ex (t : ℝ) (Φ : Finset E → ℝ) : ℝ := ∑ S : Finset E, wt univ t S * Φ S

lemma sum_split (e : E) (g : Finset E → ℝ) :
    ∑ S : Finset E, g S = ∑ S ∈ (univ.erase e).powerset, (g S + g (insert e S)) := by
  have h := Finset.sum_powerset_insert (s := univ.erase e) (a := e) (by simp) g
  rw [Finset.insert_erase (mem_univ e), Finset.powerset_univ] at h
  rw [h, Finset.sum_add_distrib]

lemma wt_univ (e : E) (t : ℝ) (S : Finset E) :
    wt univ t S = (if e ∈ S then t else 1 - t) * wt (univ.erase e) t S := by
  exact (Finset.mul_prod_erase univ (fun f => if f ∈ S then t else 1 - t) (mem_univ e)).symm

lemma wt_insert (e : E) (t : ℝ) (S : Finset E) :
    wt (univ.erase e) t (insert e S) = wt (univ.erase e) t S := by
  unfold wt
  refine Finset.prod_congr rfl fun f hf => ?_
  have : f ≠ e := Finset.ne_of_mem_erase hf
  simp [this]

/-- Expectation, computed by summing over the state of `e` first. -/
lemma Ex_split (e : E) (t : ℝ) (Φ : Finset E → ℝ) :
    Ex t Φ = ∑ S ∈ (univ.erase e).powerset,
      wt (univ.erase e) t S * ((1 - t) * Φ S + t * Φ (insert e S)) := by
  unfold Ex
  rw [sum_split e]
  refine Finset.sum_congr rfl fun S hS => ?_
  have he : e ∉ S := fun h => by simpa using Finset.mem_powerset.1 hS h
  rw [wt_univ e, wt_univ e t (insert e S), wt_insert]
  simp only [he, ite_false, mem_insert_self, ite_true]
  ring

lemma Ex_indep (e : E) (t : ℝ) (Φ : Finset E → ℝ) (h : ∀ S, Φ (insert e S) = Φ (S.erase e)) :
    Ex t Φ = ∑ S ∈ (univ.erase e).powerset, wt (univ.erase e) t S * Φ S := by
  rw [Ex_split e]
  refine Finset.sum_congr rfl fun S hS => ?_
  have he : e ∉ S := fun h => by simpa using Finset.mem_powerset.1 hS h
  rw [h, Finset.erase_eq_of_notMem he]; ring

/-- Conditioning on the state of one edge. -/
lemma Ex_cond (e : E) (t : ℝ) (Φ : Finset E → ℝ) :
    Ex t Φ = (1 - t) * Ex t (fun S => Φ (S.erase e)) + t * Ex t (fun S => Φ (insert e S)) := by
  rw [Ex_indep e t (fun S => Φ (S.erase e)) (by intro S; simp),
    Ex_indep e t (fun S => Φ (insert e S)) (by intro S; simp), Ex_split e,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have he : e ∉ S := fun h => by simpa using Finset.mem_powerset.1 hS h
  rw [Finset.erase_eq_of_notMem he]; ring

lemma wt_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (F S : Finset E) : 0 ≤ wt F t S :=
  Finset.prod_nonneg fun e _ => by split_ifs <;> linarith

lemma Ex_mono {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {Φ Ψ : Finset E → ℝ} (h : ∀ S, Φ S ≤ Ψ S) :
    Ex t Φ ≤ Ex t Ψ :=
  Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (wt_nonneg h0 h1 _ _)

lemma Ex_add (t : ℝ) (Φ Ψ : Finset E → ℝ) : Ex t (fun S => Φ S + Ψ S) = Ex t Φ + Ex t Ψ := by
  unfold Ex; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma Ex_sub (t : ℝ) (Φ Ψ : Finset E → ℝ) : Ex t (fun S => Φ S - Ψ S) = Ex t Φ - Ex t Ψ := by
  unfold Ex; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma Ex_mul (t a : ℝ) (Φ : Finset E → ℝ) : Ex t (fun S => a * Φ S) = a * Ex t Φ := by
  unfold Ex; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma Ex_sum {ι : Type*} (s : Finset ι) (t : ℝ) (Φ : ι → Finset E → ℝ) :
    Ex t (fun S => ∑ i ∈ s, Φ i S) = ∑ i ∈ s, Ex t (Φ i) := by
  unfold Ex; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

lemma sum_wt (t : ℝ) (F : Finset E) : ∑ S ∈ F.powerset, wt F t S = 1 := by
  have h := Finset.prod_add (fun _ : E => t) (fun _ => 1 - t) F
  have h1 : ∏ _i ∈ F, (t + (1 - t)) = 1 := by simp
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finset.mem_powerset.1 hS
  unfold wt
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext e; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS' h, h⟩⟩
  · congr 1; ext e; simp only [mem_filter, mem_sdiff]

lemma Ex_const (t a : ℝ) : Ex t (fun _ : Finset E => a) = a := by
  unfold Ex
  rw [← Finset.sum_mul, ← Finset.powerset_univ, sum_wt, one_mul]

lemma Ex_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {Φ : Finset E → ℝ} (h : ∀ S, 0 ≤ Φ S) :
    0 ≤ Ex t Φ := by
  have := Ex_mono h0 h1 h
  rwa [Ex_const] at this

/-- Russo's formula. -/
lemma hasDerivAt_Ex (Φ : Finset E → ℝ) (t : ℝ) :
    HasDerivAt (fun t => Ex t Φ) (Ex t (fun S => ∑ e, (Φ (insert e S) - Φ (S.erase e)))) t := by
  have h1 : ∀ S : Finset E, HasDerivAt (fun t => wt univ t S)
      (∑ e, wt (univ.erase e) t S * (if e ∈ S then 1 else -1)) t := by
    intro S
    have := HasDerivAt.fun_finsetProd (u := (univ : Finset E)) (x := t)
      (f := fun e t => if e ∈ S then t else 1 - t) (f' := fun e => if e ∈ S then 1 else -1)
      (fun e _ => by
        by_cases h : e ∈ S
        · simpa [h] using hasDerivAt_id' t
        · simpa [h] using (hasDerivAt_id' t).const_sub 1)
    simpa [wt, smul_eq_mul] using this
  have h2 : HasDerivAt (fun t => Ex t Φ)
      (∑ S : Finset E, (∑ e, wt (univ.erase e) t S * (if e ∈ S then 1 else -1)) * Φ S) t := by
    unfold Ex
    exact HasDerivAt.fun_sum fun S _ => (h1 S).mul_const (Φ S)
  convert h2 using 1
  rw [Ex_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Ex_indep e t _ (by intro S; simp), sum_split e]
  refine Finset.sum_congr rfl fun S hS => ?_
  have he : e ∉ S := fun h => by simpa using Finset.mem_powerset.1 hS h
  rw [wt_insert, Finset.erase_eq_of_notMem he]
  simp only [he, ite_false, mem_insert_self, ite_true]
  ring

/-- The decay lemma: if opening closed edges lowers `Φ` at total rate at least `c * Φ`, then the
expectation of `Φ` decreases exponentially in `t`. -/
lemma Ex_decay {Φ : Finset E → ℝ} {c : ℝ}
    (h : ∀ S, c * Φ S ≤ ∑ e, (Φ (S.erase e) - Φ (insert e S)))
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1) :
    Ex t Φ ≤ Real.exp (-(c * (t - u))) * Ex u Φ := by
  let g : ℝ → ℝ := fun t => Real.exp (c * t) * Ex t Φ
  have hg : ∀ x, HasDerivAt g (Real.exp (c * x) * (c * 1) * Ex x Φ + Real.exp (c * x) *
      Ex x (fun S => ∑ e, (Φ (insert e S) - Φ (S.erase e)))) x := fun x =>
    (((hasDerivAt_id x).const_mul c).exp).mul (hasDerivAt_Ex Φ x)
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hg x).deriv]
    have h1 : Ex x (fun S => c * Φ S + ∑ e, (Φ (insert e S) - Φ (S.erase e))) ≤ 0 := by
      have := Ex_mono (t := x) hx.1.le hx.2.le (Φ := fun S =>
        c * Φ S + ∑ e, (Φ (insert e S) - Φ (S.erase e))) (Ψ := fun _ => 0) (fun S => by
          have := h S
          have h2 : ∑ e, (Φ (insert e S) - Φ (S.erase e))
              = - ∑ e, (Φ (S.erase e) - Φ (insert e S)) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
          simp only [h2]; linarith)
      rwa [Ex_const] at this
    rw [Ex_add, Ex_mul] at h1
    have h3 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (c * x)).le h1
    linarith
  have h4 : g t ≤ g u := hanti ⟨hu, hut.trans ht⟩ ⟨hu.trans hut, ht⟩ hut
  have h5 : Real.exp (-(c * t)) * g t ≤ Real.exp (-(c * t)) * g u :=
    mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  have h6 : Real.exp (-(c * t)) * g t = Ex t Φ := by
    simp only [g]; rw [← mul_assoc, ← Real.exp_add]; simp
  have h7 : Real.exp (-(c * t)) * g u = Real.exp (-(c * (t - u))) * Ex u Φ := by
    simp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rwa [h6, h7] at h5

end SpanningTree
