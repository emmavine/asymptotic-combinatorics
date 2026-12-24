module

public import HamiltonDecompositions.TemplatesReduction
public import HamiltonDecompositions.HamForest
public import TwoFactorizations.TaylorMain

/-!
# The Taylor coefficients of `log W_G` as sums of cumulants

Port of `TaylorMoment.lean` of the project `twoFactorizations`: only the statements which contain the class of the
colours are repeated.
-/

@[expose] public section

namespace HamiltonDecompositions.Taylor

open Finset
open OneFactorizations (regs Ymat)
open OneFactorizations.Cumulants
open OneFactorizations.Cumulants.SF
open TwoFactorizations (edgePairs)
open TwoFactorizations.Taylor (Dis sum_compatible2)
open scoped Classical

noncomputable section

variable {N i : ℕ}

/-- The moments. -/
def Mw (x : Fin i × Fin 2 → Fin N) : SF (Fin i) := fun S =>
  if Dis x S then ((2 : ℝ) ^ S.card)⁻¹ * ((hams N).card : ℝ)⁻¹ *
    (((hams N).filter fun F => ∀ e ∈ S, F.Adj (x (e, 0)) (x (e, 1))).card : ℝ) else 0

lemma Mw_empty (h : (hams N).card ≠ 0) (x : Fin i × Fin 2 → Fin N) : Mw x ∅ = 1 := by
  have h1 : Dis x ∅ := fun e he => absurd he (notMem_empty e)
  have h2 : ((hams N).card : ℝ) ≠ 0 := by exact_mod_cast h
  simp [Mw, h1, h2]

lemma coeff_Wpoly' (G : SimpleGraph (Fin N)) (p : ℝ) (k : ℕ) :
    (Wpoly G p).coeff k = ((hams N).card : ℝ)⁻¹ *
      ∑ F ∈ hams N, ∑ s ∈ (edgePairs F).powersetCard k, ∏ q ∈ s, Ymat G p q.1 q.2 := by
  unfold Wpoly
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  congr 1
  refine sum_congr rfl fun F _ => ?_
  rw [prod_one_add, Polynomial.finsetSum_coeff]
  have h : ∀ s : Finset (Fin N × Fin N),
      (∏ q ∈ s, Polynomial.C (Ymat G p q.1 q.2) * Polynomial.X).coeff k
        = if s.card = k then ∏ q ∈ s, Ymat G p q.1 q.2 else 0 := by
    intro s
    rw [prod_mul_distrib, ← map_prod, prod_const, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm (a := k)]
  simp only [h]
  rw [← sum_filter, powersetCard_eq_filter]

/-- `|S|! [t^{|S|}] W_G` as a sum over all maps. -/
lemma moment_eq2 (G : SimpleGraph (Fin N)) (p : ℝ) (z : Fin N) (S : Finset (Fin i)) :
    (S.card.factorial : ℝ) * (Wpoly G p).coeff S.card
      = ∑ x ∈ dom z S, (∏ e ∈ S, Ymat G p (x (e, 0)) (x (e, 1))) * Mw x S := by
  have hysym : ∀ u v, Ymat G p u v = Ymat G p v u := by
    intro u v
    simp only [Ymat, eq_comm (a := u), G.adj_comm u v]
  have h2 : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  have h1 : ∀ x ∈ dom z S, (∏ e ∈ S, Ymat G p (x (e, 0)) (x (e, 1))) * Mw x S =
      ((2 : ℝ) ^ S.card)⁻¹ * ((hams N).card : ℝ)⁻¹ * ∑ F ∈ hams N,
        if Dis x S ∧ ∀ e ∈ S, F.Adj (x (e, 0)) (x (e, 1)) then ∏ e ∈ S, Ymat G p (x (e, 0)) (x (e, 1)) else 0 := by
    intro x _
    by_cases hx : Dis x S
    · simp only [Mw, hx, if_true, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      ring
    · simp [Mw, hx]
  rw [sum_congr rfl h1, ← mul_sum, sum_comm, coeff_Wpoly']
  have h3 : ∀ F ∈ hams N, ∑ x ∈ dom z S,
      (if Dis x S ∧ ∀ e ∈ S, F.Adj (x (e, 0)) (x (e, 1)) then ∏ e ∈ S, Ymat G p (x (e, 0)) (x (e, 1)) else 0) =
      2 ^ S.card * (S.card.factorial * ∑ s ∈ (edgePairs F).powersetCard S.card, ∏ q ∈ s, Ymat G p q.1 q.2) := by
    intro F _
    rw [← sum_filter, sum_compatible2 hysym]
  rw [sum_congr rfl h3, ← mul_sum, ← mul_sum]
  field_simp

/-- The Taylor coefficient of `log W_G` as a sum over all maps. -/
theorem taylor_eq2 (h0 : (hams N).card ≠ 0) (G : SimpleGraph (Fin N)) (p : ℝ) (z : Fin N) (hi : 1 ≤ i) :
    iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G p).eval t)) 0
      = ∑ x : Fin i × Fin 2 → Fin N, (∏ e, Ymat G p (x (e, 0)) (x (e, 1))) * cum (Mw x) univ := by
  set y := Ymat G p with hy
  set A : SF (Fin i) := fun S => (S.card.factorial : ℝ) * (Wpoly G p).coeff S.card with hA
  have hA0 : A ∅ = 1 := by
    have h := moment_eq2 (i := i) G p z ∅
    have hd : dom z (∅ : Finset (Fin i)) = {fun _ => z} := by
      ext x
      rw [mem_dom, mem_singleton]
      constructor
      · intro h; funext v; exact h v (notMem_empty _)
      · rintro rfl v _; rfl
    rw [hd, sum_singleton, prod_empty, one_mul, Mw_empty h0] at h
    exact h
  have hP : (Wpoly G p).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simpa [hA] using hA0
  have huniv : (univ : Finset (Fin i)).Nonempty := ⟨⟨0, hi⟩, mem_univ _⟩
  have h1 := log_deriv_cum (Wpoly G p) hP huniv
  rw [card_univ, Fintype.card_fin] at h1
  rw [h1]
  set Ws : Finset (Fin i) → (Fin i × Fin 2 → Fin N) → ℝ :=
    fun S x => ∏ e ∈ S, y (x (e, 0)) (x (e, 1)) with hWs
  set K : SF (Fin i) := fun S => ∑ x ∈ dom z S, Ws S x * cum (Mw x) S with hK
  obtain ⟨c, hc⟩ := huniv
  have h2 : A * D c K = D c A := by
    refine SF.ext fun S => ?_
    rw [mul_comm, SF.mul_apply, D_apply]
    split_ifs with hcS
    swap
    · refine sum_eq_zero fun T hT => ?_
      rw [D_apply, if_neg (fun h => hcS (mem_powerset.1 hT h)), zero_mul]
    have hterm : ∀ T ∈ S.powerset, D c K T * A (S \ T)
        = ∑ w ∈ dom z S, Ws S w * (D c (cum (Mw w)) T * Mw w (S \ T)) := by
      intro T hT
      have hTS := mem_powerset.1 hT
      by_cases hcT : c ∈ T
      swap
      · simp [D_apply, hcT]
      have hAm : A (S \ T) = ∑ x ∈ dom z (S \ T), Ws (S \ T) x * Mw x (S \ T) := moment_eq2 G p z (S \ T)
      simp only [D_apply, if_pos hcT]
      rw [hAm]
      simp only [hK]
      rw [sum_mul_sum, ← sum_product']
      have hmemdiff : ∀ e, e ∈ S \ T → e ∉ T := fun e h => (Finset.mem_sdiff.1 h).2
      refine sum_bij' (fun q _ => fun v => if v.1 ∈ T then q.1 v else q.2 v)
        (fun w _ => (fun v => if v.1 ∈ T then w v else z, fun v => if v.1 ∈ S \ T then w v else z))
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rw [mem_product, mem_dom, mem_dom] at hq
        refine mem_dom.2 fun v hv => ?_
        have h1 : v.1 ∉ T := fun h => hv (hTS h)
        simp only [if_neg h1]
        exact hq.2 v fun h => hv (Finset.mem_sdiff.1 h).1
      · intro w _
        rw [mem_product, mem_dom, mem_dom]
        exact ⟨fun v hv => if_neg hv, fun v hv => if_neg hv⟩
      · intro q hq
        rw [mem_product, mem_dom, mem_dom] at hq
        refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
        · dsimp only
          by_cases h : v.1 ∈ T
          · simp only [if_pos h]
          · simp only [if_neg h]; exact (hq.1 v h).symm
        · dsimp only
          by_cases h : v.1 ∈ S \ T
          · simp only [if_pos h, if_neg (hmemdiff _ h)]
          · simp only [if_neg h]; exact (hq.2 v h).symm
      · intro w hw
        funext v
        by_cases h : v.1 ∈ T
        · simp only [if_pos h]
        by_cases h' : v.1 ∈ S \ T
        · simp only [if_neg h, if_pos h']
        simp only [if_neg h, if_neg h']
        exact (mem_dom.1 hw v fun hS => h' (Finset.mem_sdiff.2 ⟨hS, h⟩)).symm
      · rintro ⟨a, b⟩ _
        simp only
        set w : Fin i × Fin 2 → Fin N := fun v => if v.1 ∈ T then a v else b v with hw
        have wa : ∀ v : Fin i × Fin 2, v.1 ∈ T → w v = a v := fun v h => if_pos h
        have wb : ∀ v : Fin i × Fin 2, v.1 ∈ S \ T → w v = b v := fun v h => if_neg (hmemdiff _ h)
        have hW : Ws S w = Ws T a * Ws (S \ T) b := by
          simp only [hWs]
          rw [← prod_sdiff hTS, mul_comm]
          congr 1
          · refine prod_congr rfl fun e he => ?_
            rw [wa (e, 0) he, wa (e, 1) he]
          · refine prod_congr rfl fun e he => ?_
            rw [wb (e, 0) he, wb (e, 1) he]
        have hI : ∀ (x x' : Fin i × Fin 2 → Fin N) (U : Finset (Fin i)),
            (∀ v : Fin i × Fin 2, v.1 ∈ U → x v = x' v) → Mw x U = Mw x' U := by
          intro x x' U h
          have e1 : Dis x U ↔ Dis x' U := by
            unfold Dis
            refine forall₂_congr fun e he => forall₂_congr fun e' he' => ?_
            rw [h (e, 0) he, h (e, 1) he, h (e', 0) he', h (e', 1) he']
          have e2 : ∀ F : SimpleGraph (Fin N), (∀ e ∈ U, F.Adj (x (e, 0)) (x (e, 1))) ↔
              ∀ e ∈ U, F.Adj (x' (e, 0)) (x' (e, 1)) := by
            intro F
            refine forall₂_congr fun e he => ?_
            rw [h (e, 0) he, h (e, 1) he]
          simp only [Mw, e1, e2]
        have hC : cum (Mw w) T = cum (Mw a) T := by
          refine cum_local (Mw_empty h0 _) (Mw_empty h0 _) ⟨c, hcT⟩ fun U hU => ?_
          exact hI _ _ _ fun v hv => wa v (hU hv)
        rw [hW, hC, hI w b (S \ T) wb]
        ring
    rw [sum_congr rfl hterm, sum_comm]
    have hAS : A S = ∑ w ∈ dom z S, Ws S w * Mw w S := moment_eq2 G p z S
    rw [hAS]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum]
    congr 1
    have h := congrFun (mul_D_cum (Mw_empty h0 w) c) S
    rw [mul_comm, D_apply, if_pos hcS] at h
    exact h
  have h3 := cum_unique (f := A) (K := K) hA0 hc h2
  have hd : dom z (univ : Finset (Fin i)) = univ := by
    ext x
    simp [mem_dom]
  rw [← h3]
  simp only [hK, hd, hWs]

end

end HamiltonDecompositions.Taylor
