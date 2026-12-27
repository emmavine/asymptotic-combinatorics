module

public import LatinSeq.Templates.Cumulant
public import LatinSeq.Templates.Patterns
public import LatinSeq.ZeroFree.Poly
public import OneFactorizations.Cumulants.Taylor

@[expose] public section

/-!
# `Templates`

The Taylor coefficients of `log W_G` are sums of cumulants over all maps (`e ↦ (column, symbol)`); grouped by the
kernels of the two coordinates and expanded with `Y = 1_G / p - 1`, they are combinations of injective counts.

Origin. The reduction of `log Z` to finitely many subgraph counts, the forests giving constants, is in Mira, preprint
hexagon:2612.02237v1, Appendix A and Section 2.2.
-/

namespace LatinSeq.Tpl

open Finset Filter Asymptotics OneFactorizations.Cumulants OneFactorizations.Cumulants.SF
open scoped Classical Topology

noncomputable section

variable {n i : ℕ}

/-! ## The maps attached to a set of edges -/

def dom {α : Type*} [Fintype α] (z : α) (S : Finset (Fin i)) : Finset (Fin i → α) :=
  univ.filter fun x => ∀ e, e ∉ S → x e = z

lemma mem_dom {α : Type*} [Fintype α] {z : α} {S : Finset (Fin i)} {x} :
    x ∈ dom z S ↔ ∀ e, e ∉ S → x e = z := by simp [dom]

/-- The edges of `S` form a matching. -/
def InjS {α β : Type*} (x : Fin i → α × β) (S : Finset (Fin i)) : Prop :=
  (∀ e ∈ S, ∀ f ∈ S, (x e).1 = (x f).1 → e = f) ∧ ∀ e ∈ S, ∀ f ∈ S, (x e).2 = (x f).2 → e = f

def rho {α β : Type*} (x : Fin i → α × β) : Finset (Fin i) → ℝ := fun S => if InjS x S then 1 else 0

/-- `(n-k)!/n!`. -/
def gg (n k : ℕ) : ℝ := (n - k).factorial / n.factorial

def Mx {α β : Type*} (n : ℕ) (x : Fin i → α × β) : SF (Fin i) := fun S => gg n S.card * rho x S

lemma InjS_empty {α β : Type*} (x : Fin i → α × β) : InjS x ∅ :=
  ⟨fun a ha => absurd ha (notMem_empty _), fun a ha => absurd ha (notMem_empty _)⟩

lemma rho_empty {α β : Type*} (x : Fin i → α × β) : rho x ∅ = 1 := if_pos (InjS_empty x)

lemma Mx_empty {α β : Type*} (x : Fin i → α × β) : Mx n x ∅ = 1 := by
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp [Mx, gg, rho_empty, h]

lemma sum_matchings (y : Fin n → Fin n → ℝ) (z : Fin n × Fin n) (S : Finset (Fin i)) :
    ∑ x ∈ (dom z S).filter (fun x => InjS x S), ∏ e ∈ S, y (x e).1 (x e).2 =
      S.card.factorial * ∑ M ∈ (ZeroFree.mB n).filter (fun M => M.card = S.card), ∏ e ∈ M, y e.1 e.2 := by
  set P := (dom z S).filter (fun x => InjS x S) with hP
  have hinj : ∀ x ∈ P, Set.InjOn x S := by
    intro x hx a ha b hb h
    exact (mem_filter.1 hx).2.1 a ha b hb (congrArg Prod.fst h)
  have hmaps : ∀ x ∈ P, S.image x ∈ (ZeroFree.mB n).filter (fun M => M.card = S.card) := by
    intro x hx
    have h := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, card_image_of_injOn (hinj x hx)⟩
    · intro a ha b hb hab
      obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hb
      rw [h.1 e he f hf hab]
    · intro a ha b hb hab
      obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hb
      rw [h.2 e he f hf hab]
  rw [mul_sum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun M hM => ?_
  obtain ⟨hM1, hMc⟩ := mem_filter.1 hM
  have hMm : ZeroFree.IsM M := (mem_filter.1 hM1).2
  have hval : ∀ x ∈ P.filter (fun x => S.image x = M),
      ∏ e ∈ S, y (x e).1 (x e).2 = ∏ e ∈ M, y e.1 e.2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    rw [← h2, prod_image (hinj x h1)]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  congr 2
  have hc : Fintype.card S = Fintype.card M := by rw [Fintype.card_coe, Fintype.card_coe, hMc]
  have e0 : Fintype.card (S ≃ M) = S.card.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_coe]
  rw [← e0, ← card_univ]
  symm
  refine card_bij (fun σ _ e => if h : e ∈ S then (σ ⟨e, h⟩).1 else z) (fun σ _ => ?_)
    (fun σ _ τ _ h => ?_) (fun x hx => ?_)
  · have hx : ∀ e (he : e ∈ S), (if h : e ∈ S then (σ ⟨e, h⟩).1 else z) = (σ ⟨e, he⟩).1 :=
      fun e he => dif_pos he
    have himg : S.image (fun e => if h : e ∈ S then (σ ⟨e, h⟩).1 else z) = M := by
      ext m
      rw [mem_image]
      constructor
      · rintro ⟨e, he, rfl⟩
        rw [hx e he]; exact (σ ⟨e, he⟩).2
      · intro hm
        refine ⟨(σ.symm ⟨m, hm⟩).1, (σ.symm ⟨m, hm⟩).2, ?_⟩
        rw [hx _ (σ.symm ⟨m, hm⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_dom.2 fun e he => dif_neg he, ?_, ?_⟩, himg⟩
    · intro a ha b hb h
      dsimp only at h
      rw [hx a ha, hx b hb] at h
      have h' := hMm.1 _ (σ ⟨a, ha⟩).2 _ (σ ⟨b, hb⟩).2 h
      exact congrArg Subtype.val (σ.injective (Subtype.ext h'))
    · intro a ha b hb h
      dsimp only at h
      rw [hx a ha, hx b hb] at h
      have h' := hMm.2 _ (σ ⟨a, ha⟩).2 _ (σ ⟨b, hb⟩).2 h
      exact congrArg Subtype.val (σ.injective (Subtype.ext h'))
  · refine Equiv.ext fun a => Subtype.ext ?_
    have := congrFun h a.1
    simpa only [dif_pos a.2, Subtype.coe_eta] using this
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    have hmem : ∀ a : S, x a.1 ∈ M := fun a => h2 ▸ mem_image_of_mem _ a.2
    have hb : Function.Bijective (fun a : S => (⟨x a.1, hmem a⟩ : M)) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => ?_, hc⟩
      exact Subtype.ext (hinj x h1 a.2 b.2 (congrArg Subtype.val h))
    refine ⟨Equiv.ofBijective _ hb, mem_univ _, funext fun e => ?_⟩
    by_cases he : e ∈ S
    · rw [dif_pos he]; rfl
    · rw [dif_neg he]
      exact (mem_dom.1 (mem_filter.1 h1).1 e he).symm

/-- `|S|! [t^{|S|}] W_G` as a sum over all maps. -/
lemma moment_eq (G : Bip n) (p : ℝ) (z : Fin n × Fin n) (S : Finset (Fin i)) :
    (S.card.factorial : ℝ) * (Wpoly G p).coeff S.card =
      ∑ x ∈ dom z S, (∏ e ∈ S, Ymat G p (x e).1 (x e).2) * Mx n x S := by
  set k := S.card with hk
  have hcoeff : (Wpoly G p).coeff k = gg n k *
      ∑ M ∈ (ZeroFree.mB n).filter (fun M => M.card = k), ∏ e ∈ M, Ymat G p e.1 e.2 := by
    rw [ZeroFree.Wpoly_eq, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, sum_filter, mul_sum, mul_sum]
    refine sum_congr rfl fun M _ => ?_
    rw [Polynomial.coeff_C_mul, ZeroFree.prod_CX, Polynomial.coeff_C_mul_X_pow]
    by_cases h : M.card = k
    · rw [if_pos h.symm, if_pos h, h, gg]
      ring
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero, mul_zero, mul_zero]
  have h4 : ∑ x ∈ dom z S, (∏ e ∈ S, Ymat G p (x e).1 (x e).2) * Mx n x S =
      gg n k * ∑ x ∈ (dom z S).filter (fun x => InjS x S), ∏ e ∈ S, Ymat G p (x e).1 (x e).2 := by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Mx, rho, ← hk]
    split_ifs <;> ring
  rw [h4, hcoeff, sum_matchings (Ymat G p) z S]
  ring

/-- The Taylor coefficient of `log W_G` as a sum over all maps. -/
theorem taylor_eq (G : Bip n) (p : ℝ) (z : Fin n × Fin n) (hi : 1 ≤ i) :
    iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G p).eval t)) 0
      = ∑ x : Fin i → Fin n × Fin n, (∏ e, Ymat G p (x e).1 (x e).2) * cum (Mx n x) univ := by
  set y := Ymat G p with hy
  set A : SF (Fin i) := fun S => (S.card.factorial : ℝ) * (Wpoly G p).coeff S.card with hA
  have hA0 : A ∅ = 1 := by
    have h := moment_eq (i := i) G p z ∅
    have hd : dom z (∅ : Finset (Fin i)) = {fun _ => z} := by
      ext x
      rw [mem_dom, mem_singleton]
      constructor
      · intro h; funext v; exact h v (notMem_empty _)
      · rintro rfl v _; rfl
    rw [hd, sum_singleton, prod_empty, one_mul, Mx_empty] at h
    exact h
  have hP : (Wpoly G p).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simpa [hA] using hA0
  have huniv : (univ : Finset (Fin i)).Nonempty := ⟨⟨0, hi⟩, mem_univ _⟩
  have h1 := log_deriv_cum (Wpoly G p) hP huniv
  rw [card_univ, Fintype.card_fin] at h1
  rw [h1]
  set Ws : Finset (Fin i) → (Fin i → Fin n × Fin n) → ℝ := fun S x => ∏ e ∈ S, y (x e).1 (x e).2 with hWs
  set K : SF (Fin i) := fun S => ∑ x ∈ dom z S, Ws S x * cum (Mx n x) S with hK
  obtain ⟨c, hc⟩ := huniv
  have h2 : A * D c K = D c A := by
    refine SF.ext fun S => ?_
    rw [mul_comm, SF.mul_apply, D_apply]
    split_ifs with hcS
    swap
    · refine sum_eq_zero fun T hT => ?_
      rw [D_apply, if_neg (fun h => hcS (mem_powerset.1 hT h)), zero_mul]
    have hterm : ∀ T ∈ S.powerset, D c K T * A (S \ T)
        = ∑ w ∈ dom z S, Ws S w * (D c (cum (Mx n w)) T * Mx n w (S \ T)) := by
      intro T hT
      have hTS := mem_powerset.1 hT
      by_cases hcT : c ∈ T
      swap
      · simp [D_apply, hcT]
      have hAm : A (S \ T) = ∑ x ∈ dom z (S \ T), Ws (S \ T) x * Mx n x (S \ T) := moment_eq G p z (S \ T)
      simp only [D_apply, if_pos hcT]
      rw [hAm]
      simp only [hK]
      rw [sum_mul_sum, ← sum_product']
      have hmemdiff : ∀ e, e ∈ S \ T → e ∉ T := fun e h => (Finset.mem_sdiff.1 h).2
      refine sum_bij' (fun q _ => fun v => if v ∈ T then q.1 v else q.2 v)
        (fun w _ => (fun v => if v ∈ T then w v else z, fun v => if v ∈ S \ T then w v else z))
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rw [mem_product, mem_dom, mem_dom] at hq
        refine mem_dom.2 fun v hv => ?_
        have h1 : v ∉ T := fun h => hv (hTS h)
        simp only [if_neg h1]
        exact hq.2 v fun h => hv (Finset.mem_sdiff.1 h).1
      · intro w _
        rw [mem_product, mem_dom, mem_dom]
        exact ⟨fun v hv => if_neg hv, fun v hv => if_neg hv⟩
      · intro q hq
        rw [mem_product, mem_dom, mem_dom] at hq
        refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
        · dsimp only
          by_cases h : v ∈ T
          · simp only [if_pos h]
          · simp only [if_neg h]; exact (hq.1 v h).symm
        · dsimp only
          by_cases h : v ∈ S \ T
          · simp only [if_pos h, if_neg (hmemdiff _ h)]
          · simp only [if_neg h]; exact (hq.2 v h).symm
      · intro w hw
        funext v
        by_cases h : v ∈ T
        · simp only [if_pos h]
        by_cases h' : v ∈ S \ T
        · simp only [if_neg h, if_pos h']
        simp only [if_neg h, if_neg h']
        exact (mem_dom.1 hw v fun hS => h' (Finset.mem_sdiff.2 ⟨hS, h⟩)).symm
      · rintro ⟨a, b⟩ _
        simp only
        set w : Fin i → Fin n × Fin n := fun v => if v ∈ T then a v else b v with hw
        have wa : ∀ v, v ∈ T → w v = a v := fun v h => if_pos h
        have wb : ∀ v, v ∈ S \ T → w v = b v := fun v h => if_neg (hmemdiff _ h)
        have hW : Ws S w = Ws T a * Ws (S \ T) b := by
          simp only [hWs]
          rw [← prod_sdiff hTS, mul_comm]
          congr 1
          · exact prod_congr rfl fun e he => by rw [wa e he]
          · exact prod_congr rfl fun e he => by rw [wb e he]
        have hI : ∀ (x x' : Fin i → Fin n × Fin n) (U : Finset (Fin i)),
            (∀ v ∈ U, x v = x' v) → Mx n x U = Mx n x' U := by
          intro x x' U h
          have : InjS x U ↔ InjS x' U := by
            constructor <;> intro hx <;> refine ⟨fun p hp q hq hpq => ?_, fun p hp q hq hpq => ?_⟩
            · exact hx.1 p hp q hq (by rw [h p hp, h q hq]; exact hpq)
            · exact hx.2 p hp q hq (by rw [h p hp, h q hq]; exact hpq)
            · exact hx.1 p hp q hq (by rw [← h p hp, ← h q hq]; exact hpq)
            · exact hx.2 p hp q hq (by rw [← h p hp, ← h q hq]; exact hpq)
          simp only [Mx, rho, this]
        have hC : cum (Mx n w) T = cum (Mx n a) T := by
          refine cum_local (Mx_empty _) (Mx_empty _) ⟨c, hcT⟩ fun U hU => ?_
          exact hI _ _ _ fun v hv => wa v (hU hv)
        rw [hW, hC, hI w b (S \ T) wb]
        ring
    rw [sum_congr rfl hterm, sum_comm]
    have hAS : A S = ∑ w ∈ dom z S, Ws S w * Mx n w S := moment_eq G p z S
    rw [hAS]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum]
    congr 1
    have h := congrFun (mul_D_cum (Mx_empty (n := n) w) c) S
    rw [mul_comm, D_apply, if_pos hcS] at h
    exact h
  have h3 := cum_unique (f := A) (K := K) hA0 hc h2
  have hd : dom z (univ : Finset (Fin i)) = univ := by
    ext x
    simp [mem_dom]
  rw [← h3]
  simp only [hK, hd, hWs]

/-! ## The expansion in injective counts -/

/-- The pattern of the edges in `E` for the kernels `Ra`, `Rb`. -/
def FE (Ra Rb : Setoid (Fin i)) (E : Finset (Fin i)) : Pat (cl Ra) (cl Rb) :=
  E.image fun e => (qm Ra e, qm Rb e)

def qx (Ra Rb : Setoid (Fin i)) : Fin i → Fin (cl Ra) × Fin (cl Rb) := fun e => (qm Ra e, qm Rb e)

def kap (n : ℕ) (Ra Rb : Setoid (Fin i)) : ℝ := cum (mf (rho (qx Ra Rb)) n 0) univ

/-- The coefficient of `inj (FE Ra Rb E)`. -/
def coef (n j : ℕ) (Ra Rb : Setoid (Fin i)) (E : Finset (Fin i)) : ℝ :=
  (i.factorial : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ i * kap n Ra Rb * ((pdens n j)⁻¹) ^ E.card *
    (-1) ^ (univ \ E).card

lemma cum_Mx (hn : 0 < n) (hin : i ≤ n) (hi : 1 ≤ i) (Ra Rb : Setoid (Fin i))
    (φ : Fin (cl Ra) ↪ Fin n) (ψ : Fin (cl Rb) ↪ Fin n) :
    cum (Mx n fun e => (φ (qm Ra e), ψ (qm Rb e))) univ = ((n : ℝ)⁻¹) ^ i * kap n Ra Rb := by
  have huniv : (univ : Finset (Fin i)).Nonempty := ⟨⟨0, hi⟩, mem_univ _⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf0 : mf (rho (qx Ra Rb)) n 0 ∅ = 1 := by
    simp [mf, OneFactorizations.Cumulants.SF, gN, rho_empty]
  have hs0 : SF.scale ((n : ℝ)⁻¹) (mf (rho (qx Ra Rb)) n 0) ∅ = 1 := by
    simp only [SF.scale, card_empty, pow_zero, one_mul, hf0]
  have h1 : cum (Mx n fun e => (φ (qm Ra e), ψ (qm Rb e))) univ =
      cum (SF.scale ((n : ℝ)⁻¹) (mf (rho (qx Ra Rb)) n 0)) univ := by
    refine cum_local (Mx_empty _) hs0 huniv fun T hT => ?_
    have hT' : T.card ≤ n := ((card_le_univ T).trans_eq (Fintype.card_fin i)).trans hin
    have hr : rho (fun e => (φ (qm Ra e), ψ (qm Rb e))) T = rho (qx Ra Rb) T := by
      unfold rho InjS qx
      simp only [φ.injective.eq_iff, ψ.injective.eq_iff]
      split_ifs <;> rfl
    have hg : gg n T.card = ((n : ℝ)⁻¹) ^ T.card * gN n T.card := by
      have : ∀ k ≤ n, gN n k = (n : ℝ) ^ k * gg n k := by
        intro k
        induction k with
        | zero =>
          intro _
          have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
          simp [gN, gg, h]
        | succ k ih =>
          intro hk
          have h1 : gN n (k + 1) = gN n k * ((n : ℝ) / ((n : ℝ) - k)) := by
            simp only [gN, prod_range_succ]
          have h2 : ((n - k).factorial : ℝ) = ((n : ℝ) - k) * (n - (k + 1)).factorial := by
            rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
            push_cast [Nat.cast_sub hk]
            ring
          have h3 : (n : ℝ) - k ≠ 0 := by
            have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
            intro h; linarith
          rw [h1, ih (by omega), gg, gg, h2]
          field_simp
          ring
      rw [this _ hT', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hn0, one_pow, one_mul]
    simp only [Mx, SF.scale, mf, hr, hg, zero_add]
    have : gN n 0 = 1 := by simp [gN]
    rw [this, div_one]
    ring
  rw [h1, cum_scale hf0 _ huniv, card_univ, Fintype.card_fin]
  rfl

lemma sum_prod_Y (G : Bip n) (p : ℝ) (Ra Rb : Setoid (Fin i)) :
    ∑ φ : Fin (cl Ra) ↪ Fin n, ∑ ψ : Fin (cl Rb) ↪ Fin n, ∏ e, Ymat G p (φ (qm Ra e)) (ψ (qm Rb e)) =
      ∑ E ∈ (univ : Finset (Fin i)).powerset, (p⁻¹) ^ E.card * (-1) ^ (univ \ E).card * inj (FE Ra Rb E) G := by
  have h : ∀ (φ : Fin (cl Ra) ↪ Fin n) (ψ : Fin (cl Rb) ↪ Fin n),
      ∏ e, Ymat G p (φ (qm Ra e)) (ψ (qm Rb e)) =
        ∑ E ∈ (univ : Finset (Fin i)).powerset, (p⁻¹) ^ E.card * (-1) ^ (univ \ E).card *
          (if IsCopy (FE Ra Rb E) φ ψ G then 1 else 0) := by
    intro φ ψ
    have e : ∀ e : Fin i, Ymat G p (φ (qm Ra e)) (ψ (qm Rb e)) =
        p⁻¹ * (if G (φ (qm Ra e)) (ψ (qm Rb e)) then 1 else 0) + (-1) := by
      intro e
      unfold Ymat
      split_ifs <;> ring
    simp only [e]
    rw [prod_add]
    refine sum_congr rfl fun E _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const, prod_boole]
    have : (∀ e ∈ E, G (φ (qm Ra e)) (ψ (qm Rb e))) ↔ IsCopy (FE Ra Rb E) φ ψ G := by
      constructor
      · intro h x hx
        obtain ⟨e, he, rfl⟩ := mem_image.1 hx
        exact h e he
      · intro h e he
        exact h _ (mem_image_of_mem _ he)
    simp only [this]
    ring
  simp only [h]
  rw [sum_congr rfl fun φ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [inj_eq_sum, mul_sum]
  exact sum_congr rfl fun φ _ => by rw [mul_sum]

lemma taylor_term (G : Bip n) (j : ℕ) (hn : 0 < n) (hin : i ≤ n) (hi : 1 ≤ i) :
    iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial =
      ∑ q : Setoid (Fin i) × Setoid (Fin i), ∑ E ∈ (univ : Finset (Fin i)).powerset,
        coef n j q.1 q.2 E * inj (FE q.1 q.2 E) G := by
  set p := pdens n j with hp
  have z : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  rw [taylor_eq G p z hi]
  have h1 : ∑ x : Fin i → Fin n × Fin n, (∏ e, Ymat G p (x e).1 (x e).2) * cum (Mx n x) univ =
      ∑ a : Fin i → Fin n, ∑ b : Fin i → Fin n,
        (∏ e, Ymat G p (a e) (b e)) * cum (Mx n fun e => (a e, b e)) univ := by
    rw [← sum_product', univ_product_univ]
    exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin i) (fun _ => Fin n) fun _ => Fin n) _ _
      fun x => rfl
  have h2 : ∀ a : Fin i → Fin n, ∑ b : Fin i → Fin n,
      (∏ e, Ymat G p (a e) (b e)) * cum (Mx n fun e => (a e, b e)) univ =
      ∑ Rb : Setoid (Fin i), ∑ ψ : Fin (cl Rb) ↪ Fin n,
        (∏ e, Ymat G p (a e) (ψ (qm Rb e))) * cum (Mx n fun e => (a e, ψ (qm Rb e))) univ := by
    intro a
    exact sum_maps_eq (fun b : Fin i → Fin n => (∏ e, Ymat G p (a e) (b e)) * cum (Mx n fun e => (a e, b e)) univ)
  rw [h1, sum_congr rfl fun a _ => h2 a, sum_maps_eq, Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun Ra _ => ?_
  simp only [Function.comp_apply]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun Rb _ => ?_
  have h3 : ∑ φ : Fin (cl Ra) ↪ Fin n, ∑ ψ : Fin (cl Rb) ↪ Fin n,
      (∏ e, Ymat G p (φ (qm Ra e)) (ψ (qm Rb e))) * cum (Mx n fun e => (φ (qm Ra e), ψ (qm Rb e))) univ =
      (∑ φ : Fin (cl Ra) ↪ Fin n, ∑ ψ : Fin (cl Rb) ↪ Fin n, ∏ e, Ymat G p (φ (qm Ra e)) (ψ (qm Rb e))) *
        (((n : ℝ)⁻¹) ^ i * kap n Ra Rb) := by
    rw [sum_mul]
    refine sum_congr rfl fun φ _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun ψ _ => by rw [cum_Mx hn hin hi]
  rw [h3, sum_prod_Y, sum_mul, sum_div]
  refine sum_congr rfl fun E _ => ?_
  unfold coef
  rw [← hp]
  ring

/-! ## The size of the coefficients -/

lemma kap_bound (hi : 1 ≤ i) (Ra Rb : Setoid (Fin i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |kap n Ra Rb| ≤ C * ((n : ℝ)⁻¹) ^ (comps (FE Ra Rb univ) - 1) := by
  set H := FE Ra Rb univ with hH
  set lab : Fin i → H.graph.ConnectedComponent :=
    fun e => H.graph.connectedComponentMk (.inl (qm Ra e)) with hlab
  have hadj : ∀ e, H.graph.Adj (.inl (qm Ra e)) (.inr (qm Rb e)) := fun e =>
    (adj_lr H _ _).2 (mem_image_of_mem (fun e => (qm Ra e, qm Rb e)) (mem_univ e))
  have hlabr : ∀ e, H.graph.connectedComponentMk (.inr (qm Rb e)) = lab e := fun e =>
    SimpleGraph.ConnectedComponent.sound (hadj e).symm.reachable
  have h0 : rho (qx Ra Rb) ∅ = 1 := rho_empty _
  have h1 : ∀ S, |rho (qx Ra Rb) S| ≤ 1 := by
    intro S
    unfold rho
    split_ifs <;> norm_num
  have hmul : ∀ A B : Finset (Fin i), Disjoint (A.image lab) (B.image lab) →
      rho (qx Ra Rb) (A ∪ B) = rho (qx Ra Rb) A * rho (qx Ra Rb) B := by
    intro A B hAB
    have key : InjS (qx Ra Rb) (A ∪ B) ↔ InjS (qx Ra Rb) A ∧ InjS (qx Ra Rb) B := by
      constructor
      · intro h
        exact ⟨⟨fun e he f hf => h.1 e (mem_union_left _ he) f (mem_union_left _ hf),
          fun e he f hf => h.2 e (mem_union_left _ he) f (mem_union_left _ hf)⟩,
          ⟨fun e he f hf => h.1 e (mem_union_right _ he) f (mem_union_right _ hf),
          fun e he f hf => h.2 e (mem_union_right _ he) f (mem_union_right _ hf)⟩⟩
      · rintro ⟨hA, hB⟩
        have cross : ∀ e ∈ A, ∀ f ∈ B, lab e ≠ lab f := fun e he f hf h =>
          disjoint_left.1 hAB (mem_image_of_mem lab he) (h ▸ mem_image_of_mem lab hf)
        have c1 : ∀ e ∈ A, ∀ f ∈ B, qm Ra e ≠ qm Ra f := fun e he f hf h =>
          cross e he f hf (by simp only [hlab, h])
        have c2 : ∀ e ∈ A, ∀ f ∈ B, qm Rb e ≠ qm Rb f := fun e he f hf h =>
          cross e he f hf (by rw [← hlabr e, ← hlabr f, h])
        refine ⟨fun e he f hf h => ?_, fun e he f hf h => ?_⟩
        · rcases mem_union.1 he with he | he <;> rcases mem_union.1 hf with hf | hf
          · exact hA.1 e he f hf h
          · exact absurd h (c1 e he f hf)
          · exact absurd h.symm (c1 f hf e he)
          · exact hB.1 e he f hf h
        · rcases mem_union.1 he with he | he <;> rcases mem_union.1 hf with hf | hf
          · exact hA.2 e he f hf h
          · exact absurd h (c2 e he f hf)
          · exact absurd h.symm (c2 f hf e he)
          · exact hB.2 e he f hf h
    unfold rho
    simp only [key]
    rw [ite_and]
    split_ifs <;> simp
  have huniv : (univ : Finset (Fin i)).Nonempty := ⟨⟨0, hi⟩, mem_univ _⟩
  have hchi : chi lab univ = comps H := by
    have h : univ.image lab = univ := by
      refine eq_univ_of_forall fun c => ?_
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        rcases u with a | b
        · obtain ⟨e, he⟩ := qm_surj Ra a
          exact mem_image.2 ⟨e, mem_univ _, by simp only [hlab, he]⟩
        · obtain ⟨e, he⟩ := qm_surj Rb b
          exact mem_image.2 ⟨e, mem_univ _, by rw [← hlabr e, he]⟩
    unfold chi comps
    rw [h, card_univ, Nat.card_eq_fintype_card]
  have h := ord_cum h0 h1 hmul univ huniv 0
  rw [hchi] at h
  obtain ⟨C, hC0, hC⟩ := h.exists_pos
  refine ⟨C, hC0.le, ?_⟩
  filter_upwards [hC.bound] with n hn
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn

lemma comps_FE_le (Ra Rb : Setoid (Fin i)) (E : Finset (Fin i)) :
    (E.card + comps (FE Ra Rb E)) ≤ i + comps (FE Ra Rb univ) := by
  have h1 := comps_le_add (E := FE Ra Rb E) (F := FE Ra Rb univ) (image_subset_image (subset_univ E))
  have h2 : (FE Ra Rb univ).card ≤ (FE Ra Rb E).card + (univ \ E).card := by
    have e : FE Ra Rb univ = FE Ra Rb E ∪ (univ \ E).image fun e => (qm Ra e, qm Rb e) := by
      unfold FE
      rw [← image_union, union_sdiff_of_subset (subset_univ E)]
    rw [e]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h3 : (univ \ E).card + E.card = i := by
    rw [card_sdiff_add_card_eq_card (subset_univ E), card_univ, Fintype.card_fin]
  omega

lemma coef_small (hi : 1 ≤ i) (Ra Rb : Setoid (Fin i)) (E : Finset (Fin i)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → Small C n j (FE Ra Rb E) (coef n j Ra Rb E) := by
  obtain ⟨C, hC0, hC⟩ := kap_bound hi Ra Rb
  refine ⟨C, ?_⟩
  filter_upwards [hC, ev_bsize] with n hn hb j h1 h2
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.1.trans h1
  have hj0 : (0 : ℝ) < j := lt_of_lt_of_le one_pos hj1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hb.2
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1
  set χ0 := comps (FE Ra Rb univ) with hχ0
  set χ := comps (FE Ra Rb E) with hχ
  have hχ1 : 1 ≤ χ0 := by
    have : Nonempty (FE Ra Rb univ).graph.ConnectedComponent :=
      ⟨(FE Ra Rb univ).graph.connectedComponentMk (.inl (qm Ra ⟨0, hi⟩))⟩
    exact Nat.card_pos
  have hexp : E.card + χ ≤ i + (χ0 - 1) + 1 := by
    have := comps_FE_le Ra Rb E
    omega
  have hp : (pdens n j)⁻¹ = n / j := by rw [pdens, inv_div]
  have hcoef : |coef n j Ra Rb E| ≤
      ((n : ℝ)⁻¹) ^ i * (C * ((n : ℝ)⁻¹) ^ (χ0 - 1)) * ((n : ℝ) / j) ^ E.card := by
    unfold coef
    rw [hp, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) / j) ^ E.card),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ i),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i.factorial : ℝ)⁻¹)]
    have hf : (i.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt i.factorial_pos)
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hn (abs_nonneg _) (by positivity)) (by positivity)
    exact mul_le_of_le_one_left (by positivity) hf
  have hjpow : (j : ℝ) ^ (FE Ra Rb E).card ≤ (j : ℝ) ^ E.card := pow_le_pow_right₀ hj1 card_image_le
  unfold Small
  rw [← hχ]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity)) hjpow (by positivity)
    (by positivity)).trans ?_
  have e : ((n : ℝ)⁻¹) ^ i * (C * ((n : ℝ)⁻¹) ^ (χ0 - 1)) * ((n : ℝ) / j) ^ E.card * (n : ℝ) ^ χ *
      (j : ℝ) ^ E.card = C * ((n : ℝ) ^ (E.card + χ) / (n : ℝ) ^ (i + (χ0 - 1))) := by
    rw [div_pow, inv_pow, inv_pow, pow_add (n : ℝ) E.card χ, pow_add (n : ℝ) i (χ0 - 1)]
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  rw [div_le_iff₀ (by positivity), ← pow_succ']
  exact pow_le_pow_right₀ hn1 hexp

/-! ## The theorem -/

lemma rep_coeff {L i : ℕ} (hi : 1 ≤ i) (hiL : i ≤ L) :
    Rep L fun n j G => ∑ q : Setoid (Fin i) × Setoid (Fin i), ∑ E ∈ (univ : Finset (Fin i)).powerset,
      coef n j q.1 q.2 E * inj (FE q.1 q.2 E) G := by
  refine Rep.sum univ fun q _ => Rep.sum _ fun E _ => ?_
  exact rep_inj _ _ _ rfl ((cl_le q.1).trans hiL) ((cl_le q.2).trans hiL) (FE q.1 q.2 E)
    (fun n j => coef n j q.1 q.2 E) (coef_small hi q.1 q.2 E)

lemma rep_Ptaylor (L : ℕ) : Rep L fun n j G => Ptaylor L n j G := by
  have h : Rep L fun n j G => ∑ i ∈ Icc 1 L, ∑ q : Setoid (Fin i) × Setoid (Fin i),
      ∑ E ∈ (univ : Finset (Fin i)).powerset, coef n j q.1 q.2 E * inj (FE q.1 q.2 E) G :=
    Rep.sum _ fun i hi => rep_coeff (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
  refine h.congr ?_
  filter_upwards [eventually_ge_atTop L, eventually_gt_atTop 0] with n hn hn0 j _ _ G _
  unfold Ptaylor
  refine sum_congr rfl fun i hi => ?_
  have h := mem_Icc.1 hi
  exact taylor_term G j hn0 (h.2.trans hn) h.1

theorem templates : LatinSeq.Templates := by
  intro L
  obtain ⟨C, h⟩ := rep_Ptaylor L
  set e := (Fintype.equivFin (Idx L)).symm with he
  refine ⟨Fintype.card (Idx L), fun k => (e k).1.1.1, fun k => (e k).1.2.1.1, fun k => (e k).1.2.2,
    fun k => hasCycle_of (e k).2, fun k => card_add_comps (e k).2, C, ?_⟩
  filter_upwards [h] with n hn j h1 h2
  obtain ⟨κ, c, hc, heq⟩ := hn j h1 h2
  refine ⟨κ, fun k => c (e k), fun k => hc (e k), fun G hG => ?_⟩
  rw [heq G hG]
  congr 1
  exact (Equiv.sum_comp e fun p => c p * inj p.1.2.2 G).symm

end

end LatinSeq.Tpl
