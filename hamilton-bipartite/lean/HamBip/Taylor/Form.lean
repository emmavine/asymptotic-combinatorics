module

public import HamBip.Taylor.Cluster
public import HamBip.Taylor.Diff
public import HamBip.Taylor.Split
public import HamBip.Zero.HamCount
public import LatinSeq.Templates.Main

/-!
# `TaylorFormH`, the coefficients of `log W`
-/

@[expose] public section

namespace HamBip.Tay

open Finset Equiv Filter Real OneFactorizations.Cumulants OneFactorizations.Cumulants.SF
open HamBip.Count HamBip.Split HamBip.Diff
open LatinSeq (Bip regs Ymat pdens bsize)
open scoped Classical Topology

noncomputable section

variable {n i : ℕ}

/-! ## The coefficients of `log P` as cumulants -/

section Gen

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def dom (z : κ) (S : Finset (Fin i)) : Finset (Fin i → κ) := univ.filter fun x => ∀ e, e ∉ S → x e = z

theorem mem_dom {z : κ} {S : Finset (Fin i)} {x} : x ∈ dom z S ↔ ∀ e, e ∉ S → x e = z := by simp [dom]

theorem taylor_gen (z : κ) (P : Polynomial ℝ) (y : κ → ℝ) (M : (Fin i → κ) → SF (Fin i)) (M0 : ∀ x, M x ∅ = 1)
    (loc : ∀ (x x' : Fin i → κ) (U : Finset (Fin i)), (∀ v ∈ U, x v = x' v) → M x U = M x' U)
    (moment : ∀ S : Finset (Fin i), (S.card.factorial : ℝ) * P.coeff S.card =
      ∑ x ∈ dom z S, (∏ e ∈ S, y (x e)) * M x S) (hi : 1 ≤ i) :
    iteratedDeriv i (fun t : ℝ => Real.log (P.eval t)) 0 = ∑ x : Fin i → κ, (∏ e, y (x e)) * cum (M x) univ := by
  set A : SF (Fin i) := fun S => (S.card.factorial : ℝ) * P.coeff S.card with hA
  have hA0 : A ∅ = 1 := by
    have h := moment ∅
    have hd : dom z (∅ : Finset (Fin i)) = {fun _ => z} := by
      ext x
      rw [mem_dom, mem_singleton]
      constructor
      · intro h; funext v; exact h v (notMem_empty _)
      · rintro rfl v _; rfl
    rw [hd, sum_singleton, prod_empty, one_mul, M0] at h
    exact h
  have hP : P.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simpa [hA] using hA0
  have huniv : (univ : Finset (Fin i)).Nonempty := ⟨⟨0, hi⟩, mem_univ _⟩
  have h1 := log_deriv_cum P hP huniv
  rw [card_univ, Fintype.card_fin] at h1
  rw [h1]
  set Ws : Finset (Fin i) → (Fin i → κ) → ℝ := fun S x => ∏ e ∈ S, y (x e) with hWs
  set K : SF (Fin i) := fun S => ∑ x ∈ dom z S, Ws S x * cum (M x) S with hK
  obtain ⟨c, hc⟩ := huniv
  have h2 : A * D c K = D c A := by
    refine SF.ext fun S => ?_
    rw [mul_comm, SF.mul_apply, D_apply]
    split_ifs with hcS
    swap
    · refine sum_eq_zero fun T hT => ?_
      rw [D_apply, if_neg (fun h => hcS (mem_powerset.1 hT h)), zero_mul]
    have hterm : ∀ T ∈ S.powerset, D c K T * A (S \ T)
        = ∑ w ∈ dom z S, Ws S w * (D c (cum (M w)) T * M w (S \ T)) := by
      intro T hT
      have hTS := mem_powerset.1 hT
      by_cases hcT : c ∈ T
      swap
      · simp [D_apply, hcT]
      have hAm : A (S \ T) = ∑ x ∈ dom z (S \ T), Ws (S \ T) x * M x (S \ T) := moment (S \ T)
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
        set w : Fin i → κ := fun v => if v ∈ T then a v else b v with hw
        have wa : ∀ v, v ∈ T → w v = a v := fun v h => if_pos h
        have wb : ∀ v, v ∈ S \ T → w v = b v := fun v h => if_neg (hmemdiff _ h)
        have hW : Ws S w = Ws T a * Ws (S \ T) b := by
          simp only [hWs]
          rw [← prod_sdiff hTS, mul_comm]
          congr 1
          · exact prod_congr rfl fun e he => by rw [wa e he]
          · exact prod_congr rfl fun e he => by rw [wb e he]
        have hC : cum (M w) T = cum (M a) T := by
          refine cum_local (M0 _) (M0 _) ⟨c, hcT⟩ fun U hU => ?_
          exact loc _ _ _ fun v hv => wa v (hU hv)
        rw [hW, hC, loc w b (S \ T) wb]
        ring
    rw [sum_congr rfl hterm, sum_comm]
    have hAS : A S = ∑ w ∈ dom z S, Ws S w * M w S := moment S
    rw [hAS]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum]
    congr 1
    have h := congrFun (mul_D_cum (M0 w) c) S
    rw [mul_comm, D_apply, if_pos hcS] at h
    exact h
  have h3 := cum_unique (f := A) (K := K) hA0 hc h2
  have hd : dom z (univ : Finset (Fin i)) = univ := by
    ext x
    simp [mem_dom]
  rw [← h3]
  simp only [hK, hd, hWs]

/-- A sum over the injective placements of `S` is a sum over the sets of the same size. -/
theorem sum_inj (z : κ) (S : Finset (Fin i)) (F : Finset κ → ℝ) :
    ∑ x ∈ (dom z S).filter (fun x => Set.InjOn x S), F (S.image x) =
      S.card.factorial * ∑ X ∈ (univ : Finset κ).powersetCard S.card, F X := by
  set P := (dom z S).filter (fun x => Set.InjOn x S) with hP
  have hmaps : ∀ x ∈ P, S.image x ∈ (univ : Finset κ).powersetCard S.card := by
    intro x hx
    exact mem_powersetCard.2 ⟨subset_univ _, card_image_of_injOn (mem_filter.1 hx).2⟩
  rw [mul_sum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun X hX => ?_
  have hXc := (mem_powersetCard.1 hX).2
  have hval : ∀ x ∈ P.filter (fun x => S.image x = X), F (S.image x) = F X := fun x hx => by
    rw [(mem_filter.1 hx).2]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  congr 2
  have hc : Fintype.card S = Fintype.card X := by rw [Fintype.card_coe, Fintype.card_coe, hXc]
  have e0 : Fintype.card (S ≃ X) = S.card.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_coe]
  rw [← e0, ← card_univ]
  symm
  refine card_bij (fun σ _ e => if h : e ∈ S then (σ ⟨e, h⟩).1 else z) (fun σ _ => ?_)
    (fun σ _ τ _ h => ?_) (fun x hx => ?_)
  · have hx : ∀ e (he : e ∈ S), (if h : e ∈ S then (σ ⟨e, h⟩).1 else z) = (σ ⟨e, he⟩).1 :=
      fun e he => dif_pos he
    have himg : S.image (fun e => if h : e ∈ S then (σ ⟨e, h⟩).1 else z) = X := by
      ext m
      rw [mem_image]
      constructor
      · rintro ⟨e, he, rfl⟩
        rw [hx e he]; exact (σ ⟨e, he⟩).2
      · intro hm
        refine ⟨(σ.symm ⟨m, hm⟩).1, (σ.symm ⟨m, hm⟩).2, ?_⟩
        rw [hx _ (σ.symm ⟨m, hm⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_dom.2 fun e he => dif_neg he, ?_⟩, himg⟩
    intro a ha b hb h
    dsimp only at h
    rw [hx a ha, hx b hb] at h
    exact congrArg Subtype.val (σ.injective (Subtype.ext h))
  · refine Equiv.ext fun a => Subtype.ext ?_
    have := congrFun h a.1
    simpa only [dif_pos a.2, Subtype.coe_eta] using this
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    have inj := (mem_filter.1 h1).2
    have hmem : ∀ a : S, x a.1 ∈ X := fun a => h2 ▸ mem_image_of_mem _ a.2
    have hb : Function.Bijective (fun a : S => (⟨x a.1, hmem a⟩ : X)) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => ?_, hc⟩
      exact Subtype.ext (inj a.2 b.2 (congrArg Subtype.val h))
    refine ⟨Equiv.ofBijective _ hb, mem_univ _, funext fun e => ?_⟩
    by_cases he : e ∈ S
    · rw [dif_pos he]; rfl
    · rw [dif_neg he]
      exact (mem_dom.1 (mem_filter.1 h1).1 e he).symm

end Gen

/-! ## The moments of `W` -/

/-- The number of the Hamiltonian pairs of `K_{n,n}` which contain `X`. -/
def cnt (X : Finset (Fin n × Fin n)) : ℕ := ((hp n).filter fun q => ∀ e ∈ X, edg q e.1 e.2).card

def Mx (x : Fin i → Fin n × Fin n) : SF (Fin i) := fun S =>
  if Set.InjOn x S then (cnt (S.image x) : ℝ) / (hp n).card else 0

theorem hp_pos (hn : 2 ≤ n) : (0 : ℝ) < (hp n).card := by
  rw [HamBip.Zero.hamCount n (by omega)]
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem Mx_empty (hn : 2 ≤ n) (x : Fin i → Fin n × Fin n) : Mx x ∅ = 1 := by
  unfold Mx cnt
  rw [if_pos (by simp), image_empty, filter_true_of_mem fun q _ e he => absurd he (notMem_empty e),
    div_self (hp_pos hn).ne']

theorem Mx_loc (x x' : Fin i → Fin n × Fin n) (U : Finset (Fin i)) (h : ∀ v ∈ U, x v = x' v) : Mx x U = Mx x' U := by
  have a : Set.InjOn x U ↔ Set.InjOn x' U := Set.EqOn.injOn_iff fun v hv => h v hv
  have b : U.image x = U.image x' := image_congr fun v hv => h v hv
  unfold Mx
  simp only [a, b]

/-- The cells of a pair. -/
def cellsOf (q : Pr n) : Finset (Fin n × Fin n) := (univ.image fun c => (c, q.1 c)) ∪ univ.image fun c => (c, q.2 c)

theorem mem_cellsOf {q : Pr n} {e : Fin n × Fin n} : e ∈ cellsOf q ↔ edg q e.1 e.2 := by
  unfold cellsOf edg
  simp only [mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    exacts [.inl rfl, .inr rfl]
  · rintro (h | h)
    exacts [.inl ⟨e.1, Prod.ext rfl h⟩, .inr ⟨e.1, Prod.ext rfl h⟩]

theorem coeff_WH (hn : 2 ≤ n) (G : Bip n) (p : ℝ) (k : ℕ) : (WH G p).coeff k =
    (∑ X ∈ (univ : Finset (Fin n × Fin n)).powersetCard k, (cnt X : ℝ) * ∏ e ∈ X, Ymat G p e.1 e.2) /
      (hp n).card := by
  have one : ∀ q ∈ hp n, (∏ c, ((1 + Polynomial.C (Ymat G p c (q.1 c)) * Polynomial.X) *
      (1 + Polynomial.C (Ymat G p c (q.2 c)) * Polynomial.X))).coeff k =
      ∑ X ∈ (cellsOf q).powersetCard k, ∏ e ∈ X, Ymat G p e.1 e.2 := by
    intro q hq
    have ap := (mem_filter.1 hq).2.apart hn
    have e : ∏ c, ((1 + Polynomial.C (Ymat G p c (q.1 c)) * Polynomial.X) *
        (1 + Polynomial.C (Ymat G p c (q.2 c)) * Polynomial.X)) =
        ∏ e ∈ cellsOf q, (1 + Polynomial.C (Ymat G p e.1 e.2) * Polynomial.X) := by
      unfold cellsOf
      rw [prod_union, prod_image, prod_image, ← prod_mul_distrib]
      · exact fun a _ b _ h => (Prod.mk.inj h).1
      · exact fun a _ b _ h => (Prod.mk.inj h).1
      · refine disjoint_left.2 fun e h h' => ?_
        obtain ⟨a, -, rfl⟩ := mem_image.1 h
        obtain ⟨b, -, q'⟩ := mem_image.1 h'
        obtain ⟨x, y⟩ := Prod.mk.inj q'
        rw [x] at y
        exact ap a y.symm
    rw [e, prod_one_add, Polynomial.finsetSum_coeff, powersetCard_eq_filter, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    have f : ∏ e ∈ t, (Polynomial.C (Ymat G p e.1 e.2) * Polynomial.X) =
        Polynomial.C (∏ e ∈ t, Ymat G p e.1 e.2) * Polynomial.X ^ t.card := by
      rw [prod_mul_distrib, prod_const, map_prod]
    rw [f, Polynomial.coeff_C_mul_X_pow]
    by_cases h : t.card = k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  unfold WH
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, sum_congr rfl one, div_eq_inv_mul]
  congr 1
  have swap : ∀ q : Pr n, ∑ X ∈ (cellsOf q).powersetCard k, ∏ e ∈ X, Ymat G p e.1 e.2 =
      ∑ X ∈ (univ : Finset (Fin n × Fin n)).powersetCard k,
        if ∀ e ∈ X, edg q e.1 e.2 then ∏ e ∈ X, Ymat G p e.1 e.2 else 0 := by
    intro q
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext X
    rw [mem_filter, mem_powersetCard, mem_powersetCard]
    constructor
    · rintro ⟨s, c⟩
      exact ⟨⟨subset_univ _, c⟩, fun e he => mem_cellsOf.1 (s he)⟩
    · rintro ⟨⟨-, c⟩, h⟩
      exact ⟨fun e he => mem_cellsOf.2 (h e he), c⟩
  rw [sum_congr rfl fun q _ => swap q, sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem moment (hn : 2 ≤ n) (G : Bip n) (p : ℝ) (z : Fin n × Fin n) (S : Finset (Fin i)) :
    (S.card.factorial : ℝ) * (WH G p).coeff S.card =
      ∑ x ∈ dom z S, (∏ e ∈ S, Ymat G p (x e).1 (x e).2) * Mx x S := by
  set F : Finset (Fin n × Fin n) → ℝ := fun X => (cnt X : ℝ) * (∏ e ∈ X, Ymat G p e.1 e.2) / (hp n).card with hF
  have e : ∑ x ∈ dom z S, (∏ e ∈ S, Ymat G p (x e).1 (x e).2) * Mx x S =
      ∑ x ∈ (dom z S).filter (fun x => Set.InjOn x S), F (S.image x) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold Mx
    split_ifs with h
    · simp only [hF]
      rw [prod_image h]; ring
    · rw [mul_zero]
  rw [e, sum_inj z S F, coeff_WH hn]
  simp only [hF]
  rw [sum_div]

/-! ## The invariance of the number of pairs -/

theorem cnt_relabel (α β : Perm (Fin n)) (X : Finset (Fin n × Fin n)) : cnt (X.image (Prod.map α β)) = cnt X := by
  have ham : ∀ (α β : Perm (Fin n)) (σ τ : Perm (Fin n)), IsHam σ τ →
      IsHam (α.symm.trans (σ.trans β)) (α.symm.trans (τ.trans β)) := by
    intro α β σ τ h x y
    have e : (α.symm.trans (σ.trans β))⁻¹ * (α.symm.trans (τ.trans β)) = α * (σ⁻¹ * τ) * α⁻¹ := by
      refine Equiv.ext fun u => ?_
      simp [Perm.mul_apply, Perm.inv_def]
    rw [e, Perm.sameCycle_conj]
    exact h _ _
  unfold cnt
  refine card_bij' (fun q _ => (α.trans (q.1.trans β.symm), α.trans (q.2.trans β.symm)))
    (fun q _ => (α.symm.trans (q.1.trans β), α.symm.trans (q.2.trans β))) (fun q hq => ?_) (fun q hq => ?_)
    (fun q _ => ?_) fun q _ => ?_
  · obtain ⟨h, c⟩ := mem_filter.1 hq
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, fun e he => ?_⟩
    · have := ham α.symm β.symm _ _ (mem_filter.1 h).2
      simpa using this
    have := c (Prod.map α β e) (mem_image_of_mem _ he)
    unfold edg at this ⊢
    simp only [Prod.map_fst, Prod.map_snd, Equiv.trans_apply] at this ⊢
    exact this.imp (fun x => by rw [x, symm_apply_apply]) fun x => by rw [x, symm_apply_apply]
  · obtain ⟨h, c⟩ := mem_filter.1 hq
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ham α β _ _ (mem_filter.1 h).2⟩, fun e he => ?_⟩
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    have := c f hf
    unfold edg at this ⊢
    simp only [Prod.map_fst, Prod.map_snd, Equiv.trans_apply, symm_apply_apply]
    exact this.imp (fun x => by rw [x]) fun x => by rw [x]
  · refine Prod.ext (Equiv.ext fun u => ?_) (Equiv.ext fun u => ?_) <;> simp
  · refine Prod.ext (Equiv.ext fun u => ?_) (Equiv.ext fun u => ?_) <;> simp

theorem Mx_relabel (α β : Perm (Fin n)) (x : Fin i → Fin n × Fin n) : Mx (fun e => Prod.map α β (x e)) = Mx x := by
  funext S
  have inj : Function.Injective (Prod.map α β : Fin n × Fin n → _) := α.injective.prodMap β.injective
  have a : Set.InjOn (fun e => Prod.map α β (x e)) S ↔ Set.InjOn x S :=
    ⟨fun h u hu v hv q => h hu hv (congrArg (Prod.map α β) q), fun h u hu v hv q => h hu hv (inj q)⟩
  have b : S.image (fun e => Prod.map α β (x e)) = (S.image x).image (Prod.map α β) := by rw [image_image]; rfl
  unfold Mx
  rw [b, cnt_relabel]
  simp only [a]

end

end HamBip.Tay
