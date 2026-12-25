module

public import BoundedDegree.Local.Cumulants.Cumulant

@[expose] public section

/-!
# The exponential formula

`α` is a finite set of items with weights `w`, `M` gives the moment of a multiset of items.
`Ecoef n` is the `n`-th derivative of `E(t) = ∑ tⁿ/n! ∑_{f : Fin n → α} w(f) M(f)`, `Kcoef n` the same sum with
the cumulant of the items; `iteratedDeriv_log` states `(log E)⁽ⁿ⁾(0) = Kcoef n` for `n ≥ 1`.
-/

namespace BoundedDegree.Cum

open Finset Filter
open scoped Topology Nat

variable {α ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The moment of the items `f i`, `i ∈ B`. -/
def Mf (M : Multiset α → ℂ) (f : ι → α) (B : Finset ι) : ℂ := M (B.val.map f)

lemma Mf_empty {M : Multiset α → ℂ} (h0 : M 0 = 1) (f : ι → α) : Mf M f ∅ = 1 := by
  simpa [Mf]

lemma Mf_map (M : Multiset α → ℂ) (f : κ → α) (e : ι ↪ κ) (B : Finset ι) :
    Mf M f (B.map e) = Mf M (f ∘ e) B := by
  simp [Mf, Multiset.map_map]

lemma cum_Mf_map {M : Multiset α → ℂ} (h0 : M 0 = 1) (f : κ → α) (e : ι ↪ κ) (s : Finset ι) :
    cum (Mf M f) (s.map e) = cum (Mf M (f ∘ e)) s := by
  rw [← cum_map (Mf M f) (Mf_empty h0 f) e s]
  exact congrArg (fun g => cum g s) (funext fun B => Mf_map M f e B)

variable [Fintype α]

noncomputable def Ecoef (M : Multiset α → ℂ) (w : α → ℂ) (n : ℕ) : ℂ :=
  ∑ f : Fin n → α, (∏ i, w (f i)) * Mf M f univ

noncomputable def Kcoef (M : Multiset α → ℂ) (w : α → ℂ) (n : ℕ) : ℂ :=
  ∑ f : Fin n → α, (∏ i, w (f i)) * cum (Mf M f) univ

/-- Sequences split over a block and its complement. -/
lemma sum_split {n k : ℕ} (B : Finset (Fin n)) (hk : B.card = k) (hk' : Bᶜ.card = n - k)
    (g1 : (Fin k → α) → ℂ) (g2 : (Fin (n - k) → α) → ℂ) :
    ∑ f : Fin n → α, g1 (f ∘ B.orderEmbOfFin hk) * g2 (f ∘ Bᶜ.orderEmbOfFin hk')
      = (∑ f, g1 f) * ∑ f, g2 f := by
  rw [sum_mul_sum, ← sum_product', univ_product_univ]
  refine Fintype.sum_equiv
    ((Equiv.arrowCongr (finSumEquivOfFinset hk hk').symm (Equiv.refl α)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun f => ?_
  congr 1

lemma prod_split {n k : ℕ} (B : Finset (Fin n)) (hk : B.card = k) (hk' : Bᶜ.card = n - k)
    (g : Fin n → ℂ) :
    ∏ i, g i = (∏ i, g (B.orderEmbOfFin hk i)) * ∏ i, g (Bᶜ.orderEmbOfFin hk' i) := by
  rw [← prod_mul_prod_compl B]
  congr 1
  · conv_lhs => rw [← B.map_orderEmbOfFin_univ hk]
    rw [prod_map]
    rfl
  · conv_lhs => rw [← Bᶜ.map_orderEmbOfFin_univ hk']
    rw [prod_map]
    rfl

lemma Ecoef_rec {M : Multiset α → ℂ} (h0 : M 0 = 1) (w : α → ℂ) (n : ℕ) :
    Ecoef M w (n + 1)
      = ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (Kcoef M w (k + 1) * Ecoef M w (n - k)) := by
  have h1 : ∀ f : Fin (n + 1) → α, (∏ i, w (f i)) * Mf M f univ
      = ∑ B ∈ pt univ (0 : Fin (n + 1)), (∏ i, w (f i)) * (cum (Mf M f) B * Mf M f (univ \ B)) := by
    intro f
    rw [cum_rec (Mf M f) (Mf_empty h0 f) univ 0 (mem_univ _), mul_sum]
  have h2 : ∀ B ∈ pt univ (0 : Fin (n + 1)),
      ∑ f : Fin (n + 1) → α, (∏ i, w (f i)) * (cum (Mf M f) B * Mf M f (univ \ B))
        = Kcoef M w B.card * Ecoef M w (n + 1 - B.card) := by
    intro B _
    have hk' : Bᶜ.card = n + 1 - B.card := by rw [card_compl, Fintype.card_fin]
    rw [Kcoef, Ecoef, ← sum_split B rfl hk']
    refine sum_congr rfl fun f _ => ?_
    have c1 : cum (Mf M f) B = cum (Mf M (f ∘ B.orderEmbOfFin rfl)) univ := by
      conv_lhs => arg 2; rw [← B.map_orderEmbOfFin_univ rfl]
      rw [cum_Mf_map h0]
      rfl
    have c2 : Mf M f (univ \ B) = Mf M (f ∘ Bᶜ.orderEmbOfFin hk') univ := by
      rw [← compl_eq_univ_sdiff]
      conv_lhs => arg 3; rw [← Bᶜ.map_orderEmbOfFin_univ hk']
      rw [Mf_map]
      rfl
    rw [c1, c2, prod_split B rfl hk' (fun i => w (f i))]
    simp only [Function.comp]
    ring
  rw [Ecoef, sum_congr rfl fun f _ => h1 f, sum_comm, sum_congr rfl h2]
  have h3 : pt univ (0 : Fin (n + 1)) = ((univ.erase (0 : Fin (n + 1))).powerset).image (insert 0) := by
    ext B
    simp only [mem_pt, subset_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro h
      exact ⟨B.erase 0, erase_subset_erase _ (subset_univ _), insert_erase h⟩
    · rintro ⟨C, _, rfl⟩
      exact mem_insert_self _ _
  have hn0 : ∀ C ∈ (univ.erase (0 : Fin (n + 1))).powerset, (0 : Fin (n + 1)) ∉ C :=
    fun C hC h => (mem_erase.1 (mem_powerset.1 hC h)).1 rfl
  rw [h3, sum_image]
  · rw [sum_congr rfl (g := fun C : Finset (Fin (n + 1)) =>
        Kcoef M w (C.card + 1) * Ecoef M w (n - C.card)) fun C hC => by
      rw [card_insert_of_notMem (hn0 C hC), Nat.succ_sub_succ]]
    rw [sum_powerset_apply_card (fun k => Kcoef M w (k + 1) * Ecoef M w (n - k)),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
  · intro C hC D hD h
    have h' := congrArg (fun S => S.erase 0) h
    simpa only [erase_insert (hn0 C hC), erase_insert (hn0 D hD)] using h'

/-- The derivatives of `log E`. -/
theorem iteratedDeriv_log {M : Multiset α → ℂ} (h0 : M 0 = 1) (w : α → ℂ) (E : ℂ → ℂ)
    (hE : AnalyticAt ℂ E 0) (hc : ∀ n, iteratedDeriv n E 0 = Ecoef M w n) (n : ℕ) :
    iteratedDeriv (n + 1) (fun t => Complex.log (E t)) 0 = Kcoef M w (n + 1) := by
  have hE00 : Ecoef M w 0 = 1 := by
    simp [Ecoef, Mf, h0]
  have hE0 : E 0 = 1 := by
    rw [← hE00, ← hc 0, iteratedDeriv_zero]
  have hslit : E 0 ∈ Complex.slitPlane := by rw [hE0]; exact Complex.one_mem_slitPlane
  have hlog : AnalyticAt ℂ (fun t => Complex.log (E t)) 0 := hE.clog hslit
  set g := deriv fun t => Complex.log (E t) with hg
  have hga : AnalyticAt ℂ g 0 := hlog.deriv
  have hev : deriv E =ᶠ[𝓝 0] fun t => g t * E t := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), E t ∈ Complex.slitPlane :=
      hE.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit)
    filter_upwards [h1, hE.eventually_analyticAt] with t ht hat
    have hne : E t ≠ 0 := Complex.slitPlane_ne_zero ht
    rw [hg, (hat.differentiableAt.hasDerivAt.clog ht).deriv, div_mul_cancel₀ _ hne]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hL : iteratedDeriv (n + 1) E 0 = iteratedDeriv n (fun t => g t * E t) 0 := by
      rw [iteratedDeriv_succ']
      exact hev.iteratedDeriv_eq n
    have hmul := iteratedDeriv_mul (n := n) (x := (0 : ℂ)) (f := g) (g := E)
      (hga.contDiffAt) (hE.contDiffAt)
    have hfun : (fun t => g t * E t) = g * E := rfl
    rw [hfun, hmul, hc, Ecoef_rec h0] at hL
    have hgd : ∀ k, iteratedDeriv k g 0 = iteratedDeriv (k + 1) (fun t => Complex.log (E t)) 0 :=
      fun k => by rw [iteratedDeriv_succ']
    rw [sum_range_succ, sum_range_succ] at hL
    have heq : ∑ k ∈ range n, (n.choose k : ℂ) * (Kcoef M w (k + 1) * Ecoef M w (n - k))
        = ∑ k ∈ range n, (n.choose k : ℂ) * iteratedDeriv k g 0 * iteratedDeriv (n - k) E 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [hgd, ih k (mem_range.1 hk), hc, mul_assoc]
    rw [heq] at hL
    have := add_left_cancel hL
    rw [Nat.choose_self, Nat.sub_self, hE00, iteratedDeriv_zero, hE0, hgd] at this
    simpa using this.symm

end BoundedDegree.Cum
