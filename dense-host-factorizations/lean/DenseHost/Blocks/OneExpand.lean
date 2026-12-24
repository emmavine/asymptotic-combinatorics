module

public import DenseHost.Blocks.Plan
public import OneFactorizations.ClusterExpansion.RookDisc

@[expose] public section

/-!
# `StepOne`, part 1: the number of perfect matchings of the blow-up as a finite series in hafnians
-/

namespace DenseHost.Blocks

open Finset Equiv OneFactorizations OneFactorizations.Common OneFactorizations.ClusterExpansion
open scoped Classical

noncomputable section

variable {M : ℕ}

/-- The recursion of the sum over perfect matchings at one point. -/
lemma mh_rec (W : Fin M → Fin M → ℂ) (hW : ∀ a b, W a b = W b a) {U : Finset (Fin M)} {c : Fin M}
    (hc : c ∈ U) : mh W U = ∑ d ∈ U.erase c, W c d * mh W (U \ {c, d}) := by
  have h3 : ∀ σ ∈ mOn U, σ c ∈ U.erase c := fun σ hσ =>
    mem_erase.2 ⟨((mem_mOn.1 hσ).2 c).2 hc, mOn_apply_mem hσ hc⟩
  unfold mh
  rw [← sum_fiberwise_of_maps_to h3]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_erase] at hd
  exact mh_edge W hW hd.1.symm hc hd.2

lemma mh_empty (W : Fin M → Fin M → ℂ) : mh W ∅ = 1 := by
  rw [mh, mOn_empty, sum_singleton, filter_empty, prod_empty]

/-- Expansion of the matchings of a sum of two weights. -/
lemma mh_add (V W : Fin M → Fin M → ℂ) (hV : ∀ a b, V a b = V b a) (hW : ∀ a b, W a b = W b a)
    (U : Finset (Fin M)) :
    mh (fun a b => V a b + W a b) U = ∑ T ∈ U.powerset, mh V (U \ T) * mh W T := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp [mh_empty]
    have hsub : ∀ d, U \ {c, d} ⊂ U := fun d =>
      (ssubset_iff_of_subset sdiff_subset).2 ⟨c, hc, by simp⟩
    rw [mh_rec _ (fun a b => by rw [hV a b, hW a b]) hc,
      ← sum_filter_add_sum_filter_not U.powerset (fun T => c ∈ T)]
    have e1 : ∑ d ∈ U.erase c, (V c d + W c d) * mh (fun a b => V a b + W a b) (U \ {c, d}) =
        (∑ d ∈ U.erase c, ∑ T ∈ (U \ {c, d}).powerset,
          V c d * (mh V ((U \ {c, d}) \ T) * mh W T)) +
        ∑ d ∈ U.erase c, ∑ T ∈ (U \ {c, d}).powerset,
          W c d * (mh V ((U \ {c, d}) \ T) * mh W T) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [ih _ (hsub d), add_mul, mul_sum, mul_sum]
    rw [e1, add_comm]
    congr 1
    · -- the point `c` is matched by `W`
      have r : ∀ T ∈ U.powerset.filter (fun T => c ∈ T), mh V (U \ T) * mh W T =
          ∑ d ∈ T.erase c, W c d * (mh V (U \ T) * mh W (T \ {c, d})) := fun T hT => by
        rw [mem_filter] at hT
        rw [mh_rec W hW hT.2, mul_sum]
        exact sum_congr rfl fun d _ => by ring
      rw [sum_congr rfl r, sum_sigma', sum_sigma']
      refine sum_bij' (fun x _ => ⟨insert c (insert x.1 x.2), x.1⟩)
        (fun y _ => ⟨y.2, y.1 \ {c, y.2}⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨d, T⟩ h
        simp only [mem_sigma, mem_powerset, mem_erase] at h
        obtain ⟨⟨hdc, hdU⟩, hT⟩ := h
        simp only [mem_sigma, mem_filter, mem_powerset, mem_insert_self, and_true, mem_erase]
        refine ⟨insert_subset hc (insert_subset hdU (hT.trans sdiff_subset)), hdc,
          mem_insert_of_mem (mem_insert_self _ _)⟩
      · rintro ⟨T, d⟩ h
        simp only [mem_sigma, mem_filter, mem_powerset, mem_erase] at h
        obtain ⟨⟨hT, hcT⟩, hdc, hdT⟩ := h
        simp only [mem_sigma, mem_erase, mem_powerset]
        exact ⟨⟨hdc, hT hdT⟩, sdiff_subset_sdiff hT le_rfl⟩
      · rintro ⟨d, T⟩ h
        simp only [mem_sigma, mem_powerset, mem_erase] at h
        obtain ⟨-, hT⟩ := h
        have hcT : c ∉ T := fun h => by simpa using (Finset.mem_sdiff.1 (hT h)).2
        have hdT : d ∉ T := fun h => by simpa using (Finset.mem_sdiff.1 (hT h)).2
        have : insert c (insert d T) \ {c, d} = T := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h | h | h, hn⟩
            exacts [absurd (Or.inl h) hn, absurd (Or.inr h) hn, h]
          · exact fun hx => ⟨Or.inr (Or.inr hx), fun h => h.elim (fun e => hcT (e ▸ hx))
              (fun e => hdT (e ▸ hx))⟩
        simp [this]
      · rintro ⟨T, d⟩ h
        simp only [mem_sigma, mem_filter, mem_powerset, mem_erase] at h
        obtain ⟨⟨-, hcT⟩, -, hdT⟩ := h
        have : insert c (insert d (T \ {c, d})) = T := by
          ext x
          simp only [mem_insert, mem_sdiff, mem_singleton]
          constructor
          · rintro (rfl | rfl | ⟨h, -⟩)
            exacts [hcT, hdT, h]
          · intro hx
            by_cases h1 : x = c
            · exact Or.inl h1
            by_cases h2 : x = d
            · exact Or.inr (Or.inl h2)
            exact Or.inr (Or.inr ⟨hx, fun h => h.elim h1 h2⟩)
        simp [this]
      · rintro ⟨d, T⟩ h
        simp only [mem_sigma, mem_powerset, mem_erase] at h
        obtain ⟨-, hT⟩ := h
        have hcT : c ∉ T := fun h => by simpa using (Finset.mem_sdiff.1 (hT h)).2
        have hdT : d ∉ T := fun h => by simpa using (Finset.mem_sdiff.1 (hT h)).2
        have h1 : U \ insert c (insert d T) = (U \ {c, d}) \ T := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_singleton]
          tauto
        have h2 : insert c (insert d T) \ {c, d} = T := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h | h | h, hn⟩
            exacts [absurd (Or.inl h) hn, absurd (Or.inr h) hn, h]
          · exact fun hx => ⟨Or.inr (Or.inr hx), fun h => h.elim (fun e => hcT (e ▸ hx))
              (fun e => hdT (e ▸ hx))⟩
        simp only [h1, h2]
    · -- the point `c` is matched by `V`
      have r : ∀ T ∈ U.powerset.filter (fun T => c ∉ T), mh V (U \ T) * mh W T =
          ∑ d ∈ (U \ T).erase c, V c d * (mh V ((U \ T) \ {c, d}) * mh W T) := fun T hT => by
        rw [mem_filter] at hT
        rw [mh_rec V hV (mem_sdiff.2 ⟨hc, hT.2⟩), sum_mul]
        exact sum_congr rfl fun d _ => by ring
      rw [sum_congr rfl r]
      refine sum_comm' (fun T d => ?_) |>.trans (sum_congr rfl fun d _ => sum_congr rfl fun T _ => ?_)
        |>.symm
      · simp only [mem_filter, mem_powerset, mem_erase, mem_sdiff]
        constructor
        · rintro ⟨⟨hT, hcT⟩, hdc, hdU, hdT⟩
          refine ⟨fun x hx => mem_sdiff.2 ⟨hT hx, ?_⟩, hdc, hdU⟩
          simp only [mem_insert, mem_singleton]
          rintro (rfl | rfl)
          exacts [hcT hx, hdT hx]
        · rintro ⟨hT, hdc, hdU⟩
          refine ⟨⟨hT.trans sdiff_subset, fun h => ?_⟩, hdc, hdU, fun h => ?_⟩
          · simpa using (Finset.mem_sdiff.1 (hT h)).2
          · simpa using (Finset.mem_sdiff.1 (hT h)).2
      · congr 3
        ext x
        simp only [mem_sdiff, mem_insert, mem_singleton]
        tauto

/-- The matchings for a constant weight. -/
lemma mh_const (c : ℂ) (V : Finset (Fin M)) :
    mh (fun _ _ => c) V = if Even V.card then c ^ (V.card / 2) * ((V.card - 1).doubleFactorial : ℂ) else 0 := by
  induction V using Finset.strongInduction with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [mh_empty]
    have h1 : ∀ σ ∈ mOn V, ∏ v ∈ V.filter (fun v => v < σ v), c = c ^ (V.card / 2) := by
      intro σ hσ
      rw [prod_const]
      congr 1
      have hA : (V.filter fun v => v < σ v).card = (V.filter fun v => σ v < v).card := by
        refine card_bij' (fun v _ => σ v) (fun v _ => σ v) (fun v hv => ?_) (fun v hv => ?_)
          (fun v _ => (mem_mOn.1 hσ).1 v) (fun v _ => (mem_mOn.1 hσ).1 v)
        · rw [mem_filter] at hv ⊢
          exact ⟨mOn_apply_mem hσ hv.1, by rw [(mem_mOn.1 hσ).1]; exact hv.2⟩
        · rw [mem_filter] at hv ⊢
          exact ⟨mOn_apply_mem hσ hv.1, by rw [(mem_mOn.1 hσ).1]; exact hv.2⟩
      have hB : V.filter (fun v => ¬ v < σ v) = V.filter fun v => σ v < v :=
        filter_congr fun v hv => by
          have : σ v ≠ v := ((mem_mOn.1 hσ).2 v).2 hv
          constructor
          · exact fun h => lt_of_le_of_ne (not_lt.1 h) this
          · exact fun h => not_lt.2 h.le
      have := card_filter_add_card_filter_not (s := V) (fun v => v < σ v)
      rw [hB, ← hA] at this
      omega
    unfold mh
    rw [sum_congr rfl h1, sum_const, card_mOn, nsmul_eq_mul]
    split_ifs
    · ring
    · simp

/-- Numbers of points of `U` above each site. -/
def cnt {N : ℕ} (f : Fin M → Fin N) (U : Finset (Fin M)) (b : Fin N) : ℕ := (U.filter fun a => f a = b).card

lemma cnt_erase {N : ℕ} (f : Fin M → Fin N) {U : Finset (Fin M)} {c : Fin M} (hc : c ∈ U) :
    cnt f U = cnt f (U.erase c) + e1 (f c) := by
  funext b
  unfold cnt e1
  rw [Pi.add_apply, filter_erase]
  by_cases h : f c = b
  · subst h
    rw [Pi.single_eq_same]
    have hm : c ∈ U.filter (fun a => f a = f c) := mem_filter.2 ⟨hc, rfl⟩
    exact (card_erase_add_one hm).symm
  · rw [Pi.single_eq_of_ne (Ne.symm h), erase_eq_of_notMem (by simp [h]), add_zero]

/-- Matchings of points carrying the weight of their sites are moments of the sites. -/
lemma mh_comp {N : ℕ} (R : Fin N → Fin N → ℂ) (hR : ∀ a b, R a b = R b a) (f : Fin M → Fin N)
    (U : Finset (Fin M)) : mh (fun a b => R (f a) (f b)) U = haf R (cnt f U) := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · have : cnt f ∅ = 0 := by funext b; simp [cnt]
      rw [this, haf_zero, mh_empty]
    rw [mh_rec _ (fun a b => hR _ _) hc, cnt_erase f hc, haf_wick R hR]
    have key : ∀ d, (cnt f (U.erase c) d : ℂ) * haf R (cnt f (U.erase c) - e1 d) =
        ∑ a ∈ (U.erase c).filter (fun a => f a = d), haf R (cnt f (U \ {c, a})) := by
      intro d
      have h1 : ∀ a ∈ (U.erase c).filter (fun a => f a = d),
          haf R (cnt f (U \ {c, a})) = haf R (cnt f (U.erase c) - e1 d) := by
        intro a ha
        rw [mem_filter] at ha
        have e : U \ {c, a} = (U.erase c).erase a := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
          tauto
        rw [e, cnt_erase f ha.1, ha.2]
        congr 2
        funext b
        simp
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
      rfl
    simp only [mul_assoc, key, mul_sum]
    rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (s := U.erase c) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun d _ => sum_congr rfl fun a ha => ?_
    rw [mem_filter] at ha
    rw [ha.2, ih _ ((ssubset_iff_of_subset sdiff_subset).2 ⟨c, hc, by simp⟩)]

variable {N k : ℕ}

/-- The site of a point of the blow-up. -/
def site (a : Fin (N * k)) : Fin N := (finProdFinEquiv.symm a).1

/-- Summing over sets of points of the blow-up. -/
lemma sum_cnt (φ : (Fin N → ℕ) → ℂ) :
    ∑ U : Finset (Fin (N * k)), φ (cnt site U) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin N => range (k + 1)), (∏ a, (k.choose (p a) : ℂ)) * φ p := by
  let e : (Fin N → Finset (Fin k)) ≃ Finset (Fin (N * k)) :=
    { toFun := fun V => univ.filter fun a => (finProdFinEquiv.symm a).2 ∈ V (finProdFinEquiv.symm a).1
      invFun := fun U b => univ.filter fun i => finProdFinEquiv (b, i) ∈ U
      left_inv := fun V => by funext b; ext i; simp [-finProdFinEquiv_symm_apply]
      right_inv := fun U => by
        ext a
        simp [-finProdFinEquiv_symm_apply, Prod.mk.eta] }
  have hc : ∀ V : Fin N → Finset (Fin k), cnt site (e V) = fun b => (V b).card := by
    intro V
    funext b
    have h : (e V).filter (fun a => site a = b) = (V b).image fun i => finProdFinEquiv (b, i) := by
      ext a
      have hm : a ∈ e V ↔ (finProdFinEquiv.symm a).2 ∈ V (finProdFinEquiv.symm a).1 := by
        simp [e, -finProdFinEquiv_symm_apply]
      rw [mem_filter, mem_image, hm]
      unfold site
      constructor
      · rintro ⟨h, rfl⟩
        refine ⟨(finProdFinEquiv.symm a).2, ?_, ?_⟩
        · exact h
        · rw [Prod.mk.eta, apply_symm_apply]
      · rintro ⟨i, hi, rfl⟩
        simp [-finProdFinEquiv_symm_apply, hi]
    unfold cnt
    rw [h, card_image_of_injective]
    intro i j hij
    exact (Prod.ext_iff.1 (finProdFinEquiv.injective hij)).2
  rw [← e.sum_comp]
  simp only [hc]
  have hm : ∀ V ∈ (univ : Finset (Fin N → Finset (Fin k))),
      (fun b => (V b).card) ∈ Fintype.piFinset (fun _ : Fin N => range (k + 1)) := fun V _ =>
    Fintype.mem_piFinset.2 fun b => mem_range.2 (Nat.lt_succ_of_le
      ((card_le_univ _).trans_eq (Fintype.card_fin k)))
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun p _ => ?_
  have h : univ.filter (fun V : Fin N → Finset (Fin k) => (fun b => (V b).card) = p) =
      Fintype.piFinset fun b => univ.powersetCard (p b) := by
    ext V
    simp [Fintype.mem_piFinset, funext_iff, mem_powersetCard]
  rw [sum_congr rfl (fun V hV => by rw [(mem_filter.1 hV).2] : ∀ V ∈ univ.filter
    (fun V : Fin N → Finset (Fin k) => (fun b => (V b).card) = p), φ (fun b => (V b).card) = φ p),
    sum_const, nsmul_eq_mul, h, Fintype.card_piFinset]
  simp [card_powersetCard]

/-- The perfect matchings of the blow-up as matchings of `Fin (N k)`. -/
lemma card_pms_eq (G : SimpleGraph (Fin N)) :
    ((pms (k := k) G fun _ => ()).card : ℂ) =
      mh (fun a b : Fin (N * k) => if G.Adj (site a) (site b) then 1 else 0) univ := by
  have h : (pms (k := k) G fun _ => ()).card =
      ((mOn (univ : Finset (Fin (N * k)))).filter fun σ => ∀ a, G.Adj (site a) (site (σ a))).card := by
    refine card_equiv (permCongr finProdFinEquiv) fun ω => ?_
    have ap : ∀ a, permCongr finProdFinEquiv ω a =
        finProdFinEquiv (ω (finProdFinEquiv.symm a)) := fun a => rfl
    have st : ∀ a, site (permCongr finProdFinEquiv ω a) = (ω (finProdFinEquiv.symm a)).1 := fun a => by
      rw [ap, site, symm_apply_apply]
    simp only [pms, mem_filter, mem_univ, true_and, mem_mOn, iff_true, st]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun a => ?_, fun a ha => ?_⟩, fun a => (h2 _).2⟩
      · rw [ap, ap, symm_apply_apply, h1, apply_symm_apply]
      · have h3 := (h2 (finProdFinEquiv.symm a)).2
        rw [← st, ha] at h3
        exact G.irrefl h3
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨fun a => ?_, fun a => ⟨rfl, ?_⟩⟩
      · have := h1 (finProdFinEquiv a)
        rw [ap, ap, symm_apply_apply, symm_apply_apply] at this
        exact finProdFinEquiv.injective this
      · have := h2 (finProdFinEquiv a)
        rwa [site, symm_apply_apply] at this
  rw [h, mh, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have h1 : (∀ a, G.Adj (site a) (site (σ a))) ↔
      ∀ v ∈ (univ : Finset (Fin (N * k))).filter (fun v => v < σ v), G.Adj (site v) (site (σ v)) := by
    refine ⟨fun h v _ => h v, fun h a => ?_⟩
    have ha : σ a ≠ a := ((mem_mOn.1 hσ).2 a).2 (mem_univ a)
    rcases lt_or_gt_of_ne ha with hlt | hlt
    · have := h (σ a) (mem_filter.2 ⟨mem_univ _, by rwa [(mem_mOn.1 hσ).1]⟩)
      rw [(mem_mOn.1 hσ).1] at this
      exact this.symm
    · exact h a (mem_filter.2 ⟨mem_univ _, hlt⟩)
  rw [prod_boole]
  simp only [h1]
  split_ifs <;> simp

end

end DenseHost.Blocks
