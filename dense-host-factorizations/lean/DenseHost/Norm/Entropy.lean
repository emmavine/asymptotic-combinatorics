module

public import DenseHost.Norm.Chain
public import OneFactorizations.Sequential.Chain

@[expose] public section

/-!
# The finite entropy facts used for the upper bound

The Donsker-Varadhan inequality, the splitting of a factorization according to a set of colours, and
the reindexing of the pairs (factor, matching).
-/

namespace DenseHost.Host

open Finset Equiv OneFactorizations OneFactorizations.Sequential DenseHost.Exceptional
open scoped Classical

noncomputable section

variable {N g : ℕ} {G : SimpleGraph (Fin N)}

/-- Donsker-Varadhan on a finite set. -/
lemma dv {ι : Type*} (s : Finset ι) (μ q h : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i) (hμ1 : ∑ i ∈ s, μ i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hpos : ∀ i ∈ s, 0 < μ i → 0 < q i) :
    ∑ i ∈ s, μ i * h i ≤ ∑ i ∈ s, μ i * Real.log (μ i / q i) + Real.log (∑ i ∈ s, q i * Real.exp (h i)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ i ∈ s, q i * Real.exp (h i) := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 < W := by
    have : ∃ i ∈ s, 0 < μ i := by
      by_contra hcon
      push Not at hcon
      have : ∑ i ∈ s, μ i ≤ 0 := sum_nonpos hcon
      linarith
    obtain ⟨i, hi, h0⟩ := this
    rw [hW]
    exact sum_pos' (fun j hj => mul_nonneg (hq j hj) (Real.exp_pos _).le)
      ⟨i, hi, mul_pos (hpos i hi h0) (Real.exp_pos _)⟩
  have key : ∀ i ∈ s, μ i * h i - μ i * Real.log (μ i / q i) - μ i * Real.log W ≤
      q i * Real.exp (h i) / W - μ i := by
    intro i hi
    rcases (hμ i hi).eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg (hq i hi) (Real.exp_pos _).le) hW0.le
    have hqi := hpos i hi h0
    have hy : 0 < q i * Real.exp (h i) / (μ i * W) :=
      div_pos (mul_pos hqi (Real.exp_pos _)) (mul_pos h0 hW0)
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) h0.le
    have e1 : Real.log (q i * Real.exp (h i) / (μ i * W)) = h i - Real.log (μ i / q i) - Real.log W := by
      rw [Real.log_div (mul_pos hqi (Real.exp_pos _)).ne' (mul_pos h0 hW0).ne',
        Real.log_mul hqi.ne' (Real.exp_pos _).ne', Real.log_mul h0.ne' hW0.ne', Real.log_exp,
        Real.log_div h0.ne' hqi.ne']
      ring
    have e2 : μ i * (q i * Real.exp (h i) / (μ i * W) - 1) = q i * Real.exp (h i) / W - μ i := by
      field_simp
    rw [e1, e2] at h1
    refine le_trans (le_of_eq (by ring)) h1
  have h1 := sum_le_sum key
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hμ1, one_mul, ← sum_div, ← hW,
    div_self hW0.ne'] at h1
  linarith

/-- `C log C ≤ C log #s + ∑ c log c` for `C = ∑ c`. -/
lemma log_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i) * Real.log (∑ i ∈ s, c i) ≤
      (∑ i ∈ s, c i) * Real.log (s.card : ℝ) + ∑ i ∈ s, c i * Real.log (c i) := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ i ∈ s, c i := ⟨_, rfl⟩
  rw [← hC]
  rcases (hC ▸ sum_nonneg hc : 0 ≤ C).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul, zero_add]
    refine le_of_eq (sum_eq_zero fun i hi => ?_).symm
    rw [(sum_eq_zero_iff_of_nonneg hc).1 (hC ▸ h0.symm) i hi, zero_mul]
  have hs : s.Nonempty := by
    refine nonempty_iff_ne_empty.2 fun h => ?_
    rw [h, sum_empty] at hC
    linarith
  have hsr : (0 : ℝ) < s.card := by exact_mod_cast card_pos.2 hs
  have key : ∀ i ∈ s, c i * (Real.log C - Real.log s.card - Real.log (c i)) ≤ C / s.card - c i := by
    intro i hi
    rcases (hc i hi).eq_or_lt with h | h
    · rw [← h]; simp only [zero_mul, sub_zero]; exact div_nonneg h0.le hsr.le
    have hy : 0 < C / (s.card * c i) := div_pos h0 (mul_pos hsr h)
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) h.le
    rw [Real.log_div h0.ne' (mul_pos hsr h).ne', Real.log_mul hsr.ne' h.ne'] at h1
    have e : c i * (C / (s.card * c i) - 1) = C / s.card - c i := by field_simp
    rw [e] at h1
    refine le_trans (le_of_eq (by ring)) h1
  have h1 := sum_le_sum key
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hsr.ne', ← hC, sub_self] at h1
  have e : ∑ i ∈ s, c i * (Real.log C - Real.log s.card - Real.log (c i)) =
      C * Real.log C - C * Real.log s.card - ∑ i ∈ s, c i * Real.log (c i) := by
    rw [hC]
    conv_rhs => rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e] at h1
  linarith

/-- The ordered factorizations of `G` with `k` colours. -/
def fz (G : SimpleGraph (Fin N)) (k : ℕ) : Finset (Fin k → Perm (Fin N)) :=
  univ.filter fun F => IsPartial F ∧ ∀ u v, G.Adj u v ↔ ∃ i, F i u = v

lemma card_fz (G : SimpleGraph (Fin N)) (k : ℕ) : (fz G k).card = Col k G := rfl

lemma mem_fz {k : ℕ} {F : Fin k → Perm (Fin N)} :
    F ∈ fz G k ↔ IsPartial F ∧ ∀ u v, G.Adj u v ↔ ∃ i, F i u = v := by
  unfold fz
  rw [mem_filter]
  simp

lemma colourGraph_fz {k : ℕ} {F : Fin k → Perm (Fin N)} (hF : F ∈ fz G k) : IsPartial F ∧ colourGraph F = G := by
  obtain ⟨h1, h2⟩ := mem_fz.1 hF
  refine ⟨h1, ?_⟩
  ext u v
  rw [colourGraph_adj h1, h2]

lemma on_mem_factors {k : ℕ} {F : Fin k → Perm (Fin N)} (hF : F ∈ fz G k) (S : Finset (Fin k)) :
    colourGraphOn F S ∈ factors G S.card := by
  obtain ⟨h1, h2⟩ := mem_fz.1 hF
  refine mem_factors.2 ⟨?_, fun u v h => ?_⟩
  · rw [mem_regs]
    intro v
    have e : univ.filter ((colourGraphOn F S).Adj v) = S.image fun i => F i v := by
      ext w; simp [colourGraphOn_adj h1]
    have hinj : Set.InjOn (fun i => F i v) S := by
      intro i _ j _ h
      by_contra hij
      exact h1.2 hij v h
    have h3 := card_image_of_injOn hinj
    rw [← e] at h3
    convert h3 using 2
  · obtain ⟨i, -, hi⟩ := (colourGraphOn_adj h1 S u v).1 h
    exact (h2 u v).2 ⟨i, hi⟩

/-- The factorizations of `G` whose colours in `S` have union `H`. -/
lemma card_split {k : ℕ} (hG : IsRegular G k) (S : Finset (Fin k)) {H : SimpleGraph (Fin N)}
    (hH : H ∈ factors G S.card) :
    ((fz G k).filter fun F => colourGraphOn F S = H).card = Col S.card H * Col (k - S.card) (G \ H) := by
  have hHm := mem_factors.1 hH
  have hc : Fintype.card {i : Fin k // i ∉ S} = k - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨e1, -⟩ : ∃ e1 : Fin S.card ≃ {i : Fin k // i ∈ S}, True := ⟨S.equivFin.symm, trivial⟩
  obtain ⟨e2, -⟩ : ∃ e2 : Fin (k - S.card) ≃ {i : Fin k // i ∉ S}, True :=
    ⟨(Fintype.equivFinOfCardEq hc).symm, trivial⟩
  obtain ⟨e, he⟩ : ∃ e : Fin S.card ⊕ Fin (k - S.card) ≃ Fin k,
      e = (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl fun i => i ∈ S) := ⟨_, rfl⟩
  have hl : ∀ a, e (Sum.inl a) ∈ S := fun a => by
    rw [he]; exact (e1 a).2
  have hr : ∀ b, e (Sum.inr b) ∉ S := fun b => by
    rw [he]; exact (e2 b).2
  have hsl : ∀ i ∈ S, ∃ a, e (Sum.inl a) = i := by
    intro i hi
    rcases h : e.symm i with a | b
    · exact ⟨a, by rw [← h, e.apply_symm_apply]⟩
    · exact absurd (by rw [← h, e.apply_symm_apply]; exact hi) (hr b)
  rw [← card_fz, ← card_fz, ← card_product]
  refine card_bij' (fun F _ => (fun a => F (e (Sum.inl a)), fun b => F (e (Sum.inr b))))
    (fun p _ => fun i => Sum.elim p.1 p.2 (e.symm i)) (fun F hF => ?_) (fun p hp => ?_) (fun F _ => ?_)
    (fun p _ => ?_)
  · obtain ⟨hF1, hF2⟩ := mem_filter.1 hF
    obtain ⟨hp, ha⟩ := mem_fz.1 hF1
    have hHa : ∀ u v, H.Adj u v ↔ ∃ i ∈ S, F i u = v := fun u v => by
      rw [← hF2, colourGraphOn_adj hp]
    refine mem_product.2 ⟨mem_fz.2 ⟨⟨fun a => hp.1 _, fun a a' h => ?_⟩, fun u v => ?_⟩,
      mem_fz.2 ⟨⟨fun b => hp.1 _, fun b b' h => ?_⟩, fun u v => ?_⟩⟩
    · exact hp.2 fun h' => h (Sum.inl_injective (e.injective h'))
    · rw [hHa]
      constructor
      · rintro ⟨i, hi, h⟩
        obtain ⟨a, rfl⟩ := hsl i hi
        exact ⟨a, h⟩
      · rintro ⟨a, h⟩
        exact ⟨_, hl a, h⟩
    · exact hp.2 fun h' => h (Sum.inr_injective (e.injective h'))
    · dsimp only
      rw [SimpleGraph.sdiff_adj, hHa, ha]
      constructor
      · rintro ⟨⟨i, hi⟩, hn⟩
        rcases h : e.symm i with a | b
        · exact absurd ⟨i, by rw [← e.apply_symm_apply i, h]; exact hl a, hi⟩ hn
        · exact ⟨b, by rw [← h, e.apply_symm_apply]; exact hi⟩
      · rintro ⟨b, hb⟩
        refine ⟨⟨_, hb⟩, ?_⟩
        rintro ⟨i, hi, h⟩
        have hne : i ≠ e (Sum.inr b) := fun h' => hr b (h' ▸ hi)
        exact hp.2 hne u (h.trans hb.symm)
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨hp1, ha1⟩ := mem_fz.1 h1
    obtain ⟨hp2, ha2⟩ := mem_fz.1 h2
    have hcross : ∀ a b v, p.1 a v ≠ p.2 b v := by
      intro a b v h
      have q1 : H.Adj v (p.1 a v) := (ha1 _ _).2 ⟨a, rfl⟩
      have q2 : (G \ H).Adj v (p.2 b v) := (ha2 _ _).2 ⟨b, rfl⟩
      exact q2.2 (h ▸ q1)
    have hpart : IsPartial fun i => Sum.elim p.1 p.2 (e.symm i) := by
      refine ⟨fun i => ?_, fun i j hij v => ?_⟩
      · dsimp only
        rcases e.symm i with a | b
        · exact hp1.1 a
        · exact hp2.1 b
      · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
        rcases hi : e.symm i with a | b <;> rcases hj : e.symm j with a' | b' <;> rw [hi, hj] at hne <;>
          simp only [hi, hj, Sum.elim_inl, Sum.elim_inr]
        · exact hp1.2 (fun h => hne (congrArg _ h)) v
        · exact hcross _ _ _
        · exact (hcross _ _ _).symm
        · exact hp2.2 (fun h => hne (congrArg _ h)) v
    refine mem_filter.2 ⟨mem_fz.2 ⟨hpart, fun u v => ?_⟩, ?_⟩
    · constructor
      · intro h
        by_cases hH' : H.Adj u v
        · obtain ⟨a, ha⟩ := (ha1 u v).1 hH'
          exact ⟨e (Sum.inl a), by simpa using ha⟩
        · obtain ⟨b, hb⟩ := (ha2 u v).1 ⟨h, hH'⟩
          exact ⟨e (Sum.inr b), by simpa using hb⟩
      · rintro ⟨i, hi⟩
        rcases h : e.symm i with a | b <;> rw [h] at hi
        · exact hHm.2 ((ha1 u v).2 ⟨a, hi⟩)
        · exact ((ha2 u v).2 ⟨b, hi⟩).1
    · ext u v
      rw [colourGraphOn_adj hpart, ha1]
      constructor
      · rintro ⟨i, hi, h⟩
        obtain ⟨a, rfl⟩ := hsl i hi
        exact ⟨a, by simpa using h⟩
      · rintro ⟨a, ha⟩
        exact ⟨_, hl a, by simpa using ha⟩
  · funext i
    dsimp only
    rcases h : e.symm i with a | b <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [← h, e.apply_symm_apply]
  · refine Prod.ext (funext fun a => ?_) (funext fun b => ?_) <;> simp

/-- Sum over the factorizations of a function of the union of the colours in `S`. -/
lemma sum_fz_on {k : ℕ} (hG : IsRegular G k) (S : Finset (Fin k)) (φ : SimpleGraph (Fin N) → ℝ) :
    ∑ F ∈ fz G k, φ (colourGraphOn F S) =
      ∑ H ∈ factors G S.card, φ H * ((Col S.card H : ℝ) * Col (k - S.card) (G \ H)) := by
  rw [← sum_fiberwise_of_maps_to (g := fun F => colourGraphOn F S) (t := factors G S.card)
    fun F hF => on_mem_factors hF S]
  refine sum_congr rfl fun H hH => ?_
  rw [sum_congr rfl fun F hF => congrArg φ (mem_filter.1 hF).2, sum_const, nsmul_eq_mul,
    card_split hG S hH, Nat.cast_mul, mul_comm]

/-- `Col(G) = ∑_H Col(H) Col(G ∖ H)` over the `j`-factors. -/
lemma Col_split {k j : ℕ} (hG : IsRegular G k) (hj : j ≤ k) :
    (Col k G : ℝ) = ∑ H ∈ factors G j, (Col j H : ℝ) * Col (k - j) (G \ H) := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := j) (by simpa using hj)
  have h := sum_fz_on hG S fun _ => 1
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, card_fz] at h
  rwa [hS] at h

/-- The mean over the `j`-subsets of the colours, summed over all the factorizations. -/
lemma sum_fz_avgSub {k j : ℕ} (hG : IsRegular G k) (hj : j ≤ k) (φ : SimpleGraph (Fin N) → ℝ) :
    ∑ F ∈ fz G k, avgSub j F φ = ∑ H ∈ factors G j, φ H * ((Col j H : ℝ) * Col (k - j) (G \ H)) := by
  unfold avgSub
  rw [← sum_div, sum_comm]
  have h : ∀ S ∈ powersetCard j (univ : Finset (Fin k)), ∑ F ∈ fz G k, φ (colourGraphOn F S) =
      ∑ H ∈ factors G j, φ H * ((Col j H : ℝ) * Col (k - j) (G \ H)) := by
    intro S hS
    have h := sum_fz_on hG S φ
    rwa [(mem_powersetCard.1 hS).2] at h
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  exact_mod_cast (Nat.choose_pos hj).ne'

/-- Pairs (factor of degree `i+1`, matching in it) against pairs (factor of degree `i`, matching outside it). -/
lemma sum_switch2 (G : SimpleGraph (Fin N)) (i : ℕ) (f : SimpleGraph (Fin N) → Perm (Fin N) → ℝ) :
    ∑ H ∈ factors G (i + 1), ∑ σ ∈ PM H, f H σ =
      ∑ K ∈ factors G i, ∑ σ ∈ PM (G \ K), f (K ⊔ Sequential.mg σ) σ := by
  rw [sum_sigma', sum_sigma']
  have hfacts : ∀ x ∈ (factors G (i + 1)).sigma fun H => PM H,
      x.2 ∈ PM x.1 ∧ Sequential.mg x.2 ≤ x.1 ∧ x.1 ≤ G ∧ x.1 ∈ regs N (i + 1) := by
    rintro ⟨H, σ⟩ hx
    obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    obtain ⟨h3, h4⟩ := mem_factors.1 h1
    have h2' : σ ∈ PM H := h2
    refine ⟨h2', fun u v h => ?_, h4, h3⟩
    have h5 := (Sequential.mg_adj (mem_PM.1 h2').1 _ _).1 h
    exact h5 ▸ (mem_PM.1 h2').2 u
  have hfacts' : ∀ y ∈ (factors G i).sigma fun K => PM (G \ K),
      y.2 ∈ PM y.1ᶜ ∧ Sequential.mg y.2 ≤ G ∧ y.1 ≤ G ∧ y.1 ∈ regs N i := by
    rintro ⟨K, σ⟩ hy
    obtain ⟨h1, h2⟩ := mem_sigma.1 hy
    obtain ⟨h3, h4⟩ := mem_factors.1 h1
    have h2' : σ ∈ PM (G \ K) := h2
    have h5 := mem_PM.1 h2'
    refine ⟨mem_PM.2 ⟨h5.1, fun v => ⟨(h5.2 v).1.ne, (h5.2 v).2⟩⟩, fun u v h => ?_, h4, h3⟩
    have h6 := (Sequential.mg_adj h5.1 _ _).1 h
    exact h6 ▸ (h5.2 u).1
  refine sum_bij' (fun x _ => ⟨x.1 \ Sequential.mg x.2, x.2⟩) (fun y _ => ⟨y.1 ⊔ Sequential.mg y.2, y.2⟩)
    (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := hfacts x hx
    have hm := (mem_PM.1 h1).1
    refine mem_sigma.2 ⟨mem_factors.2 ⟨sdiff_regs h4 h1, sdiff_le.trans h3⟩, mem_PM.2 ⟨hm, fun u => ?_⟩⟩
    have h5 : (Sequential.mg x.2).Adj u (x.2 u) := (Sequential.mg_adj hm _ _).2 rfl
    exact ⟨h3 (h2 h5), fun h => h.2 h5⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hfacts' y hy
    have hm := (mem_PM.1 h1).1
    refine mem_sigma.2 ⟨mem_factors.2 ⟨?_, sup_le h3 h2⟩, (sup_sdiff_mg h1).1⟩
    rw [mem_regs]
    intro v
    rw [card_nbr_sup h1 rfl, (mem_regs.1 h4) v]
  · obtain ⟨-, h2, -, -⟩ := hfacts x hx
    obtain ⟨H, σ⟩ := x
    simp only [sdiff_sup_cancel h2]
  · obtain ⟨h1, -, -, -⟩ := hfacts' y hy
    obtain ⟨K, σ⟩ := y
    simp only [(sup_sdiff_mg h1).2]
  · obtain ⟨-, h2, -, -⟩ := hfacts x hx
    obtain ⟨H, σ⟩ := x
    simp only [sdiff_sup_cancel h2]

end

end DenseHost.Host
