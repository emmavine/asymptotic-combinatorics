module

public import MixedDegree.Blocks.Stats
public import MixedDegree.Blocks.Pairs
public import BoundedDegree.Blocks.Prob

@[expose] public section

/-!
# The probability that a typical configuration is simple, and the number of simple data (XI.5, XI.6)
-/

namespace MixedDegree.Blocks

open Finset Equiv MeasureTheory BoundedDegree BoundedDegree.Small
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

variable {N t : ℕ} {m : Fin t → ℕ} {a : (ι : Fin t) → Fin (m ι) → ℕ}

/-- The size of a cell. -/
def Mc (π : Fam N a) (c : Lb m) : ℝ := ∑ v, ((nset (π v) c).card : ℝ)

lemma mc_cm (π : Fam N a) (h : Half N a) : mc (cm π) h = Mc π (cm π h) := by
  have : cellCard (cm π) (cm π h)
      = ((univ : Finset (Fin N)).sigma fun v => nset (π v) (cm π h)).card := by
    have e : cellCard (cm π) (cm π h) = (univ.filter fun x : Half N a => cm π x = cm π h).card := by
      unfold cellCard; congr!
    rw [e]
    refine card_bij (fun x _ => (⟨x.1, x.2⟩ : (_ : Fin N) × Vp a)) (fun x hx => ?_) (fun x _ y _ h => ?_)
      (fun y hy => ?_)
    · exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩⟩
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
      exact Prod.ext h1 (eq_of_heq h2)
    · exact ⟨(y.1, y.2), mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 hy).2).2⟩, rfl⟩
  unfold mc Mc
  rw [this, card_sigma, Nat.cast_sum]

lemma sum_cpairs_le_loops (π : Fam N a) :
    ∑ c : Lb m, (∑ v, ((cpairs (π v) c c).card : ℝ)) / Mc π c
      ≤ 2 * ∑ B ∈ loops (Prod.fst : Half N a → Fin N) (cm π), 1 / Small.wt (cm π) B := by
  refine le_trans ?_ (BoundedDegree.Blocks.loops_lower (X := (Prod.fst : Half N a → Fin N)) (γ := cm π))
  set S := (univ : Finset (Lb m)).sigma fun c => (univ : Finset (Fin N)).sigma fun v => cpairs (π v) c c with hS
  set g : (_ : Lb m) × (_ : Fin N) × (Vp a × Vp a) → Half N a × Half N a :=
    fun q => ((q.2.1, q.2.2.1), (q.2.1, q.2.2.2)) with hg
  have lhs : ∑ c : Lb m, (∑ v, ((cpairs (π v) c c).card : ℝ)) / Mc π c = ∑ q ∈ S, 1 / mc (cm π) (g q).1 := by
    rw [hS, sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_sigma, sum_div]
    refine sum_congr rfl fun v _ => ?_
    have : ∀ x ∈ cpairs (π v) c c, 1 / mc (cm π) (g ⟨c, v, x⟩).1 = 1 / Mc π c := by
      intro x hx
      obtain ⟨-, -, h1, -⟩ := mem_filter.1 hx
      rw [mc_cm]
      have : cm π (g ⟨c, v, x⟩).1 = c := h1
      rw [this]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one_div]
  have inj : Set.InjOn g S := by
    rintro ⟨c, v, x⟩ hq ⟨c', v', x'⟩ hq' h
    obtain ⟨p1, p2⟩ := Prod.mk.inj h
    obtain ⟨rfl, h1⟩ := Prod.mk.inj p1
    have h2 := (Prod.mk.inj p2).2
    have hx : x = x' := Prod.ext h1 h2
    subst hx
    have A := (mem_filter.1 (mem_sigma.1 (mem_sigma.1 (mem_coe.1 hq)).2).2).2.2.1
    have B := (mem_filter.1 (mem_sigma.1 (mem_sigma.1 (mem_coe.1 hq')).2).2).2.2.1
    have : c = c' := A.symm.trans B
    subst this
    rfl
  rw [lhs, ← sum_image (f := fun p => 1 / mc (cm π) p.1) inj]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  obtain ⟨⟨c, v, x⟩, hq, rfl⟩ := mem_image.1 hp
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 (mem_sigma.1 (mem_sigma.1 hq).2).2
  refine mem_filter.2 ⟨mem_univ _, fun h => h1 (Prod.mk.inj h).2, rfl, ?_⟩
  exact h2.trans h3.symm

lemma sum_cpairs_le_doubles (π : Fam N a) :
    ∑ cc : Lb m × Lb m, (∑ v, ∑ w ∈ univ.erase v,
        ((cpairs (π v) cc.1 cc.2).card : ℝ) * (cpairs (π w) cc.1 cc.2).card) / (Mc π cc.1 * Mc π cc.2)
      ≤ 4 * ∑ B ∈ doubles (Prod.fst : Half N a → Fin N) (cm π), 1 / Small.wt (cm π) B := by
  refine le_trans ?_ (BoundedDegree.Blocks.doubles_lower (X := (Prod.fst : Half N a → Fin N)) (γ := cm π))
  set S := (univ : Finset (Lb m × Lb m)).sigma fun cc => (univ : Finset (Fin N)).sigma fun v =>
    (univ.erase v).sigma fun w => cpairs (π v) cc.1 cc.2 ×ˢ cpairs (π w) cc.1 cc.2 with hS
  set g : (_ : Lb m × Lb m) × (_ : Fin N) × (_ : Fin N) × ((Vp a × Vp a) × (Vp a × Vp a))
      → Half N a × Half N a × Half N a × Half N a :=
    fun q => ((q.2.1, q.2.2.2.1.1), (q.2.1, q.2.2.2.1.2), (q.2.2.1, q.2.2.2.2.1), (q.2.2.1, q.2.2.2.2.2)) with hg
  have lhs : ∑ cc : Lb m × Lb m, (∑ v, ∑ w ∈ univ.erase v,
        ((cpairs (π v) cc.1 cc.2).card : ℝ) * (cpairs (π w) cc.1 cc.2).card) / (Mc π cc.1 * Mc π cc.2)
      = ∑ q ∈ S, 1 / (mc (cm π) (g q).1 * mc (cm π) (g q).2.1) := by
    rw [hS, sum_sigma]
    refine sum_congr rfl fun cc _ => ?_
    rw [sum_sigma, sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_sigma, sum_div]
    refine sum_congr rfl fun w _ => ?_
    have : ∀ x ∈ cpairs (π v) cc.1 cc.2 ×ˢ cpairs (π w) cc.1 cc.2,
        1 / (mc (cm π) (g ⟨cc, v, w, x⟩).1 * mc (cm π) (g ⟨cc, v, w, x⟩).2.1)
          = 1 / (Mc π cc.1 * Mc π cc.2) := by
      intro x hx
      obtain ⟨hx1, -⟩ := mem_product.1 hx
      obtain ⟨-, -, h1, h2⟩ := mem_filter.1 hx1
      rw [mc_cm, mc_cm]
      have e1 : cm π (g ⟨cc, v, w, x⟩).1 = cc.1 := h1
      have e2 : cm π (g ⟨cc, v, w, x⟩).2.1 = cc.2 := h2
      rw [e1, e2]
    rw [sum_congr rfl this, sum_const, card_product, nsmul_eq_mul, mul_one_div, Nat.cast_mul]
  have inj : Set.InjOn g S := by
    rintro ⟨cc, v, w, ⟨x1, x2⟩, x3, x4⟩ hq ⟨cc', v', w', ⟨y1, y2⟩, y3, y4⟩ hq' h
    obtain ⟨p1, h'⟩ := Prod.mk.inj h
    obtain ⟨p2, h''⟩ := Prod.mk.inj h'
    obtain ⟨p3, p4⟩ := Prod.mk.inj h''
    obtain ⟨rfl, h1⟩ := Prod.mk.inj p1
    have h2 := (Prod.mk.inj p2).2
    obtain ⟨rfl, h3⟩ := Prod.mk.inj p3
    have h4 := (Prod.mk.inj p4).2
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    have A := (mem_filter.1 (mem_product.1
      (mem_sigma.1 (mem_sigma.1 (mem_sigma.1 (mem_coe.1 hq)).2).2).2).1).2
    have B := (mem_filter.1 (mem_product.1
      (mem_sigma.1 (mem_sigma.1 (mem_sigma.1 (mem_coe.1 hq')).2).2).2).1).2
    have : cc = cc' := Prod.ext (A.2.1.symm.trans B.2.1) (A.2.2.symm.trans B.2.2)
    subst this
    rfl
  rw [lhs, ← sum_image (f := fun q => 1 / (mc (cm π) q.1 * mc (cm π) q.2.1)) inj]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  obtain ⟨⟨cc, v, w, ⟨x1, x2⟩, x3, x4⟩, hq, rfl⟩ := mem_image.1 hp
  obtain ⟨-, hv⟩ := mem_sigma.1 hq
  obtain ⟨-, hw⟩ := mem_sigma.1 hv
  obtain ⟨hw1, hx⟩ := mem_sigma.1 hw
  obtain ⟨y1, y2⟩ := mem_product.1 hx
  obtain ⟨-, n1, l1, l2⟩ := mem_filter.1 y1
  obtain ⟨-, n2, l3, l4⟩ := mem_filter.1 y2
  have vw : v ≠ w := (mem_erase.1 hw1).1.symm
  exact mem_filter.2 ⟨mem_univ _, fun h => n1 (Prod.mk.inj h).2, fun h => n2 (Prod.mk.inj h).2, rfl, rfl, vw,
    l1.trans l3.symm, l2.trans l4.symm⟩

/-- The sum of the expected numbers of bad events in the limit. -/
def Asum (a : (ι : Fin t) → Fin (m ι) → ℕ) : ℝ :=
  (∑ c : Lb m, gm a c c / lm a c) / 2
    + (∑ cc : Lb m × Lb m, gm a cc.1 cc.2 ^ 2 / (lm a cc.1 * lm a cc.2)) / 4

lemma lm_pos (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 2 ≤ sz a ι) (c : Lb m) : 0 < lm a c := by
  refine lt_of_lt_of_le (div_pos one_pos ?_) (lm_ge ha c)
  have := hs c.1
  exact_mod_cast (show 0 < sz a c.1 by omega)

lemma inv_lm_le (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 2 ≤ sz a ι) (c : Lb m) : 1 / (tz a : ℝ) ≤ lm a c := by
  refine le_trans ?_ (lm_ge ha c)
  have := hs c.1
  have s0 : (0 : ℝ) < sz a c.1 := by exact_mod_cast (show 0 < sz a c.1 by omega)
  exact one_div_le_one_div_of_le s0 (by exact_mod_cast sz_le_tz c.1)

lemma card_cpairs_le_sq (τ : Om a) (c c' : Lb m) : (cpairs τ c c').card ≤ tz a ^ 2 := by
  have : cpairs τ c c' ⊆ nset τ c ×ˢ nset τ c' := by
    intro x hx
    obtain ⟨-, -, h1, h2⟩ := mem_filter.1 hx
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩
  refine (card_le_card this).trans ?_
  rw [card_product, _root_.sq]
  exact Nat.mul_le_mul (card_nset_le _ _) (card_nset_le _ _)

lemma sum_lower (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 2 ≤ sz a ι) (hN : 0 < N) {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1 / 2) {π : Fam N a} (hT : Typ η π) :
    ((1 - η) / (1 + η)) ^ 2 * Asum a - (Fintype.card (Lb m) : ℝ) ^ 2 * (tz a : ℝ) ^ 6 / (4 * N)
      ≤ ∑ B ∈ loops (Prod.fst : Half N a → Fin N) (cm π) ∪ doubles Prod.fst (cm π),
          1 / Small.wt (cm π) B := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have l0 : ∀ c, 0 < lm a c := fun c => lm_pos ha hs c
  have Mlo : ∀ c : Lb m, 0 < Mc π c ∧ Mc π c ≤ N * lm a c * (1 + η) := by
    intro c
    have h : |Mc π c - N * lm a c| ≤ η * (N * lm a c) := hT.1 c
    have h' := abs_le.1 h
    have p : 0 < (N : ℝ) * lm a c := mul_pos NR (l0 c)
    have q : η * ((N : ℝ) * lm a c) ≤ 1 / 2 * ((N : ℝ) * lm a c) := mul_le_mul_of_nonneg_right hη1 p.le
    have eU : (N : ℝ) * lm a c * (1 + η) = N * lm a c + η * (N * lm a c) := by ring
    exact ⟨by linarith [h'.1], by rw [eU]; linarith [h'.2]⟩
  set ρ : ℝ := ((1 - η) / (1 + η)) ^ 2 with hρ
  have r0 : 0 ≤ (1 - η) / (1 + η) := div_nonneg (by linarith) (by linarith)
  have r1 : (1 - η) / (1 + η) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have ρr : ρ ≤ (1 - η) / (1 + η) := by
    rw [hρ, pow_two]; exact mul_le_of_le_one_left r0 r1
  have g0 : ∀ c c' : Lb m, 0 ≤ gm a c c' := fun c c' => gm_nonneg hs c c'
  have low : ∀ c c' : Lb m, (N : ℝ) * gm a c c' * (1 - η) ≤ ∑ v, ((cpairs (π v) c c').card : ℝ) := by
    intro c c'
    have h := (abs_le.1 (hT.2 c c')).1
    have e : (N : ℝ) * gm a c c' * (1 - η) = N * gm a c c' - η * (N * gm a c c') := by ring
    rw [e]; linarith
  -- loops
  have L : ∀ c : Lb m, ρ * (gm a c c / lm a c) ≤ (∑ v, ((cpairs (π v) c c).card : ℝ)) / Mc π c := by
    intro c
    have h1 : (N : ℝ) * gm a c c * (1 - η) / (N * lm a c * (1 + η))
        ≤ (∑ v, ((cpairs (π v) c c).card : ℝ)) / Mc π c :=
      div_le_div₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) (low c c) (Mlo c).1 (Mlo c).2
    have e : (N : ℝ) * gm a c c * (1 - η) / (N * lm a c * (1 + η)) = (1 - η) / (1 + η) * (gm a c c / lm a c) := by
      have h1' : (1 : ℝ) + η ≠ 0 := by linarith
      have := (l0 c).ne'
      field_simp
    rw [e] at h1
    exact (mul_le_mul_of_nonneg_right ρr (div_nonneg (g0 c c) (l0 c).le)).trans h1
  -- doubles
  have T0 : (0 : ℝ) ≤ (tz a : ℝ) := Nat.cast_nonneg _
  set B : ℝ := (tz a : ℝ) ^ 6 / N with hB
  have D : ∀ cc : Lb m × Lb m, ρ * (gm a cc.1 cc.2 ^ 2 / (lm a cc.1 * lm a cc.2)) - B
      ≤ (∑ v, ∑ w ∈ univ.erase v, ((cpairs (π v) cc.1 cc.2).card : ℝ) * (cpairs (π w) cc.1 cc.2).card)
          / (Mc π cc.1 * Mc π cc.2) := by
    rintro ⟨c, c'⟩
    set x : Fin N → ℝ := fun v => ((cpairs (π v) c c').card : ℝ) with hx
    set S := ∑ v, ∑ w ∈ univ.erase v, x v * x w with hS
    have x0 : ∀ v, 0 ≤ x v := fun v => Nat.cast_nonneg _
    have S0 : 0 ≤ S := sum_nonneg fun v _ => sum_nonneg fun w _ => mul_nonneg (x0 v) (x0 w)
    have id : S = (∑ v, x v) ^ 2 - ∑ v, x v ^ 2 := by
      have : ∀ v, ∑ w ∈ univ.erase v, x v * x w = x v * (∑ w, x w) - x v ^ 2 := by
        intro v
        rw [← mul_sum, sum_erase_eq_sub (mem_univ v)]
        ring
      rw [hS, sum_congr rfl fun v _ => this v, sum_sub_distrib, ← sum_mul, pow_two]
    have xs : ∑ v, x v ^ 2 ≤ N * (tz a : ℝ) ^ 4 := by
      have : ∀ v ∈ (univ : Finset (Fin N)), x v ^ 2 ≤ (tz a : ℝ) ^ 4 := by
        intro v _
        have h2 : x v ≤ (tz a : ℝ) ^ 2 := by
          change ((cpairs (π v) c c').card : ℝ) ≤ (tz a : ℝ) ^ 2
          exact_mod_cast card_cpairs_le_sq (π v) c c'
        calc x v ^ 2 ≤ ((tz a : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (x0 v) h2 2
          _ = (tz a : ℝ) ^ 4 := by ring
      refine (sum_le_sum this).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have sq_low : ((N : ℝ) * gm a c c' * (1 - η)) ^ 2 ≤ (∑ v, x v) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg NR.le (g0 c c')) (by linarith)) (low c c') 2
    set U : ℝ := N * lm a c * (1 + η) with hU
    set U' : ℝ := N * lm a c' * (1 + η) with hU'
    have U0 : 0 < U := mul_pos (mul_pos NR (l0 c)) (by linarith)
    have U0' : 0 < U' := mul_pos (mul_pos NR (l0 c')) (by linarith)
    have h1 : S / (U * U') ≤ S / (Mc π c * Mc π c') :=
      div_le_div_of_nonneg_left S0 (mul_pos (Mlo c).1 (Mlo c').1) (mul_le_mul (Mlo c).2 (Mlo c').2 (Mlo c').1.le U0.le)
    refine le_trans ?_ h1
    have h2 : (((N : ℝ) * gm a c c' * (1 - η)) ^ 2 - N * (tz a : ℝ) ^ 4) / (U * U') ≤ S / (U * U') :=
      div_le_div_of_nonneg_right (by rw [id]; linarith) (mul_nonneg U0.le U0'.le)
    refine le_trans ?_ h2
    have h1' : (1 : ℝ) + η ≠ 0 := by linarith
    have n1 := (l0 c).ne'
    have n2 := (l0 c').ne'
    have e : (((N : ℝ) * gm a c c' * (1 - η)) ^ 2 - N * (tz a : ℝ) ^ 4) / (U * U')
        = ρ * (gm a c c' ^ 2 / (lm a c * lm a c'))
          - (tz a : ℝ) ^ 4 / (N * (lm a c * lm a c') * (1 + η) ^ 2) := by
      rw [hU, hU', hρ]; field_simp
    rw [e]
    have : (tz a : ℝ) ^ 4 / (N * (lm a c * lm a c') * (1 + η) ^ 2) ≤ B := by
      have T1 : (0 : ℝ) < tz a := by
        have := hs c.1
        have h := sz_le_tz (a := a) c.1
        exact_mod_cast (show 0 < tz a by omega)
      have ll : 1 / (tz a : ℝ) ^ 2 ≤ lm a c * lm a c' := by
        rw [_root_.sq, ← one_div_mul_one_div]
        exact mul_le_mul (inv_lm_le ha hs c) (inv_lm_le ha hs c') (by positivity) (l0 c).le
      have den : (N : ℝ) * (1 / (tz a : ℝ) ^ 2) ≤ N * (lm a c * lm a c') * (1 + η) ^ 2 := by
        refine (mul_le_mul_of_nonneg_left ll NR.le).trans (le_mul_of_one_le_right ?_ (one_le_pow₀ (by linarith)))
        exact mul_nonneg NR.le (mul_nonneg (l0 c).le (l0 c').le)
      refine (div_le_div_of_nonneg_left (pow_nonneg T0 _) (mul_pos NR (by positivity)) den).trans (le_of_eq ?_)
      rw [hB]
      field_simp
    simp only
    linarith
  have A1 := (sum_le_sum fun c (_ : c ∈ univ) => L c).trans (sum_cpairs_le_loops π)
  have A2 := (sum_le_sum fun cc (_ : cc ∈ univ) => D cc).trans (sum_cpairs_le_doubles π)
  rw [← mul_sum] at A1
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul] at A2
  rw [sum_union disjoint_loops_doubles]
  have e : ρ * Asum a - (Fintype.card (Lb m) : ℝ) ^ 2 * (tz a : ℝ) ^ 6 / (4 * N)
      = ρ * (∑ c : Lb m, gm a c c / lm a c) / 2
        + (ρ * (∑ cc : Lb m × Lb m, gm a cc.1 cc.2 ^ 2 / (lm a cc.1 * lm a cc.2))
          - ((Fintype.card (Lb m) * Fintype.card (Lb m) : ℕ) : ℝ) * B) / 4 := by
    unfold Asum
    rw [hB]
    push_cast
    ring
  rw [e]
  linarith

lemma degLe_Half : DegLe (Prod.fst : Half N a → Fin N) (tz a) := by
  intro v
  have : (univ.filter fun h : Half N a => h.1 = v) = (univ : Finset (Vp a)).image fun p => (v, p) := by
    ext ⟨w, p⟩
    simp [eq_comm]
  refine le_of_eq ?_
  calc _ = ((univ : Finset (Vp a)).image fun p => ((v, p) : Half N a)).card := by
          rw [← this]; congr!
    _ = tz a := by
          rw [card_image_of_injective _ (fun p q h => (Prod.mk.inj h).2), card_univ, Fintype.card_sigma]
          exact sum_congr rfl fun ι _ => card_Pl

/-- **A typical family is simple with probability at most `exp (-A + o(1))`.** -/
theorem simple_le (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 2 ≤ sz a ι) (hT0 : 0 < tz a) (hN : 0 < N) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hbig : 168 * (tz a : ℝ) ^ 2 ≤ N / (2 * tz a)) {π : Fam N a}
    (hT : Typ η π) :
    ((simpleB π).card : ℝ) ≤ (confF π).card * Real.exp (-(1 - 100 * (tz a : ℝ) ^ 2 / (N / (2 * tz a)))
        * (((1 - η) / (1 + η)) ^ 2 * Asum a - (Fintype.card (Lb m) : ℝ) ^ 2 * (tz a : ℝ) ^ 6 / (4 * N))) := by
  set Ms : ℝ := N / (2 * tz a) with hMs
  set sd := tz a with hsd
  have sd1 : 1 ≤ sd := hT0
  have sdR : (1 : ℝ) ≤ sd := by exact_mod_cast sd1
  have sq1 : (1 : ℝ) ≤ (sd : ℝ) ^ 2 := one_le_pow₀ sdR
  have M1 : 1 ≤ Ms := by linarith
  have M0 : 0 < Ms := by linarith
  have sub : simpleB π ⊆ confF π := fun x hx => (mem_avoid.1 hx).1
  rcases (confF π).eq_empty_or_nonempty with he | hne
  · have : simpleB π = ∅ := subset_empty.1 (he ▸ sub)
    rw [this, he]
    simp
  have cell : ∀ h : Half N a, Ms ≤ mc (cm π) h := by
    intro h
    rw [mc_cm]
    have h1 := (abs_le.1 (hT.1 (cm π h))).1
    have NR : (0 : ℝ) < N := by exact_mod_cast hN
    have l := inv_lm_le ha hs (cm π h)
    rw [← hsd] at l
    have p : 0 ≤ (N : ℝ) * lm a (cm π h) := mul_nonneg NR.le (lm_pos ha hs _).le
    have q : η * ((N : ℝ) * lm a (cm π h)) ≤ 1 / 2 * ((N : ℝ) * lm a (cm π h)) := mul_le_mul_of_nonneg_right hη1 p
    have u := mul_le_mul_of_nonneg_left l NR.le
    have e : Ms = N * (1 / (sd : ℝ)) / 2 := by rw [hMs]; ring
    unfold Mc
    rw [e]
    linarith
  have S : Setting (Prod.fst : Half N a → Fin N) (cm π) sd Ms :=
    { one_le := sd1
      deg := degLe_Half
      big := le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hbig
      cell := cell }
  obtain ⟨hpos, hlog⟩ := log_prob_simple S hbig M1 hne
  have C0 : (0 : ℝ) < (confF π).card := by exact_mod_cast card_pos.2 hne
  have A0' : (0 : ℝ) < (simpleB π).card := by exact_mod_cast hpos
  set Sw := ∑ B ∈ loops (Prod.fst : Half N a → Fin N) (cm π) ∪ doubles Prod.fst (cm π), 1 / Small.wt (cm π) B
    with hSw
  have low := sum_lower ha hs hN hη hη1 hT
  rw [← hsd] at low
  have δ1 : 0 ≤ 1 - 100 * (sd : ℝ) ^ 2 / Ms := by
    rw [sub_nonneg, div_le_one M0]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hbig
  have h := (abs_le.1 hlog).2
  have h2 : Real.log (simpleB π).card ≤ Real.log (confF π).card - (1 - 100 * (sd : ℝ) ^ 2 / Ms) * Sw := by
    have e : (1 - 100 * (sd : ℝ) ^ 2 / Ms) * Sw = Sw - 100 * (sd : ℝ) ^ 2 / Ms * Sw := by ring
    rw [e]
    change Real.log (simpleB π).card - Real.log (confF π).card + Sw ≤ 100 * (sd : ℝ) ^ 2 / Ms * Sw at h
    linarith
  have h3 := Real.exp_le_exp.2 (h2.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left low δ1) _))
  rw [Real.exp_log A0', Real.exp_sub, Real.exp_log C0] at h3
  refine h3.trans_eq ?_
  rw [neg_mul, Real.exp_neg, div_eq_mul_inv]

/-! ## The value of the sum -/

/-- The expected number of bad events of one block. -/
def A0 {k : ℕ} (b : Fin k → ℕ) : ℝ :=
  (((∑ i, b i : ℕ) : ℝ) - k) ^ 2 / (2 * (((∑ i, b i : ℕ) : ℝ) - 1))
    + (((∑ i, b i : ℕ) : ℝ) ^ 2 - 2 * (∑ i, b i : ℕ) + k) ^ 2 / (4 * (((∑ i, b i : ℕ) : ℝ) - 1) ^ 2)

section Sums

variable {k : ℕ} {b : Fin k → ℕ}

lemma sum_a : ∑ i, (b i : ℝ) = ((∑ i, b i : ℕ) : ℝ) := by rw [Nat.cast_sum]

/-- `∑ (a i - 1) = s - k`. -/
lemma sum_sub_one : ∑ i, ((b i : ℝ) - 1) = ((∑ i, b i : ℕ) : ℝ) - k := by
  rw [sum_sub_distrib, sum_a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma sum_double (hb : ∀ i, 0 < b i) :
    ∑ i, ∑ j, (b i : ℝ) * ((b j : ℝ) - if i = j then 1 else 0) ^ 2 / b j
      = ((∑ i, b i : ℕ) : ℝ) ^ 2 - 2 * (∑ i, b i : ℕ) + k := by
  have one : ∀ i j, (b i : ℝ) * ((b j : ℝ) - if i = j then 1 else 0) ^ 2 / b j
      = (b i : ℝ) * b j + if i = j then 1 - 2 * (b i : ℝ) else 0 := by
    intro i j
    have bj : (b j : ℝ) ≠ 0 := by exact_mod_cast (hb j).ne'
    split_ifs with h
    · subst h
      field_simp
      ring
    · field_simp
      ring
  simp_rw [one, sum_add_distrib, sum_ite_eq univ, if_pos (mem_univ _)]
  rw [← sum_mul_sum, sum_a, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← mul_sum, sum_a]
  ring

end Sums

lemma sum_lm (ι : Fin t) (hs : 0 < sz a ι) : ∑ p : Fin (m ι) × Fin (m ι), lm a ⟨ι, p⟩ = (sz a ι : ℕ) := by
  have s0 : ((sz a ι : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold lm
  simp only
  rw [← sum_div, Fintype.sum_prod_type]
  simp only
  rw [← sum_mul_sum, sum_a, ← _root_.sq, _root_.sq, mul_div_assoc, div_self s0, mul_one]

lemma Asum_eq (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 2 ≤ sz a ι) :
    Asum a = (∑ ι, A0 (a ι)) + (∑ ι, ∑ ι' ∈ univ.erase ι, ((sz a ι : ℕ) : ℝ) * (sz a ι' : ℕ)) / 4 := by
  have sR : ∀ ι, (2 : ℝ) ≤ (sz a ι : ℕ) := fun ι => by exact_mod_cast hs ι
  have s1 : ∀ ι, ((sz a ι : ℕ) : ℝ) - 1 ≠ 0 := fun ι => by have := sR ι; linarith
  have s0 : ∀ ι, ((sz a ι : ℕ) : ℝ) ≠ 0 := fun ι => by have := sR ι; linarith
  have a0 : ∀ ι i, (a ι i : ℝ) ≠ 0 := fun ι i => by exact_mod_cast (ha ι i).ne'
  -- the loops
  have L : ∑ c : Lb m, gm a c c / lm a c = ∑ ι, (((sz a ι : ℕ) : ℝ) - m ι) ^ 2 / (((sz a ι : ℕ) : ℝ) - 1) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun ι _ => ?_
    have one : ∀ p : Fin (m ι) × Fin (m ι), gm a ⟨ι, p⟩ ⟨ι, p⟩ / lm a ⟨ι, p⟩
        = (((a ι p.1 : ℝ) - 1) * ((a ι p.2 : ℝ) - 1)) / (((sz a ι : ℕ) : ℝ) - 1) := by
      intro p
      unfold gm lm
      simp only [if_true]
      have := s0 ι
      have := s1 ι
      have := a0 ι p.1
      have := a0 ι p.2
      field_simp
    rw [sum_congr rfl fun p _ => one p, ← sum_div, Fintype.sum_prod_type]
    simp only
    rw [← sum_mul_sum, sum_sub_one, ← _root_.sq]
  -- one block with itself
  have same : ∀ ι : Fin t, ∑ p : Fin (m ι) × Fin (m ι), ∑ q : Fin (m ι) × Fin (m ι),
      gm a ⟨ι, p⟩ ⟨ι, q⟩ ^ 2 / (lm a ⟨ι, p⟩ * lm a ⟨ι, q⟩)
      = (((sz a ι : ℕ) : ℝ) ^ 2 - 2 * (sz a ι : ℕ) + m ι) ^ 2 / (((sz a ι : ℕ) : ℝ) - 1) ^ 2 := by
    intro ι
    set f : Fin (m ι) → Fin (m ι) → ℝ := fun i j =>
      (a ι i : ℝ) * ((a ι j : ℝ) - if i = j then 1 else 0) ^ 2 / a ι j with hf
    have sg : ∀ u v : Fin (m ι), ((⟨ι, u⟩ : Σ ι, Fin (m ι)) = ⟨ι, v⟩) ↔ u = v := fun u v =>
      ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2, fun h => by rw [h]⟩
    have one : ∀ p q : Fin (m ι) × Fin (m ι), gm a ⟨ι, p⟩ ⟨ι, q⟩ ^ 2 / (lm a ⟨ι, p⟩ * lm a ⟨ι, q⟩)
        = f p.1 q.1 * f p.2 q.2 / (((sz a ι : ℕ) : ℝ) - 1) ^ 2 := by
      intro p q
      unfold gm lm
      simp only [if_true, sg, hf]
      have := s0 ι
      have := s1 ι
      have := a0 ι p.1
      have := a0 ι p.2
      have := a0 ι q.1
      have := a0 ι q.2
      field_simp
    have sum4 : ∑ p : Fin (m ι) × Fin (m ι), ∑ q : Fin (m ι) × Fin (m ι), f p.1 q.1 * f p.2 q.2
        = (∑ i, ∑ j, f i j) ^ 2 := by
      rw [_root_.sq, Fintype.sum_prod_type, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, sum_mul_sum]
    simp_rw [one, ← sum_div]
    rw [sum4, sum_double (ha ι)]
  have diff : ∀ ι ι' : Fin t, ι ≠ ι' → ∑ p : Fin (m ι) × Fin (m ι), ∑ q : Fin (m ι') × Fin (m ι'),
      gm a ⟨ι, p⟩ ⟨ι', q⟩ ^ 2 / (lm a ⟨ι, p⟩ * lm a ⟨ι', q⟩) = ((sz a ι : ℕ) : ℝ) * (sz a ι' : ℕ) := by
    intro ι ι' h
    have one : ∀ (p : Fin (m ι) × Fin (m ι)) (q : Fin (m ι') × Fin (m ι')),
        gm a ⟨ι, p⟩ ⟨ι', q⟩ ^ 2 / (lm a ⟨ι, p⟩ * lm a ⟨ι', q⟩) = lm a ⟨ι, p⟩ * lm a ⟨ι', q⟩ := by
      intro p q
      unfold gm
      rw [if_neg h]
      have n1 := (lm_pos ha hs ⟨ι, p⟩).ne'
      have n2 := (lm_pos ha hs ⟨ι', q⟩).ne'
      field_simp
    simp_rw [one]
    rw [← sum_mul_sum, sum_lm ι (by have := hs ι; omega), sum_lm ι' (by have := hs ι'; omega)]
  have D : ∑ cc : Lb m × Lb m, gm a cc.1 cc.2 ^ 2 / (lm a cc.1 * lm a cc.2)
      = (∑ ι, (((sz a ι : ℕ) : ℝ) ^ 2 - 2 * (sz a ι : ℕ) + m ι) ^ 2 / (((sz a ι : ℕ) : ℝ) - 1) ^ 2)
        + ∑ ι, ∑ ι' ∈ univ.erase ι, ((sz a ι : ℕ) : ℝ) * (sz a ι' : ℕ) := by
    have reorder : ∑ cc : Lb m × Lb m, gm a cc.1 cc.2 ^ 2 / (lm a cc.1 * lm a cc.2)
        = ∑ ι : Fin t, ∑ ι' : Fin t, ∑ p : Fin (m ι) × Fin (m ι), ∑ q : Fin (m ι') × Fin (m ι'),
            gm a ⟨ι, p⟩ ⟨ι', q⟩ ^ 2 / (lm a ⟨ι, p⟩ * lm a ⟨ι', q⟩) := by
      rw [Fintype.sum_prod_type, Fintype.sum_sigma]
      refine sum_congr rfl fun ι _ => ?_
      refine (sum_congr rfl fun p _ => Fintype.sum_sigma _).trans ?_
      exact sum_comm
    rw [reorder, ← sum_add_distrib]
    refine sum_congr rfl fun ι _ => ?_
    rw [← add_sum_erase univ _ (mem_univ ι), same ι]
    congr 1
    exact sum_congr rfl fun ι' h => diff ι ι' (mem_erase.1 h).1.symm
  unfold Asum
  rw [L, D, add_div, ← add_assoc, sum_div, sum_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun ι _ => ?_
  unfold A0
  have := s1 ι
  change _ = (((sz a ι : ℕ) : ℝ) - m ι) ^ 2 / (2 * (((sz a ι : ℕ) : ℝ) - 1))
    + (((sz a ι : ℕ) : ℝ) ^ 2 - 2 * (sz a ι : ℕ) + m ι) ^ 2 / (4 * (((sz a ι : ℕ) : ℝ) - 1) ^ 2)
  field_simp

/-! ## The number of simple data -/

/-- `∫ exp (N F)` over the neighbourhoods of the sign patterns. -/
def Gn (N : ℕ) {k : ℕ} (b : Fin k → ℕ) (r : ℝ) : ℝ :=
  2 ^ (2 * (k - 1) + 1) * (Real.exp (N * (40 * (Real.sqrt (∑ i, b i : ℕ) * r) ^ 3)) * Gb N b)

/-- The integral of the dominating function far from them. -/
def Df (N : ℕ) {k : ℕ} (b : Fin k → ℕ) (r : ℝ) : ℝ := ∫ x : Mat k, Dom N b r x

lemma Df_nonneg {k : ℕ} {b : Fin k → ℕ} (r : ℝ) : 0 ≤ Df N b r := integral_nonneg fun x => Dom_nonneg _ _

lemma sum_confF_eq : ∑ π : Fam N a, ((confF π).card : ℝ)
    = ∏ ι, ∑ ρ : Fin N → Perm (Pl (a ι)), w1 ρ := by
  simp_rw [card_confF]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin N) (ι : Fin t) => Perm (Pl (a ι))) _ _ fun π => rfl

lemma m_pos {k : ℕ} {b : Fin k → ℕ} (h : 0 < ∑ i, b i) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp at h
  · exact h0

lemma sum_confF_le (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 3 ≤ sz a ι) (hN : ∀ ι i, Even (N * a ι i)) (hN0 : 0 < N)
    {r : ℝ} (hr : 0 < r) (h : ∀ ι, 640 * ((sz a ι : ℕ) : ℝ) ^ 3 * r ≤ 1) (S : Finset (Fam N a)) :
    ∑ π ∈ S, ((confF π).card : ℝ) ≤ (∏ ι, Kf N (a ι)) * ∏ ι, (Gn N (a ι) r + Df N (a ι) r) := by
  have hw : ∀ ι, ∑ ρ : Fin N → Perm (Pl (a ι)), w1 ρ ≤ Kf N (a ι) * (Gn N (a ι) r + Df N (a ι) r) := by
    intro ι
    have s0 : 0 < sz a ι := by have := hs ι; omega
    rw [sum_w1_eq (ha ι) s0 hN0]
    refine mul_le_mul_of_nonneg_left ?_ (Kf_pos (ha ι) s0 hN0).le
    have key : ∀ (k : ℕ) (b : Fin k → ℕ), (∀ i, 0 < b i) → 3 ≤ ∑ i, b i → (∀ i, Even (N * b i))
        → 640 * ((∑ i, b i : ℕ) : ℝ) ^ 3 * r ≤ 1 → ∫ x : Mat k, Ws N b x ≤ Gn N b r + Df N b r := by
      intro k b hb h3 he h6
      obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by have := m_pos (b := b) (by omega); omega⟩
      have := (integral_Ws_le (N := N) hb h3 he hN0 hr h6).2
      unfold Gn Df
      rw [Nat.add_sub_cancel]
      exact this
    exact key _ _ (ha ι) (hs ι) (hN ι) (h ι)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => Nat.cast_nonneg _).trans ?_
  rw [sum_confF_eq, ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun ι _ => sum_nonneg fun _ _ => w1_nonneg _) fun ι _ => hw ι

/-- **The number of simple data**, with explicit errors. -/
theorem sum_simple_le (ha : ∀ ι i, 0 < a ι i) (hs : ∀ ι, 3 ≤ sz a ι) (hT0 : 0 < tz a)
    (hN : ∀ ι i, Even (N * a ι i)) (hN0 : 0 < N)
    {η r : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hr : 0 < r)
    (h : ∀ ι, 640 * ((sz a ι : ℕ) : ℝ) ^ 3 * r ≤ 1) (hbig : 168 * (tz a : ℝ) ^ 2 ≤ N / (2 * tz a)) :
    ∑ π : Fam N a, ((simpleB π).card : ℝ) ≤ (∏ ι, Kf N (a ι)) *
      (Real.exp (-(1 - 100 * (tz a : ℝ) ^ 2 / (N / (2 * tz a)))
          * (((1 - η) / (1 + η)) ^ 2 * Asum a - (Fintype.card (Lb m) : ℝ) ^ 2 * (tz a : ℝ) ^ 6 / (4 * N)))
          * (∏ ι, (Gn N (a ι) r + Df N (a ι) r))
        + ((Fintype.card (Lb m) + Fintype.card (Lb m) ^ 2 : ℕ)
              * (2 * Real.exp (-(η ^ 2 * N / (4 * (tz a : ℝ) ^ 8)))))
            * Real.exp (2 * N * (tz a : ℝ) * r)
        + ∑ j, Df N (a j) r * ∏ ι ∈ univ.erase j, (1 + Df N (a ι) r)) := by
  set E := univ.filter fun π : Fam N a => ¬ Typ η π with hE
  set V := Real.exp (-(1 - 100 * (tz a : ℝ) ^ 2 / (N / (2 * tz a)))
    * (((1 - η) / (1 + η)) ^ 2 * Asum a - (Fintype.card (Lb m) : ℝ) ^ 2 * (tz a : ℝ) ^ 6 / (4 * N))) with hV
  have s2 : ∀ ι, 2 ≤ sz a ι := fun ι => by have := hs ι; omega
  have KF : 0 < ∏ ι, Kf N (a ι) := prod_pos fun ι _ => Kf_pos (ha ι) (lt_of_lt_of_le (by norm_num) (hs ι)) hN0
  have pt : ∀ π : Fam N a, ((simpleB π).card : ℝ)
      ≤ (confF π).card * V + if π ∈ E then ((confF π).card : ℝ) else 0 := by
    intro π
    have sub : simpleB π ⊆ confF π := fun x hx => (mem_avoid.1 hx).1
    have c0 : (0 : ℝ) ≤ (confF π).card * V := mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
    by_cases hπ : π ∈ E
    · rw [if_pos hπ]
      have : ((simpleB π).card : ℝ) ≤ (confF π).card := by exact_mod_cast card_le_card sub
      linarith
    · rw [if_neg hπ, add_zero]
      have hT : Typ η π := by
        by_contra hc
        exact hπ (mem_filter.2 ⟨mem_univ _, hc⟩)
      exact simple_le ha s2 hT0 hN0 hη hη1 hbig hT
  refine (sum_le_sum fun π _ => pt π).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_ite_mem, univ_inter]
  have A := mul_le_mul_of_nonneg_right (sum_confF_le ha hs hN hN0 hr h univ) (Real.exp_nonneg
    (-(1 - 100 * (tz a : ℝ) ^ 2 / (N / (2 * tz a)))
    * (((1 - η) / (1 + η)) ^ 2 * Asum a - (Fintype.card (Lb m) : ℝ) ^ 2 * (tz a : ℝ) ^ 6 / (4 * N))))
  rw [← hV] at A
  have B := sum_conf_le E ha hs hN0 hr h
  have F : (0 : ℝ) < ∏ ι, ((sz a ι)! : ℝ) ^ N :=
    prod_pos fun ι _ => pow_pos (by exact_mod_cast Nat.factorial_pos _) _
  have Eb : (E.card : ℝ) / (∏ ι, ((sz a ι)! : ℝ) ^ N)
      ≤ (Fintype.card (Lb m) + Fintype.card (Lb m) ^ 2 : ℕ)
        * (2 * Real.exp (-(η ^ 2 * N / (4 * (tz a : ℝ) ^ 8)))) := by
    rw [div_le_iff₀ F]
    refine (card_atypical ha s2 hT0 hη (by linarith) hN0).trans_eq ?_
    rw [card_Om, ← prod_pow]
    ring
  have tzc : (∑ ι, ((sz a ι : ℕ) : ℝ)) = (tz a : ℝ) := by rw [Nat.cast_sum]
  have B' := B.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right Eb
    (Real.exp_nonneg (2 * N * (∑ ι, ((sz a ι : ℕ) : ℝ)) * r))) le_rfl) KF.le)
  refine (add_le_add A B').trans_eq ?_
  rw [tzc]
  unfold Df
  ring

end

end MixedDegree.Blocks
