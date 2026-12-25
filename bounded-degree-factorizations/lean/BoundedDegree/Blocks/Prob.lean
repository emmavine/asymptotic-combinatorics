module

public import BoundedDegree.Blocks.Simple

@[expose] public section

/-!
# The probability that a typical configuration is simple, and the resulting bound on the number of simple data
-/

namespace BoundedDegree.Blocks

open Finset Equiv MeasureTheory BoundedDegree.Small
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

/-! ## Lower bounds for the sums over the precise loops and double edges -/

section Generic

variable {H V Γ : Type*} [Fintype H] [DecidableEq H] [DecidableEq V] [DecidableEq Γ] {X : H → V} {γ : H → Γ}

lemma wt_nonneg' (B : Finset (Sym2 H)) : 0 ≤ Small.wt γ B := by
  unfold Small.wt mce mc
  exact prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma loops_lower :
    ∑ p ∈ (univ : Finset (H × H)).filter (fun p => p.1 ≠ p.2 ∧ X p.1 = X p.2 ∧ γ p.1 = γ p.2), 1 / mc γ p.1
      ≤ 2 * ∑ B ∈ loops X γ, 1 / Small.wt γ B := by
  set P := (univ : Finset (H × H)).filter (fun p => p.1 ≠ p.2 ∧ X p.1 = X p.2 ∧ γ p.1 = γ p.2) with hP
  have hmaps : ∀ p ∈ P, ({s(p.1, p.2)} : Finset (Sym2 H)) ∈ loops X γ := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hp).2
    exact mem_loops.2 ⟨p.1, p.2, h1, h2, h3, rfl⟩
  rw [← sum_fiberwise_of_maps_to hmaps fun p => 1 / mc γ p.1, mul_sum]
  refine sum_le_sum fun B hB => ?_
  obtain ⟨x, y, hxy, -, hγ, rfl⟩ := mem_loops.1 hB
  have w : Small.wt γ {s(x, y)} = mc γ x := by
    rw [Small.wt, prod_singleton, mce_mk hγ]
  have sub : P.filter (fun p => ({s(p.1, p.2)} : Finset (Sym2 H)) = {s(x, y)}) ⊆ {(x, y), (y, x)} := by
    rintro ⟨u, v⟩ h
    have e := (mem_filter.1 h).2
    rw [singleton_inj, Sym2.eq_iff] at e
    rw [mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    exact e
  have val : ∀ p ∈ ({(x, y), (y, x)} : Finset (H × H)), 1 / mc γ p.1 = 1 / mc γ x := by
    intro p hp
    rw [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · rfl
    · have : mc γ y = mc γ x := by unfold mc; rw [hγ]
      rw [this]
  have n0 : ∀ p : H × H, 0 ≤ 1 / mc γ p.1 := fun p => div_nonneg zero_le_one (Nat.cast_nonneg _)
  refine (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => n0 p).trans ?_
  rw [sum_congr rfl val, sum_const, nsmul_eq_mul, w]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_two) (n0 (x, y))

/-- Ordered data `(a, c, b, d)` of the precise double edges `{a b, c d}`. -/
def dset (X : H → V) (γ : H → Γ) : Finset (H × H × H × H) :=
  univ.filter fun q => q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧ X q.1 = X q.2.1 ∧ X q.2.2.1 = X q.2.2.2 ∧
    X q.1 ≠ X q.2.2.1 ∧ γ q.1 = γ q.2.2.1 ∧ γ q.2.1 = γ q.2.2.2

lemma doubles_lower :
    ∑ q ∈ dset X γ, 1 / (mc γ q.1 * mc γ q.2.1) ≤ 4 * ∑ B ∈ doubles X γ, 1 / Small.wt γ B := by
  set f : H × H × H × H → Finset (Sym2 H) := fun q => {s(q.1, q.2.2.1), s(q.2.1, q.2.2.2)} with hf
  have hmaps : ∀ q ∈ dset X γ, f q ∈ doubles X γ := by
    rintro ⟨a, c, b, d⟩ h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (mem_filter.1 h).2
    exact mem_doubles.2 ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  rw [← sum_fiberwise_of_maps_to hmaps fun q => 1 / (mc γ q.1 * mc γ q.2.1), mul_sum]
  refine sum_le_sum fun B hB => ?_
  obtain ⟨p, q, r, t, hpr, hqt, hXpr, hXqt, hXpq, hγpq, hγrt, rfl⟩ := mem_doubles.1 hB
  have hpt : p ≠ t := fun h => hXpq (by rw [h, ← hXqt])
  have hne : (s(p, q) : Sym2 H) ≠ s(r, t) := fun h => by
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hpr h, hpt h]
  have w : Small.wt γ {s(p, q), s(r, t)} = mc γ p * mc γ r := by
    rw [Small.wt, prod_pair hne, mce_mk hγpq, mce_mk hγrt]
  have mq : mc γ q = mc γ p := by unfold mc; rw [hγpq]
  have mt : mc γ t = mc γ r := by unfold mc; rw [hγrt]
  set S : Finset (H × H × H × H) := {(p, r, q, t), (r, p, t, q), (q, t, p, r), (t, q, r, p)} with hS
  have sub : (dset X γ).filter (fun d => f d = {s(p, q), s(r, t)}) ⊆ S := by
    rintro ⟨x, z, y, w⟩ h
    obtain ⟨hd, he⟩ := mem_filter.1 h
    obtain ⟨h1, -, h2, -, h5, -, -⟩ := (mem_filter.1 hd).2
    have m1 : s(x, y) ∈ ({s(p, q), s(r, t)} : Finset (Sym2 H)) := he ▸ mem_insert_self _ _
    have m2 : s(z, w) ∈ ({s(p, q), s(r, t)} : Finset (Sym2 H)) :=
      he ▸ mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at m1 m2
    rw [hS]
    simp only [mem_insert, mem_singleton]
    rcases m1 with (⟨a1, a2⟩ | ⟨a1, a2⟩) | (⟨a1, a2⟩ | ⟨a1, a2⟩) <;>
      rcases m2 with (⟨b1, b2⟩ | ⟨b1, b2⟩) | (⟨b1, b2⟩ | ⟨b1, b2⟩) <;> subst x y z w <;>
      first
      | exact absurd rfl h1
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | (exfalso
         try simp only [← hXpr, ← hXqt] at h2
         first
         | exact hXpq h2
         | exact hXpq h2.symm)
  have val : ∀ d ∈ S, 1 / (mc γ d.1 * mc γ d.2.1) = 1 / (mc γ p * mc γ r) := by
    intro d hd
    simp only [hS, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · rfl
    · simp only [mul_comm]
    · simp only [mq, mt]
    · simp only [mq, mt, mul_comm]
  have n0 : ∀ d : H × H × H × H, 0 ≤ 1 / (mc γ d.1 * mc γ d.2.1) := fun d =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have c4 : S.card ≤ 4 := by
    rw [hS]
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact card_le_two
  refine (sum_le_sum_of_subset_of_nonneg sub fun d _ _ => n0 d).trans ?_
  rw [sum_congr rfl val, sum_const, nsmul_eq_mul, w]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c4) (n0 (p, r, q, t))

end Generic

/-! ## The block model -/

variable {N t k σ : ℕ}

/-- The size of the cell `c`. -/
def Mc (π : Fam N t k σ) (c : Lb t k) : ℝ := ∑ v, ((nset (π v) c).card : ℝ)

lemma mc_cm (π : Fam N t k σ) (h : Half N t k σ) : mc (cm π) h = Mc π (cm π h) := by
  have : cellCard (cm π) (cm π h)
      = ((univ : Finset (Fin N)).sigma fun v => nset (π v) (cm π h)).card := by
    have e : cellCard (cm π) (cm π h) = (univ.filter fun x : Half N t k σ => cm π x = cm π h).card := by
      unfold cellCard; congr!
    rw [e]
    refine card_bij (fun x _ => (⟨x.1, x.2⟩ : (_ : Fin N) × Pl t k σ)) (fun x hx => ?_) (fun a _ b _ h => ?_)
      (fun y hy => ?_)
    · exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩⟩
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj h
      exact Prod.ext h1 (eq_of_heq h2)
    · exact ⟨(y.1, y.2), mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 hy).2).2⟩, rfl⟩
  unfold mc Mc
  rw [this, card_sigma, Nat.cast_sum]

lemma sum_cpairs_le_loops (π : Fam N t k σ) :
    ∑ c : Lb t k, (∑ v, ((cpairs (π v) c c).card : ℝ)) / Mc π c
      ≤ 2 * ∑ B ∈ loops (Prod.fst : Half N t k σ → Fin N) (cm π), 1 / Small.wt (cm π) B := by
  refine le_trans ?_ (loops_lower (X := (Prod.fst : Half N t k σ → Fin N)) (γ := cm π))
  set S := (univ : Finset (Lb t k)).sigma fun c => (univ : Finset (Fin N)).sigma fun v => cpairs (π v) c c with hS
  set g : (_ : Lb t k) × (_ : Fin N) × (Pl t k σ × Pl t k σ) → Half N t k σ × Half N t k σ :=
    fun q => ((q.2.1, q.2.2.1), (q.2.1, q.2.2.2)) with hg
  have lhs : ∑ c : Lb t k, (∑ v, ((cpairs (π v) c c).card : ℝ)) / Mc π c
      = ∑ q ∈ S, 1 / mc (cm π) (g q).1 := by
    rw [hS, sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_sigma, sum_div]
    refine sum_congr rfl fun v _ => ?_
    have : ∀ x ∈ cpairs (π v) c c, 1 / mc (cm π) (g ⟨c, v, x⟩).1 = 1 / Mc π c := by
      intro x hx
      obtain ⟨-, -, h1, -⟩ := mem_filter.1 hx
      rw [mc_cm]
      congr 2
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one_div]
  have inj : Set.InjOn g S := by
    rintro ⟨c, v, x⟩ hq ⟨c', v', x'⟩ hq' h
    simp only [hg, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, -, h2⟩ := h
    have hx : x = x' := Prod.ext h1 h2
    subst hx
    have a := (mem_filter.1 (mem_sigma.1 (mem_sigma.1 (mem_coe.1 hq)).2).2).2.2.1
    have b := (mem_filter.1 (mem_sigma.1 (mem_sigma.1 (mem_coe.1 hq')).2).2).2.2.1
    have : c = c' := a.symm.trans b
    subst this
    rfl
  rw [lhs, ← sum_image (f := fun p => 1 / mc (cm π) p.1) inj]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  obtain ⟨⟨c, v, x⟩, hq, rfl⟩ := mem_image.1 hp
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 (mem_sigma.1 (mem_sigma.1 hq).2).2
  refine mem_filter.2 ⟨mem_univ _, fun h => h1 (Prod.mk.inj h).2, rfl, ?_⟩
  exact h2.trans h3.symm

lemma sum_cpairs_le_doubles (π : Fam N t k σ) :
    ∑ cc : Lb t k × Lb t k, (∑ v, ∑ w ∈ univ.erase v,
        ((cpairs (π v) cc.1 cc.2).card : ℝ) * (cpairs (π w) cc.1 cc.2).card) / (Mc π cc.1 * Mc π cc.2)
      ≤ 4 * ∑ B ∈ doubles (Prod.fst : Half N t k σ → Fin N) (cm π), 1 / Small.wt (cm π) B := by
  refine le_trans ?_ (doubles_lower (X := (Prod.fst : Half N t k σ → Fin N)) (γ := cm π))
  set S := (univ : Finset (Lb t k × Lb t k)).sigma fun cc => (univ : Finset (Fin N)).sigma fun v =>
    (univ.erase v).sigma fun w => cpairs (π v) cc.1 cc.2 ×ˢ cpairs (π w) cc.1 cc.2 with hS
  set g : (_ : Lb t k × Lb t k) × (_ : Fin N) × (_ : Fin N) × ((Pl t k σ × Pl t k σ) × (Pl t k σ × Pl t k σ))
      → Half N t k σ × Half N t k σ × Half N t k σ × Half N t k σ :=
    fun q => ((q.2.1, q.2.2.2.1.1), (q.2.1, q.2.2.2.1.2), (q.2.2.1, q.2.2.2.2.1), (q.2.2.1, q.2.2.2.2.2)) with hg
  have lhs : ∑ cc : Lb t k × Lb t k, (∑ v, ∑ w ∈ univ.erase v,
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
    rintro ⟨cc, v, w, ⟨a, b⟩, c, d⟩ hq ⟨cc', v', w', ⟨a', b'⟩, c', d'⟩ hq' h
    simp only [hg, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, ⟨-, h2⟩, ⟨rfl, h3⟩, -, h4⟩ := h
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
  obtain ⟨⟨cc, v, w, ⟨a, b⟩, c, d⟩, hq, rfl⟩ := mem_image.1 hp
  obtain ⟨-, hv⟩ := mem_sigma.1 hq
  obtain ⟨-, hw⟩ := mem_sigma.1 hv
  obtain ⟨hw1, hx⟩ := mem_sigma.1 hw
  obtain ⟨x1, x2⟩ := mem_product.1 hx
  obtain ⟨-, n1, l1, l2⟩ := mem_filter.1 x1
  obtain ⟨-, n2, l3, l4⟩ := mem_filter.1 x2
  have vw : v ≠ w := (mem_erase.1 hw1).1.symm
  exact mem_filter.2 ⟨mem_univ _, fun h => n1 (Prod.mk.inj h).2, fun h => n2 (Prod.mk.inj h).2, rfl, rfl, vw,
    l1.trans l3.symm, l2.trans l4.symm⟩

/-- The sum of the expected numbers of bad events in the limit. -/
def Asum (t k σ : ℕ) : ℝ :=
  (∑ c : Lb t k, gm k σ c c) / (2 * ((σ : ℝ) / k))
    + (∑ cc : Lb t k × Lb t k, gm k σ cc.1 cc.2 ^ 2) / (4 * ((σ : ℝ) / k) ^ 2)

lemma sum_lower (hk : 0 < k) (hσ : 0 < σ) (hs : 2 ≤ k * σ) (hN : 0 < N) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    {π : Fam N t k σ} (hT : Typ η π) :
    ((1 - η) / (1 + η)) ^ 2 * Asum t k σ
        - (Fintype.card (Lb t k) : ℝ) ^ 2 * ((k * σ : ℕ) : ℝ) ^ 4 / (4 * N * ((σ : ℝ) / k) ^ 2)
      ≤ ∑ B ∈ loops (Prod.fst : Half N t k σ → Fin N) (cm π) ∪ doubles Prod.fst (cm π),
          1 / Small.wt (cm π) B := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  set l : ℝ := (σ : ℝ) / k with hl
  have l0 : 0 < l := div_pos σR kR
  set U : ℝ := N * l * (1 + η) with hU
  have U0 : 0 < U := mul_pos (mul_pos NR l0) (by linarith)
  have Mlo : ∀ c : Lb t k, 0 < Mc π c ∧ Mc π c ≤ U := by
    intro c
    have h : |Mc π c - N * l| ≤ η * (N * l) := hT.1 c
    have h' := abs_le.1 h
    have p : 0 < (N : ℝ) * l := mul_pos NR l0
    have q : η * ((N : ℝ) * l) ≤ 1 / 2 * ((N : ℝ) * l) := mul_le_mul_of_nonneg_right hη1 p.le
    have eU : U = N * l + η * (N * l) := by rw [hU]; ring
    exact ⟨by linarith [h'.1], by rw [eU]; linarith [h'.2]⟩
  set ρ : ℝ := ((1 - η) / (1 + η)) ^ 2 with hρ
  have r0 : 0 ≤ (1 - η) / (1 + η) := div_nonneg (by linarith) (by linarith)
  have r1 : (1 - η) / (1 + η) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have ρr : ρ ≤ (1 - η) / (1 + η) := by
    rw [hρ, pow_two]; exact mul_le_of_le_one_left r0 r1
  have g0 : ∀ c c' : Lb t k, 0 ≤ gm k σ c c' := fun c c' => gm_nonneg hs c c'
  have low : ∀ c c' : Lb t k, (N : ℝ) * gm k σ c c' * (1 - η) ≤ ∑ v, ((cpairs (π v) c c').card : ℝ) := by
    intro c c'
    have h := (abs_le.1 (hT.2 c c')).1
    have e : (N : ℝ) * gm k σ c c' * (1 - η) = N * gm k σ c c' - η * (N * gm k σ c c') := by ring
    rw [e]; linarith
  -- loops
  have L : ∀ c : Lb t k, ρ * (gm k σ c c / l) ≤ (∑ v, ((cpairs (π v) c c).card : ℝ)) / Mc π c := by
    intro c
    have h1 : (N : ℝ) * gm k σ c c * (1 - η) / U ≤ (∑ v, ((cpairs (π v) c c).card : ℝ)) / Mc π c :=
      div_le_div₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) (low c c) (Mlo c).1 (Mlo c).2
    have e : (N : ℝ) * gm k σ c c * (1 - η) / U = (1 - η) / (1 + η) * (gm k σ c c / l) := by
      have h1' : (1 : ℝ) + η ≠ 0 := by linarith
      rw [hU]; field_simp
    rw [e] at h1
    exact (mul_le_mul_of_nonneg_right ρr (div_nonneg (g0 c c) l0.le)).trans h1
  -- doubles
  set B : ℝ := ((k * σ : ℕ) : ℝ) ^ 4 / (N * l ^ 2) with hB
  have D : ∀ cc : Lb t k × Lb t k, ρ * (gm k σ cc.1 cc.2 ^ 2 / l ^ 2) - B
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
    have xs : ∑ v, x v ^ 2 ≤ N * ((k * σ : ℕ) : ℝ) ^ 4 := by
      have : ∀ v ∈ (univ : Finset (Fin N)), x v ^ 2 ≤ ((k * σ : ℕ) : ℝ) ^ 4 := by
        intro v _
        have h1 : (cpairs (π v) c c').card ≤ (k * σ) ^ 2 := by
          refine (card_cpairs_le _ _ _).trans ?_
          rw [pow_two]
          exact Nat.mul_le_mul (Nat.le_mul_of_pos_left σ hk) (Nat.le_mul_of_pos_left σ hk)
        have h2 : x v ≤ ((k * σ : ℕ) : ℝ) ^ 2 := by
          change ((cpairs (π v) c c').card : ℝ) ≤ ((k * σ : ℕ) : ℝ) ^ 2
          exact_mod_cast h1
        calc x v ^ 2 ≤ (((k * σ : ℕ) : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (x0 v) h2 2
          _ = ((k * σ : ℕ) : ℝ) ^ 4 := by ring
      refine (sum_le_sum this).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have sq_low : ((N : ℝ) * gm k σ c c' * (1 - η)) ^ 2 ≤ (∑ v, x v) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg NR.le (g0 c c')) (by linarith)) (low c c') 2
    have h1 : S / U ^ 2 ≤ S / (Mc π c * Mc π c') := by
      refine div_le_div_of_nonneg_left S0 (mul_pos (Mlo c).1 (Mlo c').1) ?_
      rw [pow_two]; exact mul_le_mul (Mlo c).2 (Mlo c').2 (Mlo c').1.le U0.le
    refine le_trans ?_ h1
    have h2 : (((N : ℝ) * gm k σ c c' * (1 - η)) ^ 2 - N * ((k * σ : ℕ) : ℝ) ^ 4) / U ^ 2 ≤ S / U ^ 2 :=
      div_le_div_of_nonneg_right (by rw [id]; linarith) (sq_nonneg _)
    refine le_trans ?_ h2
    have e : (((N : ℝ) * gm k σ c c' * (1 - η)) ^ 2 - N * ((k * σ : ℕ) : ℝ) ^ 4) / U ^ 2
        = ρ * (gm k σ c c' ^ 2 / l ^ 2) - B / (1 + η) ^ 2 := by
      have h1' : (1 : ℝ) + η ≠ 0 := by linarith
      rw [hU, hρ, hB]; field_simp
    rw [e]
    have : B / (1 + η) ^ 2 ≤ B :=
      div_le_self (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg NR.le (sq_nonneg _)))
        (one_le_pow₀ (by linarith))
    simp only
    linarith
  have A1 := (sum_le_sum fun c (_ : c ∈ univ) => L c).trans (sum_cpairs_le_loops π)
  have A2 := (sum_le_sum fun cc (_ : cc ∈ univ) => D cc).trans (sum_cpairs_le_doubles π)
  rw [← mul_sum, ← sum_div] at A1
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul] at A2
  rw [sum_union disjoint_loops_doubles]
  have e : ρ * Asum t k σ - (Fintype.card (Lb t k) : ℝ) ^ 2 * ((k * σ : ℕ) : ℝ) ^ 4 / (4 * N * l ^ 2)
      = ρ * ((∑ c : Lb t k, gm k σ c c) / l) / 2
        + (ρ * ((∑ cc : Lb t k × Lb t k, gm k σ cc.1 cc.2 ^ 2) / l ^ 2)
          - ((Fintype.card (Lb t k) * Fintype.card (Lb t k) : ℕ) : ℝ) * B) / 4 := by
    unfold Asum
    rw [← hl, hB]
    push_cast
    ring
  rw [e]
  linarith

lemma degLe_Half : DegLe (Prod.fst : Half N t k σ → Fin N) (t * (k * σ)) := by
  intro v
  have : (univ.filter fun h : Half N t k σ => h.1 = v) = (univ : Finset (Pl t k σ)).image fun p => (v, p) := by
    ext ⟨w, p⟩
    simp [eq_comm]
  refine le_of_eq ?_
  calc _ = ((univ : Finset (Pl t k σ)).image fun p => ((v, p) : Half N t k σ)).card := by
          rw [← this]; congr!
    _ = t * (k * σ) := by
          rw [card_image_of_injective _ (fun p q h => (Prod.mk.inj h).2), card_univ]
          simp only [Fintype.card_prod, Fintype.card_fin]

/-- **A typical family is simple with probability at most `exp (-A + o(1))`.** -/
theorem simple_le (hk : 0 < k) (hσ : 0 < σ) (ht : 0 < t) (hs : 2 ≤ k * σ) (hN : 0 < N) {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1 / 2) (hbig : 168 * ((t * (k * σ) : ℕ) : ℝ) ^ 2 ≤ N * ((σ : ℝ) / k) / 2)
    {π : Fam N t k σ} (hT : Typ η π) :
    ((simpleB π).card : ℝ) ≤ (confF π).card * Real.exp (-(1 - 100 * ((t * (k * σ) : ℕ) : ℝ) ^ 2
          / (N * ((σ : ℝ) / k) / 2))
        * (((1 - η) / (1 + η)) ^ 2 * Asum t k σ
          - (Fintype.card (Lb t k) : ℝ) ^ 2 * ((k * σ : ℕ) : ℝ) ^ 4 / (4 * N * ((σ : ℝ) / k) ^ 2))) := by
  set Ms : ℝ := N * ((σ : ℝ) / k) / 2 with hMs
  set sd := t * (k * σ) with hsd
  have sd1 : 1 ≤ sd := Nat.mul_pos ht (Nat.mul_pos hk hσ)
  have sdR : (1 : ℝ) ≤ sd := by exact_mod_cast sd1
  have sq1 : (1 : ℝ) ≤ (sd : ℝ) ^ 2 := one_le_pow₀ sdR
  have M1 : 1 ≤ Ms := by linarith
  have M0 : 0 < Ms := by linarith
  have sub : simpleB π ⊆ confF π := fun x hx => (mem_avoid.1 hx).1
  rcases (confF π).eq_empty_or_nonempty with he | hne
  · have : simpleB π = ∅ := subset_empty.1 (he ▸ sub)
    rw [this, he]
    simp
  have cell : ∀ h : Half N t k σ, Ms ≤ mc (cm π) h := by
    intro h
    rw [mc_cm]
    have h1 := (abs_le.1 (hT.1 (cm π h))).1
    have kR : (0 : ℝ) < k := by exact_mod_cast hk
    have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
    have p : 0 ≤ (N : ℝ) * ((σ : ℝ) / k) := mul_nonneg (Nat.cast_nonneg _) (div_pos σR kR).le
    have q : η * ((N : ℝ) * ((σ : ℝ) / k)) ≤ 1 / 2 * ((N : ℝ) * ((σ : ℝ) / k)) := mul_le_mul_of_nonneg_right hη1 p
    unfold Mc
    rw [hMs]
    linarith
  have S : Setting (Prod.fst : Half N t k σ → Fin N) (cm π) sd Ms :=
    { one_le := sd1
      deg := degLe_Half
      big := le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hbig
      cell := cell }
  obtain ⟨hpos, hlog⟩ := log_prob_simple S hbig M1 hne
  have C0 : (0 : ℝ) < (confF π).card := by exact_mod_cast card_pos.2 hne
  have A0' : (0 : ℝ) < (simpleB π).card := by exact_mod_cast hpos
  set Sw := ∑ B ∈ loops (Prod.fst : Half N t k σ → Fin N) (cm π) ∪ doubles Prod.fst (cm π), 1 / Small.wt (cm π) B
    with hSw
  have low := sum_lower hk hσ hs hN hη hη1 hT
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
def A0 (k σ : ℕ) : ℝ :=
  (((k * σ : ℕ) : ℝ) - k) ^ 2 / (2 * (((k * σ : ℕ) : ℝ) - 1))
    + (((k * σ : ℕ) : ℝ) ^ 2 - 2 * (k * σ : ℕ) + k) ^ 2 / (4 * (((k * σ : ℕ) : ℝ) - 1) ^ 2)

lemma sum_delta (k : ℕ) (x : ℝ) :
    ∑ i : Fin k, ∑ j : Fin k, (x * (x - if i = j then 1 else 0)) ^ 2
      = k * ((k - 1) * (x ^ 2) ^ 2 + (x * (x - 1)) ^ 2) := by
  have : ∀ i : Fin k, ∑ j : Fin k, (x * (x - if i = j then 1 else 0)) ^ 2
      = (k - 1) * (x ^ 2) ^ 2 + (x * (x - 1)) ^ 2 := by
    intro i
    have e : ∀ j : Fin k, (x * (x - if i = j then 1 else 0)) ^ 2
        = (x ^ 2) ^ 2 + if i = j then (x * (x - 1)) ^ 2 - (x ^ 2) ^ 2 else 0 := by
      intro j; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_const, sum_ite_eq univ i, if_pos (mem_univ _),
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma Asum_eq (hk : 0 < k) (hσ : 0 < σ) (hs : 2 ≤ k * σ) :
    Asum t k σ = t * A0 k σ + t * ((t : ℝ) - 1) * ((k * σ : ℕ) : ℝ) ^ 2 / 4 := by
  have kR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have σR : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  have s2 : (2 : ℝ) ≤ (k : ℝ) * σ := by exact_mod_cast hs
  have s1 : (k : ℝ) * σ - 1 ≠ 0 := by linarith
  have s0 : (k : ℝ) * σ ≠ 0 := by positivity
  -- the loops
  have L : ∑ c : Lb t k, gm k σ c c
      = t * ((k : ℝ) ^ 2 * ((σ * ((σ : ℝ) - 1)) ^ 2 / ((k * σ) * (k * σ - 1)))) := by
    have : ∀ c : Lb t k, gm k σ c c = (σ * ((σ : ℝ) - 1)) ^ 2 / ((k * σ) * (k * σ - 1)) := by
      intro c
      unfold gm
      rw [if_pos rfl, if_pos rfl, if_pos rfl, pow_two]
      push_cast; ring
    rw [sum_congr rfl fun c _ => this c, sum_const, card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  -- the doubles
  set Q : ℝ := ∑ i : Fin k, ∑ j : Fin k, (σ * ((σ : ℝ) - if i = j then 1 else 0)) ^ 2 with hQ
  set den : ℝ := (k * σ) * (k * σ - 1) with hden
  have same : ∀ ι : Fin t, ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k, gm k σ (ι, p) (ι, q) ^ 2
      = Q ^ 2 / den ^ 2 := by
    intro ι
    have : ∀ p q : Fin k × Fin k, gm k σ (ι, p) (ι, q) ^ 2
        = (σ * ((σ : ℝ) - if p.1 = q.1 then 1 else 0)) ^ 2 * (σ * ((σ : ℝ) - if p.2 = q.2 then 1 else 0)) ^ 2
          / den ^ 2 := by
      intro p q
      unfold gm
      rw [if_pos rfl, div_pow, mul_pow, hden]
      push_cast; ring
    simp_rw [this, ← sum_div]
    congr 1
    rw [pow_two, hQ]
    simp_rw [Fintype.sum_prod_type]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j' _ => ?_
    rw [mul_sum]
  have diff : ∀ ι ι' : Fin t, ι ≠ ι' → ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k, gm k σ (ι, p) (ι', q) ^ 2
      = (k : ℝ) ^ 4 * (((σ : ℝ) / k) ^ 2) ^ 2 := by
    intro ι ι' h
    have : ∀ p q : Fin k × Fin k, gm k σ (ι, p) (ι', q) ^ 2 = (((σ : ℝ) / k) ^ 2) ^ 2 := by
      intro p q
      unfold gm
      rw [if_neg h]
    simp_rw [this]
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have D : ∑ cc : Lb t k × Lb t k, gm k σ cc.1 cc.2 ^ 2
      = t * (Q ^ 2 / den ^ 2) + t * ((t : ℝ) - 1) * ((k : ℝ) ^ 4 * (((σ : ℝ) / k) ^ 2) ^ 2) := by
    have reorder : ∑ cc : Lb t k × Lb t k, gm k σ cc.1 cc.2 ^ 2
        = ∑ ι : Fin t, ∑ ι' : Fin t, ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k, gm k σ (ι, p) (ι', q) ^ 2 := by
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type (f := fun x : Lb t k => ∑ y : Lb t k, gm k σ x y ^ 2)]
      refine sum_congr rfl fun ι _ => ?_
      have e : ∀ p : Fin k × Fin k, ∑ y : Lb t k, gm k σ (ι, p) y ^ 2
          = ∑ ι' : Fin t, ∑ q : Fin k × Fin k, gm k σ (ι, p) (ι', q) ^ 2 := fun p => Fintype.sum_prod_type _
      rw [sum_congr rfl fun p _ => e p, sum_comm]
    have inner : ∀ ι : Fin t, ∑ ι' : Fin t, ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k, gm k σ (ι, p) (ι', q) ^ 2
        = Q ^ 2 / den ^ 2 + ((t : ℝ) - 1) * ((k : ℝ) ^ 4 * (((σ : ℝ) / k) ^ 2) ^ 2) := by
      intro ι
      rw [← add_sum_erase univ _ (mem_univ ι), same ι,
        sum_congr rfl fun ι' h => diff ι ι' (mem_erase.1 h).1.symm, sum_const, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by have := ι.pos; omega), Nat.cast_one]
    rw [reorder, sum_congr rfl fun ι _ => inner ι, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have Qv : Q = k * ((k - 1) * ((σ : ℝ) ^ 2) ^ 2 + (σ * ((σ : ℝ) - 1)) ^ 2) := by rw [hQ, sum_delta]
  unfold Asum A0
  rw [L, D, Qv, hden]
  push_cast
  field_simp
  ring

/-! ## The number of simple data -/

/-- `∫ exp (N F)` over the neighbourhoods of the sign patterns. -/
def Gn (N k σ : ℕ) (r : ℝ) : ℝ :=
  2 ^ (2 * (k - 1) + 1) * (Real.exp (N * (40 * (Real.sqrt (k * σ : ℕ) * r) ^ 3)) * Gb N k σ)

/-- The integral of the dominating function far from them. -/
def Df (N k σ : ℕ) (r : ℝ) : ℝ := ∫ x : Mat k, Dom N σ r x

lemma Df_nonneg (r : ℝ) : 0 ≤ Df N k σ r := integral_nonneg fun x => Dom_nonneg _ _

lemma sum_confF_le (hk : 0 < k) (hσ : 0 < σ) (hs : 3 ≤ k * σ) (hN : Even (N * σ)) (hN0 : 0 < N) {r : ℝ}
    (hr : 0 < r) (h : 640 * ((k * σ : ℕ) : ℝ) ^ 3 * r ≤ 1) (S : Finset (Fam N t k σ)) :
    ∑ π ∈ S, ((confF π).card : ℝ) ≤ Kf N k σ ^ t * (Gn N k σ r + Df N k σ r) ^ t := by
  have hw : ∑ ρ : Fin N → Perm (Fin k × Fin σ), w1 ρ ≤ Kf N k σ * (Gn N k σ r + Df N k σ r) := by
    rw [sum_w1_eq hk hσ hN0]
    refine mul_le_mul_of_nonneg_left ?_ (Kf_pos hk hσ hN0).le
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := (integral_Ws_le (N := N) (σ := σ) (m := m) hσ hs hN hN0 hr h).2
    unfold Gn Df
    rw [Nat.add_sub_cancel]
    exact this
  have nn : 0 ≤ ∑ ρ : Fin N → Perm (Fin k × Fin σ), w1 ρ := sum_nonneg fun _ _ => w1_nonneg _
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => Nat.cast_nonneg _).trans ?_
  have e : ∑ π : Fam N t k σ, ((confF π).card : ℝ) = (∑ ρ : Fin N → Perm (Fin k × Fin σ), w1 ρ) ^ t :=
    sum_confF N t k σ
  rw [e, ← mul_pow]
  exact pow_le_pow_left₀ nn hw t

/-- **The number of simple data**, with explicit errors. -/
theorem sum_simple_le (hk : 0 < k) (hσ : 0 < σ) (ht : 0 < t) (hs : 3 ≤ k * σ) (hN : Even (N * σ)) (hN0 : 0 < N)
    {η r : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hr : 0 < r) (hr1 : r ≤ 1 / 4)
    (h : 640 * ((k * σ : ℕ) : ℝ) ^ 3 * r ≤ 1)
    (hbig : 168 * ((t * (k * σ) : ℕ) : ℝ) ^ 2 ≤ N * ((σ : ℝ) / k) / 2) :
    ∑ π : Fam N t k σ, ((simpleB π).card : ℝ) ≤ Kf N k σ ^ t *
      (Real.exp (-(1 - 100 * ((t * (k * σ) : ℕ) : ℝ) ^ 2 / (N * ((σ : ℝ) / k) / 2))
          * (((1 - η) / (1 + η)) ^ 2 * Asum t k σ
            - (Fintype.card (Lb t k) : ℝ) ^ 2 * ((k * σ : ℕ) : ℝ) ^ 4 / (4 * N * ((σ : ℝ) / k) ^ 2)))
          * (Gn N k σ r + Df N k σ r) ^ t
        + ((Fintype.card (Lb t k) + Fintype.card (Lb t k) ^ 2 : ℕ)
              * (2 * Real.exp (-(η ^ 2 * N / (4 * ((k * σ : ℕ) : ℝ) ^ 8)))))
            * Real.exp (2 * N * (k * σ : ℕ) * r * t)
        + t * (Df N k σ r * (1 + Df N k σ r) ^ (t - 1))) := by
  set E := univ.filter fun π : Fam N t k σ => ¬ Typ η π with hE
  set V := Real.exp (-(1 - 100 * ((t * (k * σ) : ℕ) : ℝ) ^ 2 / (N * ((σ : ℝ) / k) / 2))
    * (((1 - η) / (1 + η)) ^ 2 * Asum t k σ
      - (Fintype.card (Lb t k) : ℝ) ^ 2 * ((k * σ : ℕ) : ℝ) ^ 4 / (4 * N * ((σ : ℝ) / k) ^ 2))) with hV
  have s2 : 2 ≤ k * σ := by omega
  have KF := Kf_pos (N := N) hk hσ hN0
  have pt : ∀ π : Fam N t k σ, ((simpleB π).card : ℝ)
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
      exact simple_le hk hσ ht s2 hN0 hη hη1 hbig hT
  refine (sum_le_sum fun π _ => pt π).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_ite_mem, univ_inter]
  have A := mul_le_mul_of_nonneg_right (sum_confF_le (t := t) hk hσ hs hN hN0 hr h univ) (Real.exp_nonneg
    (-(1 - 100 * ((t * (k * σ) : ℕ) : ℝ) ^ 2 / (N * ((σ : ℝ) / k) / 2))
    * (((1 - η) / (1 + η)) ^ 2 * Asum t k σ
      - (Fintype.card (Lb t k) : ℝ) ^ 2 * ((k * σ : ℕ) : ℝ) ^ 4 / (4 * N * ((σ : ℝ) / k) ^ 2))))
  rw [← hV] at A
  have B := sum_conf_le E hk hσ hN0 hs hr hr1 h
  have F : (0 : ℝ) < ((k * σ)! : ℝ) ^ (t * N) := pow_pos (by exact_mod_cast Nat.factorial_pos _) _
  have Eb : (E.card : ℝ) / ((k * σ)! : ℝ) ^ (t * N)
      ≤ (Fintype.card (Lb t k) + Fintype.card (Lb t k) ^ 2 : ℕ)
        * (2 * Real.exp (-(η ^ 2 * N / (4 * ((k * σ : ℕ) : ℝ) ^ 8)))) := by
    rw [div_le_iff₀ F]
    refine (card_atypical s2 hη (by linarith) hN0).trans_eq ?_
    ring
  have B' := B.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right Eb
    (Real.exp_nonneg (2 * N * (k * σ : ℕ) * r * t))) le_rfl) (pow_nonneg KF.le t))
  refine (add_le_add A B').trans_eq ?_
  unfold Df
  ring

end

end BoundedDegree.Blocks
