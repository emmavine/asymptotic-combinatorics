module

public import Resolutions.Install.Law

/-!
# The choice of the exchanges
-/

@[expose] public section

namespace Resolutions.Inst

open Finset
open Groups.Inst (Fam greedy_choice overloaded)
open scoped Classical

variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {E : Finset (Finset W)} {U : ι → Finset W} {d : Draw W ι} {mv : Finset (Move W ι)} {l : Finset (Op W ι)}
variable {c : Key W ι → Finset W} {K e₀ w bd cm : ℕ}

section Counts

variable (Z : Size E U d mv l K e₀ w bd cm) (X : Ctx E U d mv l)
include Z X

/-- The operations at the index `i`. -/
theorem ops_at (i : ι) : (l.filter fun o => At o i).card ≤ w * cm := by
  have sub : (l.filter fun o => At o i) ⊆ (WW d mv l i).biUnion fun v => l.filter fun o => o.Pos (i, v) ∨ o.Neg (i, v) := by
    intro o ho
    obtain ⟨h1, h2⟩ := mem_filter.1 ho
    obtain ⟨q, hq⟩ := X.ne o h1
    rcases h2 with h | h
    · have hp : o.Pos (i, q.1) := by rw [← h]; exact pos_fst hq
      exact mem_biUnion.2 ⟨q.1, mem_WW.2 (.inr (.inr (.inl ⟨o, h1, .inl hp⟩))), mem_filter.2 ⟨h1, .inl hp⟩⟩
    · have hp : o.Pos (i, q.2) := by rw [← h]; exact pos_snd hq
      exact mem_biUnion.2 ⟨q.2, mem_WW.2 (.inr (.inr (.inl ⟨o, h1, .inl hp⟩))), mem_filter.2 ⟨h1, .inl hp⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ cm fun v _ => ?_).trans (Nat.mul_le_mul_right _ (Z.row i)))
  exact Z.mult (i, v)

theorem ops_card : l.card ≤ Fintype.card W * (w * cm) := by
  have sub : l ⊆ (univ : Finset ι).biUnion fun i => l.filter fun o => At o i := fun o ho =>
    mem_biUnion.2 ⟨o.1.1, mem_univ _, mem_filter.2 ⟨ho, .inl rfl⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ fun i _ => ops_at Z X i).trans ?_)
  rw [card_univ]
  exact Nat.mul_le_mul_right _ Z.card

variable {cap₁ : ℕ} (F₁ : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap₁ (keys d l) c)
include F₁

/-- The operations for which `v` is imposed. -/
theorem ops_imp (v : W) : (l.filter fun o => Imp c o v).card ≤ cap₁ * cm := by
  have sub : (l.filter fun o => Imp c o v) ⊆ ((keys d l).filter fun k => inc₁ k (c k) v).biUnion fun k =>
      l.filter fun o => o.Pos k.1 ∨ o.Neg k.1 := by
    intro o ho
    obtain ⟨h1, h2⟩ := mem_filter.1 ho
    obtain ⟨p, p1, p2, p3, _⟩ := imp_key (d := d) h1 h2
    exact mem_biUnion.2 ⟨(p, false), mem_filter.2 ⟨p3, p2⟩, mem_filter.2 ⟨h1, .inl p1⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ cm fun k _ => Z.mult k.1).trans
    (Nat.mul_le_mul_right _ (F₁.load v)))

variable {lam cap₂ : ℕ} {g : Op W ι → Finset (Finset W) × Finset (Finset W)} {t : Finset (Op W ι)} (ht : t ⊆ l)
  (F₂ : Fam (good₂ E U d mv l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ t g)
include ht F₂

/-- The blocks of the exchanges which contain a point. -/
theorem path_card (v : W) : ∑ o ∈ t, deg ((g o).1 ∪ (g o).2) v ≤ 2 * (cap₂ + cap₁ * cm) := by
  have two : ∀ o ∈ t, deg ((g o).1 ∪ (g o).2) v ≤ if Free c o (g o) v ∨ Imp c o v then 2 else 0 := by
    intro o ho
    have R := (F₂.good o ho).1
    split_ifs with h
    · rw [deg_union R.disj]
      exact Nat.add_le_add ((deg_mono subset_union_right v).trans (R.right v)) ((deg_mono subset_union_right v).trans (R.left v))
    · push Not at h
      by_contra q
      exact h.1 ⟨by omega, h.2⟩
  refine (sum_le_sum two).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  have sub : (t.filter fun o => Free c o (g o) v ∨ Imp c o v) ⊆
      (t.filter fun o => Free c o (g o) v) ∪ l.filter fun o => Imp c o v := by
    intro o ho
    obtain ⟨h1, h2 | h2⟩ := mem_filter.1 ho
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h2⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨ht h1, h2⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (F₂.load v) (ops_imp Z X F₁ v)))

end Counts

/-- The points of a set of blocks. -/
theorem names_card (G : Geo E) {Q : Finset (Finset W)} (hQ : Q ⊆ E) : (univ.filter fun v => deg Q v ≠ 0).card ≤ 3 * Q.card := by
  have sub : (univ.filter fun v => deg Q v ≠ 0) ⊆ Q.biUnion id := by
    intro v hv
    obtain ⟨e, he, h⟩ := deg_ne.1 (mem_filter.1 hv).2
    exact mem_biUnion.2 ⟨e, he, h⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 3 fun e he => ?_).trans (by rw [mul_comm]))
  exact (G.three e (hQ he)).le

/-- A set of blocks with few blocks for each point. -/
theorem cells_card (G : Geo E) {B : Finset (Finset W)} (hB : B ⊆ E) {Bv : ℕ} (h : ∀ v, (B.filter fun x => v ∈ x).card ≤ Bv) :
    B.card ≤ Fintype.card W * Bv := by
  have sub : B ⊆ (univ : Finset W).biUnion fun v => B.filter fun x => v ∈ x := by
    intro x hx
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [G.three x (hB hx)]; norm_num : 0 < x.card)
    exact mem_biUnion.2 ⟨v, mem_univ _, mem_filter.2 ⟨hx, hv⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ Bv fun v _ => h v).trans (by rw [card_univ]))

theorem exists_paths [AddCommGroup W] {Ck Cp : ℝ} (HP : HasExchanges E Ck Cp) (Z : Size E U d mv l K e₀ w bd cm)
    (X : Ctx E U d mv l) {cap₁ : ℕ} (F₁ : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap₁ (keys d l) c) {kk lam cap₂ ov : ℕ}
    (lab : ∀ o ∈ l, ∑ q ∈ o.2, (q.1 - q.2) = 0) (hk : ∀ o ∈ l, 2 * o.2.card ≤ kk)
    (hkk : ∀ o ∈ l, (o.2.card : ℝ) ≤ Ck * Real.log (Fintype.card W)) (hl : Cp * Real.log (Fintype.card W) ^ 2 < lam + 1)
    (hc : 0 < cap₂) (hov : Fintype.card W * (w * cm) * (3 * lam) ≤ ov * cap₂) (Cp0 : 0 ≤ Cp)
    (tot : ((2 * (bd + (2 * w + w * cm) * 2 + w * cm * (3 * lam)) + ov : ℕ) : ℝ) *
        (Cp * Real.log (Fintype.card W) ^ 2 / Fintype.card W) +
      (((Fintype.card W * (K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm)) : ℕ) : ℝ) *
          (Cp * Real.log (Fintype.card W) ^ 2 / (Fintype.card W : ℝ) ^ 2) +
        ((4 * kk : ℕ) : ℝ) * (((K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm) : ℕ) : ℝ) *
          (Cp * Real.log (Fintype.card W) ^ 2 / Fintype.card W))) < 1) :
    ∃ g, Fam (good₂ E U d mv l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ l g := by
  refine greedy_choice l _ _ (fun o b o' b' h => ?_) _ cap₂ fun o ho t ht hot g F₂ => ?_
  · rcases h with ⟨x, h1, h2⟩ | ⟨i, v, h1, h2, h3, h4⟩
    · exact .inl ⟨x, h2, h1⟩
    · exact .inr ⟨i, v, h2, h1, h4, h3⟩
  obtain ⟨μ, m1, m2, m3, m4, m5, m6⟩ := exch_law HP X F₁ ho (lab o ho) (hkk o ho)
  let load : W → ℕ := fun v => (t.filter fun o' => Free c o' (g o') v).card
  let V₁ : ι → Finset W := fun i => Bad U d mv l i ∪ (univ.filter fun v => ∃ k ∈ keys d l, JJ l k i ∧ Oth (c k) k.1.2 v) ∪
    (l.filter fun o' => At o' i).biUnion fun o' => univ.filter fun v => o' ∈ t ∧ Free c o' (g o') v
  let V : Finset W := V₁ o.1.1 ∪ V₁ o.1.2 ∪ univ.filter fun v => cap₂ ≤ load v
  have free3 : ∀ o' ∈ t, (univ.filter fun v => Free c o' (g o') v).card ≤ 3 * lam := by
    intro o' ho'
    refine (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.1⟩).trans
      ((names_card X.geo (F₂.good o' ho').1.sub).trans (Nat.mul_le_mul_left _ (F₂.good o' ho').2.1))
  have hV₁ : ∀ i, (V₁ i).card ≤ bd + (2 * w + w * cm) * 2 + w * cm * (3 * lam) := by
    intro i
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (Z.bad i) (lst_card Z X.geo Subset.rfl F₁ i))) ?_)
    refine (card_biUnion_le_card_mul _ _ (3 * lam) fun o' _ => ?_).trans (Nat.mul_le_mul_right _ (ops_at Z X i))
    by_cases h : o' ∈ t
    · exact (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.2⟩).trans (free3 o' h)
    · rw [filter_false_of_mem fun v _ q => h q.1, card_empty]; exact Nat.zero_le _
  have hV : V.card ≤ 2 * (bd + (2 * w + w * cm) * 2 + w * cm * (3 * lam)) + ov := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (card_union_le _ _).trans ((Nat.add_le_add (hV₁ _) (hV₁ _)).trans (by omega))
    · refine overloaded load (tot := t.card * (3 * lam)) ?_ hc (le_trans ?_ hov)
      · have : ∑ v, load v = ∑ o' ∈ t, (univ.filter fun v => Free c o' (g o') v).card := by
          simp only [load, card_filter]; exact sum_comm
        rw [this, ← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ free3
      · exact Nat.mul_le_mul_right _ ((card_le_card ht).trans (ops_card Z X))
  let B : Finset (Finset W) := (Rs d mv).filter (fun x => x ∈ E) ∪ (keys d l).image c ∪ t.biUnion fun o' => (g o').1 ∪ (g o').2
  have hBE : B ⊆ E := by
    refine union_subset (union_subset (fun x hx => (mem_filter.1 hx).2) fun x hx => ?_) fun x hx => ?_
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      exact (F₁.good k hk).2.1
    · obtain ⟨o', ho', hx⟩ := mem_biUnion.1 hx
      exact (F₂.good o' ho').1.sub hx
  have hB : ∀ v, (B.filter fun x => v ∈ x).card ≤ K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm) := by
    intro v
    rw [filter_union, filter_union]
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
    · refine le_trans (card_le_card ?_) ((Z.res v).trans (Nat.le_add_left _ _))
      exact filter_subset_filter _ (filter_subset _ _)
    · rw [filter_image]
      exact card_image_le.trans (init_card Z Subset.rfl F₁ v)
    · refine le_trans ?_ (path_card Z X F₁ ht F₂ v)
      rw [filter_biUnion]
      exact card_biUnion_le
  have p0 : 0 ≤ Cp * Real.log (Fintype.card W) ^ 2 := mul_nonneg Cp0 (sq_nonneg _)
  have hI : (univ.filter fun v => Ful c o v).card ≤ 4 * kk := (ful_card X F₁ ho).trans (by have := hk o ho; omega)
  obtain ⟨b, b1, b2, b3⟩ := exists_avoid m1 m2 (by positivity) (by positivity) m4 m5 m6 V B hB hI (lt_of_le_of_lt (by
      refine add_le_add ?_ (add_le_add ?_ le_rfl)
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hV) (by positivity)
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cells_card X.geo hBE hB)) (by positivity)) tot)
  obtain ⟨R, sz⟩ := m3 b b1
  have hcc : ∀ q ∈ o.2, q.1 ∈ c ((o.1.1, q.1), false) ∧ q.2 ∈ c ((o.1.2, q.2), false) := fun q hq =>
    ⟨(F₁.good _ (key_pos ho (pos_fst hq))).1, (F₁.good _ (key_pos ho (pos_snd hq))).1⟩
  have fr : ∀ v, Free c o b v → v ∉ V := fun v h q => h.1 (b2 v q fun ⟨r, hr, hv⟩ => by
    have z := path_ne (X.diff o ho) (X.diff' o ho) hcc R hr
    rcases hv with hv | hv
    · by_cases e : v = r.1
      · exact h.1 (by rw [e]; exact z.1)
      · exact h.2 ⟨r, hr, .inl ⟨e, hv⟩⟩
    · by_cases e : v = r.2
      · exact h.1 (by rw [e]; exact z.2)
      · exact h.2 ⟨r, hr, .inr ⟨e, hv⟩⟩)
  have in₁ : ∀ i v, At o i → v ∈ V₁ i → v ∈ V := by
    intro i v hi hv
    refine mem_union_left _ ?_
    rcases hi with hi | hi
    · exact mem_union_left _ (hi ▸ hv)
    · exact mem_union_right _ (hi ▸ hv)
  refine ⟨b, ⟨R, ?_, fun i v hi hv => ⟨fun q => ?_, fun q => ?_⟩, fun x hx => ⟨?_, fun k hk e => ?_⟩⟩, fun o' ho' q => ?_,
    fun v hv => ?_⟩
  · have : ((b.1 ∪ b.2).card : ℝ) < ((lam + 1 : ℕ) : ℝ) := by push_cast; exact lt_of_le_of_lt sz hl
    have := Nat.cast_lt.1 this
    omega
  · exact fr v hv (in₁ i v hi (mem_union_left _ (mem_union_left _ q)))
  · exact fr v hv (in₁ i v hi (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, q⟩))))
  · exact fun q => b3 x (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨q, R.sub hx⟩))) hx
  · exact b3 x (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨k, hk, e.symm⟩))) hx
  · rcases q with ⟨x, h1, h2⟩ | ⟨i, v, h1, h2, h3, h4⟩
    · exact b3 x (mem_union_right _ (mem_biUnion.2 ⟨o', ho', h2⟩)) h1
    · refine fr v h3 (in₁ i v h1 (mem_union_right _ ?_))
      exact mem_biUnion.2 ⟨o', mem_filter.2 ⟨ht ho', h2⟩, mem_filter.2 ⟨mem_univ _, ho', h4⟩⟩
  · by_contra q
    exact fr v hv (mem_union_right _ (mem_filter.2 ⟨mem_univ _, not_lt.1 q⟩))

end Resolutions.Inst
