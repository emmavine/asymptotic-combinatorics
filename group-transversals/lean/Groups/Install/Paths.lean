module

public import Groups.Install.Law

/-!
# The choice of the paths
-/

@[expose] public section

namespace Groups.Inst

open Finset
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {d : Draw M ι} {l : Finset (Op M ι)} {c : Key M ι → M.Cell}
variable {K e₀ w bd cm : ℕ}

section Counts

variable (Z : Size E U d l K e₀ w bd cm) (X : Ctx U d l)
include Z X

/-- The operations at the index `i`. -/
theorem ops_at (i : ι) : (l.filter fun o => At o i).card ≤ w * cm := by
  have sub : (l.filter fun o => At o i) ⊆ (WW d l i).biUnion fun v => l.filter fun o => o.Pos (i, v) ∨ o.Neg (i, v) := by
    intro o ho
    obtain ⟨h1, h2⟩ := mem_filter.1 ho
    obtain ⟨q, hq⟩ := X.ne o h1
    rcases h2 with h | h
    · have hp : o.Pos (i, q.1) := by rw [← h]; exact pos_fst hq
      exact mem_biUnion.2 ⟨q.1, mem_WW.2 (.inr (.inr ⟨o, h1, .inl hp⟩)), mem_filter.2 ⟨h1, .inl hp⟩⟩
    · have hp : o.Pos (i, q.2) := by rw [← h]; exact pos_snd hq
      exact mem_biUnion.2 ⟨q.2, mem_WW.2 (.inr (.inr ⟨o, h1, .inl hp⟩)), mem_filter.2 ⟨h1, .inl hp⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ cm fun v _ => ?_).trans (Nat.mul_le_mul_right _ (Z.row i)))
  exact Z.mult (i, v)

theorem ops_card : l.card ≤ M.n * (w * cm) := by
  have sub : l ⊆ (univ : Finset ι).biUnion fun i => l.filter fun o => At o i := fun o ho =>
    mem_biUnion.2 ⟨o.1.1, mem_univ _, mem_filter.2 ⟨ho, .inl rfl⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ fun i _ => ops_at Z X i).trans ?_)
  rw [card_univ, Z.card]

variable {cap₁ : ℕ} (F₁ : Fam (good₁ E U d l) (conf₁ l) inc₁ cap₁ (keys d l) c)
include F₁

/-- The operations for which `v` is imposed. -/
theorem ops_imp (v : M.Nam) : (l.filter fun o => Imp c o v).card ≤ cap₁ * cm := by
  have sub : (l.filter fun o => Imp c o v) ⊆ ((keys d l).filter fun k => inc₁ k (c k) v).biUnion fun k =>
      l.filter fun o => o.Pos k.1 ∨ o.Neg k.1 := by
    intro o ho
    obtain ⟨h1, h2⟩ := mem_filter.1 ho
    obtain ⟨p, p1, p2, p3, _⟩ := imp_key h1 h2
    exact mem_biUnion.2 ⟨(p, false), mem_filter.2 ⟨p3, p2⟩, mem_filter.2 ⟨h1, .inl p1⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ cm fun k _ => Z.mult k.1).trans
    (Nat.mul_le_mul_right _ (F₁.load v)))

variable {lam cap₂ : ℕ} {g : Op M ι → Finset M.Cell × Finset M.Cell} {t : Finset (Op M ι)} (ht : t ⊆ l)
  (F₂ : Fam (good₂ E U d l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ t g)
include ht F₂

/-- The cells of the paths which contain a name. -/
theorem path_card (v : M.Nam) : ∑ o ∈ t, M.deg ((g o).1 ∪ (g o).2) v ≤ 2 * (cap₂ + cap₁ * cm) := by
  have two : ∀ o ∈ t, M.deg ((g o).1 ∪ (g o).2) v ≤ if Free c o (g o) v ∨ Imp c o v then 2 else 0 := by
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

/-- The names of a set of cells. -/
theorem names_card (Q : Finset M.Cell) : (univ.filter fun v => M.deg Q v ≠ 0).card ≤ 3 * Q.card := by
  have sub : (univ.filter fun v => M.deg Q v ≠ 0) ⊆ Q.biUnion fun e => univ.filter fun v => Con M e v := by
    intro v hv
    obtain ⟨e, he, h⟩ := deg_ne.1 (mem_filter.1 hv).2
    exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, h⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 3 fun e _ => ?_).trans (by rw [mul_comm]))
  exact (le_of_eq (congrArg card (by ext v; simp))).trans (card_names e).le

/-- A set of cells with few cells for each name. -/
theorem cells_card (B : Finset M.Cell) {Bv : ℕ} (h : ∀ v, (B.filter fun x => Con M x v).card ≤ Bv) : B.card ≤ M.n * Bv := by
  rw [card_eq_sum_card_fiberwise (f := fun e : M.Cell => e.1) (t := univ) fun _ _ => mem_univ _]
  have : ∀ x ∈ (univ : Finset M.α), (B.filter fun e => e.1 = x).card ≤ Bv := by
    intro x _
    refine le_trans (le_of_eq (congrArg card ?_)) (h (0, x))
    ext e; rw [mem_filter, mem_filter]; rfl
  refine (sum_le_card_nsmul _ _ Bv this).trans (le_of_eq ?_)
  rw [card_univ, smul_eq_mul]

theorem exists_paths {Ck Cp : ℝ} (HP : HasPaths M Ck Cp) (Z : Size E U d l K e₀ w bd cm) (X : Ctx U d l) {cap₁ : ℕ}
    (F₁ : Fam (good₁ E U d l) (conf₁ l) inc₁ cap₁ (keys d l) c) {kk lam cap₂ ov : ℕ}
    (hk : ∀ o ∈ l, o.2.card ≤ kk) (hkk : (kk : ℝ) ≤ Ck * Real.log M.n) (hl : Cp * Real.log M.n ^ 2 < lam + 1) (hc : 0 < cap₂)
    (hov : M.n * (w * cm) * (3 * lam) ≤ ov * cap₂) (Cp0 : 0 ≤ Cp)
    (tot : ((2 * (bd + (2 * w + w * cm) * 2 + w * cm * (3 * lam)) + ov : ℕ) : ℝ) * (Cp * Real.log M.n ^ 2 / M.n) +
      (((M.n * (K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm)) : ℕ) : ℝ) * (Cp * Real.log M.n ^ 2 / (M.n : ℝ) ^ 2) +
        ((4 * kk : ℕ) : ℝ) * (((K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm) : ℕ) : ℝ) *
          (Cp * Real.log M.n ^ 2 / M.n))) < 1) :
    ∃ g, Fam (good₂ E U d l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ l g := by
  refine greedy_choice l _ _ (fun o b o' b' h => ?_) _ cap₂ fun o ho t ht hot g F₂ => ?_
  · rcases h with ⟨x, h1, h2⟩ | ⟨i, v, h1, h2, h3, h4⟩
    · exact .inl ⟨x, h2, h1⟩
    · exact .inr ⟨i, v, h2, h1, h4, h3⟩
  obtain ⟨μ, m1, m2, m3, m4, m5, m6⟩ := paths_law HP X F₁ ho ((Nat.cast_le.2 (hk o ho)).trans hkk)
  let load : M.Nam → ℕ := fun v => (t.filter fun o' => Free c o' (g o') v).card
  let V₁ : ι → Finset M.Nam := fun i => Bad U d l i ∪ (univ.filter fun v => ∃ k ∈ keys d l, JJ l k i ∧ Oth (c k) k.1.2 v) ∪
    (l.filter fun o' => At o' i).biUnion fun o' => univ.filter fun v => o' ∈ t ∧ Free c o' (g o') v
  let V : Finset M.Nam := V₁ o.1.1 ∪ V₁ o.1.2 ∪ univ.filter fun v => cap₂ ≤ load v
  have free3 : ∀ o' ∈ t, (univ.filter fun v => Free c o' (g o') v).card ≤ 3 * lam := by
    intro o' ho'
    refine (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.1⟩).trans
      ((names_card ((g o').1 ∪ (g o').2)).trans (Nat.mul_le_mul_left _ (F₂.good o' ho').2.1))
  have hV₁ : ∀ i, (V₁ i).card ≤ bd + (2 * w + w * cm) * 2 + w * cm * (3 * lam) := by
    intro i
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (Z.bad i) (lst_card Z Subset.rfl F₁ i))) ?_)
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
  let B : Finset M.Cell := Eᶜ ∪ d.E₀ ∪ (keys d l).image c ∪ t.biUnion fun o' => (g o').1 ∪ (g o').2
  have hB : ∀ v, (B.filter fun x => Con M x v).card ≤ K + e₀ + (2 * w + cap₁) + 2 * (cap₂ + cap₁ * cm) := by
    intro v
    rw [filter_union, filter_union, filter_union]
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (Z.miss v) (Z.res v))) ?_)) ?_)
    · rw [filter_image]
      exact card_image_le.trans (init_card Z Subset.rfl F₁ v)
    · refine le_trans ?_ (path_card Z X F₁ ht F₂ v)
      rw [filter_biUnion]
      exact card_biUnion_le
  have p0 : 0 ≤ Cp * Real.log M.n ^ 2 := mul_nonneg Cp0 (sq_nonneg _)
  obtain ⟨b, b1, b2, b3⟩ := exists_avoid m1 m2 (by positivity) (by positivity) m4 m5 m6 V B hB
    ((imp_card X F₁ ho).trans (Nat.mul_le_mul_left _ (hk o ho))) (lt_of_le_of_lt (by
      refine add_le_add ?_ (add_le_add ?_ le_rfl)
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hV) (by positivity)
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cells_card B hB)) (by positivity)) tot)
  obtain ⟨R, sz⟩ := m3 b b1
  have fr : ∀ v, Free c o b v → v ∉ V := fun v h q => h.1 (b2 v q h.2)
  have in₁ : ∀ i v, At o i → v ∈ V₁ i → v ∈ V := by
    intro i v hi hv
    refine mem_union_left _ ?_
    rcases hi with hi | hi
    · exact mem_union_left _ (hi ▸ hv)
    · exact mem_union_right _ (hi ▸ hv)
  refine ⟨b, ⟨R, ?_, fun i v hi hv => ⟨fun q => ?_, fun q => ?_⟩, fun x hx => ⟨?_, ?_, fun k hk e => ?_⟩⟩, fun o' ho' q => ?_,
    fun v hv => ?_⟩
  · have : ((b.1 ∪ b.2).card : ℝ) < ((lam + 1 : ℕ) : ℝ) := by push_cast; exact lt_of_le_of_lt sz hl
    have := Nat.cast_lt.1 this
    omega
  · exact fr v hv (in₁ i v hi (mem_union_left _ (mem_union_left _ q)))
  · exact fr v hv (in₁ i v hi (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, q⟩))))
  · by_contra q
    exact b3 x (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_compl.2 q)))) hx
  · intro q
    exact b3 x (mem_union_left _ (mem_union_left _ (mem_union_right _ q))) hx
  · exact b3 x (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨k, hk, e.symm⟩))) hx
  · rcases q with ⟨x, h1, h2⟩ | ⟨i, v, h1, h2, h3, h4⟩
    · exact b3 x (mem_union_right _ (mem_biUnion.2 ⟨o', ho', h2⟩)) h1
    · refine fr v h3 (in₁ i v h1 (mem_union_right _ ?_))
      exact mem_biUnion.2 ⟨o', mem_filter.2 ⟨ht ho', h2⟩, mem_filter.2 ⟨mem_univ _, ho', h4⟩⟩
  · by_contra q
    exact fr v hv (mem_union_right _ (mem_filter.2 ⟨mem_univ _, not_lt.1 q⟩))

end Groups.Inst
