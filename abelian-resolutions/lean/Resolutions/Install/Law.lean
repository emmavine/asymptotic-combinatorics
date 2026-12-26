module

public import Resolutions.Install.Cells

/-!
# The random exchange of one operation
-/

@[expose] public section

namespace Resolutions.Inst

open Finset
open Groups.Inst (Fam)
open scoped Classical

variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {E : Finset (Finset W)} {U : ι → Finset W} {d : Draw W ι} {mv : Finset (Move W ι)} {l : Finset (Op W ι)}
variable {c : Key W ι → Finset W}

/-- The initial blocks of an operation are disjoint. -/
theorem firsts_disj {cap : ℕ} (F₁ : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap (keys d l) c) {o : Op W ι} (ho : o ∈ l)
    {p p' : ι × W} (hp : o.Pos p) (hp' : o.Pos p') (ne : p.2 ≠ p'.2) : Disjoint (c (p, false)) (c (p', false)) := by
  refine disjoint_left.2 fun v v1 v2 => ?_
  have at' : ∀ {p : ι × W}, o.Pos p → At o p.1 := by
    rintro p ⟨q, _, h | h⟩
    · exact .inl (by rw [h])
    · exact .inr (by rw [h])
  have g := F₁.good _ (key_pos ho hp)
  have g' := F₁.good _ (key_pos ho hp')
  by_cases h : v = p.2 <;> by_cases h' : v = p'.2
  · exact ne (h.symm.trans h')
  · refine g'.2.2.2 p.1 v (JJ_at ho hp' (at' hp)) ⟨h', v2⟩ ?_
    rw [h]
    have w := key_W (d := d) (mv := mv) (key_pos ho hp)
    exact WW_sub p.1 w
  · refine g.2.2.2 p'.1 v (JJ_at ho hp (at' hp')) ⟨h, v1⟩ ?_
    rw [h']
    have w := key_W (d := d) (mv := mv) (key_pos ho hp')
    exact WW_sub p'.1 w
  · have kne : ((p, false) : Key W ι) ≠ (p', false) := fun e => ne (by rw [show p = p' from (Prod.ext_iff.1 e).1])
    have h3 : conf₁ l (p, false) (c (p, false)) (p', false) (c (p', false)) :=
      .inr ⟨p.1, v, JJ_at ho hp (at' hp), JJ_at ho hp' (at' hp), ⟨h, v1⟩, h', v2⟩
    exact F₁.conf (p, false) (key_pos ho hp) (p', false) (key_pos ho hp') kne h3

/-- All the points of the initial blocks of `o`. -/
def Ful (c : Key W ι → Finset W) (o : Op W ι) (v : W) : Prop :=
  ∃ q ∈ o.2, v ∈ c ((o.1.1, q.1), false) ∨ v ∈ c ((o.1.2, q.2), false)

theorem exch_law [AddCommGroup W] {Ck Cp : ℝ} (HP : HasExchanges E Ck Cp) (X : Ctx E U d mv l) {cap : ℕ}
    (F₁ : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap (keys d l) c) {o : Op W ι} (ho : o ∈ l) (lab : ∑ q ∈ o.2, (q.1 - q.2) = 0)
    (hk : (o.2.card : ℝ) ≤ Ck * Real.log (Fintype.card W)) :
    ∃ μ : Finset (Finset W) × Finset (Finset W) → ℝ, (∀ b, 0 ≤ μ b) ∧ ∑ b, μ b = 1 ∧
      (∀ b, μ b ≠ 0 → Real E c o b ∧ ((b.1 ∪ b.2).card : ℝ) ≤ Cp * Real.log (Fintype.card W) ^ 2) ∧
      (∀ v, ¬Ful c o v → ∑ b ∈ univ.filter (fun b => deg (b.1 ∪ b.2) v ≠ 0), μ b ≤
        Cp * Real.log (Fintype.card W) ^ 2 / Fintype.card W) ∧
      (∀ x, ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤ Cp * Real.log (Fintype.card W) ^ 2 / Fintype.card W) ∧
      ∀ x, (∀ v ∈ x, ¬Ful c o v) →
        ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤ Cp * Real.log (Fintype.card W) ^ 2 / (Fintype.card W : ℝ) ^ 2 := by
  let φ : Fin o.2.card ≃ o.2 := o.2.equivFin.symm
  let x : Fin o.2.card → W := fun i => (φ i).1.1
  let y : Fin o.2.card → W := fun i => (φ i).1.2
  let e : Fin o.2.card → Finset W := fun i => c ((o.1.1, (φ i).1.1), false)
  let f : Fin o.2.card → Finset W := fun i => c ((o.1.2, (φ i).1.2), false)
  have mem : ∀ i, (φ i).1 ∈ o.2 := fun i => (φ i).2
  have onto : ∀ q ∈ o.2, ∃ i, (φ i).1 = q := fun q hq => ⟨φ.symm ⟨q, hq⟩, by rw [Equiv.apply_symm_apply]⟩
  have ne : ∀ i j, i ≠ j → (φ i).1 ≠ (φ j).1 := fun i j h q => h (φ.injective (Subtype.ext q))
  have sum_φ : ∀ {R : Type} [AddCommMonoid R] (h : W × W → R), ∑ i, h (φ i).1 = ∑ q ∈ o.2, h q := by
    intro R _ h
    rw [← sum_coe_sort o.2 h]
    exact Equiv.sum_comp φ fun q : o.2 => h q.1
  have imp : ∀ v, Imposed e f v ↔ Ful c o v := by
    intro v
    constructor
    · rintro ⟨i, h⟩; exact ⟨_, mem i, h⟩
    · rintro ⟨q, hq, h⟩
      obtain ⟨i, rfl⟩ := onto q hq
      exact ⟨i, h⟩
  have iA : univ.image e = cA c o := by
    ext z
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.1 h
      exact mem_image.2 ⟨_, mem i, rfl⟩
    · intro h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      obtain ⟨i, rfl⟩ := onto q hq
      exact mem_image.2 ⟨i, mem_univ _, rfl⟩
  have iB : univ.image f = cB c o := by
    ext z
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.1 h
      exact mem_image.2 ⟨_, mem i, rfl⟩
    · intro h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      obtain ⟨i, rfl⟩ := onto q hq
      exact mem_image.2 ⟨i, mem_univ _, rfl⟩
  have D := X.diff o ho
  have D' := X.diff' o ho
  have ini : Initial x y e f E :=
    { block := fun i => ⟨(F₁.good _ (key_pos ho (pos_fst (mem i)))).2.1, (F₁.good _ (key_pos ho (pos_snd (mem i)))).2.1⟩
      mem := fun i => ⟨(F₁.good _ (key_pos ho (pos_fst (mem i)))).1, (F₁.good _ (key_pos ho (pos_snd (mem i)))).1⟩
      ee := fun i j h => firsts_disj F₁ ho (pos_fst (mem i)) (pos_fst (mem j)) (D' _ (mem i) _ (mem j) (ne i j h)).1
      ff := fun i j h => firsts_disj F₁ ho (pos_snd (mem i)) (pos_snd (mem j)) (D' _ (mem i) _ (mem j) (ne i j h)).2.2
      ef := fun i j => firsts_disj F₁ ho (pos_fst (mem i)) (pos_snd (mem j)) (by
        by_cases q : i = j
        · rw [q]; exact D _ (mem j)
        · exact (D' _ (mem i) _ (mem j) (ne i j q)).2.1)
      label := (sum_φ fun q => q.1 - q.2).trans lab }
  obtain ⟨μ, m1, m2, m3, m4, m5, m6⟩ := HP _ x y e f hk ini
  refine ⟨μ, m1, m2, fun b hb => ?_, fun v hv => ?_, fun z => ?_, fun z hz => ?_⟩
  · obtain ⟨R, sz⟩ := m3 b hb
    refine ⟨⟨R.blocks, R.disj, fun z hz => ?_, ?_, ?_, fun v => ?_⟩, sz⟩
    · rw [← iA, ← iB] at hz
      rcases mem_union.1 hz with h | h <;> obtain ⟨i, _, rfl⟩ := mem_image.1 h
      · exact (R.fresh i).1
      · exact (R.fresh i).2
    · rw [← iA]; exact R.left
    · rw [← iB]; exact R.right
    · rw [← iA, ← iB, R.degrees v]
      exact sum_φ fun q => ((if v = q.1 then 1 else 0) - if v = q.2 then 1 else 0 : ℤ)
  · refine le_trans (le_of_eq ?_) (m4 v fun h => hv ((imp v).1 h))
    exact sum_congr (by ext b; simp) fun _ _ => rfl
  · refine le_trans (le_of_eq ?_) (m5 z)
    exact sum_congr (by ext b; simp) fun _ _ => rfl
  · refine le_trans (le_of_eq ?_) (m6 z fun v hv h => hz v hv ((imp v).1 h))
    exact sum_congr (by ext b; simp) fun _ _ => rfl

/-- An outcome which avoids the points of `V` and the blocks of `B`. -/
theorem exists_avoid {o : Op W ι} {μ : Finset (Finset W) × Finset (Finset W) → ℝ} (m1 : ∀ b, 0 ≤ μ b) (m2 : ∑ b, μ b = 1)
    {π₁ π₂ : ℝ} (p1 : 0 ≤ π₁) (p2 : 0 ≤ π₂)
    (m4 : ∀ v, ¬Ful c o v → ∑ b ∈ univ.filter (fun b => deg (b.1 ∪ b.2) v ≠ 0), μ b ≤ π₁)
    (m5 : ∀ x, ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤ π₁)
    (m6 : ∀ x, (∀ v ∈ x, ¬Ful c o v) → ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤ π₂)
    (V : Finset W) (B : Finset (Finset W)) {Bv Im : ℕ} (hB : ∀ v, (B.filter fun x => v ∈ x).card ≤ Bv)
    (hI : (univ.filter fun v => Ful c o v).card ≤ Im)
    (tot : (V.card : ℝ) * π₁ + (B.card * π₂ + Im * (Bv * π₁)) < 1) :
    ∃ b, μ b ≠ 0 ∧ (∀ v ∈ V, ¬Ful c o v → deg (b.1 ∪ b.2) v = 0) ∧ ∀ x ∈ B, x ∉ b.1 ∪ b.2 := by
  by_contra H
  push Not at H
  have cell : ∀ x, ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤
      π₂ + ∑ v ∈ univ.filter (fun v => Ful c o v), if v ∈ x then π₁ else 0 := by
    intro x
    have z : ∀ v ∈ univ.filter (fun v => Ful c o v), 0 ≤ if v ∈ x then π₁ else 0 := fun v _ => by
      split_ifs <;> [exact p1; exact le_rfl]
    by_cases h : ∀ v ∈ x, ¬Ful c o v
    · exact (m6 x h).trans (le_add_of_nonneg_right (sum_nonneg z))
    · push Not at h
      obtain ⟨v, h1, h2⟩ := h
      refine (m5 x).trans (le_trans ?_ (le_add_of_nonneg_left p2))
      exact (le_of_eq (if_pos h1).symm).trans (single_le_sum z (mem_filter.2 ⟨mem_univ _, h2⟩))
  have big : ∀ b, μ b ≤ (∑ v ∈ V.filter (fun v => ¬Ful c o v), if deg (b.1 ∪ b.2) v ≠ 0 then μ b else 0) +
      ∑ x ∈ B, if x ∈ b.1 ∪ b.2 then μ b else 0 := by
    intro b
    have z1 : ∀ v ∈ V.filter (fun v => ¬Ful c o v), 0 ≤ if deg (b.1 ∪ b.2) v ≠ 0 then μ b else 0 := fun v _ => by
      split_ifs <;> first | exact m1 b | exact le_rfl
    have z2 : ∀ x ∈ B, 0 ≤ if x ∈ b.1 ∪ b.2 then μ b else 0 := fun v _ => by
      split_ifs <;> first | exact m1 b | exact le_rfl
    by_cases h0 : μ b = 0
    · rw [h0]; simp
    by_cases h : ∀ v ∈ V, ¬Ful c o v → deg (b.1 ∪ b.2) v = 0
    · obtain ⟨x, hx, hx'⟩ := H b h0 h
      refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg z1))
      exact (le_of_eq (if_pos hx').symm).trans (single_le_sum z2 hx)
    · push Not at h
      obtain ⟨v, h1, h2, h3⟩ := h
      refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg z2))
      exact (le_of_eq (if_pos h3).symm).trans (single_le_sum z1 (mem_filter.2 ⟨h1, h2⟩))
  have s1 : ∑ b, ∑ v ∈ V.filter (fun v => ¬Ful c o v), (if deg (b.1 ∪ b.2) v ≠ 0 then μ b else 0) ≤ V.card * π₁ := by
    rw [sum_comm]
    calc _ ≤ ∑ v ∈ V.filter (fun v => ¬Ful c o v), π₁ :=
          sum_le_sum fun v hv => by rw [← sum_filter]; exact m4 v (mem_filter.1 hv).2
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card (filter_subset _ _))) p1
  have s2 : ∑ b, ∑ x ∈ B, (if x ∈ b.1 ∪ b.2 then μ b else 0) ≤ B.card * π₂ + Im * (Bv * π₁) := by
    rw [sum_comm]
    calc _ ≤ ∑ x ∈ B, (π₂ + ∑ v ∈ univ.filter (fun v => Ful c o v), if v ∈ x then π₁ else 0) :=
          sum_le_sum fun x _ => by rw [← sum_filter]; exact cell x
      _ = B.card * π₂ + ∑ v ∈ univ.filter (fun v => Ful c o v), ((B.filter fun x => v ∈ x).card : ℝ) * π₁ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
          congr 1
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ B.card * π₂ + ∑ v ∈ univ.filter (fun v => Ful c o v), (Bv : ℝ) * π₁ := by
          refine add_le_add le_rfl (sum_le_sum fun v _ => ?_)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hB v)) p1
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hI) (by positivity))
  have := sum_le_sum fun b (_ : b ∈ (univ : Finset (Finset (Finset W) × Finset (Finset W)))) => big b
  rw [m2, sum_add_distrib] at this
  linarith

/-- The number of the points of the initial blocks. -/
theorem ful_card (X : Ctx E U d mv l) {cap : ℕ} (F₁ : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap (keys d l) c) {o : Op W ι}
    (ho : o ∈ l) : (univ.filter fun v => Ful c o v).card ≤ 6 * o.2.card := by
  have sub : (univ.filter fun v => Ful c o v) ⊆ o.2.biUnion fun q => c ((o.1.1, q.1), false) ∪ c ((o.1.2, q.2), false) := by
    intro v hv
    obtain ⟨q, hq, h⟩ := (mem_filter.1 hv).2
    exact mem_biUnion.2 ⟨q, hq, mem_union.2 h⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 6 fun q hq => ?_).trans (by omega))
  have h1 := X.geo.three _ (F₁.good _ (key_pos ho (pos_fst hq))).2.1
  have h2 := X.geo.three _ (F₁.good _ (key_pos ho (pos_snd hq))).2.1
  exact (card_union_le _ _).trans (by omega)

end Resolutions.Inst
