module

public import Groups.Install.Cells

/-!
# The random paths of one operation
-/

@[expose] public section

namespace Groups.Inst

open Finset
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {d : Draw M ι} {l : Finset (Op M ι)} {c : Key M ι → M.Cell}

theorem con_name {e : M.Cell} {x : M.Nam} (h : Con M e x) : (x.1, M.na e x.1) = x := Prod.ext rfl h

/-- The initial cells of an operation have different names of each kind. -/
theorem names_ne {cap : ℕ} (F₁ : Fam (good₁ E U d l) (conf₁ l) inc₁ cap (keys d l) c) {o : Op M ι} (ho : o ∈ l)
    {p p' : ι × M.Nam} (hp : o.Pos p) (hp' : o.Pos p') (ne : p.2 ≠ p'.2) (κ : Fin 3) :
    M.na (c (p, false)) κ ≠ M.na (c (p', false)) κ := by
  intro eq
  have at' : ∀ {p : ι × M.Nam}, o.Pos p → At o p.1 := by
    rintro p ⟨q, _, h | h⟩
    · exact .inl (by rw [h])
    · exact .inr (by rw [h])
  have g := F₁.good _ (key_pos ho hp)
  have g' := F₁.good _ (key_pos ho hp')
  have v1 : Con M (c (p, false)) (κ, M.na (c (p, false)) κ) := rfl
  have v2 : Con M (c (p', false)) (κ, M.na (c (p, false)) κ) := eq.symm
  by_cases h : κ = p.2.1 <;> by_cases h' : κ = p'.2.1
  · exact ne ((con_inj v1 g.1 h).symm.trans (con_inj v2 g'.1 h'))
  · refine g'.2.2.2 p.1 _ (JJ_at ho hp' (at' hp)) ⟨h', v2⟩ ?_
    rw [con_inj v1 g.1 h]
    have w := key_W (d := d) (key_pos ho hp)
    exact WW_sub p.1 w
  · refine g.2.2.2 p'.1 _ (JJ_at ho hp (at' hp')) ⟨h, v1⟩ ?_
    rw [con_inj v2 g'.1 h']
    have w := key_W (d := d) (key_pos ho hp')
    exact WW_sub p'.1 w
  · have kne : ((p, false) : Key M ι) ≠ (p', false) := fun e => ne (by rw [show p = p' from (Prod.ext_iff.1 e).1])
    have h1 : Oth (c (p, false)) p.2 (κ, M.na (c (p, false)) κ) := ⟨h, v1⟩
    have h2 : Oth (c (p', false)) p'.2 (κ, M.na (c (p, false)) κ) := ⟨h', v2⟩
    have h3 : conf₁ l (p, false) (c (p, false)) (p', false) (c (p', false)) :=
      .inr ⟨p.1, _, JJ_at ho hp (at' hp), JJ_at ho hp' (at' hp), h1, h2⟩
    exact F₁.conf (p, false) (key_pos ho hp) (p', false) (key_pos ho hp') kne h3

theorem paths_law {Ck Cp : ℝ} (HP : HasPaths M Ck Cp) (X : Ctx U d l) {cap : ℕ}
    (F₁ : Fam (good₁ E U d l) (conf₁ l) inc₁ cap (keys d l) c) {o : Op M ι} (ho : o ∈ l)
    (hk : (o.2.card : ℝ) ≤ Ck * Real.log M.n) :
    ∃ μ : Finset M.Cell × Finset M.Cell → ℝ, (∀ b, 0 ≤ μ b) ∧ ∑ b, μ b = 1 ∧
      (∀ b, μ b ≠ 0 → Real c o b ∧ ((b.1 ∪ b.2).card : ℝ) ≤ Cp * Real.log M.n ^ 2) ∧
      (∀ v, ¬Imp c o v → ∑ b ∈ univ.filter (fun b => M.deg (b.1 ∪ b.2) v ≠ 0), μ b ≤ Cp * Real.log M.n ^ 2 / M.n) ∧
      (∀ x, ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤ Cp * Real.log M.n ^ 2 / M.n) ∧
      ∀ x, (∀ v, Con M x v → ¬Imp c o v) →
        ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤ Cp * Real.log M.n ^ 2 / (M.n : ℝ) ^ 2 := by
  let φ : Fin o.2.card ≃ o.2 := o.2.equivFin.symm
  let e : Fin o.2.card → M.Cell := fun i => c ((o.1.1, (φ i).1.1), false)
  let f : Fin o.2.card → M.Cell := fun i => c ((o.1.2, (φ i).1.2), false)
  let s : Fin o.2.card → Fin 3 := fun i => (φ i).1.1.1
  have mem : ∀ i, (φ i).1 ∈ o.2 := fun i => (φ i).2
  have onto : ∀ q ∈ o.2, ∃ i, (φ i).1 = q := fun q hq => ⟨φ.symm ⟨q, hq⟩, by rw [Equiv.apply_symm_apply]⟩
  have ce : ∀ i, Con M (e i) (φ i).1.1 := fun i => (F₁.good _ (key_pos ho (pos_fst (mem i)))).1
  have cf : ∀ i, Con M (f i) (φ i).1.2 := fun i => (F₁.good _ (key_pos ho (pos_snd (mem i)))).1
  have sd : ∀ i, (φ i).1.1.1 = (φ i).1.2.1 := fun i => (X.side o ho _ (mem i)).1
  have ne : ∀ i j, i ≠ j → (φ i).1 ≠ (φ j).1 := fun i j h q => h (φ.injective (Subtype.ext q))
  have ne1 : ∀ i, (s i, M.na (e i) (s i)) = (φ i).1.1 := fun i => con_name (ce i)
  have ne2 : ∀ i, (s i, M.na (f i) (s i)) = (φ i).1.2 := fun i => by
    have : s i = (φ i).1.2.1 := sd i
    rw [this]; exact con_name (cf i)
  have sum_φ : ∀ {R : Type} [AddCommMonoid R] (h : M.Nam × M.Nam → R), ∑ i, h (φ i).1 = ∑ q ∈ o.2, h q := by
    intro R _ h
    rw [← sum_coe_sort o.2 h]
    exact Equiv.sum_comp φ fun q : o.2 => h q.1
  have imp : ∀ v, Imposed M e f s v ↔ Imp c o v := by
    intro v
    constructor
    · rintro ⟨i, h1, h2 | h2⟩
      · exact ⟨_, mem i, .inl ⟨h1, h2⟩⟩
      · exact ⟨_, mem i, .inr ⟨by rw [← sd i]; exact h1, h2⟩⟩
    · rintro ⟨q, hq, h⟩
      obtain ⟨i, rfl⟩ := onto q hq
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i, h1, .inl h2⟩
      · exact ⟨i, by rw [← sd i] at h1; exact h1, .inr h2⟩
  have iA : univ.image e = cA c o := by
    ext x
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.1 h
      exact mem_image.2 ⟨_, mem i, rfl⟩
    · intro h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      obtain ⟨i, rfl⟩ := onto q hq
      exact mem_image.2 ⟨i, mem_univ _, rfl⟩
  have iB : univ.image f = cB c o := by
    ext x
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.1 h
      exact mem_image.2 ⟨_, mem i, rfl⟩
    · intro h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      obtain ⟨i, rfl⟩ := onto q hq
      exact mem_image.2 ⟨i, mem_univ _, rfl⟩
  have inj : ∀ κ, Function.Injective (Sum.elim (fun i => M.na (e i) κ) fun i => M.na (f i) κ) := by
    intro κ
    have D := X.diff o ho
    have D' := X.diff' o ho
    rintro (i | i) (j | j) h
    · by_contra q
      have q : i ≠ j := fun e => q (by rw [e])
      exact names_ne F₁ ho (pos_fst (mem i)) (pos_fst (mem j)) (D' _ (mem i) _ (mem j) (ne i j q)).1 κ h
    · refine absurd h (names_ne F₁ ho (pos_fst (mem i)) (pos_snd (mem j)) ?_ κ)
      by_cases q : i = j
      · rw [q]; exact D _ (mem j)
      · exact (D' _ (mem i) _ (mem j) (ne i j q)).2.1
    · refine absurd h.symm (names_ne F₁ ho (pos_fst (mem j)) (pos_snd (mem i)) ?_ κ)
      by_cases q : j = i
      · rw [q]; exact D _ (mem i)
      · exact (D' _ (mem j) _ (mem i) (ne j i q)).2.1
    · by_contra q
      have q : i ≠ j := fun e => q (by rw [e])
      exact names_ne F₁ ho (pos_snd (mem i)) (pos_snd (mem j)) (D' _ (mem i) _ (mem j) (ne i j q)).2.2 κ h
  have lab : ∑ i, (M.π (M.na (e i) (s i)) - M.π (M.na (f i) (s i))) = 0 := by
    have : ∀ i, M.π (M.na (e i) (s i)) - M.π (M.na (f i) (s i)) = M.π (φ i).1.1.2 - M.π (φ i).1.2.2 := fun i => by
      rw [← ne1 i, ← ne2 i]
    rw [sum_congr rfl fun i _ => this i, sum_φ fun q => M.π q.1.2 - M.π q.2.2]
    exact X.label o ho
  obtain ⟨μ, m1, m2, m3, m4, m5, m6⟩ := HP _ e f s hk (fun i => (X.side o ho _ (mem i)).2) inj lab
  refine ⟨μ, m1, m2, fun b hb => ?_, fun v hv => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨R, sz⟩ := m3 b hb
    refine ⟨⟨R.disj, fun x hx => ?_, ?_, ?_, fun v => ?_⟩, sz⟩
    · rw [← iA, ← iB] at hx
      rcases mem_union.1 hx with h | h <;> obtain ⟨i, _, rfl⟩ := mem_image.1 h
      · exact (R.fresh i).1
      · exact (R.fresh i).2
    · rw [← iA]; exact R.left
    · rw [← iB]; exact R.right
    · rw [← iA, ← iB, R.degrees v, ← sum_φ]
      exact sum_congr rfl fun i _ => by rw [ne1, ne2]
  · refine le_trans (le_of_eq ?_) (m4 v fun h => hv ((imp v).1 h))
    exact sum_congr (by ext b; simp) fun _ _ => rfl
  · refine le_trans (le_of_eq ?_) (m5 x)
    exact sum_congr (by ext b; simp) fun _ _ => rfl
  · refine le_trans (le_of_eq ?_) (m6 x fun κ h => hx (κ, M.na x κ) rfl ((imp _).1 h))
    exact sum_congr (by ext b; simp) fun _ _ => rfl

/-- An outcome which avoids the names of `V` and the cells of `B`. -/
theorem exists_avoid {o : Op M ι} {μ : Finset M.Cell × Finset M.Cell → ℝ} (m1 : ∀ b, 0 ≤ μ b) (m2 : ∑ b, μ b = 1) {π₁ π₂ : ℝ}
    (p1 : 0 ≤ π₁) (p2 : 0 ≤ π₂)
    (m4 : ∀ v, ¬Imp c o v → ∑ b ∈ univ.filter (fun b => M.deg (b.1 ∪ b.2) v ≠ 0), μ b ≤ π₁)
    (m5 : ∀ x, ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤ π₁)
    (m6 : ∀ x, (∀ v, Con M x v → ¬Imp c o v) → ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤ π₂)
    (V : Finset M.Nam) (B : Finset M.Cell) {Bv Im : ℕ} (hB : ∀ v, (B.filter fun x => Con M x v).card ≤ Bv)
    (hI : (univ.filter fun v => Imp c o v).card ≤ Im)
    (tot : (V.card : ℝ) * π₁ + (B.card * π₂ + Im * (Bv * π₁)) < 1) :
    ∃ b, μ b ≠ 0 ∧ (∀ v ∈ V, ¬Imp c o v → M.deg (b.1 ∪ b.2) v = 0) ∧ ∀ x ∈ B, x ∉ b.1 ∪ b.2 := by
  by_contra H
  push Not at H
  have cell : ∀ x, ∑ b ∈ univ.filter (fun b => x ∈ b.1 ∪ b.2), μ b ≤
      π₂ + ∑ v ∈ univ.filter (fun v => Imp c o v), if Con M x v then π₁ else 0 := by
    intro x
    have z : ∀ v ∈ univ.filter (fun v => Imp c o v), 0 ≤ if Con M x v then π₁ else 0 := fun v _ => by
      split_ifs <;> [exact p1; exact le_rfl]
    by_cases h : ∀ v, Con M x v → ¬Imp c o v
    · exact (m6 x h).trans (le_add_of_nonneg_right (sum_nonneg z))
    · push Not at h
      obtain ⟨v, h1, h2⟩ := h
      refine (m5 x).trans (le_trans ?_ (le_add_of_nonneg_left p2))
      exact (le_of_eq (if_pos h1).symm).trans (single_le_sum z (mem_filter.2 ⟨mem_univ _, h2⟩))
  have big : ∀ b, μ b ≤ (∑ v ∈ V.filter (fun v => ¬Imp c o v), if M.deg (b.1 ∪ b.2) v ≠ 0 then μ b else 0) +
      ∑ x ∈ B, if x ∈ b.1 ∪ b.2 then μ b else 0 := by
    intro b
    have z1 : ∀ v ∈ V.filter (fun v => ¬Imp c o v), 0 ≤ if M.deg (b.1 ∪ b.2) v ≠ 0 then μ b else 0 := fun v _ => by
      split_ifs <;> first | exact m1 b | exact le_rfl
    have z2 : ∀ x ∈ B, 0 ≤ if x ∈ b.1 ∪ b.2 then μ b else 0 := fun v _ => by
      split_ifs <;> first | exact m1 b | exact le_rfl
    by_cases h0 : μ b = 0
    · rw [h0]; simp
    by_cases h : ∀ v ∈ V, ¬Imp c o v → M.deg (b.1 ∪ b.2) v = 0
    · obtain ⟨x, hx, hx'⟩ := H b h0 h
      refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg z1))
      exact (le_of_eq (if_pos hx').symm).trans (single_le_sum z2 hx)
    · push Not at h
      obtain ⟨v, h1, h2, h3⟩ := h
      refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg z2))
      exact (le_of_eq (if_pos h3).symm).trans (single_le_sum z1 (mem_filter.2 ⟨h1, h2⟩))
  have s1 : ∑ b, ∑ v ∈ V.filter (fun v => ¬Imp c o v), (if M.deg (b.1 ∪ b.2) v ≠ 0 then μ b else 0) ≤ V.card * π₁ := by
    rw [sum_comm]
    calc _ ≤ ∑ v ∈ V.filter (fun v => ¬Imp c o v), π₁ :=
          sum_le_sum fun v hv => by rw [← sum_filter]; exact m4 v (mem_filter.1 hv).2
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card (filter_subset _ _))) p1
  have s2 : ∑ b, ∑ x ∈ B, (if x ∈ b.1 ∪ b.2 then μ b else 0) ≤ B.card * π₂ + Im * (Bv * π₁) := by
    rw [sum_comm]
    calc _ ≤ ∑ x ∈ B, (π₂ + ∑ v ∈ univ.filter (fun v => Imp c o v), if Con M x v then π₁ else 0) :=
          sum_le_sum fun x _ => by rw [← sum_filter]; exact cell x
      _ = B.card * π₂ + ∑ v ∈ univ.filter (fun v => Imp c o v), ((B.filter fun x => Con M x v).card : ℝ) * π₁ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
          congr 1
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ B.card * π₂ + ∑ v ∈ univ.filter (fun v => Imp c o v), (Bv : ℝ) * π₁ := by
          refine add_le_add le_rfl (sum_le_sum fun v _ => ?_)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hB v)) p1
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hI) (by positivity))
  have := sum_le_sum fun b (_ : b ∈ (univ : Finset (Finset M.Cell × Finset M.Cell))) => big b
  rw [m2, sum_add_distrib] at this
  linarith

/-- The number of imposed names. -/
theorem imp_card (X : Ctx U d l) {cap : ℕ} (F₁ : Fam (good₁ E U d l) (conf₁ l) inc₁ cap (keys d l) c) {o : Op M ι}
    (ho : o ∈ l) : (univ.filter fun v => Imp c o v).card ≤ 4 * o.2.card := by
  have sub : (univ.filter fun v => Imp c o v) ⊆ o.2.biUnion fun q =>
      (univ.filter fun v => Oth (c ((o.1.1, q.1), false)) q.1 v) ∪ univ.filter fun v => Oth (c ((o.1.2, q.2), false)) q.2 v := by
    intro v hv
    obtain ⟨q, hq, h⟩ := (mem_filter.1 hv).2
    refine mem_biUnion.2 ⟨q, hq, ?_⟩
    rcases h with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 4 fun q hq => ?_).trans (by omega))
  have h1 := card_oth (F₁.good _ (key_pos ho (pos_fst hq))).1
  have h2 := card_oth (F₁.good _ (key_pos ho (pos_snd hq))).1
  exact (card_union_le _ _).trans (Nat.add_le_add h1 h2)

end Groups.Inst
