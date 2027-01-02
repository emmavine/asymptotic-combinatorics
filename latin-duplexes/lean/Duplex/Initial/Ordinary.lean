module

public import Duplex.Initial.Roles

@[expose] public section

/-!
# Almost all centres are ordinary

The allowed cells are given by the set `X` of roles and a set `W` of letters which may be used. If `X` is small and few letters are
missing in `W`, almost all centres are ordinary. The tokens of an ordinary centre are all the cells which touch it and have a role.
-/

namespace Duplex.Initial
open Finset
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Exchange.Table V Cell n}

namespace Roles

/-- The cells with one letter in `X` and the other letters in `W`. -/
def of (B : Exchange.Table V Cell n) (X W : Finset V) : Roles B where
  X := X
  R := {e | ∃ v ∈ X, v ∈ B.A e ∧ ∀ w ∈ B.A e, w ≠ v → w ∈ W ∧ w ∉ X}
  ρ e := if h : ∃ v ∈ X, v ∈ B.A e then h.choose else B.lab e 0
  role_X e he := by
    obtain ⟨-, v, h1, h2, -⟩ := mem_filter.mp he
    have h : ∃ v ∈ X, v ∈ B.A e := ⟨v, h1, h2⟩
    rw [dif_pos h]
    exact h.choose_spec.1
  role_mem e he := by
    obtain ⟨-, v, h1, h2, -⟩ := mem_filter.mp he
    have h : ∃ v ∈ X, v ∈ B.A e := ⟨v, h1, h2⟩
    rw [dif_pos h]
    exact h.choose_spec.2
  only e he w hw hX := by
    obtain ⟨-, v, h1, h2, h3⟩ := mem_filter.mp he
    have h : ∃ v ∈ X, v ∈ B.A e := ⟨v, h1, h2⟩
    have h4 : ∀ w ∈ B.A e, w ∈ X → w = v := fun w hw hX => by
      by_contra hne
      exact (h3 w hw hne).2 hX
    rw [dif_pos h, h4 w hw hX, h4 _ h.choose_spec.2 h.choose_spec.1]

variable {X W : Finset V}

theorem mem_of {e : Cell} : e ∈ (of B X W).R ↔ ∃ v ∈ X, v ∈ B.A e ∧ ∀ w ∈ B.A e, w ≠ v → w ∈ W ∧ w ∉ X := by simp [of]

theorem of_letter {e : Cell} (he : e ∈ (of B X W).R) {w : V} (hw : w ∈ B.A e) (hX : w ∉ X) : w ∈ W := by
  obtain ⟨v, h1, h2, h3⟩ := mem_of.mp he
  exact (h3 w hw fun h => hX (h ▸ h1)).1

/-- The cells with a role which are not allowed. -/
def forbidden (B : Exchange.Table V Cell n) (X W : Finset V) : Finset Cell := {e | (∃ v ∈ X, v ∈ B.A e) ∧ e ∉ (of B X W).R}

theorem card_forbidden (B : Exchange.Table V Cell n) (X W : Finset V) : #(forbidden B X W) ≤ #X * (#Wᶜ + #X) := by
  have h1 : forbidden B X W ⊆ (X ×ˢ (Wᶜ ∪ X)).image fun p => B.join p.1 p.2 := fun e he => by
    obtain ⟨-, ⟨v, hv, hve⟩, h2⟩ := mem_filter.mp he
    have h3 : ¬ ∀ w ∈ B.A e, w ≠ v → w ∈ W ∧ w ∉ X := fun h3 => h2 (mem_of.mpr ⟨v, hv, hve, h3⟩)
    push Not at h3
    obtain ⟨w, hw, hne, h4⟩ := h3
    refine mem_image.mpr ⟨(v, w), mem_product.mpr ⟨hv, ?_⟩, (B.eq_join hve hw (B.ty_ne hve hw hne.symm)).symm⟩
    by_cases h5 : w ∈ W
    · exact mem_union_right _ (h4 h5)
    · exact mem_union_left _ (mem_compl.mpr h5)
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul_left _ (card_union_le _ _)

/-- **Almost all centres are ordinary.** -/
theorem card_not_ordinary (B : Exchange.Table V Cell n) (X W : Finset V) : (#{f | ¬ (of B X W).Ordinary f} : ℝ) ≤
    #X * n + 3 * (#X * (#Wᶜ + #X) * n) + 27 * (#X * #X * n) := by
  let T : Finset (V × Cell × Cell) := (X ×ˢ (X ×ˢ univ)).image fun p => (p.2.2, B.join p.1 p.2.2, B.join p.2.1 p.2.2)
  have h1 : ({f | ¬ (of B X W).Ordinary f} : Finset Cell) ⊆ (univ.filter fun f => ∃ v ∈ X, v ∈ B.A f) ∪
      ((univ.filter fun f => ∃ e ∈ forbidden B X W, ¬ Disjoint (B.A f) (B.A e)) ∪
        univ.filter fun f => ∃ t ∈ T, B.Hit f t.2.1 t.2.2) := fun f hf => by
    have hf := (mem_filter.mp hf).2
    by_contra hc
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_exists, not_and] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have h4 : ∀ i, ∀ v ∈ X, B.ty v ≠ i → tok B f i v ∈ (of B X W).R := fun i v hv hi => by
      by_contra h4
      exact h2 _ (mem_filter.mpr ⟨mem_univ _, ⟨v, hv, tok_role hi f⟩, h4⟩)
        (not_disjoint_iff.mpr ⟨_, B.lab_mem f i, tok_central hi f⟩)
    refine hf ⟨h1, h4, fun i j hij v hv hvi h hh hhj w hw hw' => ?_⟩
    by_contra hX
    have h5 := B.eq_join (tok_role hvi f) hw (B.ty_ne (tok_role hvi f) hw fun h => hX (h ▸ hv))
    have h6 := B.eq_join (tok_role hhj f) hw' (B.ty_ne (tok_role hhj f) hw' fun h' => hX (h' ▸ hh))
    refine h3 (w, B.join v w, B.join h w) (mem_image.mpr ⟨(v, h, w), mem_product.mpr ⟨hv, mem_product.mpr ⟨hh, mem_univ _⟩⟩, rfl⟩) ?_
    refine ⟨B.lab f i, ?_, B.lab f j, ?_, fun h => hij ?_, B.lab_mem _ _, B.lab_mem _ _⟩
    · rw [← h5]; exact tok_central hvi f
    · rw [← h6]; exact tok_central hhj f
    · rw [← B.ty_lab f i, h, B.ty_lab]
  have h2 : #(univ.filter fun f => ∃ v ∈ X, v ∈ B.A f) ≤ #X * n := Scales.card_touch_letters B.star_le X
  have h3 := B.card_touch_set (forbidden B X W)
  have h4 : #(univ.filter fun f => ∃ t ∈ T, B.Hit f t.2.1 t.2.2) ≤ 9 * #T := B.card_hit_exists T _ fun f hf => (mem_filter.mp hf).2
  have h5 : #T ≤ #X * (#X * (3 * n)) := card_image_le.trans (by rw [card_product, card_product, card_univ, B.card_letters])
  have h6 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have h7 : (#(forbidden B X W) : ℝ) * n ≤ #X * (#Wᶜ + #X) * n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_forbidden B X W) (Nat.cast_nonneg _)
  have h2 : (#(univ.filter fun f => ∃ v ∈ X, v ∈ B.A f) : ℝ) ≤ #X * n := by exact_mod_cast h2
  have h4 : (#(univ.filter fun f => ∃ t ∈ T, B.Hit f t.2.1 t.2.2) : ℝ) ≤ 27 * (#X * #X * n) := by
    refine (Nat.cast_le.mpr (h4.trans (Nat.mul_le_mul_left _ h5))).trans_eq ?_
    push_cast
    ring
  have h6' : (#{f | ¬ (of B X W).Ordinary f} : ℝ) ≤ #(univ.filter fun f => ∃ v ∈ X, v ∈ B.A f) +
      (#(univ.filter fun f => ∃ e ∈ forbidden B X W, ¬ Disjoint (B.A f) (B.A e)) +
        #(univ.filter fun f => ∃ t ∈ T, B.Hit f t.2.1 t.2.2)) := by exact_mod_cast h6
  linarith

variable {D : Roles B}

/-- The cells which touch `f` and have a role. -/
def tokens (D : Roles B) (f : Cell) : Finset Cell := {e | ¬ Disjoint (B.A e) (B.A f) ∧ ¬ Disjoint (B.A e) D.X}

theorem Ordinary.mem_tokens {f : Cell} (hf : D.Ordinary f) {e : Cell} : e ∈ D.tokens f ↔ ∃ t, ∃ v ∈ D.at_ t, e = tok B f t v := by
  constructor
  · intro he
    obtain ⟨-, h1, h2⟩ := mem_filter.mp he
    obtain ⟨x, hx, hxf⟩ := not_disjoint_iff.mp h1
    obtain ⟨v, hv, hvX⟩ := not_disjoint_iff.mp h2
    have h3 := B.ty_ne hv hx fun h => hf.away v hvX (h ▸ hxf)
    refine ⟨B.ty x, v, mem_at.mpr ⟨hvX, h3⟩, ?_⟩
    rw [tok, ← B.eq_lab hxf]
    exact B.eq_join hv hx h3
  · rintro ⟨t, v, hv, rfl⟩
    obtain ⟨h1, h2⟩ := mem_at.mp hv
    exact mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨_, tok_central h2 f, B.lab_mem _ _⟩,
      not_disjoint_iff.mpr ⟨v, tok_role h2 f, h1⟩⟩

theorem Ordinary.sum_tokens {f : Cell} (hf : D.Ordinary f) {M : Type} [AddCommMonoid M] (F : Cell → M) :
    ∑ e ∈ D.tokens f, F e = ∑ t, ∑ v ∈ D.at_ t, F (tok B f t v) := by
  rw [sum_sigma']
  refine (sum_bij (fun p _ => tok B f p.1 p.2) (fun p hp => ?_) (fun p hp p' hp' he => ?_) (fun e he => ?_) fun _ _ => rfl).symm
  · exact hf.mem_tokens.mpr ⟨p.1, p.2, (mem_sigma.mp hp).2, rfl⟩
  · obtain ⟨t, v⟩ := p
    obtain ⟨t', v'⟩ := p'
    obtain ⟨h1, h2⟩ : v ∈ D.X ∧ B.ty v ≠ t := mem_at.mp (mem_sigma.mp hp).2
    obtain ⟨h1', h2'⟩ : v' ∈ D.X ∧ B.ty v' ≠ t' := mem_at.mp (mem_sigma.mp hp').2
    have he : tok B f t v = tok B f t' v' := he
    have h3 : v = v' := by rw [← hf.role h1 h2, he, hf.role h1' h2']
    subst h3
    by_cases h4 : t = t'
    · rw [h4]
    · have h5 := B.linear (tok B f t v) f (B.lab f t) (B.lab f t') (fun h => h4 (by rw [← B.ty_lab f t, h, B.ty_lab]))
        (tok_central h2 f) (he ▸ tok_central h2' f) (B.lab_mem _ _) (B.lab_mem _ _)
      exact (hf.away v h1 (h5 ▸ tok_role h2 f)).elim
  · obtain ⟨t, v, hv, rfl⟩ := hf.mem_tokens.mp he
    exact ⟨⟨t, v⟩, mem_sigma.mpr ⟨mem_univ _, hv⟩, rfl⟩

theorem Ordinary.tokens_sub {f : Cell} (hf : D.Ordinary f) : D.tokens f ⊆ D.R := fun e he => by
  obtain ⟨t, v, hv, rfl⟩ := hf.mem_tokens.mp he
  exact hf.good t v (mem_at.mp hv).1 (mem_at.mp hv).2

theorem Ordinary.tokens_roles {f : Cell} (hf : D.Ordinary f) : (D.tokens f).val.map D.ρ = ∑ t, (D.at_ t).val := by
  have h1 := hf.sum_tokens (D.mark fun _ : Cell => (0 : ℤ))
  rw [sum_mark, sum_congr rfl fun t _ => hf.sum_eq (κ := fun _ : Cell => (0 : ℤ)) (subset_refl (D.at_ t))] at h1
  exact (congrArg Prod.fst h1).trans Prod.fst_sum

/-- Each role has two tokens. -/
theorem card_of_roles {f : Cell} (hf : D.Ordinary f) {P : Finset Cell} (hP : P.val.map D.ρ = (D.tokens f).val.map D.ρ) {v : V}
    (hv : v ∈ D.X) : #{e ∈ P | D.ρ e = v} = 2 := by rw [card_role, hP, hf.tokens_roles, count_star v hv]

end Roles

/-! ## Disjoint cells -/

/-- Many cells contain a given number of cells without common letters. -/
theorem exists_disjoint (B : Exchange.Table V Cell n) (M : Finset Cell) (m : ℕ) (hM : m * (3 * n) < #M) :
    ∃ c : Fin m → Cell, (∀ i, c i ∈ M) ∧ ∀ i i' w, w ∈ B.A (c i) → w ∈ B.A (c i') → i = i' := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨c, h1, h2⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ m)) hM)
    obtain ⟨e, he, h3⟩ : ∃ e ∈ M, ∀ i, Disjoint (B.A e) (B.A (c i)) := by
      by_contra! hc
      have h4 : #M ≤ _ := le_trans (card_le_card fun e he => by
        obtain ⟨i, hi⟩ := hc e he
        exact mem_filter.mpr ⟨mem_univ _, c i, mem_image_of_mem _ (mem_univ _), hi⟩)
        (Scales.card_touch (fun e => (B.three e).le) B.star_le (univ.image c))
      have h5 : #(univ.image c) ≤ m := card_image_le.trans (by simp)
      have h6 : #(univ.image c) * (3 * n) ≤ (m + 1) * (3 * n) := Nat.mul_le_mul_right (3 * n) (h5.trans (Nat.le_succ m))
      omega
    refine ⟨Fin.snoc c e, fun i => ?_, fun i i' => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact h1 i
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun i' => ?_) i' <;> intro w hw hw'
      · rfl
      · rw [Fin.snoc_last] at hw; rw [Fin.snoc_castSucc] at hw'
        exact (disjoint_left.mp (h3 i') hw hw').elim
      · rw [Fin.snoc_last] at hw'; rw [Fin.snoc_castSucc] at hw
        exact (disjoint_left.mp (h3 i) hw' hw).elim
      · rw [Fin.snoc_castSucc] at hw hw'
        rw [h2 i i' w hw hw']

end

end Duplex.Initial
