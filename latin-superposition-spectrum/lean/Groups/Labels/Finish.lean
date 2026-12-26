module

public import Groups.Labels.Finite

/-!
# Lists of balanced operations, sixth part: the finite statement

`finish`: for a base whose rectangles form a `BlockList`, whose carries cancel all small tables of digits, and for numbers which
satisfy the inequality of the greedy choice, there is a list with all the required properties and explicit bounds.
-/

@[expose] public section

namespace Groups.Labels

open Finset

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

section Block

variable {J K X : Type} [Fintype J] [Fintype K] [Fintype X] [DecidableEq J] [DecidableEq K] [DecidableEq X]

theorem signs_block {sg : J × (K × X) → ℤ} {m : ℝ} (h : Signs sg m) (k : K) : Signs (fun p : J × X => sg (p.1, (k, p.2))) m where
  val p := h.val _
  row i := by
    refine le_trans ?_ (h.row i)
    have : (univ.filter fun x => sg (i, (k, x)) ≠ 0).card ≤ (univ.filter fun v => sg (i, v) ≠ 0).card :=
      card_le_card_of_injOn (fun x => (k, x)) (fun x hx => mem_coe.2 (mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 (mem_coe.1 hx)).2⟩)) fun x _ y _ e => congrArg (fun p : K × X => p.2) e
    exact Nat.cast_le.2 this
  col x := h.col (k, x)

theorem forb_block {sg : J × (K × X) → ℤ} {Φ : Finset (J × (K × X))} {m : ℝ} (h : Forbidden sg Φ m) (k : K) :
    Forbidden (fun p : J × X => sg (p.1, (k, p.2))) (univ.filter fun p : J × X => (p.1, (k, p.2)) ∈ Φ) m where
  out p hp := h.out _ (mem_filter.1 hp).2
  row i := by
    refine le_trans ?_ (h.row i)
    have : (univ.filter fun x => (i, x) ∈ univ.filter fun p : J × X => (p.1, (k, p.2)) ∈ Φ).card ≤
        (univ.filter fun v => (i, v) ∈ Φ).card :=
      card_le_card_of_injOn (fun x => (k, x)) (fun x hx => mem_coe.2 (mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 (mem_filter.1 (mem_coe.1 hx)).2).2⟩)) fun x _ y _ e => congrArg (fun p : K × X => p.2) e
    exact Nat.cast_le.2 this
  col x := by
    refine le_trans ?_ (h.col (k, x))
    exact Nat.cast_le.2 (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _,
      (mem_filter.1 (mem_filter.1 hi).2).2⟩)

end Block

theorem exists_first (B : Base M ι) (G : Finset (ι × M.Nam)) (hG : ∀ r ∈ B.A, ∀ p, r.Pos p ∨ r.Neg p → p ∈ G) {L₁ gr cap : ℕ}
    (hL : ∀ i, (touch B i).card ≤ L₁) (hr : ∀ i, (univ.filter fun v => (i, v) ∈ G).card ≤ gr)
    (h : Fintype.card ι * L₁ + cap * (4 * gr + 2 * L₁) < cap * B.N) :
    ∃ T : Attach B, T.G = G ∧ ∀ P : B.Pr, (univ.filter fun o => T.pr o = P).card ≤ cap := by
  obtain ⟨g, g1, g2, g3⟩ := exists_g B G hL hr h
  exact ⟨{ g := g
           G := G
           A_G := hG
           g_ne := fun o o' ne _ h => g1 o o' ne h
           g_out := g2
           E := ∅
           E_ok := fun r hr => absurd hr (notMem_empty r)
           E_dig := fun r hr => absurd hr (notMem_empty r)
           E_out := fun r hr => absurd hr (notMem_empty r) }, rfl, g3⟩

theorem sgP_signs {B : Base M ι} (T : Attach B) {L₁ cap : ℕ} {m : ℝ} (hL : ∀ i, (touch B i).card ≤ L₁)
    (hc : ∀ P : B.Pr, (univ.filter fun o => T.pr o = P).card ≤ cap) (h1 : (L₁ : ℝ) ≤ m) (h2 : ((2 * cap : ℕ) : ℝ) ≤ m) :
    Signs (sgP T) m where
  val := sgP_val T
  row i := le_trans (Nat.cast_le.2 ((card_le_card fun P hP => mem_filter.2 ⟨mem_univ _,
    occ_of_sgP T (mem_filter.1 hP).2⟩).trans (row_occ T hL i))) h1
  col P := le_trans (Nat.cast_le.2 ((card_le_card fun i hi => mem_filter.2 ⟨mem_univ _,
    occ_of_sgP T (mem_filter.1 hi).2⟩).trans (col_occ T hc P))) h2

theorem forb_forb {B : Base M ι} (T : Attach B) {gr gc : ℕ} {m : ℝ} (hr : ∀ i, (univ.filter fun v => (i, v) ∈ T.G).card ≤ gr)
    (hc : ∀ v, (univ.filter fun i => (i, v) ∈ T.G).card ≤ gc) (h1 : ((2 * gr : ℕ) : ℝ) ≤ m) (h2 : ((2 * gc : ℕ) : ℝ) ≤ m)
    (k : B.S) : Forbidden (fun p : ι × Fin B.N => sgP T (p.1, (k, p.2)))
      (univ.filter fun p : ι × Fin B.N => (p.1, (k, p.2)) ∈ forb T) m where
  out p hp := sgP_forb T (mem_filter.1 hp).2
  row i := by
    refine le_trans (Nat.cast_le.2 ?_) h1
    refine le_trans (card_le_card fun x hx => ?_) (card_np_le B T.G (hr i) k)
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 (mem_filter.1 hx).2).2).2⟩
  col x := by
    refine le_trans (Nat.cast_le.2 ?_) h2
    have sub : (univ.filter fun i => (i, x) ∈ univ.filter fun p : ι × Fin B.N => (p.1, (k, p.2)) ∈ forb T) ⊆
        (univ.filter fun i => (i, B.np (k, x)) ∈ T.G) ∪ univ.filter fun i => (i, B.nm (k, x)) ∈ T.G := by
      intro i hi
      rcases (mem_filter.1 (mem_filter.1 (mem_filter.1 hi).2).2).2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have c := (card_le_card sub).trans (card_union_le _ _)
    have c1 := hc (B.np (k, x))
    have c2 := hc (B.nm (k, x))
    omega

theorem exists_last (B : Base M ι) (G : Finset (ι × M.Nam)) (hG : ∀ r ∈ B.A, ∀ p, r.Pos p ∨ r.Neg p → p ∈ G)
    {L₁ gr gc cap : ℕ} {m C₂ m₂ : ℝ} (hL : ∀ i, (touch B i).card ≤ L₁) (hr : ∀ i, (univ.filter fun v => (i, v) ∈ G).card ≤ gr)
    (hc : ∀ v, (univ.filter fun i => (i, v) ∈ G).card ≤ gc) (h : Fintype.card ι * L₁ + cap * (4 * gr + 2 * L₁) < cap * B.N)
    (h1 : (L₁ : ℝ) ≤ m) (h2 : ((2 * cap : ℕ) : ℝ) ≤ m) (h3 : ((2 * gr : ℕ) : ℝ) ≤ m) (h4 : ((2 * gc : ℕ) : ℝ) ≤ m)
    (HB : ∀ (sg : ι × B.Pr → ℤ) (Φ : Finset (ι × B.Pr)), (∀ k, Signs (fun p : ι × Fin B.N => sg (p.1, (k, p.2))) m) →
      (∀ k, Forbidden (fun p : ι × Fin B.N => sg (p.1, (k, p.2))) (univ.filter fun p : ι × Fin B.N => (p.1, (k, p.2)) ∈ Φ) m) →
        ∃ l, BlockList sg Φ C₂ m₂ l) :
    ∃ T : Attach B, T.G = G ∧ Esg T ∧ BlockList (sgP T) (forb T) C₂ m₂ T.E ∧
      ∀ P : B.Pr, (univ.filter fun o => T.pr o = P).card ≤ cap := by
  obtain ⟨T, rfl, hT⟩ := exists_first B G hG hL hr h
  obtain ⟨l, hl⟩ := HB (sgP T) (forb T) (signs_block (sgP_signs T hL hT h1 h2)) (forb_forb T hr hc h3 h4)
  exact ⟨withE T l hl, rfl, withE_sg T l hl, hl, hT⟩

/-- **The finite statement.** -/
theorem finish (B : Base M ι) {sg : ι × M.Nam → ℤ} {Φ : Finset (ι × M.Nam)} {C₁ m₁ C₂ m₂ m k : ℝ} {L₀ L₁ gr gc cap : ℕ}
    (hA : BlockList sg Φ C₁ m₁ B.A) (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (hm₂ : 0 ≤ m₂) (hrow : ∀ i, rowUses B.A i ≤ L₀)
    (hW : ∀ w : ι → B.S → ℤ, (∀ i, ∑ s, w i s • B.val s = 0) → (∀ s, ∑ i, w i s = 0) → (∀ i s, |w i s| ≤ L₀) →
      ∃ Q : Finset B.W, ∀ i s, ∑ e ∈ Q, B.f (.inr e) s * B.rs (.inr e) i = -w i s)
    (G : Finset (ι × M.Nam)) (hG : ∀ r ∈ B.A, ∀ p, r.Pos p ∨ r.Neg p → p ∈ G) (hout : ∀ p ∉ G, sg p = 0 ∧ p ∉ Φ)
    (hL : ∀ i, (touch B i).card ≤ L₁) (hr : ∀ i, (univ.filter fun v => (i, v) ∈ G).card ≤ gr)
    (hc : ∀ v, (univ.filter fun i => (i, v) ∈ G).card ≤ gc) (h : Fintype.card ι * L₁ + cap * (4 * gr + 2 * L₁) < cap * B.N)
    (h1 : (L₁ : ℝ) ≤ m) (h2 : ((2 * cap : ℕ) : ℝ) ≤ m) (h3 : ((2 * gr : ℕ) : ℝ) ≤ m) (h4 : ((2 * gc : ℕ) : ℝ) ≤ m)
    (HB : ∀ (sg : ι × B.Pr → ℤ) (Φ : Finset (ι × B.Pr)), (∀ k, Signs (fun p : ι × Fin B.N => sg (p.1, (k, p.2))) m) →
      (∀ k, Forbidden (fun p : ι × Fin B.N => sg (p.1, (k, p.2))) (univ.filter fun p : ι × Fin B.N => (p.1, (k, p.2)) ∈ Φ) m) →
        ∃ l, BlockList sg Φ C₂ m₂ l)
    (hk : ∀ ω, ((1 + ∑ s, (B.f ω s).natAbs : ℕ) : ℝ) ≤ k) (hk2 : 2 ≤ k) :
    ∃ l : Finset (Op M ι), (∀ o ∈ l, o.Ok k) ∧ (∀ D, Defect sg D → OpGen l D) ∧
      (∀ o ∈ l, ∀ p, (o.Pos p → sg p ≠ -1 ∧ p ∉ Φ) ∧ (o.Neg p → sg p ≠ 1 ∧ p ∉ Φ)) ∧
      (∀ p, ((l.filter fun o => o.Pos p ∨ o.Neg p).card : ℝ) ≤ C₁ + (1 + C₂)) ∧
      (∀ p j, (l.filter fun o => o.Pos p ∧ o.Rows p.1 j).card ≤ 1) ∧
      (∀ i, ((univ.filter fun v => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ 3 * m₁ + 2 * (L₁ + Fintype.card B.S * m₂)) ∧
      ∀ v, ((univ.filter fun i => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ m₁ + (2 * cap + m₂) := by
  obtain ⟨T, rfl, esg, hE, hT⟩ := exists_last B G hG hL hr hc h h1 h2 h3 h4 HB
  refine ⟨lst T, fun o ho => ?_, fun D hD => ?_, fun o ho p => ⟨fun h => ?_, fun h => ?_⟩, fun p => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 ho
    rcases x with ω | r
    · exact opF_ok T ω (hk ω)
    · exact opE_ok r.1 (hE.ok r.1 r.2) (hE.same r.1 r.2) hk2
  · obtain ⟨Q, q1, q2, q3⟩ := generate (T := T) (L₀ := L₀) esg (fun D hD => hA.gen D hD.carried hD.row hD.col)
      (fun i => Int.ofNat_le.2 (hrow i)) hW (fun Z z1 z2 z3 => hE.gen Z z1 z2 z3) hD
    exact opGen_of Q q1 q2 q3
  · obtain ⟨x, -, rfl⟩ := mem_image.1 ho
    rcases sign_of_pos h with ⟨r, hr, h⟩ | h
    · exact (hA.sign r hr p).1 h
    · rw [(hout p h).1]; exact ⟨by decide, (hout p h).2⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 ho
    rcases sign_of_neg h with ⟨r, hr, h⟩ | h
    · exact (hA.sign r hr p).2 h
    · rw [(hout p h).1]; exact ⟨by decide, (hout p h).2⟩
  · have h := mult_lst T (a := ⌊C₁⌋₊) (e := ⌊C₂⌋₊) (fun p => Nat.le_floor (hA.uses p)) (fun q => Nat.le_floor (hE.uses q)) p
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    linarith [Nat.floor_le c1, Nat.floor_le c2]
  · exact partner_lst T esg (fun p j => (hA.partner p j).1) hE.partner
  · exact fun i => row_used T hA.row hE.row hL i
  · exact fun v => col_used T hA.col hE.col hm₂ hT v

end Groups.Labels
