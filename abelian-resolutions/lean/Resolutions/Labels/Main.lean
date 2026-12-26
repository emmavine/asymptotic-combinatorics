module

public import Resolutions.Labels.Push
public import Resolutions.Weights.Basic
public import Groups.Labels.Main

/-!
# Lists of balanced operations (`StepLabels`, sections 5.4 and 5.5)

The construction of `Groups/` in the table of the group `W`, with `n = |ι|` and `a' = 32 a / 33`; the rectangles of the main
table come from `RectWide`.
-/

@[expose] public section

namespace Resolutions.Lab

open Finset Filter
open Groups (Rect Model abModel Signs Forbidden Small qq Lr uses)
open Groups.Labels
open scoped Classical

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

/-- A name of the first kind whose point is in `V`. -/
def GoodN (V : Finset W) (v : Fin 3 × W) : Prop := v.1 = 0 ∧ v.2 ∈ V

theorem op_good {V : Finset W} {B : Base (abModel W) ι} (T : Attach B)
    (hA : ∀ r ∈ B.A, GoodN V r.1.2 ∧ GoodN V r.2.2) (hz : ∀ P, B.zp P ∈ V ∧ B.zm P ∈ V) (x : Al T) :
    ∀ q ∈ (op T x).2, GoodN V q.1 ∧ GoodN V q.2 := by
  have np : ∀ P : B.Pr, GoodN V (B.np P) := fun P => ⟨rfl, (hz P).1⟩
  have nm : ∀ P : B.Pr, GoodN V (B.nm P) := fun P => ⟨rfl, (hz P).2⟩
  intro q hq
  rcases x with ω | r
  · change q ∈ (opF T ω).2 at hq
    rcases (mem_opF T).1 hq with h | ⟨u, rfl⟩
    · rcases ω with r | w
      · change q ∈ ({(r.1.1.2, r.1.2.2)} : Finset _) at h
        rw [mem_singleton] at h
        subst h
        exact hA r.1 r.2
      · change q ∈ (∅ : Finset _) at h
        exact absurd h (notMem_empty _)
    · unfold ends
      split_ifs
      exacts [⟨np _, nm _⟩, ⟨nm _, np _⟩]
  · change q ∈ ({(B.np r.1.1.2, B.np r.1.2.2), (B.nm r.1.2.2, B.nm r.1.1.2)} : Finset _) at hq
    rcases mem_insert.1 hq with rfl | h
    · exact ⟨np _, np _⟩
    · rw [mem_singleton] at h; subst h; exact ⟨nm _, nm _⟩

/-- `Groups.Labels.finish`, with the information that the pairs are in `V`. -/
theorem finishV {V : Finset W} (B : Base (abModel W) ι) (BA : ∀ r ∈ B.A, GoodN V r.1.2 ∧ GoodN V r.2.2)
    (Bz : ∀ P, B.zp P ∈ V ∧ B.zm P ∈ V) {sg : ι × (Fin 3 × W) → ℤ} {Φ : Finset (ι × (Fin 3 × W))}
    {C₁ m₁ C₂ m₂ m k : ℝ} {L₀ L₁ gr gc cap : ℕ}
    (hA : BlockList sg Φ C₁ m₁ B.A) (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (hm₂ : 0 ≤ m₂) (hrow : ∀ i, Groups.rowUses B.A i ≤ L₀)
    (hW : ∀ w : ι → B.S → ℤ, (∀ i, ∑ s, w i s • B.val s = 0) → (∀ s, ∑ i, w i s = 0) → (∀ i s, |w i s| ≤ L₀) →
      ∃ Q : Finset B.W, ∀ i s, ∑ e ∈ Q, B.f (.inr e) s * B.rs (.inr e) i = -w i s)
    (G : Finset (ι × (Fin 3 × W))) (hG : ∀ r ∈ B.A, ∀ p, r.Pos p ∨ r.Neg p → p ∈ G) (hout : ∀ p ∉ G, sg p = 0 ∧ p ∉ Φ)
    (hL : ∀ i, (touch B i).card ≤ L₁) (hr : ∀ i, (univ.filter fun v => (i, v) ∈ G).card ≤ gr)
    (hc : ∀ v, (univ.filter fun i => (i, v) ∈ G).card ≤ gc) (h : Fintype.card ι * L₁ + cap * (4 * gr + 2 * L₁) < cap * B.N)
    (h1 : (L₁ : ℝ) ≤ m) (h2 : ((2 * cap : ℕ) : ℝ) ≤ m) (h3 : ((2 * gr : ℕ) : ℝ) ≤ m) (h4 : ((2 * gc : ℕ) : ℝ) ≤ m)
    (HB : ∀ (sg : ι × B.Pr → ℤ) (Φ : Finset (ι × B.Pr)), (∀ k, Signs (fun p : ι × Fin B.N => sg (p.1, (k, p.2))) m) →
      (∀ k, Forbidden (fun p : ι × Fin B.N => sg (p.1, (k, p.2))) (univ.filter fun p : ι × Fin B.N => (p.1, (k, p.2)) ∈ Φ) m) →
        ∃ l, BlockList sg Φ C₂ m₂ l)
    (hk : ∀ ω, ((1 + ∑ s, (B.f ω s).natAbs : ℕ) : ℝ) ≤ k) (hk2 : 2 ≤ k) :
    ∃ l : Finset (Groups.Op (abModel W) ι), (∀ o ∈ l, o.Ok k) ∧ (∀ D, Groups.Defect sg D → Groups.OpGen l D) ∧
      (∀ o ∈ l, ∀ p, (o.Pos p → sg p ≠ -1 ∧ p ∉ Φ) ∧ (o.Neg p → sg p ≠ 1 ∧ p ∉ Φ)) ∧
      (∀ p, ((l.filter fun o => o.Pos p ∨ o.Neg p).card : ℝ) ≤ C₁ + (1 + C₂)) ∧
      (∀ p j, (l.filter fun o => o.Pos p ∧ o.Rows p.1 j).card ≤ 1) ∧
      (∀ i, ((univ.filter fun v => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ 3 * m₁ + 2 * (L₁ + Fintype.card B.S * m₂)) ∧
      (∀ v, ((univ.filter fun i => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ m₁ + (2 * cap + m₂)) ∧
      ∀ o ∈ l, ∀ q ∈ o.2, GoodN V q.1 ∧ GoodN V q.2 := by
  obtain ⟨T, rfl, esg, hE, hT⟩ := exists_last B G hG hL hr hc h h1 h2 h3 h4 HB
  refine ⟨lst T, fun o ho => ?_, fun D hD => ?_, fun o ho p => ⟨fun h => ?_, fun h => ?_⟩, fun p => ?_, ?_, ?_, ?_, ?_⟩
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
  · intro o ho
    obtain ⟨x, -, rfl⟩ := mem_image.1 ho
    exact op_good T BA Bz x

/-! ## Forgetting the kind of the names -/

/-- The operation on the points. -/
def down (o : Groups.Op (abModel W) ι) : Op W ι := (o.1, o.2.image fun q => (q.1.2, q.2.2))

theorem down_inj_pairs {V : Finset W} {o : Groups.Op (abModel W) ι} (g : ∀ q ∈ o.2, GoodN V q.1 ∧ GoodN V q.2) :
    ∀ q ∈ o.2, ∀ q' ∈ o.2, (q.1.2, q.2.2) = (q'.1.2, q'.2.2) → q = q' := by
  intro q hq q' hq' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨a, b⟩ := g q hq
  obtain ⟨c, d⟩ := g q' hq'
  exact Prod.ext (Prod.ext (a.1.trans c.1.symm) h1) (Prod.ext (b.1.trans d.1.symm) h2)

theorem name_eq {V : Finset W} {x : Fin 3 × W} (g : GoodN V x) (v : W) : x = (0, v) ↔ v = x.2 := by
  obtain ⟨a, b⟩ := x
  have : a = 0 := g.1
  subst this
  simp [eq_comm]

theorem down_pos {V : Finset W} {o : Groups.Op (abModel W) ι} (g : ∀ q ∈ o.2, GoodN V q.1 ∧ GoodN V q.2) (i : ι)
    (v : W) : (down o).Pos (i, v) ↔ o.Pos (i, (0, v)) := by
  unfold Op.Pos Groups.Op.Pos down
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨q0, hq0, rfl⟩ := mem_image.1 hq
    refine ⟨q0, hq0, h.imp (fun h => ?_) fun h => ?_⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj h
      exact Prod.ext a ((name_eq (g q0 hq0).1 v).2 b).symm
    · obtain ⟨a, b⟩ := Prod.mk.inj h
      exact Prod.ext a ((name_eq (g q0 hq0).2 v).2 b).symm
  · rintro ⟨q0, hq0, h⟩
    refine ⟨_, mem_image_of_mem _ hq0, h.imp (fun h => ?_) fun h => ?_⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj h
      have b' := congrArg Prod.snd b
      exact Prod.ext a b'
    · obtain ⟨a, b⟩ := Prod.mk.inj h
      have b' := congrArg Prod.snd b
      exact Prod.ext a b'

theorem down_neg {V : Finset W} {o : Groups.Op (abModel W) ι} (g : ∀ q ∈ o.2, GoodN V q.1 ∧ GoodN V q.2) (i : ι)
    (v : W) : (down o).Neg (i, v) ↔ o.Neg (i, (0, v)) := by
  unfold Op.Neg Groups.Op.Neg down
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨q0, hq0, rfl⟩ := mem_image.1 hq
    refine ⟨q0, hq0, h.imp (fun h => ?_) fun h => ?_⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj h
      exact Prod.ext a ((name_eq (g q0 hq0).2 v).2 b).symm
    · obtain ⟨a, b⟩ := Prod.mk.inj h
      exact Prod.ext a ((name_eq (g q0 hq0).1 v).2 b).symm
  · rintro ⟨q0, hq0, h⟩
    refine ⟨_, mem_image_of_mem _ hq0, h.imp (fun h => ?_) fun h => ?_⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj h
      have b' := congrArg Prod.snd b
      exact Prod.ext a b'
    · obtain ⟨a, b⟩ := Prod.mk.inj h
      have b' := congrArg Prod.snd b
      exact Prod.ext a b'

theorem down_ent {V : Finset W} {o : Groups.Op (abModel W) ι} (g : ∀ q ∈ o.2, GoodN V q.1 ∧ GoodN V q.2) (i : ι)
    (v : W) : (down o).ent (i, v) = o.ent (i, (0, v)) := by
  unfold Op.ent Groups.Op.ent down
  dsimp only
  rw [sum_image (down_inj_pairs g)]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  have a : ((0 : Fin 3), v) = q.1 ↔ v = q.1.2 := by rw [eq_comm]; exact name_eq (g q hq).1 v
  have b : ((0 : Fin 3), v) = q.2 ↔ v = q.2.2 := by rw [eq_comm]; exact name_eq (g q hq).2 v
  congr 1
  · exact if_congr a.symm rfl rfl
  · exact if_congr b.symm rfl rfl

/-- The list on the points, from a list on the names with all its properties. -/
theorem transfer {V : Finset W} {sg : ι × W → ℤ} {Φ : Finset (ι × W)} {k C m r c : ℝ}
    {l : Finset (Groups.Op (abModel W) ι)} (good : ∀ o ∈ l, ∀ q ∈ o.2, GoodN V q.1 ∧ GoodN V q.2)
    (ok : ∀ o ∈ l, o.Ok k) (gen : ∀ D, Groups.Defect (sg3 sg) D → Groups.OpGen l D)
    (sign : ∀ o ∈ l, ∀ p, (o.Pos p → sg3 sg p ≠ -1 ∧ p ∉ ph3 Φ) ∧ (o.Neg p → sg3 sg p ≠ 1 ∧ p ∉ ph3 Φ))
    (mult : ∀ p, ((l.filter fun o => o.Pos p ∨ o.Neg p).card : ℝ) ≤ C)
    (part : ∀ p j, (l.filter fun o => o.Pos p ∧ o.Rows p.1 j).card ≤ 1)
    (row : ∀ i, ((univ.filter fun v => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ r)
    (col : ∀ v, ((univ.filter fun i => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ c)
    {k' : ℝ} (kk : k ≤ k') (rm : r ≤ m) (cm : c ≤ m) :
    ∃ l' : Finset (Op W ι), OpList V sg Φ k' C m l' ∧
      ∀ D, Defect₀ sg D → ∃ S ⊆ l', (∀ p, (S.filter fun o => o.Pos p).card ≤ 1 ∧ (S.filter fun o => o.Neg p).card ≤ 1) ∧
        ∀ p, ∑ o ∈ S, o.ent p = D p := by
  have gp : ∀ o ∈ l, ∀ i v, (down o).Pos (i, v) ↔ o.Pos (i, (0, v)) := fun o ho => down_pos (good o ho)
  have gn : ∀ o ∈ l, ∀ i v, (down o).Neg (i, v) ↔ o.Neg (i, (0, v)) := fun o ho => down_neg (good o ho)
  have filt : ∀ (S : Finset (Groups.Op (abModel W) ι)) (P : Op W ι → Prop) (Q : Groups.Op (abModel W) ι → Prop)
      [DecidablePred P] [DecidablePred Q], (∀ o ∈ S, P (down o) → Q o) →
      ((S.image down).filter P).card ≤ (S.filter Q).card := by
    intro S P Q _ _ h
    rw [filter_image]
    exact card_image_le.trans (card_le_card fun o ho =>
      mem_filter.2 ⟨(mem_filter.1 ho).1, h o (mem_filter.1 ho).1 (mem_filter.1 ho).2⟩)
  refine ⟨l.image down, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun D hD => ?_⟩
  · intro o0 ho0
    obtain ⟨o, ho, rfl⟩ := mem_image.1 ho0
    have h := ok o ho
    have g := good o ho
    refine ⟨h.ne, fun q hq => ?_, fun q hq => ?_, fun q hq q' hq' ne => ?_, ?_, ?_⟩
    · obtain ⟨q0, m0, rfl⟩ := mem_image.1 hq
      exact ⟨(g q0 m0).1.2, (g q0 m0).2.2⟩
    · obtain ⟨q0, m0, rfl⟩ := mem_image.1 hq
      intro e
      exact h.diff q0 m0 (Prod.ext ((g q0 m0).1.1.trans (g q0 m0).2.1.symm) e)
    · obtain ⟨q0, m0, rfl⟩ := mem_image.1 hq
      obtain ⟨q1, m1, rfl⟩ := mem_image.1 hq'
      have d := h.diff' q0 m0 q1 m1 fun e => ne (by rw [e])
      refine ⟨fun e => d.1 ?_, fun e => d.2.1 ?_, fun e => d.2.2 ?_⟩
      · exact Prod.ext ((g q0 m0).1.1.trans (g q1 m1).1.1.symm) e
      · exact Prod.ext ((g q0 m0).1.1.trans (g q1 m1).2.1.symm) e
      · exact Prod.ext ((g q0 m0).2.1.trans (g q1 m1).2.1.symm) e
    · show ∑ q ∈ o.2.image (fun q => (q.1.2, q.2.2)), (q.1 - q.2) = 0
      rw [sum_image (down_inj_pairs g)]
      exact h.label
    · exact le_trans (Nat.cast_le.2 card_image_le) (h.size.trans kk)
  · intro o0 ho0 p
    obtain ⟨o, ho, rfl⟩ := mem_image.1 ho0
    obtain ⟨i, v⟩ := p
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨a, b⟩ := (sign o ho (i, (0, v))).1 ((gp o ho i v).1 h)
      refine ⟨by simpa [sg3] using a, fun z => b (mem_ph3.2 ⟨rfl, z⟩)⟩
    · obtain ⟨a, b⟩ := (sign o ho (i, (0, v))).2 ((gn o ho i v).1 h)
      refine ⟨by simpa [sg3] using a, fun z => b (mem_ph3.2 ⟨rfl, z⟩)⟩
  · rintro ⟨i, v⟩
    refine le_trans (Nat.cast_le.2 (filt l _ (fun o => o.Pos (i, (0, v)) ∨ o.Neg (i, (0, v))) fun o ho h =>
      h.imp (gp o ho i v).1 (gn o ho i v).1)) (mult _)
  · rintro ⟨i, v⟩ j
    exact (filt l _ (fun o => o.Pos (i, (0, v)) ∧ o.Rows i j) fun o ho h => ⟨(gp o ho i v).1 h.1, h.2⟩).trans
      (part (i, (0, v)) j)
  · intro i
    refine le_trans (Nat.cast_le.2 ?_) ((row i).trans rm)
    refine card_le_card_of_injOn (fun v => ((0 : Fin 3), v)) (fun v hv => ?_) fun _ _ _ _ e => (Prod.mk.inj e).2
    obtain ⟨o0, ho0, h⟩ := (mem_filter.1 (mem_coe.1 hv)).2
    obtain ⟨o, ho, rfl⟩ := mem_image.1 ho0
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, o, ho, h.imp (gp o ho i v).1 (gn o ho i v).1⟩)
  · intro v
    refine le_trans (Nat.cast_le.2 (card_le_card fun i hi => ?_)) ((col (0, v)).trans cm)
    obtain ⟨o0, ho0, h⟩ := (mem_filter.1 hi).2
    obtain ⟨o, ho, rfl⟩ := mem_image.1 ho0
    exact mem_filter.2 ⟨mem_univ _, o, ho, h.imp (gp o ho i v).1 (gn o ho i v).1⟩
  · set D3 : ι × (Fin 3 × W) → ℤ := sg3 D with hD3
    have dz : ∀ i (k : Fin 3) v, k ≠ 0 → D3 (i, (k, v)) = 0 := fun i k v h => by simp [hD3, sg3, h]
    have d0 : ∀ i v, D3 (i, (0, v)) = D (i, v) := fun i v => by simp [hD3, sg3]
    have def3 : Groups.Defect (M := abModel W) (sg3 sg) D3 := by
      refine ⟨fun p => ?_, fun i x => dz i 2 x (by decide), fun v => ?_, fun i k => ?_, fun i => ?_⟩
      · obtain ⟨i, k, v⟩ := p
        by_cases h : k = 0
        · subst h
          rw [d0]
          have := hD.carried (i, v)
          simpa [sg3] using this
        · exact Or.inl (dz i k v h)
      · obtain ⟨k, v⟩ := v
        by_cases h : k = 0
        · subst h; simp only [d0]; exact hD.col v
        · exact sum_eq_zero fun i _ => dz i k v h
      · by_cases h : k = 0
        · subst h; simp only [d0]; exact hD.row i
        · exact sum_eq_zero fun v _ => dz i k v h
      · show ∑ v : Fin 3 × W, D3 (i, v) • v.2 = 0
        rw [Fintype.sum_prod_type, sum_eq_single (0 : Fin 3)]
        · simp only [d0]; exact hD.label i
        · exact fun k _ h => sum_eq_zero fun v _ => by rw [dz i k v h, zero_smul]
        · exact fun h => absurd (mem_univ _) h
    obtain ⟨S, Sl, clean, sm⟩ := gen D3 def3
    refine ⟨S.image down, image_subset_image Sl, ?_, ?_⟩
    · rintro ⟨i, v⟩
      exact ⟨(filt S _ (fun o => o.Pos (i, (0, v))) fun o ho h => (gp o (Sl ho) i v).1 h).trans (clean _).1,
        (filt S _ (fun o => o.Neg (i, (0, v))) fun o ho h => (gn o (Sl ho) i v).1 h).trans (clean _).2⟩
    · rintro ⟨i, v⟩
      have inj : Set.InjOn (down (W := W) (ι := ι)) S := by
        intro o ho o' ho' e
        have g := good o (Sl ho)
        have g' := good o' (Sl ho')
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have half : ∀ a b : Groups.Op (abModel W) ι, (∀ q ∈ a.2, GoodN V q.1 ∧ GoodN V q.2) →
            (∀ q ∈ b.2, GoodN V q.1 ∧ GoodN V q.2) → (down a).2 = (down b).2 → a.2 ⊆ b.2 := by
          intro a b ga gb h q hq
          have : (q.1.2, q.2.2) ∈ (down b).2 := h ▸ mem_image_of_mem _ hq
          obtain ⟨q', hq', e⟩ := mem_image.1 this
          obtain ⟨x, y⟩ := Prod.mk.inj e
          have : q' = q := Prod.ext (Prod.ext ((gb q' hq').1.1.trans (ga q hq).1.1.symm) x)
            (Prod.ext ((gb q' hq').2.1.trans (ga q hq).2.1.symm) y)
          exact this ▸ hq'
        exact Prod.ext e1 ((half o o' g g' e2).antisymm (half o' o g' g e2.symm))
      rw [sum_image inj]
      rw [sum_congr rfl fun o ho => down_ent (good o (Sl ho)) i v, sm, d0]

end Resolutions.Lab
