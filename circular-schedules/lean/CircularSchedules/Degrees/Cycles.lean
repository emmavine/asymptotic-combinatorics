module

public import CircularSchedules.Kernel.Numbers

/-!
# Number of cycles of the union of a matching with a uniform matching

`∑_B u ^ (number of components of M ∪ B) = ∏_{i < n} (u + 2 i)`, `B` running over the perfect matchings on `2n` points.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CircularSchedules.Degrees
open Finset Equiv SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A fixed-point-free involution. -/
def IsPM (σ : Perm V) : Prop := (∀ v, σ v ≠ v) ∧ ∀ v, σ (σ v) = v

/-- The perfect matchings on `V`. -/
def PM (V : Type) [Fintype V] [DecidableEq V] : Finset (Perm V) := univ.filter IsPM

lemma mem_PM {σ : Perm V} : σ ∈ PM V ↔ IsPM σ := by simp [PM]

/-- The union of two matchings. -/
def uni (M B : Perm V) : SimpleGraph V := SimpleGraph.fromRel fun u v => M u = v ∨ B u = v

lemma uni_adj {M B : Perm V} (hM : IsPM M) (hB : IsPM B) {u v : V} : (uni M B).Adj u v ↔ M u = v ∨ B u = v := by
  rw [uni, fromRel_adj]
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact h
    · exact .inl (by rw [← h, hM.2])
    · exact .inr (by rw [← h, hB.2])
  · rintro (h | h)
    · exact ⟨fun q => hM.1 u (h.trans q.symm), .inl (.inl h)⟩
    · exact ⟨fun q => hB.1 u (h.trans q.symm), .inl (.inr h)⟩

/-- Number of cycles. -/
def cc (M B : Perm V) : ℕ := Fintype.card (uni M B).ConnectedComponent

/-! ## Removing one edge of `B` -/

section Step

variable {M B : Perm V} {v w : V}

/-- The matching `M` after the removal of `v`, `w`: their partners are joined. -/
def red (M : Perm V) (v w x : V) : V := if M x = v then M w else if M x = w then M v else M x

lemma red_mem (hM : IsPM M) (hvw : v ≠ w) {x : V} (hx : x ≠ v ∧ x ≠ w) : red M v w x ≠ v ∧ red M v w x ≠ w := by
  have inj := M.injective
  unfold red
  split_ifs with h1 h2
  · have hxv : x = M v := by rw [← h1, hM.2]
    refine ⟨fun h => hx.2 ?_, hM.1 w⟩
    rw [hxv, ← h, hM.2]
  · have hxw : x = M w := by rw [← h2, hM.2]
    refine ⟨hM.1 v, fun h => hx.1 ?_⟩
    rw [hxw, ← h, hM.2]
  · exact ⟨h1, h2⟩

lemma red_invol (hM : IsPM M) (hvw : v ≠ w) {x : V} (hx : x ≠ v ∧ x ≠ w) : red M v w (red M v w x) = x := by
  by_cases h1 : M x = v
  · have e : red M v w x = M w := if_pos h1
    have xv : M v = x := by rw [← h1, hM.2]
    rw [e, red, if_neg (by rw [hM.2]; exact hvw.symm), if_pos (hM.2 w), xv]
  by_cases h2 : M x = w
  · have e : red M v w x = M v := by rw [red, if_neg h1, if_pos h2]
    have xw : M w = x := by rw [← h2, hM.2]
    rw [e, red, if_pos (hM.2 v), xw]
  · have e : red M v w x = M x := by rw [red, if_neg h1, if_neg h2]
    rw [e, red, hM.2, if_neg hx.1, if_neg hx.2]

lemma red_ne (hM : IsPM M) (hvw : v ≠ w) {x : V} (_hx : x ≠ v ∧ x ≠ w) : red M v w x ≠ x := by
  unfold red
  split_ifs with h1 h2
  · intro q
    apply hvw
    rw [← h1, ← q, hM.2]
  · intro q
    apply hvw
    rw [← h2, ← q, hM.2]
  · exact hM.1 x

/-- `M'` on the remaining points. -/
def Mr (hM : IsPM M) (hvw : v ≠ w) : Perm {x // x ≠ v ∧ x ≠ w} :=
  Function.Involutive.toPerm (fun x => ⟨red M v w x.1, red_mem hM hvw x.2⟩) fun x => Subtype.ext (red_invol hM hvw x.2)

lemma Mr_val (hM : IsPM M) (hvw : v ≠ w) (x : {x // x ≠ v ∧ x ≠ w}) : (Mr hM hvw x).1 = red M v w x.1 := rfl

lemma Mr_PM (hM : IsPM M) (hvw : v ≠ w) : IsPM (Mr hM hvw) :=
  ⟨fun x h => red_ne hM hvw x.2 (congrArg Subtype.val h), fun x => Subtype.ext (red_invol hM hvw x.2)⟩

/-- A matching with the edge `v w` preserves the remaining points. -/
lemma keep (hB : IsPM B) (h : B v = w) (x : V) : (x ≠ v ∧ x ≠ w) ↔ (B x ≠ v ∧ B x ≠ w) := by
  have hw : B w = v := by rw [← h, hB.2]
  have e1 : B x = v ↔ x = w := ⟨fun q => by rw [← hB.2 x, q, h], fun q => by rw [q, hw]⟩
  have e2 : B x = w ↔ x = v := ⟨fun q => by rw [← hB.2 x, q, hw], fun q => by rw [q, h]⟩
  rw [Ne, Ne, Ne, Ne, e1, e2, and_comm]

/-- The restriction of `B`. -/
def Br (hB : IsPM B) (h : B v = w) : Perm {x // x ≠ v ∧ x ≠ w} := B.subtypePerm fun x => (keep hB h x).symm

lemma Br_val (hB : IsPM B) (h : B v = w) (x : {x // x ≠ v ∧ x ≠ w}) : (Br hB h x).1 = B x.1 := rfl

lemma Br_PM (hB : IsPM B) (h : B v = w) : IsPM (Br hB h) :=
  ⟨fun x q => hB.1 x.1 (congrArg Subtype.val q), fun x => Subtype.ext (hB.2 x.1)⟩

lemma cc_step (hM : IsPM M) (hB : IsPM B) (h : B v = w) (hvw : v ≠ w) :
    cc M B = cc (Mr hM hvw) (Br hB h) + (if M v = w then 1 else 0) := by
  set G := uni M B with hG
  set G' := uni (Mr hM hvw) (Br hB h) with hG'
  have adj : ∀ a b, G.Adj a b ↔ M a = b ∨ B a = b := fun a b => uni_adj hM hB
  have adj' : ∀ a b, G'.Adj a b ↔ Mr hM hvw a = b ∨ Br hB h a = b := fun a b => uni_adj (Mr_PM hM hvw) (Br_PM hB h)
  have hw : B w = v := by rw [← h, hB.2]
  have up : ∀ a b, G'.Reachable a b → G.Reachable a.1 b.1 := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact .refl _
    | @cons a c b hac _ ih =>
      refine Reachable.trans ?_ ih
      rcases (adj' _ _).1 hac with q | q
      · have q' : red M v w a.1 = c.1 := by rw [← Mr_val hM hvw, q]
        unfold red at q'
        split_ifs at q' with h1 h2
        · have s1 : G.Adj a.1 v := (adj _ _).2 (.inl h1)
          have s2 : G.Adj v w := (adj _ _).2 (.inr h)
          have s3 : G.Adj w c.1 := (adj _ _).2 (.inl q')
          exact s1.reachable.trans (s2.reachable.trans s3.reachable)
        · have s1 : G.Adj a.1 w := (adj _ _).2 (.inl h2)
          have s2 : G.Adj w v := (adj _ _).2 (.inr hw)
          have s3 : G.Adj v c.1 := (adj _ _).2 (.inl q')
          exact s1.reachable.trans (s2.reachable.trans s3.reachable)
        · exact ((adj _ _).2 (.inl q')).reachable
      · exact ((adj _ _).2 (.inr (congrArg Subtype.val q))).reachable
  have down : ∀ a b : {x // x ≠ v ∧ x ≠ w}, G.Reachable a.1 b.1 → G'.Reachable a b := by
    intro a0 b0 hab
    obtain ⟨r0, hr0⟩ : ∃ r0 : {x // x ≠ v ∧ x ≠ w}, M v ≠ w → r0.1 = M v := by
      by_cases hm : M v = w
      · exact ⟨a0, fun q => absurd hm q⟩
      · exact ⟨⟨M v, hM.1 v, hm⟩, fun _ => rfl⟩
    set r : V → {x // x ≠ v ∧ x ≠ w} := fun z => if hz : z ≠ v ∧ z ≠ w then ⟨z, hz⟩ else r0 with hr
    have rin : ∀ z : {x // x ≠ v ∧ x ≠ w}, r z.1 = z := fun z => dif_pos z.2
    have rv : r v = r0 := dif_neg fun q => q.1 rfl
    have rw' : r w = r0 := dif_neg fun q => q.2 rfl
    -- edges from `v`, `w`
    have special : ∀ s t, (s = v ∧ t = w ∨ s = w ∧ t = v) → ∀ c, G.Adj s c → G'.Reachable (r s) (r c) := by
      intro s t hst c hsc
      have rs : r s = r0 := by rcases hst with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [rv, rw']
      rw [rs]
      rcases (adj _ _).1 hsc with q | q
      · by_cases hm : M v = w
        · have : r c = r0 := by
            rcases hst with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · rw [show r c = r w from congrArg r (q.symm.trans hm), rw']
            · rw [show r c = r v from congrArg r (by rw [← q, ← hm, hM.2]), rv]
          rw [this]
        · have hr0' := hr0 hm
          rcases hst with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · have : r c = r0 := by
              have hc : c ≠ s ∧ c ≠ w := by rw [← q]; exact ⟨hM.1 s, hm⟩
              rw [show c = (⟨c, hc⟩ : {x // x ≠ s ∧ x ≠ w}).1 from rfl, rin]
              exact Subtype.ext (by rw [hr0']; exact q.symm)
            rw [this]
          · have hc : c ≠ v ∧ c ≠ s := by
              rw [← q]
              exact ⟨fun e => hm (by rw [← e, hM.2]), hM.1 s⟩
            rw [show c = (⟨c, hc⟩ : {x // x ≠ v ∧ x ≠ s}).1 from rfl, rin]
            refine ((adj' _ _).2 (.inl (Subtype.ext ?_))).reachable
            rw [Mr_val, hr0']
            unfold red
            rw [if_pos (hM.2 v)]
            exact q
      · have : r c = r0 := by
          rcases hst with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · rw [show r c = r w from congrArg r (q.symm.trans h), rw']
          · rw [show r c = r v from congrArg r (q.symm.trans hw), rv]
        rw [this]
    have edge : ∀ a c, G.Adj a c → G'.Reachable (r a) (r c) := by
      intro a c hac
      by_cases ha : a ≠ v ∧ a ≠ w
      · by_cases hc : c ≠ v ∧ c ≠ w
        · have e1 := rin ⟨a, ha⟩
          have e2 := rin ⟨c, hc⟩
          simp only at e1 e2
          rw [e1, e2]
          refine ((adj' _ _).2 ?_).reachable
          rcases (adj _ _).1 hac with q | q
          · refine .inl (Subtype.ext ?_)
            rw [Mr_val]
            unfold red
            rw [if_neg (by simp only; rw [q]; exact hc.1), if_neg (by simp only; rw [q]; exact hc.2)]
            exact q
          · exact .inr (Subtype.ext q)
        · have hc' : c = v ∧ v = v ∨ c = w := by
            rcases not_and_or.1 hc with q | q
            exacts [.inl ⟨not_not.1 q, rfl⟩, .inr (not_not.1 q)]
          rcases hc' with ⟨rfl, -⟩ | rfl
          · exact (special c w (.inl ⟨rfl, rfl⟩) a hac.symm).symm
          · exact (special c v (.inr ⟨rfl, rfl⟩) a hac.symm).symm
      · rcases not_and_or.1 ha with q | q
        · rw [not_not.1 q] at hac ⊢
          exact special v w (.inl ⟨rfl, rfl⟩) c hac
        · rw [not_not.1 q] at hac ⊢
          exact special w v (.inr ⟨rfl, rfl⟩) c hac
    have walk : ∀ a c, G.Reachable a c → G'.Reachable (r a) (r c) := by
      intro a c ⟨p⟩
      induction p with
      | nil => exact .refl _
      | cons hac _ ih => exact (edge _ _ hac).trans ih
    have := walk _ _ hab
    rwa [rin, rin] at this
  set f : G'.ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.lift (fun a => G.connectedComponentMk a.1) fun a b p _ => ConnectedComponent.sound (up a b ⟨p⟩)
    with hf
  have finj : Function.Injective f := by
    intro c d e
    induction c using ConnectedComponent.ind with
    | _ a =>
      induction d using ConnectedComponent.ind with
      | _ b => exact ConnectedComponent.sound (down a b (ConnectedComponent.exact e))
  have surjV : ∀ z, z ≠ v ∧ z ≠ w → G.connectedComponentMk z ∈ Set.range f := fun z hz =>
    ⟨G'.connectedComponentMk ⟨z, hz⟩, rfl⟩
  unfold cc
  rw [← hG, ← hG']
  by_cases hm : M v = w
  · rw [if_pos hm]
    have mw : M w = v := by rw [← hm, hM.2]
    have closed : ∀ a c, G.Reachable a c → (a = v ∨ a = w) → (c = v ∨ c = w) := by
      intro a c ⟨p⟩
      induction p with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        refine ih ?_
        rcases (adj _ _).1 hab with q | q <;> rcases ha with rfl | rfl <;> rw [← q]
        exacts [.inr hm, .inl mw, .inr h, .inl hw]
    set g : G'.ConnectedComponent ⊕ Unit → G.ConnectedComponent := Sum.elim f fun _ => G.connectedComponentMk v with hg
    have new : ∀ d, f d ≠ G.connectedComponentMk v := by
      intro d
      induction d using ConnectedComponent.ind with
      | _ a =>
        intro e
        have := closed _ _ (ConnectedComponent.exact e).symm (.inl rfl)
        exact this.elim a.2.1 a.2.2
    have bij : Function.Bijective g := by
      refine ⟨finj.sumElim (fun _ _ _ => rfl) fun d _ => new d, fun c => ?_⟩
      induction c using ConnectedComponent.ind with
      | _ z =>
        by_cases hz : z ≠ v ∧ z ≠ w
        · obtain ⟨d, hd⟩ := surjV z hz
          exact ⟨.inl d, hd⟩
        · refine ⟨.inr (), ConnectedComponent.sound ?_⟩
          rcases not_and_or.1 hz with q | q
          · rw [not_not.1 q]
          · rw [not_not.1 q]; exact ((adj _ _).2 (.inr h)).reachable
    rw [← Fintype.card_of_bijective bij, Fintype.card_sum, Fintype.card_unit]
  · rw [if_neg hm, add_zero]
    have bij : Function.Bijective f := by
      refine ⟨finj, fun c => ?_⟩
      induction c using ConnectedComponent.ind with
      | _ z =>
        by_cases hz : z ≠ v ∧ z ≠ w
        · exact surjV z hz
        · have key : G.connectedComponentMk v ∈ Set.range f := by
            have : G.connectedComponentMk v = G.connectedComponentMk (M v) :=
              ConnectedComponent.sound ((adj _ _).2 (.inl rfl)).reachable
            rw [this]; exact surjV _ ⟨hM.1 v, hm⟩
          rcases not_and_or.1 hz with q | q
          · rw [not_not.1 q]; exact key
          · rw [not_not.1 q, show G.connectedComponentMk w = G.connectedComponentMk v from
              ConnectedComponent.sound ((adj _ _).2 (.inr hw)).reachable]
            exact key
    exact (Fintype.card_of_bijective bij).symm

end Step

/-! ## The formula -/

/-- Matchings with the edge `v w` are the matchings on the remaining points. -/
lemma sum_fiber {v w : V} (hvw : v ≠ w) (F : Perm {x // x ≠ v ∧ x ≠ w} → ℝ) (G : Perm V → ℝ)
    (h : ∀ B (hB : IsPM B) (e : B v = w), G B = F (Br hB e)) :
    ∑ B ∈ (PM V).filter (fun B => B v = w), G B = ∑ C ∈ PM {x // x ≠ v ∧ x ≠ w}, F C := by
  have mem : ∀ B ∈ (PM V).filter (fun B => B v = w), IsPM B ∧ B v = w := fun B hB => by
    rw [mem_filter, mem_PM] at hB; exact hB
  refine sum_bij (fun B hB => Br (mem B hB).1 (mem B hB).2) (fun B hB => mem_PM.2 (Br_PM _ _)) ?_ ?_
    fun B hB => h B _ _
  · intro B hB B' hB' e
    ext x
    have b := mem B hB
    have b' := mem B' hB'
    by_cases hx : x ≠ v ∧ x ≠ w
    · exact congrArg Subtype.val (Equiv.congr_fun e ⟨x, hx⟩)
    · rcases not_and_or.1 hx with q | q
      · rw [not_not.1 q, b.2, b'.2]
      · rw [not_not.1 q]
        conv_lhs => rw [← b.2, b.1.2]
        conv_rhs => rw [← b'.2, b'.1.2]
  · intro C hC
    have hC := mem_PM.1 hC
    set B : Perm V := swap v w * Perm.ofSubtype C with hBd
    have out : ∀ z : V, ¬ (z ≠ v ∧ z ≠ w) → Perm.ofSubtype C z = z := fun z hz =>
      Perm.ofSubtype_apply_of_not_mem C hz
    have inn : ∀ z (hz : z ≠ v ∧ z ≠ w), B z = (C ⟨z, hz⟩).1 := fun z hz => by
      rw [hBd, Perm.mul_apply, Perm.ofSubtype_apply_of_mem C hz]
      exact swap_apply_of_ne_of_ne (C ⟨z, hz⟩).2.1 (C ⟨z, hz⟩).2.2
    have Bv : B v = w := by rw [hBd, Perm.mul_apply, out v (by simp), swap_apply_left]
    have Bw : B w = v := by rw [hBd, Perm.mul_apply, out w (by simp), swap_apply_right]
    have pm : IsPM B := by
      refine ⟨fun z => ?_, fun z => ?_⟩
      · by_cases hz : z ≠ v ∧ z ≠ w
        · rw [inn z hz]; exact fun q => hC.1 ⟨z, hz⟩ (Subtype.ext q)
        · rcases not_and_or.1 hz with q | q
          · rw [not_not.1 q, Bv]; exact hvw.symm
          · rw [not_not.1 q, Bw]; exact hvw
      · by_cases hz : z ≠ v ∧ z ≠ w
        · rw [inn z hz, inn _ (C ⟨z, hz⟩).2]
          exact congrArg Subtype.val (hC.2 ⟨z, hz⟩)
        · rcases not_and_or.1 hz with q | q
          · rw [not_not.1 q, Bv, Bw]
          · rw [not_not.1 q, Bw, Bv]
    refine ⟨B, mem_filter.2 ⟨mem_PM.2 pm, Bv⟩, ?_⟩
    ext x
    exact inn x.1 x.2

/-- **Cycle index of a uniform matching.** -/
theorem sum_pow_cc (u : ℝ) : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 2 * n →
    ∀ M : Perm V, IsPM M → ∑ B ∈ PM V, u ^ cc M B = ∏ i ∈ range n, (u + 2 * i) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hV M _
    have : IsEmpty V := Fintype.card_eq_zero_iff.1 (by simpa using hV)
    have h1 : PM V = {1} := by
      ext σ
      rw [mem_PM, mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨isEmptyElim, isEmptyElim⟩⟩
    have h2 : cc M (1 : Perm V) = 0 := by
      have : IsEmpty (uni M 1).ConnectedComponent := ⟨fun c => by
        induction c using ConnectedComponent.ind with
        | _ z => exact isEmptyElim z⟩
      exact Fintype.card_eq_zero
    rw [h1, sum_singleton, h2, pow_zero, prod_range_zero]
  | succ n ih =>
    intro V _ _ hV M hM
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have maps : ∀ B ∈ PM V, B v ∈ univ.erase v := fun B hB =>
      mem_erase.2 ⟨(mem_PM.1 hB).1 v, mem_univ _⟩
    rw [← sum_fiberwise_of_maps_to maps]
    have each : ∀ w ∈ univ.erase v, ∑ B ∈ (PM V).filter (fun B => B v = w), u ^ cc M B =
        (if M v = w then u else 1) * ∏ i ∈ range n, (u + 2 * i) := by
      intro w hw
      have hvw : v ≠ w := (mem_erase.1 hw).1.symm
      have card' : Fintype.card {x // x ≠ v ∧ x ≠ w} = 2 * n := by
        have e : (univ.filter fun x => x ≠ v ∧ x ≠ w) = (univ.erase v).erase w := by
          ext x; simp [mem_erase, and_comm]
        rw [Fintype.card_subtype, e, card_erase_of_mem (mem_erase.2 ⟨hvw.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ _), card_univ, hV]
        omega
      rw [sum_fiber hvw (fun C => (if M v = w then u else 1) * u ^ cc (Mr hM hvw) C) (fun B => u ^ cc M B)
        fun B hB e => by
          rw [cc_step hM hB e hvw, pow_add]
          split_ifs <;> ring]
      rw [← mul_sum, ih _ card' _ (Mr_PM hM hvw)]
    rw [sum_congr rfl each, ← sum_mul, prod_range_succ, mul_comm (∏ i ∈ range n, _)]
    congr 1
    have hMv : M v ∈ univ.erase v := mem_erase.2 ⟨hM.1 v, mem_univ _⟩
    rw [← add_sum_erase _ _ hMv, if_pos rfl, sum_congr rfl fun w hw => if_neg (mem_erase.1 hw).1.symm,
      sum_const, card_erase_of_mem hMv, card_erase_of_mem (mem_univ _), card_univ, hV, nsmul_eq_mul, mul_one]
    congr 1
    rw [show 2 * (n + 1) - 1 - 1 = 2 * n by omega]
    push_cast; ring

end
end CircularSchedules.Degrees
