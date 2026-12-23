module

public import RuskeySavage.Landmarks.GlobalStates
public import RuskeySavage.Circuits.Replacements

@[expose] public section

/-!
# The landmark theorem: the replacement lemma for actions given by data `d`

An action is `(d, support, restriction of the state to the support)`. The old state is recovered as
`z * (tl (circ d))⁻¹`, so the map "action ↦ data" is injective for a fixed new state `z`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}

structure Defects (F : Frame ι κ n k) (D : Type) where
  valid : Equiv.Perm ι → D → Prop
  supp : Equiv.Perm ι → D → Finset ι
  circ : D → List κ
  coef : D → ℝ
  idx : D → ι
  coef0 : ∀ d, 0 ≤ coef d
  nodup : ∀ w d, valid w d → ((circ d).map F.lvl).Nodup
  live : ∀ w d, valid w d → ∀ c ∈ circ d, F.K w c ≠ 0 ∧ F.rows c ⊆ F.U c ∧ F.U c ⊆ supp w d
  idx_mem : ∀ w d, valid w d → idx d ∈ supp w d
  loc : ∀ w ∈ F.Om, ∀ w' ∈ F.Om, ∀ d, valid w d → (∀ x ∈ supp w d, w x = w' x) →
    valid w' d ∧ supp w' d = supp w d

def rst (S : Finset ι) (w : ι → ι) : ι → ι := fun x => if x ∈ S then w x else x

theorem solve {F : Frame ι κ n k} {D : Type} [Fintype D] [DecidableEq D] (E : Defects F D)
    (hne : F.Om.Nonempty) (s : ℕ) (G : ℝ) (G0 : 0 ≤ G)
    (hs : ∀ w ∈ F.Om, ∀ d, E.valid w d → (E.supp w d).card ≤ s)
    (kernel : ∀ w ∈ F.Om, ¬ (∀ x, ∃ m, F.ex ((w : ι → ι)^[m] x)) → ∃ (x : ι) (q : D → ℝ),
      (∀ d, 0 ≤ q d) ∧ ∑ d, q d = 1 ∧
      ∀ d, q d ≠ 0 → E.valid w d ∧ E.idx d = x ∧ q d ≤ E.coef d * wt F w (E.circ d))
    (hG : ∀ v, ∀ z ∈ F.Om, ∀ Df : Finset D,
      (∀ d ∈ Df, ∃ h ∈ F.Om, E.valid h d ∧ v ∈ E.supp h d ∧ h * tl F (E.circ d) = z) →
      ∑ d ∈ Df, E.coef d * wt F z ((E.circ d).map F.rev) ≤ G)
    (small : 4 * (s : ℝ) * G < 1) : ∃ w ∈ F.Om, ∀ x, ∃ m, F.ex ((w : ι → ι)^[m] x) := by
  classical
  let good : (ι → ι) → Prop := fun w => ∀ x, ∃ m, F.ex (w^[m] x)
  let Om : Finset (ι → ι) := F.Om.image fun w => (w : ι → ι)
  have memOm : ∀ f, f ∈ Om ↔ ∃ w ∈ F.Om, (w : ι → ι) = f := by intro f; simp [Om]
  let tri (w : Equiv.Perm ι) (d : D) : D × Finset ι × (ι → ι) := (d, E.supp w d, rst (E.supp w d) w)
  let Acts : Finset (D × Finset ι × (ι → ι)) :=
    ((F.Om ×ˢ univ).filter fun p => E.valid p.1 p.2).image fun p => tri p.1 p.2
  have rep : ∀ a : Acts, ∃ w ∈ F.Om, E.valid w a.1.1 ∧ a.1 = tri w a.1.1 := by
    rintro ⟨a, ha⟩
    obtain ⟨⟨w, d⟩, h, rfl⟩ := mem_image.1 ha
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    exact ⟨w, (mem_product.1 h1).1, h2, rfl⟩
  choose rw_ rwOm rwv rwe using rep
  let S : Sys ι ι Acts :=
    { Om := Om
      supp := fun a => a.1.2.1
      idx := fun a => E.idx a.1.1
      bef := fun a => a.1.2.2
      aft := fun a v => a.1.2.2 (tl F (E.circ a.1.1) v) }
  -- basic facts about an applicable action
  have facts : ∀ (a : Acts) (w : Equiv.Perm ι), w ∈ F.Om → app S a w →
      E.valid w a.1.1 ∧ a.1.2.1 = E.supp w a.1.1 ∧ wt F (rw_ a) (E.circ a.1.1) =
        wt F w (E.circ a.1.1) := by
    intro a w hw h
    have e1 : a.1.2.1 = E.supp (rw_ a) a.1.1 := congrArg (fun t => t.2.1) (rwe a)
    have e2 : a.1.2.2 = rst (E.supp (rw_ a) a.1.1) (rw_ a) := congrArg (fun t => t.2.2) (rwe a)
    have agree : ∀ x ∈ E.supp (rw_ a) a.1.1, rw_ a x = w x := by
      intro x hx
      have h1 : w x = a.1.2.2 x := h x (show x ∈ a.1.2.1 by rw [e1]; exact hx)
      rw [h1, e2, rst, if_pos hx]
    obtain ⟨v, se⟩ := E.loc _ (rwOm a) w hw _ (rwv a) agree
    refine ⟨v, by rw [e1, se], ?_⟩
    unfold wt
    congr 1
    refine List.map_congr_left fun c hc => F.K_loc _ (rwOm a) _ hw c fun x hx => agree x ?_
    exact (E.live _ _ (rwv a) c hc).2.2 hx
  have actfun : ∀ (a : Acts) (w : Equiv.Perm ι), w ∈ F.Om → app S a w →
      act S a w = ((w * tl F (E.circ a.1.1) : Equiv.Perm ι) : ι → ι) := by
    intro a w hw h
    obtain ⟨v, se, _⟩ := facts a w hw h
    funext x
    have sub : ∀ c ∈ E.circ a.1.1, F.rows c ⊆ a.1.2.1 := by
      intro c hc
      rw [se]
      exact (E.live _ _ v c hc).2.1.trans (E.live _ _ v c hc).2.2
    have fix : ∀ y, y ∉ a.1.2.1 → tl F (E.circ a.1.1) y = y := fun y hy =>
      tl_notmem F fun c hc hr => hy (sub c hc hr)
    change (if x ∈ a.1.2.1 then a.1.2.2 (tl F (E.circ a.1.1) x) else w x) =
      w (tl F (E.circ a.1.1) x)
    split_ifs with hx
    · refine (h _ ?_).symm
      change tl F (E.circ a.1.1) x ∈ a.1.2.1
      by_contra hc
      have := fix _ hc
      rw [(tl F (E.circ a.1.1)).injective this] at hc
      exact hc hx
    · rw [fix x hx]
  have stays : ∀ (a : Acts) (w : Equiv.Perm ι), w ∈ F.Om → app S a w →
      w * tl F (E.circ a.1.1) ∈ F.Om ∧ F.mu w * wt F w (E.circ a.1.1) =
        F.mu (w * tl F (E.circ a.1.1)) *
          wt F (w * tl F (E.circ a.1.1)) ((E.circ a.1.1).map F.rev) := by
    intro a w hw h
    obtain ⟨v, _, _⟩ := facts a w hw h
    exact word_balance F _ (E.nodup _ _ v) w hw fun c hc => (E.live _ _ v c hc).1
  let mu : (ι → ι) → ℝ := fun f => if h : ∃ w ∈ F.Om, (w : ι → ι) = f then F.mu h.choose else 0
  have mue : ∀ w ∈ F.Om, mu w = F.mu w := by
    intro w hw
    have h : ∃ w' ∈ F.Om, (w' : ι → ι) = w := ⟨w, hw, rfl⟩
    simp only [mu, dif_pos h]
    rw [DFunLike.coe_injective h.choose_spec.2]
  let p : Acts → ℝ := fun a => E.coef a.1.1 * wt F (rw_ a) (E.circ a.1.1)
  have p0 : ∀ a, 0 ≤ p a := fun a => mul_nonneg (E.coef0 _) (wt_nonneg F _ _)
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨w, hw⟩ := hne
    exact ⟨w, hw, fun x => (hι.false x).elim⟩
  -- the kernel
  choose kx kq kq0 kq1 kqs using kernel
  let kap : (ι → ι) → Acts → ℝ := fun f a =>
    if h : ∃ w ∈ F.Om, (w : ι → ι) = f ∧ ¬ good w then
      (if app S a f then kq h.choose h.choose_spec.1 h.choose_spec.2.2 a.1.1 else 0) else 0
  let ind : (ι → ι) → ι := fun f =>
    if h : ∃ w ∈ F.Om, (w : ι → ι) = f ∧ ¬ good w then
      kx h.choose h.choose_spec.1 h.choose_spec.2.2 else Classical.choice hι
  have pick : ∀ (w : Equiv.Perm ι) (hw : w ∈ F.Om) (hb : ¬ good w),
      (∀ a, kap w a = if app S a w then kq w hw hb a.1.1 else 0) ∧ ind w = kx w hw hb := by
    intro w hw hb
    have h : ∃ w' ∈ F.Om, (w' : ι → ι) = w ∧ ¬ good w' := ⟨w, hw, rfl, hb⟩
    have e : h.choose = w := DFunLike.coe_injective h.choose_spec.2.1
    have c1 : ∀ w' (hw' : w' ∈ F.Om) (hb' : ¬ good w'), w' = w →
        kq w' hw' hb' = kq w hw hb ∧ kx w' hw' hb' = kx w hw hb := by
      rintro w' _ _ rfl; exact ⟨rfl, rfl⟩
    obtain ⟨c2, c3⟩ := c1 _ h.choose_spec.1 h.choose_spec.2.2 e
    refine ⟨fun a => ?_, ?_⟩
    · simp only [kap, dif_pos h, c2]
    · simp only [ind, dif_pos h, c3]
  have triAct : ∀ (w : Equiv.Perm ι), w ∈ F.Om → ∀ d, E.valid w d → tri w d ∈ Acts := by
    intro w hw d hv
    exact mem_image.2 ⟨(w, d), mem_filter.2 ⟨mem_product.2 ⟨hw, mem_univ _⟩, hv⟩, rfl⟩
  have triapp : ∀ (w : Equiv.Perm ι) (d : D) (a : Acts), a.1 = tri w d → app S a w := by
    intro w d a ha v hv
    change v ∈ a.1.2.1 at hv
    change w v = a.1.2.2 v
    rw [ha] at hv ⊢
    exact (if_pos hv).symm
  have shape : ∀ (a : Acts) (w : Equiv.Perm ι), w ∈ F.Om → app S a w → a.1 = tri w a.1.1 := by
    intro a w hw h
    obtain ⟨_, se, _⟩ := facts a w hw h
    have e2 : a.1.2.2 = rst (E.supp (rw_ a) a.1.1) (rw_ a) := congrArg (fun t => t.2.2) (rwe a)
    have e1 : a.1.2.1 = E.supp (rw_ a) a.1.1 := congrArg (fun t => t.2.1) (rwe a)
    have e3 : a.1.2.2 = rst (E.supp w a.1.1) w := by
      funext x
      unfold rst
      split_ifs with hx
      · exact (h x (show x ∈ a.1.2.1 by rw [se]; exact hx)).symm
      · rw [e2, rst, if_neg]
        rw [← e1, se]; exact hx
    exact Prod.ext rfl (Prod.ext se e3)
  have main := exists_good (S := S) mu p kap ind good s G
  have : ∃ w ∈ S.Om, good w := by
    refine main ⟨_, (memOm _).2 ⟨_, hne.choose_spec, rfl⟩⟩ ?_ ?_ ?_ p0 ?_ ?_ ?_ ?_ ?_ G0 ?_ small
    · intro f hf
      obtain ⟨w, hw, rfl⟩ := (memOm f).1 hf
      rw [mue w hw]; exact F.mu_pos w hw
    · intro a
      change E.idx a.1.1 ∈ a.1.2.1
      rw [show a.1.2.1 = E.supp (rw_ a) a.1.1 from congrArg (fun t => t.2.1) (rwe a)]
      exact E.idx_mem _ _ (rwv a)
    · intro a
      change a.1.2.1.card ≤ s
      rw [show a.1.2.1 = E.supp (rw_ a) a.1.1 from congrArg (fun t => t.2.1) (rwe a)]
      exact hs _ (rwOm a) _ (rwv a)
    · intro a f hf h
      obtain ⟨w, hw, rfl⟩ := (memOm f).1 hf
      rw [actfun a w hw h]
      exact (memOm _).2 ⟨_, (stays a w hw h).1, rfl⟩
    · intro f hf hb a
      obtain ⟨w, hw, rfl⟩ := (memOm f).1 hf
      rw [(pick w hw hb).1 a]
      split_ifs
      · exact kq0 w hw hb _
      · exact le_rfl
    · intro f hf hb
      obtain ⟨w, hw, rfl⟩ := (memOm f).1 hf
      rw [sum_congr rfl fun a _ => (pick w hw hb).1 a, ← sum_filter, ← kq1 w hw hb]
      have inj : Set.InjOn (fun a : Acts => a.1.1) (univ.filter fun a : Acts => app S a w) := by
        intro a ha b hb' e
        have h1 := shape a w hw (mem_filter.1 ha).2
        have h2 := shape b w hw (mem_filter.1 hb').2
        refine Subtype.ext (h1.trans (Eq.trans ?_ h2.symm))
        exact congrArg (tri w) e
      rw [← sum_image (f := fun d => kq w hw hb d) inj]
      refine sum_subset (subset_univ _) fun d _ hd => ?_
      by_contra hq
      have hv := (kqs w hw hb d hq).1
      let a : Acts := ⟨tri w d, triAct w hw d hv⟩
      exact hd (mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ _, triapp w d a rfl⟩, rfl⟩)
    · intro f hf hb a hk
      obtain ⟨w, hw, rfl⟩ := (memOm f).1 hf
      rw [(pick w hw hb).1 a] at hk
      split_ifs at hk with h
      · refine ⟨h, ?_⟩
        rw [(pick w hw hb).2]
        exact (kqs w hw hb _ hk).2.1
      · exact absurd rfl hk
    · intro f hf hb a
      obtain ⟨w, hw, rfl⟩ := (memOm f).1 hf
      rw [(pick w hw hb).1 a]
      split_ifs with h
      · by_cases hk : kq w hw hb a.1.1 = 0
        · rw [hk]; exact p0 a
        refine (kqs w hw hb _ hk).2.2.trans_eq ?_
        change _ = E.coef a.1.1 * wt F (rw_ a) (E.circ a.1.1)
        rw [(facts a w hw h).2.2]
      · exact p0 a
    · intro v z hz F' hF'
      obtain ⟨zp, hzp, rfl⟩ := (memOm z).1 hz
      have key : ∀ a ∈ F', ∃ h ∈ F.Om, (h : ι → ι) = undo S a zp ∧ app S a h ∧
          h * tl F (E.circ a.1.1) = zp := by
        intro a ha
        obtain ⟨_, hi⟩ := hF' a ha
        obtain ⟨h, hh, he⟩ := (memOm _).1 hi.2
        have happ : app S a h := fun x hx => by rw [he]; exact if_pos hx
        refine ⟨h, hh, he, happ, DFunLike.coe_injective ?_⟩
        rw [← actfun a h hh happ, he]
        funext x
        unfold act undo
        by_cases hx : x ∈ S.supp a
        · rw [if_pos hx, hi.1 x hx]
        · rw [if_neg hx, if_neg hx]
      have term : ∀ a ∈ F', p a * mu (undo S a zp) = F.mu zp *
          (E.coef a.1.1 * wt F zp ((E.circ a.1.1).map F.rev)) := by
        intro a ha
        obtain ⟨h, hh, he, happ, hz'⟩ := key a ha
        have b := (stays a h hh happ).2
        rw [hz'] at b
        rw [← he, mue h hh]
        change E.coef a.1.1 * wt F (rw_ a) (E.circ a.1.1) * F.mu h = _
        rw [(facts a h hh happ).2.2, mul_assoc, mul_comm (wt F h _), b]
        ring
      have inj : Set.InjOn (fun a : Acts => a.1.1) F' := by
        intro a ha b hb' e
        obtain ⟨h, hh, _, happ, hz1⟩ := key a ha
        obtain ⟨h', hh', _, happ', hz2⟩ := key b hb'
        have e' : a.1.1 = b.1.1 := e
        have : h = h' := by
          refine mul_right_cancel (b := tl F (E.circ a.1.1)) (hz1.trans ?_)
          rw [e', hz2]
        subst this
        refine Subtype.ext ((shape a h hh happ).trans (Eq.trans ?_ (shape b h hh happ').symm))
        rw [e']
      rw [sum_congr rfl term, ← mul_sum, mue zp hzp, mul_comm G]
      refine mul_le_mul_of_nonneg_left ?_ (F.mu_pos zp hzp).le
      rw [← sum_image (f := fun d => E.coef d * wt F zp ((E.circ d).map F.rev)) inj]
      refine hG v zp hzp _ fun d hd => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
      obtain ⟨h, hh, _, happ, hz'⟩ := key a ha
      obtain ⟨va, se, _⟩ := facts a h hh happ
      refine ⟨h, hh, va, ?_, hz'⟩
      rw [← se]; exact (hF' a ha).1
  obtain ⟨f, hf, hg⟩ := this
  obtain ⟨w, hw, rfl⟩ := (memOm f).1 hf
  exact ⟨w, hw, hg⟩

end

end Combined.Landmarks
