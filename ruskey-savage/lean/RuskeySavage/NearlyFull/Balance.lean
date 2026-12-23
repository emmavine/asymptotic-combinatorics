module

public import RuskeySavage.NearlyFull.Forest

@[expose] public section

/-!
# Few free edges in one direction, step 8: choice of the vertical edges

In a layer, the number of even holes minus the number of odd holes may be different from zero. We correct
this by adding the vertical edge at some holes. If the layer `j₀` has `E` more even holes than odd ones, the
layer `!j₀` has `E` more odd holes than even ones; the even holes of the layer `j₀` and the odd holes of the
layer `!j₀` are then at least `2E`, so at least `E` of them have the same value of `χ`. We take `E` of these
(`exists_verticals`). Afterwards each layer has as many even copies as odd ones (`balanced`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Combined.FewHoles

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} {M : Finset (Sym2 (V n))} {s : Fin n} {J : Bool → Finset (Fin n)}
  {D Vh : Finset (V n)} {χ : V n → Bool} {p : Bool}

/-- Parity as a Boolean. -/
def ev (v : V n) : Bool := decide (IsEvenV v)

lemma ev_fl (i : Fin n) (v : V n) : ev (fl i v) = !ev v := even_of_adj (adj_flip i v)

open Classical in
/-- Holes of the layer `j` and of parity `q`. -/
noncomputable def Hol (M : Finset (Sym2 (V n))) (s : Fin n) (j q : Bool) : Finset (V n) :=
  univ.filter fun v => ¬ Cov M v ∧ v s = j ∧ ev v = q

lemma mem_Hol {j q : Bool} {v : V n} : v ∈ Hol M s j q ↔ ¬ Cov M v ∧ v s = j ∧ ev v = q := by
  simp [Hol]

/-- As many even holes as odd ones. -/
lemma holes_balanced (hM : IsMatchingOf (Q n) M) (s : Fin n) :
    (Hol M s true true).card + (Hol M s false true).card =
      (Hol M s true false).card + (Hol M s false false).card := by
  classical
  have h1 : ∀ q, (univ.filter fun v : V n => ev v = q).card =
      (univ.filter fun v : V n => Cov M v ∧ ev v = q).card +
        ((Hol M s true q).card + (Hol M s false q).card) := by
    intro q
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_Hol]
      by_cases hc : Cov M v <;> cases v s <;> simp [hc]
    · rw [Finset.disjoint_left]
      intro v hv hv'
      have h2 := (mem_filter.1 hv).2.1
      rcases mem_union.1 hv' with h | h <;> exact (mem_Hol.1 h).1 h2
    · rw [Finset.disjoint_left]
      intro v hv hv'
      have := (mem_Hol.1 hv).2.1.symm.trans (mem_Hol.1 hv').2.1
      exact absurd this (by decide)
  have h2 : (univ.filter fun v : V n => ev v = true).card = (univ.filter fun v : V n => ev v = false).card := by
    refine card_bij (fun v _ => fl s v) (fun v hv => ?_) (fun a _ c _ h => ?_) (fun w hw => ?_)
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [ev_fl, (mem_filter.1 hv).2]; rfl
    · simpa [fl_fl] using congrArg (fl s) h
    · refine ⟨fl s w, mem_filter.2 ⟨mem_univ _, ?_⟩, fl_fl s w⟩
      rw [ev_fl, (mem_filter.1 hw).2]; rfl
  have h3 : (univ.filter fun v : V n => Cov M v ∧ ev v = true).card =
      (univ.filter fun v : V n => Cov M v ∧ ev v = false).card := by
    have key : ∀ v, Cov M v → ev (mate M v) = !ev v := fun v h => even_of_adj (mate_adj hM h)
    refine card_bij (fun v _ => mate M v) (fun v hv => ?_) (fun a _ c _ h => ?_) (fun w hw => ?_)
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hv).2
      exact mem_filter.2 ⟨mem_univ _, cov_mate h1, by rw [key v h1, h2]; rfl⟩
    · have := congrArg (mate M) h
      rwa [mate_mate hM, mate_mate hM] at this
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hw).2
      exact ⟨mate M w, mem_filter.2 ⟨mem_univ _, cov_mate h1, by rw [key w h1, h2]; rfl⟩, mate_mate hM w⟩
  have := h1 true
  have := h1 false
  omega

/-- The conditions on the chosen holes: they are even in the layer `j₀` and odd in the other one, and their
number is the excess of even holes in the layer `j₀`. -/
structure Excess (M : Finset (Sym2 (V n))) (s : Fin n) (Vh : Finset (V n)) (j₀ : Bool) : Prop where
  par : ∀ v ∈ Vh, ev v = (v s == j₀)
  num : Vh.card + (Hol M s j₀ false).card = (Hol M s j₀ true).card
  num' : Vh.card + (Hol M s (!j₀) true).card = (Hol M s (!j₀) false).card

/-- **Choice of the vertical edges.** -/
theorem exists_verticals (hM : IsMatchingOf (Q n) M) (s : Fin n) (χ : V n → Bool) :
    ∃ (Vh : Finset (V n)) (p j₀ : Bool), (∀ v ∈ Vh, ¬ Cov M v) ∧ (∀ v ∈ Vh, χ v = p) ∧
      Excess M s Vh j₀ := by
  classical
  have hb := holes_balanced hM s
  obtain ⟨j₀, hj⟩ : ∃ j₀, (Hol M s j₀ false).card ≤ (Hol M s j₀ true).card := by
    by_cases h : (Hol M s true false).card ≤ (Hol M s true true).card
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  have hb' : (Hol M s j₀ true).card + (Hol M s (!j₀) true).card =
      (Hol M s j₀ false).card + (Hol M s (!j₀) false).card := by
    cases j₀ <;> simp only [Bool.not_true, Bool.not_false] <;> omega
  set E := (Hol M s j₀ true).card - (Hol M s j₀ false).card with hE
  set Γ := Hol M s j₀ true ∪ Hol M s (!j₀) false with hΓ
  have hΓc : 2 * E ≤ Γ.card := by
    rw [hΓ, card_union_of_disjoint]
    · omega
    · rw [Finset.disjoint_left]
      intro v hv hv'
      have := (mem_Hol.1 hv).2.2.symm.trans (mem_Hol.1 hv').2.2
      exact absurd this (by decide)
  have hsplit := card_filter_add_card_filter_not (s := Γ) (fun v => χ v = true)
  obtain ⟨p, hp⟩ : ∃ p, E ≤ (Γ.filter fun v => χ v = p).card := by
    by_cases h : E ≤ (Γ.filter fun v => χ v = true).card
    · exact ⟨true, h⟩
    · refine ⟨false, ?_⟩
      have : (Γ.filter fun v => χ v = false) = Γ.filter fun v => ¬ χ v = true :=
        filter_congr fun v _ => by simp
      rw [this]; omega
  obtain ⟨Vh, hV, hVc⟩ := exists_subset_card_eq hp
  refine ⟨Vh, p, j₀, fun v hv => ?_, fun v hv => (mem_filter.1 (hV hv)).2, ⟨fun v hv => ?_, by omega,
    by omega⟩⟩
  · rcases mem_union.1 (mem_filter.1 (hV hv)).1 with h | h <;> exact (mem_Hol.1 h).1
  · rcases mem_union.1 (mem_filter.1 (hV hv)).1 with h | h
    · obtain ⟨-, h1, h2⟩ := mem_Hol.1 h
      rw [h1, h2]; simp
    · obtain ⟨-, h1, h2⟩ := mem_Hol.1 h
      rw [h1, h2]; cases j₀ <;> rfl

/-- **Balance**: each layer has as many even copies as odd ones. -/
theorem balanced (d : Data M s J D Vh χ p) {j₀ : Bool} (hV : Excess M s Vh j₀)
    (hJ : ∀ j, (J j).Nonempty) (ω : V n → Bool × Bool) (j : Bool) :
    (side (Cset M s J D Vh ω j) true).card = (side (Cset M s J D Vh ω j) false).card := by
  classical
  set X := Xreg s J D j with hX
  set Y : Bool → Finset (V n) := fun q => X.filter fun v => ev v = q with hY
  set W : Finset (V n) := univ.filter fun v => v ∈ Vh ∨ fl s v ∈ Vh with hW
  have hcore : ∀ v ∈ W, v ∈ Core J D := by
    intro v hv
    rcases (mem_filter.1 hv).2 with h | h
    · exact subset_Core (d.hole_mem (d.hole v h))
    · exact (d.core_fl v).1 (subset_Core (d.hole_mem (d.hole _ h)))
  -- the number of copies of parity `q`
  have h1 : ∀ q, (side (Cset M s J D Vh ω j) q).card + (Y q).card + ((Y q).filter fun v => v ∈ W).card =
      2 * (Y q).card + (Hol M s j q).card := by
    intro q
    have h2 : (side (Cset M s J D Vh ω j) q).card =
        ∑ v ∈ Y q, (univ.filter fun b : Bool => (v, b) ∈ Cset M s J D Vh ω (v s)).card := by
      rw [← card_sigma]
      refine card_bij (fun c _ => ⟨c.1, c.2⟩) (fun c hc => ?_) (fun a _ c _ h => ?_) (fun x hx => ?_)
      · obtain ⟨h3, h4⟩ := mem_filter.1 hc
        refine mem_sigma.2 ⟨mem_filter.2 ⟨(mem_Cset.1 h3).1, h4⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        dsimp only
        rw [cset_layer h3]; exact h3
      · exact Prod.ext (congrArg Sigma.fst h) (by simpa using (Sigma.mk.inj h).2)
      · obtain ⟨h3, h4⟩ := mem_sigma.1 hx
        obtain ⟨h5, h6⟩ := mem_filter.1 h3
        have h7 := (mem_filter.1 h4).2
        rw [(mem_Xreg.1 h5).2] at h7
        exact ⟨(x.1, x.2), mem_filter.2 ⟨h7, h6⟩, rfl⟩
    have h3 : ∑ v ∈ Y q, deg M v + ((Y q).filter fun v => ¬ Cov M v).card = (Y q).card := by
      rw [card_filter, ← sum_add_distrib, card_eq_sum_ones]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : Cov M v
      · simp [h, deg_eq_one d.hM h]
      · simp [h, deg_eq_zero.2 h]
    have h4 : (Y q).filter (fun v => ¬ Cov M v) = Hol M s j q := by
      ext v
      rw [mem_filter, mem_filter, mem_Hol, hX, mem_Xreg]
      constructor
      · rintro ⟨⟨⟨-, h5⟩, h6⟩, h7⟩; exact ⟨h7, h5, h6⟩
      · rintro ⟨h7, h5, h6⟩
        exact ⟨⟨⟨subset_Wreg j (d.hole_mem h7), h5⟩, h6⟩, h7⟩
    have h5 : ∑ v ∈ Y q, deg (Ve s Vh) v = ((Y q).filter fun v => v ∈ W).card := by
      rw [card_filter]
      refine sum_congr rfl fun v _ => ?_
      rw [deg_Ve]
      simp [hW]
    have h6 : ∑ v ∈ Y q, (deg M v + deg (Ve s Vh) v +
        (univ.filter fun b : Bool => (v, b) ∈ Cset M s J D Vh ω (v s)).card) = 2 * (Y q).card := by
      rw [sum_congr rfl fun v hv => copies_total d ω (inX_of_mem (mem_filter.1 hv).1).1, sum_const,
        smul_eq_mul, mul_comm]
    rw [sum_add_distrib, sum_add_distrib, ← h2, h5] at h6
    rw [h4] at h3
    omega
  have h2 : (Y true).card = (Y false).card := by
    obtain ⟨i, hi⟩ := hJ j
    refine card_bij (fun v _ => fl i v) (fun v hv => ?_) (fun a _ c _ h => ?_) (fun w hw => ?_)
    · obtain ⟨h3, h4⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨(Xreg_fl d.dirs hi v).2 h3, by rw [ev_fl, h4]; rfl⟩
    · simpa [fl_fl] using congrArg (fl i) h
    · obtain ⟨h3, h4⟩ := mem_filter.1 hw
      exact ⟨fl i w, mem_filter.2 ⟨(Xreg_fl d.dirs hi w).2 h3, by rw [ev_fl, h4]; rfl⟩, fl_fl i w⟩
  -- the parity of the vertices of `W` in the layer `j`
  have h3 : ∀ v ∈ W, v s = j → ev v = (j == j₀) := by
    intro v hv hvs
    rcases (mem_filter.1 hv).2 with h | h
    · rw [hV.par v h, hvs]
    · have := hV.par _ h
      rw [ev_fl, fl_self, hvs] at this
      cases h4 : ev v <;> rw [h4] at this <;> cases j <;> cases j₀ <;> simp_all
  have h4 : ((Y (j == j₀)).filter fun v => v ∈ W).card = Vh.card := by
    symm
    refine card_bij (fun v _ => if v s = j then v else fl s v) (fun v hv => ?_) (fun a ha c hc h => ?_)
      (fun w hw => ?_)
    · have hw : (if v s = j then v else fl s v) ∈ W ∧ (if v s = j then v else fl s v) s = j := by
        split_ifs with h
        · exact ⟨mem_filter.2 ⟨mem_univ _, Or.inl hv⟩, h⟩
        · refine ⟨mem_filter.2 ⟨mem_univ _, Or.inr (by rwa [fl_fl])⟩, ?_⟩
          rw [fl_self]; cases h5 : v s <;> cases j <;> simp_all
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Xreg.2 ⟨?_, hw.2⟩, h3 _ hw.1 hw.2⟩, hw.1⟩
      exact mem_Core.1 (hcore _ hw.1) j
    · have hne : ∀ u ∈ Vh, ∀ w ∈ Vh, u ≠ fl s w := fun u hu w hw h' =>
        d.hole u hu (h' ▸ d.indep w (d.hole w hw) s)
      split_ifs at h with h5 h6 h6
      · exact h
      · exact absurd h (hne a ha c hc)
      · exact absurd h.symm (hne c hc a ha)
      · simpa [fl_fl] using congrArg (fl s) h
    · obtain ⟨h5, h6⟩ := mem_filter.1 hw
      have h7 := (mem_Xreg.1 (mem_filter.1 h5).1).2
      rcases (mem_filter.1 h6).2 with h | h
      · exact ⟨w, h, by simp [h7]⟩
      · refine ⟨fl s w, h, ?_⟩
        have : ¬ (fl s w) s = j := by rw [fl_self, h7]; cases j <;> simp
        rw [ite_eq_right this, fl_fl]
  have h5 : ((Y (!(j == j₀))).filter fun v => v ∈ W).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv hvW
    obtain ⟨h6, h7⟩ := mem_filter.1 hv
    have := (h3 v hvW (mem_Xreg.1 h6).2).symm.trans h7
    cases h8 : (j == j₀) <;> rw [h8] at this <;> simp at this
  have h6 := h1 true
  have h7 := h1 false
  have h8 := hV.num
  have h9 := hV.num'
  by_cases hj : j = j₀
  · subst hj
    simp only [beq_self_eq_true, Bool.not_true] at h4 h5
    omega
  · have hj' : j = !j₀ := by cases j <;> cases j₀ <;> simp_all
    subst hj'
    have hb : ((!j₀) == j₀) = false := by cases j₀ <;> rfl
    simp only [hb, Bool.not_false] at h4 h5
    omega

end Combined.FewHoles
