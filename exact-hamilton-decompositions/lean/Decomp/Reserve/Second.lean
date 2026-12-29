module

public import Decomp.Reserve.Factors

@[expose] public section

/-!
# The second phase

`family`: the initial factors follow the rules of the levels. `second_phase`: the arcs which the first phase has left decompose into Hamilton circuits.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Decomp.Sector Decomp.Thin Decomp.Place Decomp.Net Decomp.Extract

noncomputable section

variable {V U : Type} {T : ℕ} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] {L : Layout T} [NeZero L.K] {cell : V → L.Cell}
  {levU : U → Fin L.K × Word T} {G : SimpleGraph V} {mt : Fin 3 → V → V} {e : ℕ} {z₀ : Word T} {h b p : ℕ} {fd : Fin T → ℕ}
  {a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ : ℝ} {nn : ℕ → ℕ} {n : ℕ} {S : Sk V U p} {copies : L.Ty → Finset (Commutator.Vertex → V)} {l : Fin T}

/-- The stages, the words, the decisive transitions and the marks. -/
def lam (cell : V → L.Cell) (hgeo : Geo L e z₀) : LevelData V L.K T where
  stage v := (cell v).1
  word v := (cell v).2.1
  pos i := i
  marks := {m | m < T ∨ ∃ j, m = L.wa j}
  stage_lt v := (cell v).1.2
  pos_mono _ _ h := h
  pos_lt i := by have := hgeo.big; have := i.2; omega
  pos_mem i := .inl i.2
  marks_lt m hm := by
    rcases hm with hm | ⟨j, rfl⟩
    · have := hgeo.big; omega
    · have := L.wa_end j; omega

lemma sgn_ne_zero (z : Word T) (i : Fin T) : sgn z i ≠ 0 := by
  unfold sgn; split_ifs <;> decide

/-- An arc of the deterministic part between ordinary stages keeps the word and goes to the next stage. -/
lemma Skel.ord_allowed (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S) {x y : V} (hx : T ≤ ((cell x).1 : ℕ)) (hd : S.ds x y) (g : ℕ) :
    (lam cell H.geo).Allowed g x y := by
  have g1 := H.geo.big
  have g2 := H.geo.e12
  have np : ∀ i, (lam cell H.geo).stage x ≠ (lam cell H.geo).pos i := fun i hi => by
    have hi : ((cell x).1 : ℕ) = i := hi
    have := i.2; omega
  have hw : (cell y).2.1 = (cell x).2.1 := by
    rcases hd with hd | hd
    · rw [H.det_word hd, passE_ord hx, Equiv.Perm.one_apply]
    · obtain ⟨-, -, h1, h2⟩ := H.skp_stage hd; rw [h1, h2]
  refine ⟨?_, fun i hi => absurd hi (np i), fun i hi => absurd hi (np i), fun i hi => absurd hi (np i), fun _ i _ => congrFun hw i⟩
  rcases hd with hd | hd
  · have h1 : ((cell y).1 : ℕ) = _ := congrArg Fin.val (H.det_stage hd)
    rw [val_next H.K2] at h1
    split_ifs at h1 with c
    · exact .inr ⟨c, h1⟩
    · refine .inl ⟨by change ((cell x).1 : ℕ) < (cell y).1; omega, fun m _ hm => ?_⟩
      have hm1 : ((cell x).1 : ℕ) < m := hm.1
      have hm2 : m < ((cell y).1 : ℕ) := hm.2
      omega
  · obtain ⟨h1, h2, -⟩ := H.skp_stage hd
    refine .inl ⟨by change ((cell x).1 : ℕ) < (cell y).1; omega, fun m hm hm' => ?_⟩
    have hm1 : ((cell x).1 : ℕ) < m := hm'.1
    have hm2 : m < ((cell y).1 : ℕ) := hm'.2
    rcases hm with hm | ⟨j, rfl⟩
    · omega
    · have := H.geo.win j; omega

/-- An arc which starts at a decisive stage and changes the digits as a free arc, or as the deterministic passage. -/
lemma Skel.dec_allowed (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S) {x y : V} (j : Fin T) (hx : ((cell x).1 : ℕ) = j)
    (hy : ((cell y).1 : ℕ) = j + 1) {g : ℕ} (h1 : g < j → (cell y).2.1 = passFun j (cell x).2.1)
    (h2 : (j : ℕ) ≤ g → (cell y).2.1 j ≠ (cell x).2.1 j ∧ ∀ i, j < i → (cell y).2.1 i = (cell x).2.1 i) : (lam cell H.geo).Allowed g x y := by
  have only : ∀ i, (lam cell H.geo).stage x = (lam cell H.geo).pos i → i = j := fun i hi => by
    have hi : ((cell x).1 : ℕ) = i := hi
    exact Fin.ext (by omega)
  refine ⟨.inl ⟨by change ((cell x).1 : ℕ) < (cell y).1; omega, fun m _ hm => ?_⟩, fun i hi => ?_, fun i hi hg => ?_, fun i hi hg => ?_, fun hn => absurd hx (hn j)⟩
  · have hm1 : ((cell x).1 : ℕ) < m := hm.1
    have hm2 : m < ((cell y).1 : ℕ) := hm.2
    omega
  · rw [only i hi]; exact hy
  · obtain rfl := only i hi; exact h1 hg
  · obtain rfl := only i hi; exact h2 hg

/-- The deterministic passage of a decisive transition. -/
lemma Skel.ds_dec (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S) {x y : V} (j : Fin T) (hx : ((cell x).1 : ℕ) = j) (hd : S.ds x y) :
    ((cell y).1 : ℕ) = j + 1 ∧ (cell y).2.1 = passFun j (cell x).2.1 := by
  have hj := j.2
  have g1 := H.geo.big
  rcases hd with hd | hd
  · refine ⟨?_, ?_⟩
    · rw [H.det_stage hd, val_next' H.K2 (by omega), hx]
    · rw [H.det_word hd, hx, passE_dec]
  · have := (H.skp_stage hd).1; omega

/-- The deterministic passage has the property of a free arc. -/
lemma pass_free (j : Fin T) (z : Word T) : passFun j z j ≠ z j ∧ ∀ i, j < i → passFun j z i = z i :=
  ⟨by rw [passFun_same]; exact fun h => sgn_ne_zero z j (left_eq_add.1 h.symm), fun i hi => passFun_ne hi.ne' z⟩

/-- **The family of the initial factors.** -/
theorem Skel.family (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S) (N : Network G cell copies l mt) (hl : ∀ i, i ≤ l) {dr : V → V → Prop}
    {w : ℕ} (R : Rem S dr w) {C : Type} {g : C → ℕ} {co : Fin L.r → Fin 3 → C} (hco : ∀ j, Function.Injective (co j)) (hgco : ∀ j i, T ≤ g (co j i) + 1)
    {σ : C → Equiv.Perm V} (hσ : ∀ (π : Pc T L.r) x, At L π (cell x).1 → (∀ c ∈ CSet g co π, Rel cell S mt dr π x (σ c x)) ∧ Set.InjOn (fun c => σ c x) (CSet g co π)) :
    Family (lam cell H.geo) g σ := by
  have disj : ∀ x (π π' : Pc T L.r) c c', At L π (cell x).1 → At L π' (cell x).1 → c ∈ CSet g co π → c' ∈ CSet g co π' → σ c x = σ c' x → c = c' := by
    -- two pieces at the same stage have no common arc, unless they are equal
    intro x π π' c c' h1 h2 k1 k2 he
    have r1 := (hσ π x h1).1 c k1
    have r2 := (hσ π' x h2).1 c' k2
    rw [← he] at r2
    have same : π = π' → c = c' := by rintro rfl; exact (hσ π x h1).2 k1 k2 he
    have geo := H.geo
    have dsj : ∀ {y : V}, dr x y → ¬ S.fre x y := fun h => H.ds_not_fre (R.sub _ _ h)
    have dsd : ∀ {y : V}, dr x y → ¬ S.des x y := fun h => H.ds_not_des (R.sub _ _ h)
    rcases π with _ | j | j | ⟨j, i⟩ | j <;> rcases π' with _ | j' | j' | ⟨j', i'⟩ | j'
    · exact same rfl
    · have h2 : ((cell x).1 : ℕ) = j' := h2; have := h1.1; have := j'.2; omega
    · have h2 : ((cell x).1 : ℕ) = j' := h2; have := h1.1; have := j'.2; omega
    · exact absurd ⟨j', h2⟩ h1.2
    · exact absurd ⟨j', h2⟩ h1.2
    · have h1 : ((cell x).1 : ℕ) = j := h1; have := h2.1; have := j.2; omega
    · have h1 : ((cell x).1 : ℕ) = j := h1; have h2 : ((cell x).1 : ℕ) = j' := h2
      exact same (congrArg _ (Fin.ext (h1.symm.trans h2)))
    · have h1 : ((cell x).1 : ℕ) = j := h1; have h2 : ((cell x).1 : ℕ) = j' := h2
      rcases r2.2 with h | ⟨h, -⟩
      · exact absurd h (dsj r1.2.2)
      · have := r1.2.1; omega
    · have h1 : ((cell x).1 : ℕ) = j := h1; have := (show IsWin L _ from ⟨j', h2⟩).ge geo; have := j.2; omega
    · have h1 : ((cell x).1 : ℕ) = j := h1; have := (show IsWin L _ from ⟨j', h2⟩).ge geo; have := j.2; omega
    · have h1 : ((cell x).1 : ℕ) = j := h1; have := h2.1; have := j.2; omega
    · have h1 : ((cell x).1 : ℕ) = j := h1; have h2 : ((cell x).1 : ℕ) = j' := h2
      rcases r1.2 with h | ⟨h, -⟩
      · exact absurd h (dsj r2.2.2)
      · have := r2.2.1; omega
    · have h1 : ((cell x).1 : ℕ) = j := h1; have h2 : ((cell x).1 : ℕ) = j' := h2
      exact same (congrArg _ (Fin.ext (h1.symm.trans h2)))
    · have h1 : ((cell x).1 : ℕ) = j := h1; have := (show IsWin L _ from ⟨j', h2⟩).ge geo; have := j.2; omega
    · have h1 : ((cell x).1 : ℕ) = j := h1; have := (show IsWin L _ from ⟨j', h2⟩).ge geo; have := j.2; omega
    · exact absurd ⟨j, h1⟩ h2.2
    · have h2 : ((cell x).1 : ℕ) = j' := h2; have := (show IsWin L _ from ⟨j, h1⟩).ge geo; have := j'.2; omega
    · have h2 : ((cell x).1 : ℕ) = j' := h2; have := (show IsWin L _ from ⟨j, h1⟩).ge geo; have := j'.2; omega
    · obtain rfl := InWin.unique h1 h2
      have := N.disj j x h1 (r1.2.trans r2.2.symm)
      exact same (by rw [this])
    · obtain rfl := InWin.unique h1 h2
      exact absurd ((H.des_iff _ _).2 ⟨j, i, h1, r1.2⟩) (dsd r2.2)
    · exact absurd ⟨j, h1⟩ h2.2
    · have h2 : ((cell x).1 : ℕ) = j' := h2; have := (show IsWin L _ from ⟨j, h1⟩).ge geo; have := j'.2; omega
    · have h2 : ((cell x).1 : ℕ) = j' := h2; have := (show IsWin L _ from ⟨j, h1⟩).ge geo; have := j'.2; omega
    · obtain rfl := InWin.unique h1 h2
      exact absurd ((H.des_iff _ _).2 ⟨j, i', h1, r2.2⟩) (dsd r1.2)
    · obtain rfl := InWin.unique h1 h2; exact same rfl
  refine ⟨fun x c c' he => ?_, fun c x => ?_⟩
  · obtain ⟨π, ⟨p1, p2⟩, -⟩ := piece_unique H.geo g co hco c ((cell x).1 : ℕ)
    obtain ⟨π', ⟨p1', p2'⟩, -⟩ := piece_unique H.geo g co hco c' ((cell x).1 : ℕ)
    exact disj x π π' c c' p2 p2' p1 p1' he
  · obtain ⟨π, ⟨p1, p2⟩, -⟩ := piece_unique H.geo g co hco c ((cell x).1 : ℕ)
    have r := (hσ π x p2).1 c p1
    rcases π with _ | j | j | ⟨j, i⟩ | j
    · exact H.ord_allowed p2.1 (R.sub _ _ r.2) _
    · obtain ⟨h1, h2⟩ := H.ds_dec j p2 (R.sub _ _ r.2.2)
      exact H.dec_allowed j p2 h1 (fun _ => h2) fun hg => absurd hg (not_le.2 p1)
    · rcases r.2 with h1 | ⟨-, h1⟩
      · obtain ⟨j', k1, k2, k3, k4⟩ := H.fre_lv _ _ h1
        have : j' = j := Fin.ext (k1.symm.trans p2)
        subst this
        exact H.dec_allowed j' p2 k2 (fun hg => absurd (show (j' : ℕ) ≤ g c from p1) (not_le.2 hg)) fun _ => ⟨k3, k4⟩
      · obtain ⟨h1, h2⟩ := H.ds_dec j p2 (R.sub _ _ h1)
        exact H.dec_allowed j p2 h1 (fun _ => h2) fun _ => by rw [h2]; exact pass_free j _
    · obtain rfl : c = co j i := p1
      rw [← r.2]
      exact N.allowed (Λ := lam cell H.geo) (fun _ => rfl) (fun _ => rfl) hl (j := j) (fun i => by
        change (i : ℕ) < _
        have := H.geo.win j; have := i.2; omega) (hgco j i) p2 i
    · exact H.ord_allowed (by have := (show IsWin L _ from ⟨j, p2⟩).ge H.geo; omega) (R.sub _ _ r.2) _

end

end Decomp.Reserve
