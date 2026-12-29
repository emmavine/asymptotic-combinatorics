module

public import Decomp.Reserve.Second
public import Decomp.Reserve.Orient

@[expose] public section

/-!
# The second phase: extraction and termination

`free_arcs`: the free arcs of the initial family are the arcs of the piece `fre j`. `second_phase`: the remaining arcs decompose into Hamilton circuits.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Decomp.Sector Decomp.Thin Decomp.Place Decomp.Net Decomp.Extract

noncomputable section

variable {V U : Type} {T : ℕ} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] {L : Layout T} [NeZero L.K] {cell : V → L.Cell}
  {levU : U → Fin L.K × Word T} {G : SimpleGraph V} {mt : Fin 3 → V → V} {e : ℕ} {z₀ : Word T} {h b p : ℕ} {fd : Fin T → ℕ}
  {a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ : ℝ} {nn : ℕ → ℕ} {n : ℕ} {S : Sk V U p} {copies : L.Ty → Finset (Commutator.Vertex → V)} {l : Fin T}

/-- The free arcs of the initial family. -/
lemma Skel.free_arcs (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S) (N : Network G cell copies l mt) {dr : V → V → Prop}
    {w : ℕ} (R : Rem S dr w) (B : NumB h w L.r fd) {g : Fin (hhf h w L.r fd 0) → ℕ} (hg : ∀ j ≤ T, ∀ c, j ≤ g c ↔ (c : ℕ) < hhf h w L.r fd j)
    {co : Fin L.r → Fin 3 → Fin (hhf h w L.r fd 0)} (hco : ∀ j, Function.Injective (co j)) {σ : Fin (hhf h w L.r fd 0) → Equiv.Perm V}
    (hσ : ∀ (π : Pc T L.r) x, At L π (cell x).1 → (∀ c ∈ CSet g co π, Rel cell S mt dr π x (σ c x)) ∧ Set.InjOn (fun c => σ c x) (CSet g co π)) (j : Fin T) (x y : V) :
    (lam cell H.geo).FreeArc g σ j x y ↔ Rel cell S mt dr (.fre j) x y := by
  constructor
  · rintro ⟨h1, c, h2, rfl⟩
    exact (hσ (.fre j) x h1).1 c h2
  · intro hr
    have hx : ((cell x).1 : ℕ) = j := hr.1
    obtain ⟨k1, k2⟩ := hσ (.fre j) x hx
    have eq : (fun c => σ c x) '' CSet g co (.fre j) = {y | Rel cell S mt dr (.fre j) x y} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ ⟨c, hc, rfl⟩; exact k1 c hc
      · rw [Set.InjOn.ncard_image k2, H.rel_out N R B (.fre j) x hx, ← card_cset H.geo.pos B hg hco (.fre j), Nat.card_coe_set_eq]
    have : y ∈ {y | Rel cell S mt dr (.fre j) x y} := hr
    rw [← eq] at this
    obtain ⟨c, hc, h⟩ := this
    exact ⟨hx, c, hc, h⟩

lemma ones_congr {α β α' β' : Type} {A : α → β → Prop} {A' : α' → β' → Prop} {x : α} {y : β} {x' : α'} {y' : β'} (h : A x y ↔ A' x' y') : ones A x y = ones A' x' y' := by
  by_cases c : A x y
  · unfold ones; rw [if_pos c, if_pos (h.1 c)]
  · unfold ones; rw [if_neg c, if_neg fun c' => c (h.2 c')]

/-- The numerical conditions of the extraction. -/
structure NumC {T : ℕ} (h w r : ℕ) (fd : Fin T → ℕ) (δ δ₃ : ℝ) (n : ℕ) : Prop where
  ratio : ∀ j < T, (hhf h w r fd j : ℝ) * (n : ℝ) ^ (-δ₃) ≤ hhf h w r fd (j + 1)
  pos : 0 < r
  small : ∀ j : Fin T, (j : ℕ) = 0 → ((h - fd j - w : ℕ) : ℝ) ≤ (n : ℝ) ^ (-δ) * ((fd j : ℝ) + ((h - fd j - w : ℕ) : ℝ))

/-- **The second phase.** -/
theorem second_phase (a₃ a' B₃ D₃ F₃ δ : ℝ) (ha' : 0 < a') (ha : a' < a₃) (hδ : a' < δ) (hB : 0 ≤ B₃) (hD : 0 < D₃) (hF : 0 ≤ F₃) : ∃ δ₃ : ℝ, 0 < δ₃ ∧
    ∀ (T : ℕ) (nn : ℕ → ℕ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V U σ' : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype σ'] [DecidableEq σ'] (L : Layout T) [NeZero L.K] (cell : V → L.Cell) (levU : U → Fin L.K × Word T)
      (G : SimpleGraph V) (mt : Fin 3 → V → V) (e : ℕ) (z₀ : Word T) (h b p : ℕ) (fd : Fin T → ℕ) (a₂ B₂ D₂ F₂ : ℝ) (S : Sk V U p)
      (sd : ℕ → σ') (pt : V → σ') (μ : (Commutator.Vertex → V) → ℝ) (copies : L.Ty → Finset (Commutator.Vertex → V)) (l : Fin T) (dr : V → V → Prop) (w : ℕ),
      Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S → Network G cell copies l mt → (∀ i, i ≤ l) → Placed (L.plan sd) pt μ cell copies →
      (∀ φ, μ φ ≠ 0 → Function.Injective φ) → Rem S dr w → NumB h w L.r fd → NumC h w L.r fd δ δ₃ n →
      ∃ σ : Fin (h - w) → Equiv.Perm V, (∀ c, Decomp.IsCircuit (σ c)) ∧ (∀ x, Function.Injective fun c => σ c x) ∧
        ∀ c x, dr x (σ c x) ∨ S.fre x (σ c x) ∨ S.des x (σ c x) := by
  classical
  obtain ⟨δ₃, δ0, hE⟩ := extractionTheorem a' (B₃ + 1) D₃ (F₃ + 1) ha' (by linarith) hD (by linarith)
  refine ⟨δ₃, δ0, fun T nn => ?_⟩
  obtain ⟨n₁, hE⟩ := hE T nn
  obtain ⟨n₂, hdom⟩ := Absorb.sector_dominant a₃ a' B₃ D₃ F₃ δ ha hδ (ha'.trans hδ)
  refine ⟨max (max n₁ n₂) 1, fun n hn V U σ' _ _ _ _ _ _ L _ cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ S sd pt μ copies l dr w H N hl Pl hμ R B Nc => ?_⟩
  have g1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have g2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have g3 : 1 ≤ n := (le_max_right _ _).trans hn
  have hT := H.geo.pos
  obtain ⟨g, gT, hg⟩ := exists_groups T (hhf h w L.r fd) B.mono
  have htop := hhf_top h w L.r fd hT
  have hsub : hhf h w L.r fd (T - 1) ≤ hhf h w L.r fd 0 := B.le_zero (by omega)
  have haux := B.aux
  -- the special colours
  let x₀ : Fin (hhf h w L.r fd 0) := ⟨L.r, by omega⟩
  let x₂ : Fin (hhf h w L.r fd 0) := ⟨L.r + 1, by omega⟩
  let mn : Fin L.r → Fin (hhf h w L.r fd 0) := fun j => ⟨j, by have := j.2; omega⟩
  let co : Fin L.r → Fin 3 → Fin (hhf h w L.r fd 0) := fun j => ![x₀, mn j, x₂]
  have hx : x₀ ≠ x₂ := fun h => by have : L.r = L.r + 1 := congrArg Fin.val h; omega
  have h0 : ∀ j, x₀ ≠ mn j := fun j h => by have : L.r = j := congrArg Fin.val h; have := j.2; omega
  have h2 : ∀ j, x₂ ≠ mn j := fun j h => by have : L.r + 1 = j := congrArg Fin.val h; have := j.2; omega
  have hco : ∀ j, Function.Injective (co j) := by
    intro j i i' h
    fin_cases i <;> fin_cases i' <;> simp [co] at h ⊢
    exacts [h0 j h, hx h, h0 j h.symm, h2 j h.symm, hx h.symm, h2 j h]
  have grp : ∀ c : Fin (hhf h w L.r fd 0), L.r ≤ (c : ℕ) → (c : ℕ) < L.r + 2 → g c + 1 = T := by
    intro c c1 c2
    have a1 := (hg (T - 1) (by omega) c).2 (by omega)
    have a2 : ¬ T ≤ g c := fun h => by have := (hg T le_rfl c).1 h; omega
    omega
  have gx₀ := grp x₀ le_rfl (by simp only [x₀]; omega)
  have gx₂ := grp x₂ (by simp only [x₂]; omega) (by simp only [x₂]; omega)
  have gmn : ∀ j, T ≤ g (mn j) := fun j => (hg T le_rfl _).2 (by rw [htop]; exact j.2)
  have hgco : ∀ j i, T ≤ g (co j i) + 1 := by
    intro j i
    fin_cases i
    · exact gx₀.ge
    · exact (gmn j).trans (Nat.le_succ _)
    · exact gx₂.ge
  obtain ⟨σ, hσ⟩ := H.exists_factors N R B hg hco
  have fam := H.family N hl R hco hgco hσ
  have c1 : ∀ j : ℕ, j ≤ T → Nat.card {c // j ≤ g c} = hhf h w L.r fd j := fun j hj => card_ge (B.le_zero hj) (hg j hj)
  -- the extraction hypothesis
  have ext : ∀ j, (lam cell H.geo).Extraction g j ((lam cell H.geo).FreeArc g σ j) := by
    intro j
    have hj := j.2
    refine hE n g1 V _ L.K (lam cell H.geo) g σ fam j (fun s => ?_) ?_ ?_
    · rw [c1 j hj.le]
      have fr := H.free_arcs N R B hg hco hσ j
      have sec := H.fre_sec j s
      by_cases c : (j : ℕ) = 0
      · have h1 := hdom n g2 nn _ _ (fun (x : {x : (lam cell H.geo).Out j // suf (lam cell H.geo) j x = s}) (y : {y : (lam cell H.geo).In j // suf (lam cell H.geo) j y = s}) =>
          S.fre x.1.1 y.1.1) (fun x y => dr x.1.1 y.1.1) (fd j) (h - fd j - w) sec (fun x y h1 h2 => H.ds_not_fre (R.sub _ _ h2) h1) (fun x => ?_) (fun y => ?_) (Nc.small j c)
        · rw [show fd j + (h - fd j - w) = hhf h w L.r fd j by rw [c, hhf_zero]; have := B.deg j; omega] at h1
          refine (congrArg _ ?_).mp h1
          funext x y
          change ones _ x y / _ = ones _ x.1.1 y.1.1 / _
          congr 1
          refine ones_congr ?_
          rw [fr]
          exact ⟨fun h => ⟨x.1.2, h.imp id fun h => ⟨c, h⟩⟩, fun h => h.2.imp id fun h => h.2⟩
        · have hx : ((cell x.1.1).1 : ℕ) = j := x.1.2
          have h3 := H.rem_out R x.1.1
          rw [(wd_at H.geo _).1 j hx] at h3
          have h4 := sum_ones_row (fun (_ : Unit) (y : {y : (lam cell H.geo).In j // suf (lam cell H.geo) j y = s}) => dr x.1.1 y.1.1) ()
          refine h4.trans ?_
          rw [← Set.ncard_image_of_injective _ (Subtype.val_injective.comp Subtype.val_injective : Function.Injective fun y : {y : (lam cell H.geo).In j // suf (lam cell H.geo) j y = s} => (y.1.1 : V))]
          refine congrArg Nat.cast (Eq.trans (congrArg Set.ncard (a₂ := {y | dr x.1.1 y}) ?_) (by omega))
          ext y
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hy
            obtain ⟨k1, k2⟩ := H.ds_dec j hx (R.sub _ _ hy)
            refine ⟨⟨⟨y, k1⟩, ?_⟩, hy, rfl⟩
            rw [← x.2]; funext i
            change (cell y).2.1 i = (cell x.1.1).2.1 i
            rw [k2]; exact (pass_free j _).2 i i.2
        · have hy : ((cell y.1.1).1 : ℕ) = j + 1 := y.1.2
          have hK := H.geo.big
          have hp : (pd cell y.1.1 : ℕ) = j := by
            have : pd cell y.1.1 = ⟨j, by omega⟩ := pd_iff.2 (Fin.ext (by rw [val_next' H.K2 (by simp only; omega), hy]))
            rw [this]
          have h3 := H.rem_in R y.1.1
          rw [(wd_at H.geo _).1 j hp] at h3
          have h4 := sum_ones_col (fun (x : {x : (lam cell H.geo).Out j // suf (lam cell H.geo) j x = s}) (_ : Unit) => dr x.1.1 y.1.1) ()
          refine h4.trans ?_
          rw [← Set.ncard_image_of_injective _ (Subtype.val_injective.comp Subtype.val_injective : Function.Injective fun x : {x : (lam cell H.geo).Out j // suf (lam cell H.geo) j x = s} => (x.1.1 : V))]
          refine congrArg Nat.cast (Eq.trans (congrArg Set.ncard (a₂ := {x | dr x y.1.1}) ?_) (by omega))
          ext x
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hx
            have hx' : dr x y.1.1 := hx
            have k0 : ((cell x).1 : ℕ) = j := by
              rcases H.ds_stage (R.sub _ _ hx') with q | ⟨-, q⟩
              · rw [← q]; exact hp
              · omega
            obtain ⟨k1, k2⟩ := H.ds_dec j k0 (R.sub _ _ hx')
            refine ⟨⟨⟨x, k0⟩, ?_⟩, hx, rfl⟩
            rw [← y.2]; funext i
            change (cell x).2.1 i = (cell y.1.1).2.1 i
            rw [k2]; exact ((pass_free j _).2 i i.2).symm
      · rw [hhf_mid _ _ _ _ j c]
        have h1 := sec.mono g3 ha.le (show B₃ ≤ B₃ + 1 by linarith) le_rfl (show F₃ ≤ F₃ + 1 by linarith)
        refine (congrArg _ ?_).mp h1
        funext x y
        change ones _ x.1.1 y.1.1 / _ = ones _ x.1.1 y.1.1 / _
        congr 1
        refine ones_congr ?_
        rw [fr]
        exact ⟨fun h => ⟨x.1.2, .inl h⟩, fun h => h.2.elim id fun h => absurd h.1 c⟩
    · rw [c1 j hj.le, show Nat.card {c // (j : ℕ) < g c} = hhf h w L.r fd (j + 1) from c1 (j + 1) hj]
      exact Nc.ratio j hj
    · rw [show Nat.card {c // (j : ℕ) < g c} = hhf h w L.r fd (j + 1) from c1 (j + 1) hj]
      have a1 : hhf h w L.r fd T ≤ hhf h w L.r fd (j + 1) := by
        have : ∀ k, j + 1 + k ≤ T → hhf h w L.r fd (j + 1 + k) ≤ hhf h w L.r fd (j + 1) := by
          intro k
          induction k with
          | zero => exact fun _ => le_rfl
          | succ k ih => exact fun h => (B.mono (j + 1 + k) (by omega)).trans (ih (by omega))
        have := this (T - (j + 1)) (by omega)
        rwa [show (j : ℕ) + 1 + (T - (j + 1)) = T by omega] at this
      have := Nc.pos; omega
  -- the windows
  let pr : {c // T ≤ g c} → Fin L.r := fun c => ⟨c.1, by have := (hg T le_rfl c.1).1 c.2; omega⟩
  have hpr : ∀ c, mn (pr c) = c.1 := fun c => rfl
  obtain ⟨τ, t1, t2, t3⟩ := N.finish Pl hμ (Λ := lam cell H.geo) (g := g) (σ₀ := σ) (fun _ => rfl) (fun _ => rfl) hl fam ext pr
    (fun c c' h => Subtype.ext (Fin.ext (congrArg (fun j : Fin L.r => (j : ℕ)) h))) (fun c => .inr ⟨pr c, rfl⟩) (fun c i => by
      change (i : ℕ) < _
      have := H.geo.win (pr c); have := i.2; omega) hx gx₀ gx₂
    (fun c v hv => by
      have k := fun i => ((hσ (.win (pr c) i) v hv).1 _ rfl).2
      exact ⟨(k 0).symm, (k 1).symm, (k 2).symm⟩)
    (fun c v hv d d0 d1 d2 => by
      have hd : d ∈ CSet g co (.rest (pr c) : Pc T L.r) := by
        rintro ⟨i, hi⟩
        fin_cases i
        exacts [d0 hi.symm, d1 hi.symm, d2 hi.symm]
      have r := ((hσ (.rest (pr c)) v hv).1 d hd).2
      have hw := (show IsWin L (cell v).1 from ⟨pr c, hv⟩).ge H.geo
      rcases R.sub _ _ r with r | r
      · refine ⟨?_, fun i _ => ?_⟩
        · unfold sg'; rw [H.det_stage r, val_next' H.K2 hw.2]
        · rw [H.det_word r, passE_ord (by omega), Equiv.Perm.one_apply]
      · have := (H.skp_stage r).1; omega)
  have hh0 := hhf_zero h w L.r fd
  refine ⟨fun c => τ (Fin.cast hh0.symm c), fun c => t1 _, fun x c c' h => by
    have := t2 x h; exact Fin.ext (by simpa using congrArg Fin.val this), fun c x => ?_⟩
  obtain ⟨c', hc'⟩ := (t3 x _).1 ⟨_, rfl⟩
  rw [← hc']
  obtain ⟨π, ⟨p1, p2⟩, -⟩ := piece_unique H.geo g co hco c' ((cell x).1 : ℕ)
  have r := (hσ π x p2).1 c' p1
  rcases π with _ | j | j | ⟨j, i⟩ | j
  · exact .inl r.2
  · exact .inl r.2.2
  · exact r.2.elim (fun h => .inr (.inl h)) fun h => .inl h.2
  · exact .inr (.inr ((H.des_iff _ _).2 ⟨j, i, r⟩))
  · exact .inl r.2

end

end Decomp.Reserve
