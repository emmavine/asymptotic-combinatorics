module

public import Decomp.Reserve.Finish
public import Decomp.Reserve.Absorb

@[expose] public section

/-!
# The absorption property

`absorbs_of_skel`: a reserve with the properties `Skel` absorbs every balanced graph of the rest of the host. This is the combinatorial half of the theorem on the reserve (Theorem 4.4 of the article).
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Decomp.Sector Decomp.Thin Decomp.Place Decomp.Net Decomp.Extract

noncomputable section

variable {V U : Type} {T : ℕ} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] {L : Layout T} [NeZero L.K] {cell : V → L.Cell}
  {levU : U → Fin L.K × Word T} {G : SimpleGraph V} {mt : Fin 3 → V → V} {e : ℕ} {z₀ : Word T} {h b p : ℕ} {fd : Fin T → ℕ}
  {a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ : ℝ} {nn : ℕ → ℕ} {n : ℕ} {S : Sk V U p} {copies : L.Ty → Finset (Commutator.Vertex → V)} {l : Fin T}

namespace Skel

variable (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S)
include H

/-- **The in-degree of the reserve.** -/
theorem all_in (N : Network G cell copies l mt) (hf : ∀ j, fd j ≤ h) (h3 : 3 ≤ h) (y : V) : {x | S.all x y}.ncard = h + b := by
  have e1 : {x | S.all x y} = ({x | S.ds x y} ∪ ({x | S.fre x y} ∪ {x | S.des x y})) ∪ {x | S.bck x y} := rfl
  have dj : Disjoint {x | S.ds x y} ({x | S.fre x y} ∪ {x | S.des x y}) := by
    rw [Set.disjoint_left]
    rintro x hx (hx' | hx')
    exacts [H.ds_not_fre hx hx', H.ds_not_des hx hx']
  rw [e1, Set.ncard_union_eq (Set.disjoint_left.2 fun x hx hx' => H.fwd_bck x y hx hx') (Set.toFinite _) (Set.toFinite _), H.bck_in,
    Set.ncard_union_eq dj (Set.toFinite _) (Set.toFinite _), H.ds_in y (pd cell y) (pd_iff.1 rfl)]
  congr 1
  have big := H.geo.big
  have fs : ∀ x, S.fre x y → ((pd cell y : ℕ)) = (cell x).1 := fun x h => by rw [H.fre_stage h]
  have ds : ∀ x, S.des x y → IsWin L (pd cell y) := fun x h => by
    obtain ⟨j, i, h1, h2⟩ := (H.des_iff _ _).1 h
    rw [← h2, H.des_stage N h1]; exact ⟨j, h1⟩
  have noF : T ≤ (pd cell y : ℕ) → {x | S.fre x y} = ∅ := fun hy => Set.eq_empty_iff_forall_notMem.2 fun x hx => by
    obtain ⟨j, h1, -⟩ := H.fre_lv x y hx
    have := fs x hx; have := j.2; omega
  have noD : ¬ IsWin L (pd cell y) → {x | S.des x y} = ∅ := fun hy => Set.eq_empty_iff_forall_notMem.2 fun x hx => hy (ds x hx)
  unfold wd
  split_ifs with c1 c2
  · have hy : ((cell y).1 : ℕ) = (⟨_, c1⟩ : Fin T) + 1 := by rw [pd_iff.1 (rfl : pd cell y = pd cell y), val_next' H.K2 (by omega)]
    rw [noD fun hw => by have := hw.ge H.geo; omega, Set.union_empty, H.fre_in y ⟨_, c1⟩ hy]
    have := hf ⟨_, c1⟩; omega
  · obtain ⟨j, hj⟩ := c2
    choose x hx hxy using fun i => H.win_surj N hj i (pd_iff.1 (rfl : pd cell y = pd cell y))
    have hW : ∀ i, InWin L j (cell (x i)).1 := fun i => by rw [hx i]; exact hj
    have : {x | S.des x y} = Set.range x := by
      ext z
      constructor
      · intro hz
        obtain ⟨j', i, h1, h2⟩ := (H.des_iff _ _).1 hz
        have h4 : pd cell y = (cell z).1 := by rw [← h2, H.des_stage N h1]
        have h5 : InWin L j' (pd cell y) := by rw [h4]; exact h1
        obtain rfl := InWin.unique hj h5
        exact ⟨i, N.inj j _ _ (hW i) h1 i ((hxy i).trans h2.symm)⟩
      · rintro ⟨i, rfl⟩; exact (H.des_iff _ _).2 ⟨j, i, hW i, hxy i⟩
    have inj : Function.Injective x := fun i i' h => N.disj j (x i) (hW i) (by
      simp only; rw [hxy i, h, hxy i'])
    rw [noF (by omega), Set.empty_union, this, Decomp.ncard_range_injective inj, Nat.card_fin]; omega
  · rw [noF (by omega), noD c2]; simp

/-- The reserve is a regular oriented subgraph of the host. -/
theorem balanced (N : Network G cell copies l mt) (hf : ∀ j, fd j ≤ h) (h3 : 3 ≤ h) : Balanced G (h + b) S.all :=
  ⟨H.adj, H.anti, H.all_out N.disj hf h3, H.all_in N hf h3⟩

end Skel

/-- **The absorption property.** The exponents: `(a₂, B₂, D₂, F₂)` for the private sectors, `(a₃, B₃, D₃, F₃)` for the free parts; `δ` compares the deterministic part
and the free part at the first decisive transition. -/
theorem absorbs_of_skel (a₃ a' B₃ D₃ F₃ δ : ℝ) (ha' : 0 < a') (haa : a' < a₃) (hδ : a' < δ) (hB₃ : 0 ≤ B₃) (hD₃ : 0 < D₃) (hF₃ : 0 ≤ F₃) : ∃ δ₃ : ℝ, 0 < δ₃ ∧
    ∀ (a₂ B₂ D₂ F₂ β θ C₀ : ℝ), 0 < a₂ → a₂ ≤ 1 / 4 → 0 ≤ B₂ → 0 < D₂ → 0 ≤ F₂ → 0 < β → β < a₂ / 1000 → 0 ≤ θ → θ < β → 4 ≤ C₀ →
    ∀ (T : ℕ) (nn : ℕ → ℕ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V U σ' : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype σ'] [DecidableEq σ'] (L : Layout T) [NeZero L.K] (cell : V → L.Cell)
      (levU : U → Fin L.K × Word T) (G : SimpleGraph V) (mt : Fin 3 → V → V) (e : ℕ) (z₀ : Word T) (h b p q : ℕ) (fd : Fin T → ℕ) (S : Sk V U p)
      (sd : ℕ → σ') (pt : V → σ') (μ : (Commutator.Vertex → V) → ℝ) (copies : L.Ty → Finset (Commutator.Vertex → V)) (l : Fin T),
      Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S → Network G cell copies l mt → (∀ i, i ≤ l) → Placed (L.plan sd) pt μ cell copies →
      (∀ φ, μ φ ≠ 0 → Function.Injective φ) → NumA a₂ β θ C₀ n (L.K * 3 ^ T) (Fintype.card U) L.t q b p h → NumB h (p - (q + b)) L.r fd →
      NumC h (p - (q + b)) L.r fd δ δ₃ n → Absorbs G (h + b) q S.all := by
  obtain ⟨δ₃, δ0, h2⟩ := second_phase a₃ a' B₃ D₃ F₃ δ ha' haa hδ hB₃ hD₃ hF₃
  refine ⟨δ₃, δ0, fun a₂ B₂ D₂ F₂ β θ C₀ ha ha1 hB hD hF hβ hβa hθ hθβ hC T nn => ?_⟩
  obtain ⟨n₂, h2⟩ := h2 T nn
  obtain ⟨n₁, h1⟩ := first_phase a₂ B₂ D₂ F₂ β θ C₀ ha ha1 hB hD hF hβ hβa hθ hθβ nn hC
  refine ⟨max n₁ n₂, fun n hn V U σ' _ _ _ _ _ _ L _ cell levU G mt e z₀ h b p q fd S sd pt μ copies l H N hl Pl hμ NA NB NC Q hQ => ?_⟩
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := h1 n ((le_max_left _ _).trans hn) V U T L cell levU G mt e z₀ h b p q fd a₃ B₃ D₃ F₃ S H NA Q hQ
  set w := p - (q + b) with hw
  let dr : V → V → Prop := fun x y => S.ds x y ∧ ∀ c, σ c x ≠ y
  have R : Rem S dr w := ⟨fun x y h => h.1, s4, s5⟩
  obtain ⟨τ, t1, t2, t3⟩ := h2 n ((le_max_right _ _).trans hn) V U σ' L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ S sd pt μ copies l dr w H N hl Pl hμ R NB NC
  have a1 := NA.ap
  have a2 := NA.ph
  have h3 := NB.three
  have hf : ∀ j, fd j ≤ h := fun j => by have := NB.deg j; omega
  have hR := H.balanced N hf (by omega)
  have card : p + (h - w) = q + (h + b) := by omega
  let ε : Fin (q + (h + b)) ≃ Fin p ⊕ Fin (h - w) := (finCongr card.symm).trans finSumFinEquiv.symm
  let ω : Fin p ⊕ Fin (h - w) → Equiv.Perm V := Sum.elim σ τ
  have cross : ∀ c c' x, σ c x ≠ τ c' x := by
    intro c c' x he
    have r1 := s3 c x
    have r2 := t3 c' x
    rw [← he] at r2
    have key : S.fre x (σ c x) ∨ S.des x (σ c x) → False := by
      intro h
      have ha : S.fwd x (σ c x) := .inr h
      rcases r1 with r1 | r1 | r1
      · exact (hQ.sub _ _ r1).2.1 (.inl ha)
      · exact H.fwd_bck _ _ ha r1
      · exact h.elim (H.ds_not_fre r1) (H.ds_not_des r1)
    rcases r2 with r2 | r2
    · exact r2.2 c rfl
    · exact key r2
  have inj : ∀ x, Function.Injective fun c => ω (ε c) x := by
    intro x c c' h
    apply ε.injective
    simp only at h
    generalize ε c = i at h ⊢
    generalize ε c' = i' at h ⊢
    rcases i with i | i <;> rcases i' with i' | i'
    · exact congrArg _ (s2 x h)
    · exact absurd h (cross i i' x)
    · exact absurd h.symm (cross i' i x)
    · exact congrArg _ (t2 x h)
  have arcs : ∀ c x, Q x (ω (ε c) x) ∨ S.all x (ω (ε c) x) := by
    intro c x
    generalize ε c = i
    rcases i with i | i
    · rcases s3 i x with r | r | r
      exacts [.inl r, .inr (.inr r), .inr (.inl (.inl r))]
    · rcases t3 i x with r | r
      exacts [.inr (.inl (.inl r.1)), .inr (.inl (.inr r))]
  refine ⟨fun c => ω (ε c), fun c => ?_, inj, fun x y => ⟨?_, fun hy => ?_⟩⟩
  · simp only
    generalize ε c = i
    rcases i with i | i
    exacts [s1 i, t1 i]
  · rintro ⟨c, rfl⟩; exact arcs c x
  · have eq : Set.range (fun c => ω (ε c) x) = {y | Q x y} ∪ {y | S.all x y} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ ⟨c, rfl⟩; exact arcs c x
      · rw [Decomp.ncard_range_injective (inj x), Nat.card_fin]
        refine (Set.ncard_union_le _ _).trans ?_
        rw [hQ.out, hR.out]
    have : y ∈ ({y | Q x y} ∪ {y | S.all x y} : Set V) := hy
    rw [← eq] at this
    exact this

end

end Decomp.Reserve
