module

public import Duplex.Initial.Moment
public import Duplex.Initial.Reserve
public import Duplex.Patch.Main
public import Duplex.Final.Assembly

@[expose] public section

/-!
# A patch for almost all centres

`patches` proves `Patches`: in each of the four cases of the selection, the removed cells which touch a centre can be replaced, for all
centres but few.
-/

namespace Duplex.Initial
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Duplex.Final Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)}

/-- **The initial roles**, in the four cases. -/
theorem exists_initial_roles {N₀ : ℕ} (hc : Case K N₀ E h F₀ I) (H : Setting K E η Q J h) (O : Output K hL E η Q J h F₀ I) (G : Signs O) :
    ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - E.u) ∧
      ∀ f ∈ O.last.F, f ∉ Bad → ∃ kept, (G.g.request f kept).Initial G.g.site E n := by
  have hs := Exps.sets N₀
  cases hc with
  | moment t h ψ hm =>
    refine initial_moment H hm.toDirection (hm.le.trans (H.large.mono ?_)) G.a_eq G.ball
    have h1 := hs.2.1
    have h2 : (Exps.first N₀).p ≤ 1 / 10 ^ 8 := by expo (Exps.first N₀)
    linarith
  | reserve he θ res hr => exact initial_reserve H hr G.a_eq G.ball
  | common he hK hr =>
    refine initial_common H (fun v => (hr v).le.trans_eq ?_) G.a_eq G.ball
    rw [hs.2.2.2.2.2.1]
  | rare he hK v hr => exact initial_rare H G.a_eq G.ball

/-- **The patches, in one square.** -/
theorem exists_patches {N₀ : ℕ} (hc : Case K N₀ E h F₀ I) (H : Setting K E η Q J h) (O : Output K hL E η Q J h F₀ I) (G : Signs O) :
    ∃ Bad : Finset (Cell n), (#Bad : ℝ) ≤ n ^ᵣ (2 - 4 / 5 * E.u) ∧ ∀ f ∈ O.last.F, f ∉ Bad → ∃ kept T,
      Patch.IsPatch G.g.site (G.g.request f kept).O E n O.sel.m T := by
  classical
  have hη := H.margin
  have hQ := top_le H
  obtain ⟨B₁, h1, h2⟩ := exists_initial_roles hc H O G
  obtain ⟨B₂, h3, h4⟩ := Exchange.exists_requests G.g H.large hη hQ
  refine ⟨B₁ ∪ B₂, ?_, fun f hf hfB => ?_⟩
  · have h5 : (#(B₁ ∪ B₂) : ℝ) ≤ #B₁ + #B₂ := by exact_mod_cast card_union_le _ _
    exact h5.trans (H.large.le_add h1 h3 (by expo E) (by expo E))
  · simp only [mem_union, not_or] at hfB
    obtain ⟨kept, h5⟩ := h2 f hf hfB.1
    obtain ⟨T, h6⟩ := Patch.exists_patch H.large hη (by linarith) G.g.site_valid (h4 f (by rw [O.F_eq]; exact hf) hfB.2 kept) h5
    exact ⟨kept, T, h6⟩

/-- **The statement `Patches`.** -/
theorem patches (N₀ : ℕ) : Patches N₀ :=
  ⟨fun _ => 0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ hc H O G => exists_patches hc H O G⟩

end

end Duplex.Initial
