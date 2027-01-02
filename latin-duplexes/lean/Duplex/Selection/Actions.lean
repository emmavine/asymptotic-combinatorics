module

public import Duplex.Selection.State
public import Duplex.Selection.Gain

@[expose] public section

/-!
# The four actions

If the list is not closed, a phase is added. If the test does not hold, a new test is chosen. If the space of the small lifts has
dimension at least three, the next layer begins. If this dimension is at most two and less than half of the centres have bounded
weights, the centres are replaced by those of the second alternative. In each case there is a valid state of larger rank.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {i : ℕ} {s : State L}

namespace Valid

/-- The list is closed for the layer `i`. -/
def Full (K : Core L) (E : Exps) (i : ℕ) (s : State L) : Prop :=
  Closed L (Selection.dom K s.P) s.φ s.p (n ^ᵣ (E.s i - E.b / 10)) (n ^ᵣ (1 + E.γ / 5))

variable (hv : Valid K E η i s) (H : Setting K E η Q J h)
include hv H

/-- The set `X₀` is kept inside one layer. -/
theorem same_X₀ : s.X₀ ⊆ s.P.X ∧ (#s.X₀ : ℝ) ≤ n ^ᵣ (E.s₀ + E.Δ + E.ε) ∧
    (#(s.P.X \ s.X₀) : ℝ) ≤ (rank n i s.p s.j s.t + 1) * n ^ᵣ (E.s i + cap E i + 12 * η) :=
  ⟨hv.budget.sub, hv.budget.card_X₀, hv.budget.card_X⟩

/-- **First action**: a new phase. -/
theorem add (hc : ¬ Full K E i s) : ∃ s', Valid K E η i s' ∧ Le s s' ∧ s'.X₀ = s.X₀ ∧
    rank n i s.p s.j s.t < rank n i s'.p s'.j s'.t := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hr : 0 < height E n := hL.pos _
  obtain ⟨A, θ, z, h1, h2, h3⟩ := hv.chain'.exists_extension hr hc
  obtain ⟨h4, h5, h6⟩ := hv.same_X₀ H
  have hs0 := E.le_s i
  refine hv.renew H le_rfl hv.layer (ΔR := {e ∈ Selection.dom K s.P | Disjoint (latin L e) A ∧ ¬ ‖cellSum (latin L) θ e‖ ≤ height E n})
    (ΔX := A) (t := 0) (filter_subset _ _) (fun e he h7 h8 => mem_filter.mpr ⟨he, h8, ?_⟩) h2 ?_ (Nat.le_succ _)
    (fun j hj => Function.update_of_ne hj.ne _ _) (fun j hj => Function.update_of_ne hj.ne _ _) (Nat.zero_le _) (fun T => ?_)
    (rank_lt (hv.tests H) (.inl (by omega))) ?_ (h1.trans (hL.mono (by expo E))) h4 h5 h6
  · push_cast
    linarith [hv.length H]
  · rw [pow_zero, one_mul]
    exact T.size_ge (H.sized (by push_cast; linarith [hv.length H]) h2)
  · rw [height, hL.pow, ← le_div_iff₀ (hL.pos _), hL.div] at h3
    exact h3.trans (hL.mono (by push_cast; expo E))
  · by_contra h9
    exact h7 (mem_filter.mpr ⟨he, h8, h9⟩)

/-- **Second action**: a new test. -/
theorem retest (hT : ¬ s.T.Holds (Selection.dom K s.P)) : ∃ s', Valid K E η i s' ∧ Le s s' ∧ s'.X₀ = s.X₀ ∧
    rank n i s.p s.j s.t < rank n i s'.p s'.j s'.t := by
  have hL := H.large
  obtain ⟨h4, h5, h6⟩ := hv.same_X₀ H
  refine hv.renew H le_rfl hv.layer (ΔR := ∅) (ΔX := ∅) (t := s.t + 1) subset_rfl (fun e he _ _ => he) hv.chain'
    (by linarith [hv.length H]) le_rfl (fun _ _ => rfl) (fun _ _ => rfl) (Nat.succ_le_succ (hv.tests H)) (fun T => ?_)
    (rank_lt (hv.tests H) (.inr ⟨rfl, Nat.lt_succ_self _⟩)) (by simpa using (hL.pos _).le) (by simpa using (hL.pos _).le) h4 h5 h6
  refine le_trans ?_ (s.T.restart (H.sized (by linarith [hv.length H]) hv.chain) hv.sub_C₀ hT T)
  rw [pow_succ]
  linarith [hv.size]

/-- **Third action**: the next layer. -/
theorem next (hi : i < E.top) (h0 : i = 0 → s.X₀ = ∅) : ∃ s', Valid K E η (i + 1) s' ∧ Le s s' ∧
    s'.X₀ = (if i = 0 then s.P.X else s.X₀) := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  obtain ⟨h4, h5, h6⟩ := hv.same_X₀ H
  have hr : rank n i s.p s.j s.t < rank n (i + 1) s.p s.j 0 := rank_lt (hv.tests H) (.inl (by omega))
  obtain ⟨s', h7, h8, h9, -⟩ := hv.renew H (Nat.le_succ i) hi (X₀ := if i = 0 then s.P.X else s.X₀) (ΔR := ∅) (ΔX := ∅) (t := 0)
    subset_rfl (fun e he _ _ => he) hv.chain' (by linarith [hv.length H]) le_rfl (fun _ _ => rfl) (fun _ _ => rfl) (Nat.zero_le _)
    (fun T => by
      rw [pow_zero, one_mul]
      exact T.size_ge (H.sized (by linarith [hv.length H]) hv.chain')) hr (by simpa using (hL.pos _).le)
    (by simpa using (hL.pos _).le) (by split_ifs; exacts [subset_rfl, h4]) (by
      split_ifs with h10
      · subst h10
        have h11 := H.rank_le hv.layer (by linarith [hv.length H] : (s.p : ℝ) ≤ 4 * Real.log n + 1) hv.cuts ((hv.tests H).trans (Nat.le_succ _))
        rw [h0 rfl, sdiff_empty] at h6
        refine h6.trans (hL.le_mul h11 le_rfl (hL.pos _).le ?_)
        rw [E.s_zero, cap, if_pos rfl]
        expo E
      · exact h5) (by
      split_ifs with h10
      · rw [sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero]
        have := hL.pos (E.s (i + 1) + cap E (i + 1) + 12 * η)
        positivity
      · refine h6.trans (mul_le_mul_of_nonneg_left (hL.mono ?_) (by positivity))
        have := E.s_mono (Nat.le_succ i)
        rw [cap, if_neg h10, cap, if_neg (Nat.succ_ne_zero i)]
        linarith)
  exact ⟨s', h7, h8, h9⟩

/-- **Fourth action**: a reduction of the centres. -/
theorem reduce (hT : s.T.Holds (Selection.dom K s.P))
    (hd : Module.finrank ℝ (small K E s.P s.δ s.p) ≤ 2)
    (hD : Plan.Drop L s.P.F (side K s.P) (main K s.P) (extra K s.P) (n ^ᵣ E.l) (small K E s.P s.δ s.p)) :
    ∃ s', Valid K E η i s' ∧ Le s s' ∧ s'.X₀ = s.X₀ ∧ rank n i s.p s.j s.t < rank n i s'.p s'.j s'.t := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hP := hv.budget.sizes
  obtain ⟨z, hz, m, F', h1, h2, h3, h4, h5, -, h6, h7⟩ := hD
  obtain ⟨hx, hx', hx''⟩ := hv.same_X₀ H
  have hj := hv.reductions H
  have hr : rank n i s.p s.j s.t < rank n i s.p (s.j + 1) s.t := rank_lt (hv.tests H) (.inl (by omega))
  -- the number of centres
  have hF : n ^ᵣ (2 - 4 ^ (s.j + 1 + 1) * E.p) ≤ #F' := by
    have h8 : E.p ≤ 4 ^ (s.j + 1) * E.p := le_mul_of_one_le_left E.rel.1.le (one_le_pow₀ (by norm_num))
    have h9 := hL.ge_pow 3 (hv.card_F H) le_rfl
    have h10 := hL.npow 4
    have h11 : n ^ᵣ (2 - 4 ^ (s.j + 1 + 1) * E.p) * (65536 * (n : ℝ) ^ 4) ≤ (#s.P.F : ℝ) ^ 3 := by
      refine le_trans ?_ h9
      rw [h10, mul_left_comm, hL.mul]
      refine hL.absorb (by linarith [H.Q_large]) ?_
      rw [pow_succ 4 (s.j + 1)]
      push_cast
      linarith
    have h12 : (0 : ℝ) < 65536 * (n : ℝ) ^ 4 := by have := hL.n_pos; positivity
    exact le_of_mul_le_mul_right (by linarith : n ^ᵣ (2 - 4 ^ (s.j + 1 + 1) * E.p) * (65536 * (n : ℝ) ^ 4) ≤ #F' * (65536 * (n : ℝ) ^ 4)) h12
  obtain ⟨P', h8, h9, h10, h11⟩ := hv.budget.step H le_rfl hr (H.rank_le hv.layer (by linarith [hv.length H]) hj
    ((hv.tests H).trans (Nat.le_succ _))) hj hx hx' hx'' (ΔR := ∅) (ΔX := ∅) (by simpa using (hL.pos _).le)
    (by simpa using (hL.pos _).le) h1 (by
      have := hL.pos (2 - E.u + η)
      have h12 : 0 ≤ (rank n i s.p s.j s.t : ℝ) * n ^ᵣ (2 - E.u + η) := by positivity
      linarith)
  have hsub : dom K P' ⊆ Selection.dom K s.P := dom_mono (h10.trans h1) (h8 ▸ subset_union_left) (subset_union_left.trans h9)
  -- the norm drops
  have hlow := plane_large hP H hv.chain' hz h3
  have hdrop := drop_ratio H (drop_small hP H h5 h6 hsub h7 fun e he he' => by
    obtain ⟨h12, h13⟩ := mem_dom.mp he
    have h14 : e ∉ K.H := fun h => he' (mem_main.mpr ⟨h, (mem_dom.mp (hsub he)).1⟩)
    obtain ⟨f, hf, h15⟩ := h13.resolve_left h14
    refine (h11.sizes.many_centres H (mem_side.mpr ⟨h14, h12, f, hf, h15⟩)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg h10 fun _ _ _ => Plan.common_nonneg _ _) hlow
  obtain ⟨ζ, y, h12, h13, h14⟩ := exists_multiples (hv.stage H) H.cuts_le hv.chain s.T (E.le_s i) hv.kept hT hd hz
    ((hL.pos _).trans_le hlow) hsub hdrop
  exact ⟨⟨P', s.X₀, s.φ, s.δ, s.p, s.C₀, s.T, s.t, s.j + 1⟩,
    ⟨hv.layer, hj, h11, hv.chain, hsub.trans hv.kept, hv.size,
      Spread.extend H (hP.frame_valid H) hsub hj hv.spread h12 h13 h14⟩,
    ⟨h10.trans h1, h8 ▸ subset_union_left, subset_union_left.trans h9, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl, hr⟩

end Valid

end

end Duplex.Selection
