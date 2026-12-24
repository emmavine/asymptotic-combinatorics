module

public import HamiltonDecompositions.TaylorMoment

/-!
# Hamilton cycles which contain a family of edges, in terms of the half-edges

A family of distinct edges is contained in a Hamilton cycle only if the degrees are at most two and if no part of the
family is a union of cycles (`OkH`). Then the number of the Hamilton cycles is given by `Forest.card_forest`.
-/

@[expose] public section

namespace HamiltonDecompositions.Taylor

open Finset
open OneFactorizations (regs)
open TwoFactorizations.TFC
open TwoFactorizations.Taylor (Dis Ok oth oth_fst oth_oth dgr ends hg hg_adj nb_hg nb_hg_x dgr_pos card_ends handshake hg_le_iff
  count_ok count_not_ok card_half dgr_comp ok_comp nb D2 mem_D2)
open HamiltonDecompositions.Forest
open scoped Classical

noncomputable section

variable {N i : ℕ} {γ δ : Type*}

/-- Distinct edges, degrees at most two, and no union of cycles. -/
def OkH (x : Fin i × Fin 2 → γ) (S : Finset (Fin i)) : Prop :=
  Ok x S ∧ ∀ T ⊆ S, T.Nonempty → ∃ a : Fin i × Fin 2, a.1 ∈ T ∧ dgr x T a ≠ 2

theorem okH_comp {φ : γ → δ} (hφ : Function.Injective φ) (x : Fin i × Fin 2 → γ) (S) : OkH (φ ∘ x) S ↔ OkH x S := by
  unfold OkH
  simp only [ok_comp hφ, dgr_comp hφ]

variable {x : Fin i × Fin 2 → Fin N} {S : Finset (Fin i)}

/-- `dgr` with the decidability instance of `Fin N`. -/
theorem dgr_eq (x : Fin i × Fin 2 → Fin N) (S : Finset (Fin i)) (a : Fin i × Fin 2) :
    dgr x S a = (univ.filter fun b : Fin i × Fin 2 => b.1 ∈ S ∧ x b = x a).card := by unfold dgr; congr!

theorem dg_hg (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hd : Dis x S) (a : Fin i × Fin 2) : dg (hg x S) (x a) = dgr x S a := by
  have := nb_hg_x hx hd a
  rw [← this]; rfl

theorem dg_hg_le (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hS : Ok x S) (z : Fin N) : dg (hg x S) z ≤ 2 := by
  by_cases h : 0 < dg (hg x S) z
  · obtain ⟨y, hy⟩ := dg_pos.1 h
    obtain ⟨a, h1, rfl, _⟩ := (hg_adj hx).1 hy
    rw [dg_hg hx hS.1]; exact hS.2 a h1
  · omega

/-- The graph of a good family is a linear forest. -/
theorem hg_acyclic (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hS : OkH x S) : (hg x S).IsAcyclic := by
  intro v c hc
  set T := S.filter fun e => c.toSubgraph.Adj (x (e, 0)) (x (e, 1)) with hT
  have hTa : ∀ a : Fin i × Fin 2, a.1 ∈ T ↔ a.1 ∈ S ∧ c.toSubgraph.Adj (x a) (x (oth a)) := by
    rintro ⟨e, k⟩
    rw [hT, mem_filter]
    refine and_congr_right fun _ => ?_
    fin_cases k
    · exact Iff.rfl
    · exact ⟨fun h => h.symm, fun h => h.symm⟩
  -- two half-edges at every vertex of the cycle
  have two : ∀ z ∈ c.support, ∃ b b' : Fin i × Fin 2, b ≠ b' ∧ (b.1 ∈ T ∧ x b = z) ∧ b'.1 ∈ T ∧ x b' = z := by
    intro z hz
    obtain ⟨p, q, hpq, hset⟩ := Set.ncard_eq_two.1 (hc.ncard_neighborSet_toSubgraph_eq_two hz)
    have hp : c.toSubgraph.Adj z p := by
      have : p ∈ c.toSubgraph.neighborSet z := by rw [hset]; simp
      exact this
    have hq : c.toSubgraph.Adj z q := by
      have : q ∈ c.toSubgraph.neighborSet z := by rw [hset]; simp
      exact this
    obtain ⟨b, h1, h2, h3⟩ := (hg_adj hx).1 hp.adj_sub
    obtain ⟨b', h1', h2', h3'⟩ := (hg_adj hx).1 hq.adj_sub
    refine ⟨b, b', ?_, ⟨(hTa b).2 ⟨h1, by rw [h2, h3]; exact hp⟩, h2⟩, (hTa b').2 ⟨h1', by rw [h2', h3']; exact hq⟩, h2'⟩
    rintro rfl
    exact hpq (h3.symm.trans h3')
  have hne : T.Nonempty := by
    obtain ⟨b, _, _, h, _⟩ := two v c.start_mem_support
    exact ⟨_, h.1⟩
  obtain ⟨a, ha, h2⟩ := hS.2 T (filter_subset _ _) hne
  apply h2
  have hz : x a ∈ c.support := by
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph]
    exact c.toSubgraph.edge_vert ((hTa a).1 ha).2
  obtain ⟨b, b', hbb, h3, h4⟩ := two (x a) hz
  refine le_antisymm ?_ ?_
  · refine le_trans ?_ (hS.1.2 a ((hTa a).1 ha).1)
    rw [dgr_eq, dgr_eq]
    refine card_le_card fun b hb => ?_
    obtain ⟨_, h5, h6⟩ := mem_filter.1 hb
    exact mem_filter.2 ⟨mem_univ _, ((hTa b).1 h5).1, h6⟩
  · rw [← card_pair hbb, dgr_eq]
    refine card_le_card fun z hz => ?_
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [mem_filter.2 ⟨mem_univ _, h3⟩, mem_filter.2 ⟨mem_univ _, h4⟩]

/-- **The counting formula** for a good family: `2^(p+q) (N-|S|-1)!` for `p + q` paths. -/
theorem count_okH (hN : 3 ≤ N) (hk : S.card + 1 ≤ N) (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hS : OkH x S) :
    ∃ p q : ℕ, (ends 1 x S).card = 2 * p ∧ (ends 2 x S).card = 2 * q ∧
      2 * ((hams N).filter fun F => ∀ e ∈ S, F.Adj (x (e, 0)) (x (e, 1))).card =
        2 ^ (p + q) * (N - S.card - 1).factorial := by
  have hd := hS.1.1
  obtain ⟨p, q, hp, hq, _⟩ := count_ok hx hS.1
  refine ⟨p, q, hp, hq, ?_⟩
  have h2 := dg_hg_le hx hS.1
  have hh := handshake hx hS.1
  have e1 := card_ends hx hd 1
  have e2 := card_ends hx hd 2
  have hV1 : (V (hg x S) 1).card = 2 * (p + q) := by
    have : V (hg x S) 1 = (univ.filter fun z => nb (hg x S) z = 1 ∧ ∃ y, (hg x S).Adj z y ∧ nb (hg x S) y = 1) ∪
        univ.filter fun z => nb (hg x S) z = 1 ∧ ∃ y, (hg x S).Adj z y ∧ nb (hg x S) y = 2 := by
      ext z
      rw [mem_V, mem_union, mem_filter, mem_filter]
      constructor
      · intro h
        obtain ⟨y, hy⟩ := dg_pos.1 (by omega : 0 < dg (hg x S) z)
        have h3 : 0 < dg (hg x S) y := dg_pos.2 ⟨_, hy.symm⟩
        have h4 := h2 y
        have : dg (hg x S) y = 1 ∨ dg (hg x S) y = 2 := by omega
        rcases this with h5 | h5
        · exact Or.inl ⟨mem_univ _, h, y, hy, h5⟩
        · exact Or.inr ⟨mem_univ _, h, y, hy, h5⟩
      · rintro (h | h)
        exacts [h.2.1, h.2.1]
    rw [this, card_union_of_disjoint, e1, e2, hp, hq]
    · ring
    · rw [Finset.disjoint_left]
      intro z h3 h4
      obtain ⟨_, a1, y, a2, a3⟩ := mem_filter.1 h3
      obtain ⟨_, _, y', b2, b3⟩ := mem_filter.1 h4
      have a1' : dg (hg x S) z = 1 := a1
      have : y = y' := card_le_one.1 a1'.le _ (mem_filter.2 ⟨mem_univ _, a2⟩) _ (mem_filter.2 ⟨mem_univ _, b2⟩)
      rw [this, b3] at a3
      omega
  have hV2 : (V (hg x S) 2).card = (D2 (hg x S)).card := by
    refine congrArg card (ext fun z => ?_)
    rw [mem_V, mem_D2]; rfl
  obtain ⟨_, c2⟩ := counts h2
  have key := card_forest hN (N - S.card - 1) S.card (p + q) (hg x S) (hg_acyclic hx hS) h2 (by omega) (by omega) hV1
  rw [← key]
  congr 1
  unfold cH
  exact congrArg card (filter_congr fun F _ => (hg_le_iff hx F).symm)

/-- No Hamilton cycle contains a bad family. -/
theorem count_not_okH (hk : S.card < N) (hx : ∀ e, x (e, 0) ≠ x (e, 1)) (hd : Dis x S) (hS : ¬OkH x S) :
    ((hams N).filter fun F => ∀ e ∈ S, F.Adj (x (e, 0)) (x (e, 1))).card = 0 := by
  by_cases hok : Ok x S
  swap
  · refine Nat.le_zero.1 ((card_le_card fun F hF => ?_).trans (count_not_ok hx hd hok).le)
    obtain ⟨h1, h2⟩ := mem_filter.1 hF
    exact mem_filter.2 ⟨hams_sub h1, h2⟩
  rw [card_eq_zero, filter_eq_empty_iff]
  intro C hC hCS
  apply hS
  refine ⟨hok, fun T hTS hT => ?_⟩
  by_contra hcon
  push Not at hcon
  have hdT : Dis x T := fun e he e' he' h => hd e (hTS he) e' (hTS he') h
  have hle : hg x T ≤ C := (hg_le_iff hx C).2 fun e he => hCS e (hTS he)
  set U : Finset (Fin N) := (univ.filter fun a : Fin i × Fin 2 => a.1 ∈ T).image x with hU
  have hstab : ∀ z ∈ U, ∀ w, C.Adj z w → w ∈ U := by
    intro z hz w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
    have ha := (mem_filter.1 ha).2
    have h3 : dg C (x a) ≤ dg (hg x T) (x a) := by rw [dg_ham hC, dg_hg hx hdT, hcon a ha]
    obtain ⟨b, h4, _, rfl⟩ := (hg_adj hx).1 (adj_of_dg hle h3 hw)
    exact mem_image.2 ⟨oth b, mem_filter.2 ⟨mem_univ _, h4⟩, rfl⟩
  have hne : U.Nonempty := by
    obtain ⟨e, he⟩ := hT
    exact ⟨x (e, 0), mem_image.2 ⟨(e, 0), mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩⟩
  have hall : U = univ := by
    obtain ⟨u, hu⟩ := hne
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨p⟩ := (mem_hams.1 hC).2.preconnected u v
    have : ∀ (a b : Fin N), C.Walk a b → a ∈ U → b ∈ U := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (hstab _ ha _ h)
    exact this u v p hu
  have h5 : (univ.filter fun a : Fin i × Fin 2 => a.1 ∈ T).card = ∑ z ∈ U, 2 := by
    rw [card_eq_sum_card_image x]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
    rw [filter_filter, ← dgr_eq]
    exact hcon a (mem_filter.1 ha).2
  rw [card_half, sum_const, hall, card_univ, Fintype.card_fin, smul_eq_mul] at h5
  have := card_le_card hTS
  omega

end

end HamiltonDecompositions.Taylor
