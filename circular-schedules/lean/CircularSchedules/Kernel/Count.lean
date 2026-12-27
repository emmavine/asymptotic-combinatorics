module

public import CircularSchedules.Statement
public import HamiltonDecompositions.HamForest

/-!
# Matchings which contain prescribed edges and form one cycle with a given matching

`con σ τ`: the union of the matchings `σ`, `τ` is connected (then it is a Hamiltonian cycle). With `N = 2n` and `a`
prescribed disjoint edges `T`, a matching `σ` has at most `2^(n-a-1) (n-a-1)!` connected partners containing `T`, with
equality for `T = ∅`.
-/

@[expose] public section

namespace CircularSchedules.Kernel
open Finset Equiv Sequential HamiltonDecompositions HamiltonDecompositions.Forest
open scoped Classical

noncomputable section

variable {N : ℕ} {σ τ : Perm (Fin N)} {T : Finset (Fin N × Fin N)}

/-- The union of two matchings is connected. -/
def con (σ τ : Perm (Fin N)) : Prop := (twoRounds σ τ).Connected

lemma adj_iff (hσ : IsMatching σ) (hτ : IsMatching τ) {u v : Fin N} : (twoRounds σ τ).Adj u v ↔ σ u = v ∨ τ u = v := by
  rw [twoRounds, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact h
    · exact .inl (by rw [← h, hσ.2])
    · exact .inr (by rw [← h, hτ.2])
  · rintro (h | h)
    · exact ⟨fun q => hσ.1 u (h.trans q.symm), .inl (.inl h)⟩
    · exact ⟨fun q => hτ.1 u (h.trans q.symm), .inl (.inr h)⟩

lemma con_comm : con σ τ ↔ con τ σ := by
  have : twoRounds σ τ = twoRounds τ σ := by unfold twoRounds; congr 1; funext u v; exact propext or_comm
  unfold con; rw [this]

/-- A set closed under both matchings is everything. -/
lemma con_closed (h : con σ τ) (hσ : IsMatching σ) (hτ : IsMatching τ) (S : Set (Fin N)) {v : Fin N} (hv : v ∈ S)
    (h1 : ∀ u ∈ S, σ u ∈ S) (h2 : ∀ u ∈ S, τ u ∈ S) (w : Fin N) : w ∈ S := by
  obtain ⟨p⟩ := h.preconnected v w
  induction p with
  | nil => exact hv
  | cons hadj _ ih =>
    refine ih ?_
    rcases (adj_iff hσ hτ).1 hadj with q | q
    · exact q ▸ h1 _ hv
    · exact q ▸ h2 _ hv

lemma con_ne (hN : 3 ≤ N) (h : con σ τ) (hσ : IsMatching σ) (hτ : IsMatching τ) (v : Fin N) : σ v ≠ τ v := by
  intro q
  have cl := con_closed h hσ hτ {v, σ v} (v := v) (by simp) (by
    rintro u (rfl | rfl)
    · simp
    · simp [hσ.2]) (by
    rintro u (rfl | rfl)
    · simp [← q]
    · rw [q, hτ.2]; simp)
  have : (univ : Finset (Fin N)) ⊆ {v, σ v} := fun w _ => by simpa using cl w
  have := card_le_card this
  rw [card_univ, Fintype.card_fin] at this
  have := this.trans (card_le_two)
  omega

lemma mem_hams (hN : 3 ≤ N) (h : con σ τ) (hσ : IsMatching σ) (hτ : IsMatching τ) : twoRounds σ τ ∈ hams N := by
  refine mem_filter.2 ⟨TwoFactorizations.mem_regs.2 fun v => ?_, h⟩
  have : univ.filter ((twoRounds σ τ).Adj v) = {σ v, τ v} := by
    ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, adj_iff hσ hτ, eq_comm]
  rw [this, card_pair (con_ne hN h hσ hτ v)]

/-- Part of a Hamilton cycle, not all of it: a forest. -/
lemma acyclic_of_lt {H C : SimpleGraph (Fin N)} (hC : C ∈ hams N) (hle : H ≤ C) (hne : H ≠ C) : H.IsAcyclic := by
  intro v p hp
  apply hne
  have two : ∀ u ∈ p.support, ∃ a ∈ p.support, ∃ b ∈ p.support, a ≠ b ∧ H.Adj u a ∧ H.Adj u b := by
    intro u hu
    have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hu
    obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.1 h2
    have ha : p.toSubgraph.Adj u a := by
      have : a ∈ p.toSubgraph.neighborSet u := by rw [he]; simp
      exact this
    have hb : p.toSubgraph.Adj u b := by
      have : b ∈ p.toSubgraph.neighborSet u := by rw [he]; simp
      exact this
    exact ⟨a, by simpa using p.toSubgraph.edge_vert ha.symm, b, by simpa using p.toSubgraph.edge_vert hb.symm, hab,
      ha.adj_sub, hb.adj_sub⟩
  have nb : ∀ u ∈ p.support, ∀ w, C.Adj u w → w ∈ p.support ∧ H.Adj u w := by
    intro u hu w hw
    obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := two u hu
    have hs : ({a, b} : Finset (Fin N)) ⊆ univ.filter (C.Adj u) := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨mem_univ _, hle h1⟩
      · rw [mem_singleton.1 hx]; exact mem_filter.2 ⟨mem_univ _, hle h2⟩
    have he := eq_of_subset_of_card_le hs (by rw [card_pair hab]; exact (dg_ham hC u).le)
    have : w ∈ ({a, b} : Finset (Fin N)) := by rw [he]; exact mem_filter.2 ⟨mem_univ _, hw⟩
    rcases mem_insert.1 this with rfl | hx
    · exact ⟨ha, h1⟩
    · rw [mem_singleton.1 hx]; exact ⟨hb, h2⟩
  have all : ∀ w, w ∈ p.support := by
    intro w
    obtain ⟨q⟩ := (mem_filter.1 hC).2.preconnected v w
    have : ∀ {x y : Fin N}, C.Walk x y → x ∈ p.support → y ∈ p.support := by
      intro x y q
      induction q with
      | nil => exact id
      | cons hadj _ ih => exact fun hx => ih (nb _ hx _ hadj).1
    exact this q p.start_mem_support
  exact le_antisymm hle fun u w huw => (nb u (all u) w huw).2

/-- Prescribed edges: disjoint pairs. -/
def Valid (T : Finset (Fin N × Fin N)) : Prop :=
  (∀ e ∈ T, e.1 ≠ e.2) ∧ ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2

/-- The vertices of the prescribed edges. -/
def vt (T : Finset (Fin N × Fin N)) : Finset (Fin N) := T.image Prod.fst ∪ T.image Prod.snd

/-- The perfect matchings which contain `T`. -/
def Om (T : Finset (Fin N × Fin N)) : Finset (Perm (Fin N)) := univ.filter fun σ => IsMatching σ ∧ ∀ e ∈ T, σ e.1 = e.2

lemma mem_Om : σ ∈ Om T ↔ IsMatching σ ∧ ∀ e ∈ T, σ e.1 = e.2 := by simp [Om]

lemma mem_vt {v : Fin N} : v ∈ vt T ↔ ∃ e ∈ T, e.1 = v ∨ e.2 = v := by
  simp only [vt, mem_union, mem_image]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    exacts [⟨e, he, .inl h⟩, ⟨e, he, .inr h⟩]
  · rintro ⟨e, he, h | h⟩
    exacts [.inl ⟨e, he, h⟩, .inr ⟨e, he, h⟩]

lemma card_vt (hT : Valid T) : (vt T).card = 2 * T.card := by
  unfold vt
  rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, two_mul]
  · intro e he e' he' h
    by_contra hne; exact (hT.2 e he e' he' hne).2.2.2 h
  · intro e he e' he' h
    by_contra hne; exact (hT.2 e he e' he' hne).1 h
  · rw [Finset.disjoint_left]
    rintro v h1 h2
    obtain ⟨e, he, rfl⟩ := mem_image.1 h1
    obtain ⟨e', he', h⟩ := mem_image.1 h2
    by_cases hne : e = e'
    · subst hne; exact hT.1 e he h.symm
    · exact (hT.2 e he e' he' hne).2.1 h.symm

/-- The graph formed by `σ` and the prescribed edges. -/
def G0 (σ : Perm (Fin N)) (T : Finset (Fin N × Fin N)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => σ u = v ∨ (u, v) ∈ T

lemma G0_adj (hσ : IsMatching σ) (hT : Valid T) {u v : Fin N} : (G0 σ T).Adj u v ↔ σ u = v ∨ (u, v) ∈ T ∨ (v, u) ∈ T := by
  rw [G0, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (h | h) | h | h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl (by rw [← h, hσ.2])
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact ⟨fun q => hσ.1 u (h.trans q.symm), .inl (.inl h)⟩
    · exact ⟨hT.1 _ h, .inl (.inr h)⟩
    · exact ⟨(hT.1 _ h).symm, .inr (.inr h)⟩

lemma dg_G0 (hσ : IsMatching σ) (hT : Valid T) (hd : ∀ e ∈ T, σ e.1 ≠ e.2) (v : Fin N) :
    dg (G0 σ T) v = 1 + if v ∈ vt T then 1 else 0 := by
  unfold dg
  split_ifs with h
  · obtain ⟨e, he, hv⟩ := mem_vt.1 h
    have key : ∃ w, σ v ≠ w ∧ univ.filter ((G0 σ T).Adj v) = {σ v, w} := by
      rcases hv with rfl | rfl
      · refine ⟨e.2, hd e he, ?_⟩
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, G0_adj hσ hT]
        constructor
        · rintro (h | h | h)
          · exact .inl h.symm
          · by_cases q : (e.1, w) = e
            · exact .inr (congrArg Prod.snd q)
            · exact absurd rfl (hT.2 _ h _ he q).1
          · by_cases q : (w, e.1) = e
            · exact absurd (congrArg Prod.snd q) (hT.1 e he)
            · exact absurd rfl (hT.2 _ h _ he q).2.2.1
        · rintro (h | h)
          · exact .inl h.symm
          · rw [h]; exact .inr (.inl he)
      · refine ⟨e.1, fun q => hd e he (by rw [← q, hσ.2]), ?_⟩
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, G0_adj hσ hT]
        constructor
        · rintro (h | h | h)
          · exact .inl h.symm
          · by_cases q : (e.2, w) = e
            · exact absurd (congrArg Prod.fst q).symm (hT.1 e he)
            · exact absurd rfl (hT.2 _ h _ he q).2.1
          · by_cases q : (w, e.2) = e
            · exact .inr (congrArg Prod.fst q)
            · exact absurd rfl (hT.2 _ h _ he q).2.2.2
        · rintro (h | h)
          · exact .inl h.symm
          · rw [h]; exact .inr (.inr he)
    obtain ⟨w, hw, hs⟩ := key
    rw [hs, card_pair hw]
  · have : univ.filter ((G0 σ T).Adj v) = {σ v} := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_singleton, G0_adj hσ hT]
      constructor
      · rintro (q | q | q)
        · exact q.symm
        · exact absurd (mem_vt.2 ⟨_, q, .inl rfl⟩) h
        · exact absurd (mem_vt.2 ⟨_, q, .inr rfl⟩) h
      · exact fun q => .inl q.symm
    rw [this, card_singleton]

/-- The number of partners of `σ` which contain `T`. -/
def rc (σ : Perm (Fin N)) (T : Finset (Fin N × Fin N)) : ℕ := ((Om T).filter fun τ => con σ τ).card

lemma twoRounds_inj {τ' : Perm (Fin N)} (hN : 3 ≤ N) (hσ : IsMatching σ) (hτ : IsMatching τ) (hτ' : IsMatching τ')
    (h : con σ τ) (h' : con σ τ') (e : twoRounds σ τ = twoRounds σ τ') : τ = τ' := by
  ext1 v
  have h1 : (twoRounds σ τ').Adj v (τ v) := by rw [← e]; exact (adj_iff hσ hτ).2 (.inr rfl)
  rcases (adj_iff hσ hτ').1 h1 with q | q
  · exact absurd q (con_ne hN h hσ hτ v)
  · exact q.symm

/-- The count of Hamilton cycles which contain `σ` and `T`. -/
lemma cH_G0 {n : ℕ} (hn : 2 ≤ n) (hN : N = 2 * n) (hσ : IsMatching σ) (hT : Valid T) (hd : ∀ e ∈ T, σ e.1 ≠ e.2)
    (ha : T.card < n) (hac : (G0 σ T).IsAcyclic) : cH (G0 σ T) = 2 ^ (n - T.card - 1) * (n - T.card - 1).factorial := by
  have d := dg_G0 hσ hT hd
  have cv := card_vt hT
  have s : ∑ v, dg (G0 σ T) v = 2 * (n + T.card) := by
    rw [sum_congr rfl fun v _ => d v, sum_add_distrib, sum_boole]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.cast_id]
    rw [filter_mem_eq_inter, univ_inter, cv]; omega
  have v1 : (V (G0 σ T) 1).card = 2 * (n - T.card) := by
    have : V (G0 σ T) 1 = univ \ vt T := by
      ext v; rw [mem_V, d, mem_sdiff]; by_cases h : v ∈ vt T <;> simp [h]
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, cv]; omega
  have := card_forest (by omega) (n - T.card - 1) (n + T.card) (n - T.card) _ hac
    (fun v => by rw [d]; split_ifs <;> omega) s (by omega) v1
  obtain ⟨b, hb⟩ : ∃ b, n - T.card = b + 1 := ⟨n - T.card - 1, by omega⟩
  rw [hb] at this ⊢
  rw [Nat.add_sub_cancel] at this ⊢
  rw [pow_succ] at this
  linarith

/-- **Rows of the kernel, upper bound.** -/
theorem rc_le {n : ℕ} (hn : 2 ≤ n) (hN : N = 2 * n) (hσ : IsMatching σ) (hT : Valid T) (ha : T.card < n) :
    rc σ T ≤ 2 ^ (n - T.card - 1) * (n - T.card - 1).factorial := by
  have hN3 : 3 ≤ N := by omega
  by_cases h0 : rc σ T = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨τ, hτ⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
  obtain ⟨hτ, hc⟩ := mem_filter.1 hτ
  obtain ⟨hτ, hτT⟩ := mem_Om.1 hτ
  have hd : ∀ e ∈ T, σ e.1 ≠ e.2 := fun e he q => con_ne hN3 hc hσ hτ e.1 (q.trans (hτT e he).symm)
  have le : ∀ {τ}, IsMatching τ → (∀ e ∈ T, τ e.1 = e.2) → G0 σ T ≤ twoRounds σ τ := by
    intro τ hτ hτT u v huv
    rw [adj_iff hσ hτ]
    rcases (G0_adj hσ hT).1 huv with q | q | q
    · exact .inl q
    · exact .inr (hτT _ q)
    · exact .inr (by have := hτT _ q; simp only at this; rw [← this, hτ.2])
  have hac : (G0 σ T).IsAcyclic := by
    refine acyclic_of_lt (mem_hams hN3 hc hσ hτ) (le hτ hτT) fun q => ?_
    have h2 : ∀ v, dg (G0 σ T) v = 2 := fun v => by rw [q]; exact dg_ham (mem_hams hN3 hc hσ hτ) v
    have : ∀ v, v ∈ vt T := fun v => by
      by_contra hv
      have := h2 v
      rw [dg_G0 hσ hT hd, if_neg hv] at this; omega
    have := card_le_card (fun v _ => this v : (univ : Finset (Fin N)) ⊆ vt T)
    rw [card_vt hT, card_univ, Fintype.card_fin] at this; omega
  rw [← cH_G0 hn hN hσ hT hd ha hac]
  refine card_le_card_of_injOn (fun τ => twoRounds σ τ) (fun τ h => ?_) fun τ h τ' h' e => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨h1, h3⟩ := mem_Om.1 h1
    exact mem_filter.2 ⟨mem_hams hN3 h2 hσ h1, le h1 h3⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨h1', h2'⟩ := mem_filter.1 h'
    exact twoRounds_inj hN3 hσ (mem_Om.1 h1).1 (mem_Om.1 h1').1 h2 h2' e

end
end CircularSchedules.Kernel
