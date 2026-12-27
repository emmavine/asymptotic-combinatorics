module

public import HamBip.Count.Forest
public import HamBip.Cycles
public import HamiltonDecompositions.HamSwitch
public import HamiltonDecompositions.Glue

/-!
# The exchange of two edges in a Hamilton cycle of `K_{n,n}` (lemma 3.2)

The cycles are the Hamilton cycles of `K_{n+n}` whose edges join the two sides; the oriented switch is that of
`HamiltonDecompositions.HamSwitch`.
-/

@[expose] public section

namespace HamBip.Count

open Finset Equiv SimpleGraph
open HamiltonDecompositions (hams hams_sub Idx exists_idx toggle_connected square_comm)
open OneFactorizations (regs)
open OneFactorizations.Inclusion (square toggle_mem)
open LatinSeq.ZeroFree (lft rgt lft_ne_rgt lft_inj rgt_inj)
open HamBip.Zero (side)
open scoped Classical

noncomputable section

variable {n l : ℕ} {L S : Finset (Fin n × Fin n)} {F : SimpleGraph (Fin (n + n))}

/-- Every edge joins the two sides. -/
def Two (F : SimpleGraph (Fin (n + n))) : Prop :=
  ∀ u v, F.Adj u v → ∃ c s, (u = lft c ∧ v = rgt s) ∨ (u = rgt s ∧ v = lft c)

def cyc (n : ℕ) : Finset (SimpleGraph (Fin (n + n))) := (hams (n + n)).filter Two

/-- The cycles which avoid `L` and contain `S`. -/
def X (L S : Finset (Fin n × Fin n)) : Finset (SimpleGraph (Fin (n + n))) :=
  (cyc n).filter fun F => (∀ e ∈ L, ¬F.Adj (lft e.1) (rgt e.2)) ∧ ∀ e ∈ S, F.Adj (lft e.1) (rgt e.2)

theorem mem_X : F ∈ X L S ↔ (F ∈ hams (n + n) ∧ Two F) ∧ (∀ e ∈ L, ¬F.Adj (lft e.1) (rgt e.2)) ∧
    ∀ e ∈ S, F.Adj (lft e.1) (rgt e.2) := by
  unfold X cyc
  rw [Finset.mem_filter, Finset.mem_filter]

theorem X_insert (e : Fin n × Fin n) : X L (insert e S) = (X L S).filter fun F => F.Adj (lft e.1) (rgt e.2) := by
  ext F
  rw [Finset.mem_filter, mem_X, mem_X, forall_mem_insert]
  tauto

/-- The degrees of a set of edges. -/
def Deg (L : Finset (Fin n × Fin n)) (l : ℕ) : Prop :=
  (∀ c, (L.filter fun e => e.1 = c).card ≤ l) ∧ ∀ s, (L.filter fun e => e.2 = s).card ≤ l

theorem nbr_l (hF : F ∈ hams (n + n)) (h2 : Two F) (c : Fin n) : (univ.filter fun s => F.Adj (lft c) (rgt s)).card = 2 := by
  rw [← TwoFactorizations.SmallDeg.card_nbr (hams_sub hF) (lft c)]
  refine card_bij (fun s _ => rgt s) (fun s hs => ?_) (fun a _ b _ e => rgt_inj e) fun w hw => ?_
  · exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hs).2⟩
  · have h := (Finset.mem_filter.1 hw).2
    obtain ⟨c', s, ⟨-, e⟩ | ⟨e, -⟩⟩ := h2 _ _ h
    · exact ⟨s, Finset.mem_filter.2 ⟨mem_univ _, e ▸ h⟩, e.symm⟩
    · exact absurd e (lft_ne_rgt _ _)

theorem nbr_r (hF : F ∈ hams (n + n)) (h2 : Two F) (s : Fin n) : (univ.filter fun c => F.Adj (lft c) (rgt s)).card = 2 := by
  rw [← TwoFactorizations.SmallDeg.card_nbr (hams_sub hF) (rgt s)]
  refine card_bij (fun c _ => lft c) (fun c hc => ?_) (fun a _ b _ e => lft_inj e) fun w hw => ?_
  · exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hc).2.symm⟩
  · have h := (Finset.mem_filter.1 hw).2
    obtain ⟨c', s', ⟨e, -⟩ | ⟨-, e⟩⟩ := h2 _ _ h
    · exact absurd e.symm (lft_ne_rgt _ _)
    · exact ⟨c', Finset.mem_filter.2 ⟨mem_univ _, (e ▸ h).symm⟩, e.symm⟩

/-! ## The switch -/

/-- `x = lft c₀`, `y = rgt s₀`, `a = rgt s₁`, `b = lft c₁`. -/
def sq (c0 s0 c1 s1 : Fin n) : SimpleGraph (Fin (n + n)) := square (lft c0) (rgt s0) (rgt s1) (lft c1)

def Ok (F : SimpleGraph (Fin (n + n))) (c0 s0 : Fin n) (p : Fin n × Fin n) : Prop :=
  (symmDiff F (sq c0 s0 p.1 p.2)).Connected

/-- The two edges `c₀s₀`, `c₁s₁` are there and the two others are not. -/
def K1 (F : SimpleGraph (Fin (n + n))) (c0 s0 : Fin n) (p : Fin n × Fin n) : Prop :=
  (F.Adj (lft c0) (rgt s0) ∧ F.Adj (lft p.1) (rgt p.2) ∧ ¬F.Adj (lft c0) (rgt p.2) ∧ ¬F.Adj (lft p.1) (rgt s0)) ∧
    Ok F c0 s0 p

def K2 (F : SimpleGraph (Fin (n + n))) (c0 s0 : Fin n) (p : Fin n × Fin n) : Prop :=
  (F.Adj (lft c0) (rgt p.2) ∧ F.Adj (lft p.1) (rgt s0) ∧ ¬F.Adj (lft c0) (rgt s0) ∧ ¬F.Adj (lft p.1) (rgt p.2)) ∧
    Ok F c0 s0 p

/-- The admissible pairs. -/
def Gd (L S : Finset (Fin n × Fin n)) (c0 s0 : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 ≠ c0 ∧ p.2 ≠ s0 ∧ p ∉ L ∪ S ∧ (c0, p.2) ∉ L ∪ S ∧ (p.1, s0) ∉ L ∪ S

theorem sq_adj {c0 s0 c1 s1 c s : Fin n} : (sq c0 s0 c1 s1).Adj (lft c) (rgt s) ↔
    (c = c0 ∧ s = s0) ∨ (c = c1 ∧ s = s1) ∨ (c = c0 ∧ s = s1) ∨ (c = c1 ∧ s = s0) := by
  simp only [sq, square, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  have li : ∀ a b : Fin n, lft a = lft b ↔ a = b := fun a b => ⟨fun h => lft_inj h, fun h => h ▸ rfl⟩
  have ri : ∀ a b : Fin n, rgt a = rgt b ↔ a = b := fun a b => ⟨fun h => rgt_inj h, fun h => h ▸ rfl⟩
  simp only [li, ri, lft_ne_rgt, (lft_ne_rgt _ _).symm, false_and, and_false, or_false,
    false_or, ne_eq, not_false_eq_true, and_true]

theorem sq_two {c0 s0 c1 s1 : Fin n} : Two (sq c0 s0 c1 s1) := by
  intro u v h
  simp only [sq, square, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h
  rcases h.1 with (⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩)
  exacts [⟨_, _, .inl ⟨a, b⟩⟩, ⟨_, _, .inr ⟨a, b⟩⟩, ⟨_, _, .inr ⟨a, b⟩⟩, ⟨_, _, .inl ⟨a, b⟩⟩,
    ⟨_, _, .inl ⟨a, b⟩⟩, ⟨_, _, .inr ⟨a, b⟩⟩, ⟨_, _, .inr ⟨a, b⟩⟩, ⟨_, _, .inl ⟨a, b⟩⟩]

theorem switch_card {c0 s0 : Fin n} {p : Fin n × Fin n} (h0 : (c0, s0) ∉ L ∪ S) (hp : p ∈ Gd L S c0 s0) :
    ((X L S).filter fun F => K1 F c0 s0 p).card = ((X L S).filter fun F => K2 F c0 s0 p).card := by
  obtain ⟨c1, s1⟩ := p
  obtain ⟨n1, n2, h2, h3, h4⟩ := (Finset.mem_filter.1 hp).2
  dsimp only at n1 n2 h2 h3 h4
  set T := sq c0 s0 c1 s1 with hT
  have flip : ∀ (G : SimpleGraph (Fin (n + n))) (c s : Fin n), T.Adj (lft c) (rgt s) →
      ((symmDiff G T).Adj (lft c) (rgt s) ↔ ¬G.Adj (lft c) (rgt s)) := by
    intro G c s h
    simp [symmDiff_def, h]
  have A1 : T.Adj (lft c0) (rgt s0) := sq_adj.2 (.inl ⟨rfl, rfl⟩)
  have A2 : T.Adj (lft c1) (rgt s1) := sq_adj.2 (.inr (.inl ⟨rfl, rfl⟩))
  have A3 : T.Adj (lft c0) (rgt s1) := sq_adj.2 (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have A4 : T.Adj (lft c1) (rgt s0) := sq_adj.2 (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  have keep : ∀ G : SimpleGraph (Fin (n + n)), ∀ e ∈ L ∪ S,
      ((symmDiff G T).Adj (lft e.1) (rgt e.2) ↔ G.Adj (lft e.1) (rgt e.2)) := by
    intro G e he
    have : ¬T.Adj (lft e.1) (rgt e.2) := by
      rw [hT, sq_adj]
      rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
      · exact h0 (by rw [← a, ← b]; exact he)
      · exact h2 (by rw [← a, ← b]; exact he)
      · exact h3 (by rw [← a, ← b]; exact he)
      · exact h4 (by rw [← a, ← b]; exact he)
    simp [symmDiff_def, this]
  have two : ∀ G : SimpleGraph (Fin (n + n)), Two G → Two (symmDiff G T) := by
    intro G hG u v h
    rw [symmDiff_def, sup_adj, sdiff_adj, sdiff_adj] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hG u v h, sq_two u v h]
  have stay : ∀ G ∈ X L S, symmDiff G T ∈ hams (n + n) → symmDiff G T ∈ X L S := by
    intro G hG hr
    rw [mem_X] at hG ⊢
    exact ⟨⟨hr, two G hG.1.2⟩, fun e he h => hG.2.1 e he ((keep G e (mem_union_left _ he)).1 h),
      fun e he => (keep G e (mem_union_right _ he)).2 (hG.2.2 e he)⟩
  have e1 : lft c0 ≠ rgt s0 := lft_ne_rgt _ _
  have e2 : rgt s1 ≠ lft c1 := (lft_ne_rgt _ _).symm
  have e3 : lft c0 ≠ rgt s1 := lft_ne_rgt _ _
  have e4 : lft c0 ≠ lft c1 := fun h => n1 (lft_inj h).symm
  have e5 : rgt s0 ≠ rgt s1 := fun h => n2 (rgt_inj h).symm
  have e6 : rgt s0 ≠ lft c1 := (lft_ne_rgt _ _).symm
  refine card_bij' (fun G _ => symmDiff G T) (fun G _ => symmDiff G T) (fun G hG => ?_) (fun G hG => ?_)
    (fun G _ => symmDiff_symmDiff_cancel_right T G) (fun G _ => symmDiff_symmDiff_cancel_right T G)
  · obtain ⟨hX, ⟨a1, a2, a3, a4⟩, ok⟩ := Finset.mem_filter.1 hG
    have ham := (mem_X.1 hX).1.1
    have mem := toggle_mem e1 e2 e3 e4 e5 e6 (hams_sub ham) (Or.inl ⟨a1, a2.symm, a3, fun h => a4 h.symm⟩)
    refine Finset.mem_filter.2 ⟨stay G hX (HamiltonDecompositions.mem_hams.2 ⟨mem, ok⟩), ?_, ?_⟩
    · dsimp only
      rw [flip G _ _ A3, flip G _ _ A4, flip G _ _ A1, flip G _ _ A2, not_not, not_not]
      exact ⟨a3, a4, a1, a2⟩
    · change (symmDiff (symmDiff G T) T).Connected
      rw [symmDiff_symmDiff_cancel_right]
      exact (HamiltonDecompositions.mem_hams.1 ham).2
  · obtain ⟨hX, ⟨a1, a2, a3, a4⟩, ok⟩ := Finset.mem_filter.1 hG
    have ham := (mem_X.1 hX).1.1
    have mem := toggle_mem e1 e2 e3 e4 e5 e6 (hams_sub ham) (Or.inr ⟨a1, a2.symm, a3, fun h => a4 h.symm⟩)
    refine Finset.mem_filter.2 ⟨stay G hX (HamiltonDecompositions.mem_hams.2 ⟨mem, ok⟩), ?_, ?_⟩
    · dsimp only
      rw [flip G _ _ A3, flip G _ _ A4, flip G _ _ A1, flip G _ _ A2, not_not, not_not]
      exact ⟨a3, a4, a1, a2⟩
    · change (symmDiff (symmDiff G T) T).Connected
      rw [symmDiff_symmDiff_cancel_right]
      exact (HamiltonDecompositions.mem_hams.1 ham).2

theorem double_count {c0 s0 : Fin n} (h0 : (c0, s0) ∉ L ∪ S) :
    ∑ F ∈ X L S, ((Gd L S c0 s0).filter fun p => K1 F c0 s0 p).card =
      ∑ F ∈ X L S, ((Gd L S c0 s0).filter fun p => K2 F c0 s0 p).card := by
  simp only [card_filter]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← card_filter, ← card_filter]
  exact switch_card h0 hp

/-! ## The numbering of a cycle -/

theorem parity {x y : Fin (n + n)} {f : Fin (n + n) → ℕ} (I : Idx F x y f) (h2 : Two F) {s0 : Fin n} (hy : y = rgt s0) :
    (∀ s, f (rgt s) % 2 = 0) ∧ ∀ c, f (lft c) % 2 = 1 := by
  have key : ∀ i, ∀ z, f z = i → (i % 2 = 0 → ∃ s, z = rgt s) ∧ (i % 2 = 1 → ∃ c, z = lft c) := by
    intro i
    induction i with
    | zero =>
      intro z hz
      have : z = y := I.inj _ _ (by rw [hz, I.fq])
      exact ⟨fun _ => ⟨s0, this.trans hy⟩, fun h => by omega⟩
    | succ i ih =>
      intro z hz
      have lt := I.lt z
      obtain ⟨w, hw⟩ := I.surj (i := i) (by omega)
      have adj : F.Adj w z := (I.adj w z).2 (.inl (by rw [hz, hw]))
      obtain ⟨c, s, ⟨a, b⟩ | ⟨a, b⟩⟩ := h2 _ _ adj
      · have odd : i % 2 = 1 := by
          by_contra q
          obtain ⟨s', q'⟩ := (ih w hw).1 (by omega)
          exact lft_ne_rgt c s' (a.symm.trans q')
        exact ⟨fun _ => ⟨s, b⟩, fun h => by omega⟩
      · have even : i % 2 = 0 := by
          by_contra q
          obtain ⟨c', q'⟩ := (ih w hw).2 (by omega)
          exact lft_ne_rgt c' s (q'.symm.trans a)
        exact ⟨fun h => by omega, fun _ => ⟨c, b⟩⟩
  refine ⟨fun s => ?_, fun c => ?_⟩
  · by_contra q
    obtain ⟨c, h⟩ := (key _ (rgt s) rfl).2 (by omega)
    exact lft_ne_rgt c s h.symm
  · by_contra q
    obtain ⟨s, h⟩ := (key _ (lft c) rfl).1 (by omega)
    exact lft_ne_rgt c s h

end

end HamBip.Count
