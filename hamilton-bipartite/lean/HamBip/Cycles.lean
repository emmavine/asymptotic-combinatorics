module

public import HamBip.Statement
public import LatinSeq.Glue

/-!
# Hamilton cycles of `K_{n,n}` and Hamiltonian pairs of permutations

`gr σ τ`: the union of two perfect matchings, as a graph. Every Hamilton cycle of `K_{n,n}` is `gr σ τ` for exactly two ordered
Hamiltonian pairs (`card_pairs`).
-/

@[expose] public section

namespace HamBip

open Finset Equiv LatinSeq
open OneFactorizations (Apart)
open HamiltonDecompositions (IsHamiltonCycle)
open scoped Classical

variable {n : ℕ}

abbrev KG (n : ℕ) := SimpleGraph (Fin n ⊕ Fin n)

/-- The union of two perfect matchings. -/
def gr (σ τ : Perm (Fin n)) : KG n where
  Adj a b := (∃ c, a = .inl c ∧ (b = .inr (σ c) ∨ b = .inr (τ c))) ∨ ∃ c, b = .inl c ∧ (a = .inr (σ c) ∨ a = .inr (τ c))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨c, rfl, h | h⟩ | ⟨c, rfl, h | h⟩ <;> exact absurd h (by simp)⟩

theorem gr_lr {σ τ : Perm (Fin n)} {c s : Fin n} : (gr σ τ).Adj (.inl c) (.inr s) ↔ σ c = s ∨ τ c = s := by
  simp [gr, eq_comm]

theorem gr_ll {σ τ : Perm (Fin n)} {c d : Fin n} : ¬(gr σ τ).Adj (.inl c) (.inl d) := by simp [gr]
theorem gr_rr {σ τ : Perm (Fin n)} {c d : Fin n} : ¬(gr σ τ).Adj (.inr c) (.inr d) := by simp [gr]

theorem gr_le (σ τ : Perm (Fin n)) : gr σ τ ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact absurd h gr_ll
  · simp
  · simp
  · exact absurd h gr_rr

/-- Graphs of `K_{n,n}` are determined by the edges from the left to the right. -/
theorem ext_lr {C D : KG n} (hC : C ≤ completeBipartiteGraph (Fin n) (Fin n)) (hD : D ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h : ∀ c s, C.Adj (.inl c) (.inr s) ↔ D.Adj (.inl c) (.inr s)) : C = D := by
  ext a b
  rcases a with a | a <;> rcases b with b | b
  · exact ⟨fun e => absurd (hC e) (by simp), fun e => absurd (hD e) (by simp)⟩
  · exact h a b
  · rw [C.adj_comm, D.adj_comm]; exact h b a
  · exact ⟨fun e => absurd (hC e) (by simp), fun e => absurd (hD e) (by simp)⟩

theorem gr_comm (σ τ : Perm (Fin n)) : gr σ τ = gr τ σ :=
  ext_lr (gr_le _ _) (gr_le _ _) fun c s => by rw [gr_lr, gr_lr]; exact or_comm

theorem disjoint_gr {σ τ σ' τ' : Perm (Fin n)} :
    Disjoint (gr σ τ) (gr σ' τ') ↔ (Apart σ σ' ∧ Apart σ τ') ∧ Apart τ σ' ∧ Apart τ τ' := by
  rw [SimpleGraph.disjoint_left]
  constructor
  · intro h
    refine ⟨⟨fun c e => ?_, fun c e => ?_⟩, fun c e => ?_, fun c e => ?_⟩
    · exact h (.inl c) (.inr (σ c)) (gr_lr.2 (.inl rfl)) (gr_lr.2 (.inl e.symm))
    · exact h (.inl c) (.inr (σ c)) (gr_lr.2 (.inl rfl)) (gr_lr.2 (.inr e.symm))
    · exact h (.inl c) (.inr (τ c)) (gr_lr.2 (.inr rfl)) (gr_lr.2 (.inl e.symm))
    · exact h (.inl c) (.inr (τ c)) (gr_lr.2 (.inr rfl)) (gr_lr.2 (.inr e.symm))
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have key : ∀ c s, (gr σ τ).Adj (.inl c) (.inr s) → ¬(gr σ' τ').Adj (.inl c) (.inr s) := by
      intro c s a b
      rw [gr_lr] at a b
      rcases a with rfl | rfl <;> rcases b with b | b
      exacts [h1 c b.symm, h2 c b.symm, h3 c b.symm, h4 c b.symm]
    intro a b x y
    rcases a with a | a <;> rcases b with b | b
    · exact gr_ll x
    · exact key a b x y
    · exact key b a x.symm y.symm
    · exact gr_rr x

/-! ## From the pairs to the cycles -/

/-- A Hamiltonian pair has no common edge. -/
theorem IsHam.apart (hn : 2 ≤ n) {σ τ : Perm (Fin n)} (h : IsHam σ τ) : Apart σ τ := by
  intro c e
  have fix : (σ⁻¹ * τ) c = c := by rw [Perm.mul_apply, ← e]; exact σ.symm_apply_apply c
  obtain ⟨d, hd⟩ : ∃ d : Fin n, d ≠ c := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne c
  exact hd ((h c d).eq_of_left fix).symm

theorem IsHam.symm {σ τ : Perm (Fin n)} (h : IsHam σ τ) : IsHam τ σ := by
  intro c d
  have : (τ⁻¹ * σ) = (σ⁻¹ * τ)⁻¹ := by rw [mul_inv_rev, inv_inv]
  rw [this]; exact Perm.sameCycle_inv.2 (h c d)

theorem hamCycle_gr (hn : 2 ≤ n) {σ τ : Perm (Fin n)} (h : IsHam σ τ) : IsHamiltonCycle (gr σ τ) := by
  have ap := h.apart hn
  have n0 : 0 < n := by omega
  constructor
  · -- every column is reached
    have step : ∀ c, (gr σ τ).Reachable (.inl c) (.inl ((σ⁻¹ * τ) c)) := fun c =>
      (SimpleGraph.Adj.reachable (gr_lr.2 (.inr rfl) : (gr σ τ).Adj (.inl c) (.inr (τ c)))).trans
        (SimpleGraph.Adj.reachable (gr_lr.2 (.inl (σ.apply_symm_apply _)) : (gr σ τ).Adj (.inl ((σ⁻¹ * τ) c)) (.inr (τ c)))).symm
    have pow : ∀ (i : ℕ) c, (gr σ τ).Reachable (.inl c) (.inl (((σ⁻¹ * τ) ^ i) c)) := by
      intro i
      induction i with
      | zero => intro c; exact SimpleGraph.Reachable.refl _
      | succ i ih => intro c; rw [pow_succ', Perm.mul_apply]; exact (ih c).trans (step _)
    have left : ∀ c d, (gr σ τ).Reachable (.inl c) (.inl d) := fun c d => by
      obtain ⟨i, hi⟩ := (h c d).exists_nat_pow_eq
      rw [← hi]; exact pow i c
    have any : ∀ a, (gr σ τ).Reachable (.inl ⟨0, n0⟩) a := by
      intro a
      rcases a with c | s
      · exact left _ c
      · exact (left _ (σ.symm s)).trans (SimpleGraph.Adj.reachable (gr_lr.2 (.inl (σ.apply_symm_apply s))))
    have : Nonempty (Fin n ⊕ Fin n) := ⟨.inl ⟨0, n0⟩⟩
    exact ⟨fun a b => (any a).symm.trans (any b)⟩
  · intro v
    rw [Set.ncard_eq_two]
    rcases v with c | s
    · refine ⟨.inr (σ c), .inr (τ c), fun e => ap c (Sum.inr.inj e), ?_⟩
      ext b
      rw [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases b with b | b
      · simp [gr_ll]
      · rw [gr_lr, Sum.inr.injEq, Sum.inr.injEq, eq_comm, @eq_comm _ (τ c)]
    · refine ⟨.inl (σ.symm s), .inl (τ.symm s), fun e => ?_, ?_⟩
      · have e := Sum.inl.inj e
        refine ap (σ.symm s) ?_
        rw [σ.apply_symm_apply, e]; exact (τ.apply_symm_apply s).symm
      · ext b
        rw [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases b with b | b
        · rw [SimpleGraph.adj_comm, gr_lr, Sum.inl.injEq, Sum.inl.injEq, Equiv.eq_symm_apply, Equiv.eq_symm_apply]
        · simp [gr_rr]

/-! ## From the cycles to the pairs -/

/-- The edges of `G` which are not in `σ`. -/
def other (G : Bip n) (σ : Perm (Fin n)) : Bip n := fun c s => G c s ∧ σ c ≠ s

theorem other_iff {G : Bip n} {σ : Perm (Fin n)} {c s : Fin n} : other G σ c s ↔ G c s ∧ σ c ≠ s := Iff.rfl

/-- A two-regular subgraph of `K_{n,n}` is the union of two disjoint perfect matchings. -/
theorem exists_pair {C : KG n} (hC : IsHamiltonCycle C) (hK : C ≤ completeBipartiteGraph (Fin n) (Fin n)) :
    ∃ σ τ : Perm (Fin n), Apart σ τ ∧ gr σ τ = C := by
  set G : Bip n := fun c s => C.Adj (.inl c) (.inr s) with hG
  have cardl : ∀ c, (univ.filter (G c)).card = 2 := by
    intro c
    rw [← hC.2 (.inl c), Set.ncard_eq_toFinset_card']
    refine card_bij (fun s _ => .inr s) (fun s hs => ?_) (fun _ _ _ _ e => Sum.inr.inj e) fun b hb => ?_
    · rw [Set.mem_toFinset]; exact (mem_filter.1 hs).2
    · rw [Set.mem_toFinset] at hb
      rcases b with b | b
      · exact absurd (hK hb) (by simp)
      · exact ⟨b, mem_filter.2 ⟨mem_univ _, hb⟩, rfl⟩
  have cardr : ∀ s, (univ.filter fun c => G c s).card = 2 := by
    intro s
    rw [← hC.2 (.inr s), Set.ncard_eq_toFinset_card']
    refine card_bij (fun c _ => .inl c) (fun c hc => ?_) (fun _ _ _ _ e => Sum.inl.inj e) fun b hb => ?_
    · rw [Set.mem_toFinset]; exact (mem_filter.1 hc).2.symm
    · rw [Set.mem_toFinset] at hb
      rcases b with b | b
      · exact ⟨b, mem_filter.2 ⟨mem_univ _, SimpleGraph.Adj.symm hb⟩, rfl⟩
      · exact absurd (hK hb) (by simp)
  have reg : G ∈ regs n 2 := mem_regs.2 ⟨cardl, cardr⟩
  obtain ⟨σ, hσ⟩ := card_pos.1 (Z_pos_of_regs reg two_pos)
  have hσ := (mem_filter.1 hσ).2
  -- the other matching
  have regH : other G σ ∈ regs n 1 := by
    refine mem_regs.2 ⟨fun c => ?_, fun s => ?_⟩
    · have e : univ.filter (other G σ c) = (univ.filter (G c)).erase (σ c) := by
        ext s; simp only [other_iff, mem_filter, mem_univ, true_and, mem_erase]; exact ⟨fun h => ⟨Ne.symm h.2, h.1⟩, fun h => ⟨h.2, Ne.symm h.1⟩⟩
      rw [e, card_erase_of_mem (mem_filter.2 ⟨mem_univ _, hσ c⟩), cardl c]
    · have e : (univ.filter fun c => other G σ c s) = (univ.filter fun c => G c s).erase (σ.symm s) := by
        ext c; simp only [other_iff, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Equiv.eq_symm_apply]
        exact and_comm
      have m : σ.symm s ∈ univ.filter fun c => G c s := mem_filter.2 ⟨mem_univ _, by have := hσ (σ.symm s); rwa [σ.apply_symm_apply] at this⟩
      rw [e, card_erase_of_mem m, cardr s]
  obtain ⟨τ, hτ⟩ := card_pos.1 (Z_pos_of_regs regH one_pos)
  have hτ := (mem_filter.1 hτ).2
  refine ⟨σ, τ, fun c => (hτ c).2, ext_lr (gr_le _ _) hK fun c s => ?_⟩
  rw [gr_lr]
  constructor
  · rintro (rfl | rfl)
    exacts [hσ c, (hτ c).1]
  · intro h
    by_contra! no
    have three : ({σ c, τ c, s} : Finset (Fin n)) ⊆ univ.filter (G c) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [mem_filter.2 ⟨mem_univ _, hσ c⟩, mem_filter.2 ⟨mem_univ _, (hτ c).1⟩, mem_filter.2 ⟨mem_univ _, h⟩]
    have := card_le_card three
    rw [cardl c, card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hτ c).2, no.1⟩),
      card_pair no.2] at this
    omega

/-- If the union of two perfect matchings is connected, the pair is Hamiltonian. -/
theorem isHam_of_connected {σ τ : Perm (Fin n)} (h : (gr σ τ).Connected) : IsHam σ τ := by
  intro c d
  -- the columns and the symbols of the cycle of `c`
  let P : Fin n ⊕ Fin n → Prop := Sum.elim (fun e => (σ⁻¹ * τ).SameCycle c e) fun s => (σ⁻¹ * τ).SameCycle c (σ.symm s)
  have edge : ∀ e s, (gr σ τ).Adj (.inl e) (.inr s) → (P (.inl e) ↔ P (.inr s)) := by
    intro e s a
    rcases gr_lr.1 a with rfl | rfl
    · change _ ↔ (σ⁻¹ * τ).SameCycle c (σ.symm (σ e)); rw [σ.symm_apply_apply]; rfl
    · change _ ↔ (σ⁻¹ * τ).SameCycle c ((σ⁻¹ * τ) e); exact Perm.sameCycle_apply_right.symm
  have adj : ∀ a b, (gr σ τ).Adj a b → (P a ↔ P b) := by
    intro a b x
    rcases a with a | a <;> rcases b with b | b
    · exact absurd x gr_ll
    · exact edge a b x
    · exact (edge b a x.symm).symm
    · exact absurd x gr_rr
  have walk : ∀ a b, (gr σ τ).Walk a b → (P a ↔ P b) := by
    intro a b w
    induction w with
    | nil => exact Iff.rfl
    | cons x _ ih => exact (adj _ _ x).trans ih
  obtain ⟨w⟩ := h.preconnected (.inl c) (.inl d)
  exact (walk _ _ w).1 (Perm.SameCycle.refl _ c)

/-- Only two ordered pairs give the same cycle. -/
theorem pair_unique (hn : 2 ≤ n) {σ τ σ' τ' : Perm (Fin n)} (h : IsHam σ τ) (h' : IsHam σ' τ') (e : gr σ' τ' = gr σ τ) :
    (σ' = σ ∧ τ' = τ) ∨ (σ' = τ ∧ τ' = σ) := by
  have ap := h.apart hn
  have ap' := h'.apart hn
  have c1 : ∀ c, σ' c = σ c ∨ σ' c = τ c := fun c => by
    have := gr_lr.1 (e ▸ (gr_lr.2 (.inl rfl) : (gr σ' τ').Adj (.inl c) (.inr (σ' c))))
    exact this.imp Eq.symm Eq.symm
  have c2 : ∀ c, τ' c = σ c ∨ τ' c = τ c := fun c => by
    have := gr_lr.1 (e ▸ (gr_lr.2 (.inr rfl) : (gr σ' τ').Adj (.inl c) (.inr (τ' c))))
    exact this.imp Eq.symm Eq.symm
  have next : ∀ c, σ' c = σ c → σ' ((τ⁻¹ * σ) c) = σ ((τ⁻¹ * σ) c) := by
    intro c hc
    refine (c1 _).resolve_right fun x => ?_
    have t : τ ((τ⁻¹ * σ) c) = σ c := τ.apply_symm_apply _
    rw [t, ← hc] at x
    have x := σ'.injective x
    have : τ c = σ c := by nth_rewrite 1 [← x]; exact t
    exact ap c this.symm
  have pow : ∀ (i : ℕ) c, σ' c = σ c → σ' (((τ⁻¹ * σ) ^ i) c) = σ (((τ⁻¹ * σ) ^ i) c) := by
    intro i
    induction i with
    | zero => intro c hc; exact hc
    | succ i ih => intro c hc; rw [pow_succ', Perm.mul_apply]; exact next _ (ih c hc)
  by_cases ex : ∃ c, σ' c = σ c
  · obtain ⟨c, hc⟩ := ex
    have all : ∀ d, σ' d = σ d := fun d => by
      obtain ⟨i, hi⟩ := (h.symm c d).exists_nat_pow_eq
      rw [← hi]; exact pow i c hc
    refine .inl ⟨Equiv.ext all, Equiv.ext fun d => (c2 d).resolve_left fun x => ap' d ((all d).trans x.symm)⟩
  · push Not at ex
    have all : ∀ d, σ' d = τ d := fun d => (c1 d).resolve_left (ex d)
    exact .inr ⟨Equiv.ext all, Equiv.ext fun d => (c2 d).resolve_right fun x => ap' d ((all d).trans x.symm)⟩

/-- **Two ordered pairs for each cycle.** -/
theorem card_pairs (hn : 2 ≤ n) {C : KG n} (hC : IsHamiltonCycle C) (hK : C ≤ completeBipartiteGraph (Fin n) (Fin n)) :
    (univ.filter fun p : Perm (Fin n) × Perm (Fin n) => IsHam p.1 p.2 ∧ gr p.1 p.2 = C).card = 2 := by
  obtain ⟨σ, τ, ap, rfl⟩ := exists_pair hC hK
  have h := isHam_of_connected hC.1
  have e : (univ.filter fun p : Perm (Fin n) × Perm (Fin n) => IsHam p.1 p.2 ∧ gr p.1 p.2 = gr σ τ) = {(σ, τ), (τ, σ)} := by
    ext ⟨σ', τ'⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h', e⟩; exact pair_unique hn h h' e
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨h, rfl⟩, ⟨h.symm, gr_comm _ _⟩]
  rw [e, card_pair]
  intro x
  have : σ = τ := (Prod.mk.inj x).1
  subst this
  exact ap ⟨0, by omega⟩ rfl

end HamBip
