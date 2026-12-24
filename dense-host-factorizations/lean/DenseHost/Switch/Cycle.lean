module

public import DenseHost.Switch.Paths
public import DenseHost.Defs

@[expose] public section

/-!
# Exchanging the two colours along an alternating cycle

`G` is the host, `A ≤ G`. A path `x = c 0, c 1, …, c (n+1) = y` (`n` even) whose steps are alternately outside and inside
`A`, closed by the edge `yx` of `A`, is an alternating cycle; exchanging the edges inside and outside `A` along it gives a
subgraph of `G` with the same degrees (`toggle_mem`). For a fixed cycle the exchange is an involution, whence the double
counting `switch_count`.
-/

namespace DenseHost.Switch

open Finset OneFactorizations
open scoped Classical

noncomputable section

variable {N n : ℕ}

/-- The cycle graph of a cyclic sequence. -/
def cycG (c : Fin (n + 2) → Fin N) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => ∃ i, c i = u ∧ c (i + 1) = v

lemma add_one_ne (i : Fin (n + 2)) : i + 1 ≠ i := by
  intro h
  simp at h

lemma cycG_adj {c : Fin (n + 2) → Fin N} (hc : Function.Injective c) (i : Fin (n + 2)) (y : Fin N) :
    (cycG c).Adj (c i) y ↔ y = c (i + 1) ∨ y = c (i - 1) := by
  simp only [cycG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩⟩
    · rw [hc h1] at h2; exact Or.inl h2.symm
    · have := hc h2
      right; rw [← h1, ← this]; simp
  · rintro (rfl | rfl)
    · exact ⟨fun h => add_one_ne i (hc h).symm, Or.inl ⟨i, rfl, rfl⟩⟩
    · refine ⟨fun h => ?_, Or.inr ⟨i - 1, rfl, by simp⟩⟩
      have := hc h
      exact add_one_ne (i - 1) (by simpa using this)

lemma cycG_not_adj {c : Fin (n + 2) → Fin N} {v : Fin N} (hv : ∀ i, c i ≠ v) (y : Fin N) : ¬(cycG c).Adj v y := by
  simp only [cycG, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨j, h1, -⟩ | ⟨j, -, h2⟩⟩
  · exact hv _ h1
  · exact hv _ h2

lemma odd_add_one (hn : Even n) (i : Fin (n + 2)) : Odd (i + 1).val ↔ ¬Odd i.val := by
  rw [Fin.val_add_one]
  split_ifs with h
  · subst h
    simp only [Fin.val_last]
    obtain ⟨t, rfl⟩ := hn
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd ⟨t, by omega⟩ h
  · constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
    · intro h
      rcases Nat.even_or_odd i.val with ⟨a, ha⟩ | h'
      · exact ⟨a, by omega⟩
      · exact absurd h' h

/-- The steps of the cycle are inside `A` exactly at the odd places. -/
def Alt (A : SimpleGraph (Fin N)) (c : Fin (n + 2) → Fin N) : Prop := ∀ i, A.Adj (c i) (c (i + 1)) ↔ Odd i.val

/-- The exchange. -/
def toggle (A : SimpleGraph (Fin N)) (c : Fin (n + 2) → Fin N) : SimpleGraph (Fin N) := symmDiff A (cycG c)

lemma toggle_toggle (A : SimpleGraph (Fin N)) (c : Fin (n + 2) → Fin N) : toggle (toggle A c) c = A :=
  symmDiff_symmDiff_cancel_right _ _

lemma toggle_adj (A : SimpleGraph (Fin N)) (c : Fin (n + 2) → Fin N) (u v : Fin N) :
    (toggle A c).Adj u v ↔ (A.Adj u v ∧ ¬(cycG c).Adj u v) ∨ ((cycG c).Adj u v ∧ ¬A.Adj u v) := Iff.rfl

lemma toggle_step {A : SimpleGraph (Fin N)} {c : Fin (n + 2) → Fin N} (hc : Function.Injective c)
    (i : Fin (n + 2)) : (toggle A c).Adj (c i) (c (i + 1)) ↔ ¬A.Adj (c i) (c (i + 1)) := by
  have h : (cycG c).Adj (c i) (c (i + 1)) := (cycG_adj hc _ _).2 (Or.inl rfl)
  rw [toggle_adj]; tauto

/-- The exchange keeps all the degrees. -/
theorem toggle_mem (hn : Even n) {A : SimpleGraph (Fin N)} {k : ℕ} (hA : A ∈ regs N k) {c : Fin (n + 2) → Fin N}
    (hc : Function.Injective c) (h : Alt A c) : toggle A c ∈ regs N k := by
  simp only [regs, mem_filter, mem_univ, true_and] at hA ⊢
  intro v
  rw [← hA v]
  by_cases hv : ∃ i, c i = v
  · obtain ⟨i, rfl⟩ := hv
    have h1 := h i
    have h2 : A.Adj (c i) (c (i - 1)) ↔ ¬Odd i.val := by
      have h3 := h (i - 1)
      have h4 := odd_add_one hn (i - 1)
      rw [sub_add_cancel] at h3 h4
      rw [A.adj_comm, h3, h4, not_not]
    by_cases ho : Odd i.val
    · exact Inclusion.card_symmDiff_nbrs A (cycG c) (c i) (c (i + 1)) (c (i - 1)) (cycG_adj hc i) (h1.2 ho)
        fun h' => h2.1 h' ho
    · exact Inclusion.card_symmDiff_nbrs A (cycG c) (c i) (c (i - 1)) (c (i + 1))
        (fun y => (cycG_adj hc i y).trans or_comm) (h2.2 ho) fun h' => ho (h1.1 h')
  · push Not at hv
    exact Inclusion.card_symmDiff_same A (cycG c) v (cycG_not_adj hv)

theorem toggle_le {G A : SimpleGraph (Fin N)} (hA : A ≤ G) {c : Fin (n + 2) → Fin N}
    (h : ∀ i, G.Adj (c i) (c (i + 1))) : toggle A c ≤ G := by
  intro u v huv
  rcases (toggle_adj A c u v).1 huv with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hA h1
  · simp only [cycG, SimpleGraph.fromRel_adj] at h1
    rcases h1 with ⟨-, ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩⟩
    · exact h i
    · exact (h i).symm

/-! ## Paths and cyclic sequences -/

/-- The cyclic sequence `x, z 0, …, z (n-1), y`. -/
def cyc (x : Fin N) (z : Fin n → Fin N) (y : Fin N) : Fin (n + 2) → Fin N :=
  Fin.cons (α := fun _ => Fin N) x (Fin.snoc (α := fun _ => Fin N) z y)

lemma cyc_zero (x : Fin N) (z : Fin n → Fin N) (y : Fin N) : cyc x z y 0 = x := rfl

lemma cyc_last (x : Fin N) (z : Fin n → Fin N) (y : Fin N) : cyc x z y (Fin.last (n + 1)) = y := by
  unfold cyc
  rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

lemma cyc_inner (x : Fin N) (z : Fin n → Fin N) (y : Fin N) (i : Fin n) : cyc x z y i.castSucc.succ = z i := by
  unfold cyc
  rw [Fin.cons_succ, Fin.snoc_castSucc]

lemma cyc_injective {x y : Fin N} {z : Fin n → Fin N} (hxy : x ≠ y) (hz : Function.Injective z)
    (hx : ∀ i, z i ≠ x) (hy : ∀ i, z i ≠ y) : Function.Injective (cyc x z y) := by
  unfold cyc
  rw [Fin.cons_injective_iff]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last] at hi; exact hxy hi.symm
    | cast i => rw [Fin.snoc_castSucc] at hi; exact hx i hi
  · rw [Fin.snoc_injective_iff]
    exact ⟨hz, fun ⟨i, hi⟩ => hy i hi⟩

/-- The weight of a path is the product of the steps of the cyclic sequence, the closing one excepted. -/
lemma pe_eq_prod (X : ℕ → Matrix (Fin N) (Fin N) ℝ) : ∀ (n i : ℕ) (x : Fin N) (z : Fin n → Fin N) (y : Fin N),
    pe X n i x z y = ∏ r : Fin (n + 1), X (i + r) (cyc x z y r.castSucc) (cyc x z y r.succ) := by
  intro n
  induction n with
  | zero =>
    intro i x z y
    simp only [pe, Nat.reduceAdd, univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_eq_zero, add_zero,
      prod_singleton]
    rfl
  | succ n ih =>
    intro i x z y
    rw [Fin.prod_univ_succ, pe, ih]
    congr 1
    refine prod_congr rfl fun r _ => ?_
    have e : ∀ s : Fin (n + 2), cyc (z 0) (Fin.tail z) y s = cyc x z y s.succ := by
      intro s
      conv_rhs => unfold cyc
      rw [Fin.cons_succ]
      unfold cyc
      conv_rhs => rw [← Fin.cons_self_tail z, ← Fin.cons_snoc_eq_snoc_cons]
    rw [e, e, Fin.val_succ, show i + 1 + r.val = i + (r.val + 1) by omega]
    rfl

/-- The steps of a removal sequence: even places outside `A`, odd places inside `A`. -/
def stepM (G A : SimpleGraph (Fin N)) (i : ℕ) : Matrix (Fin N) (Fin N) ℝ := if Even i then adj (G \ A) else adj A

/-- The steps of an addition sequence: even places inside `A`, odd places outside `A`. -/
def stepP (G A : SimpleGraph (Fin N)) (i : ℕ) : Matrix (Fin N) (Fin N) ℝ := if Even i then adj A else adj (G \ A)

/-- The valid removal sequences from `x` to `y`: distinct vertices, alternating steps, no step in `E`. -/
def remSeq (n : ℕ) (G A : SimpleGraph (Fin N)) (E : Finset (Sym2 (Fin N))) (x y : Fin N) :
    Finset (Fin n → Fin N) :=
  univ.filter fun z => Function.Injective (cyc x z y) ∧
    (∀ r : Fin (n + 1), (Even r.val → (G \ A).Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
      (¬Even r.val → A.Adj (cyc x z y r.castSucc) (cyc x z y r.succ))) ∧
    ∀ r : Fin (n + 1), s(cyc x z y r.castSucc, cyc x z y r.succ) ∉ E

/-- The addition sequences from `x` to `y` (only the steps are required). -/
def addSeq (n : ℕ) (G A : SimpleGraph (Fin N)) (x y : Fin N) : Finset (Fin n → Fin N) :=
  univ.filter fun z => ∀ r : Fin (n + 1), (Even r.val → A.Adj (cyc x z y r.castSucc) (cyc x z y r.succ)) ∧
      (¬Even r.val → (G \ A).Adj (cyc x z y r.castSucc) (cyc x z y r.succ))

lemma closing_step (hn : Even n) (x y : Fin N) (z : Fin n → Fin N) :
    cyc x z y (Fin.last (n + 1) + 1) = x ∧ Odd (Fin.last (n + 1)).val := by
  constructor
  · rw [Fin.last_add_one]; rfl
  · rw [Fin.val_last]; exact hn.add_one

lemma remSeq_alt (hn : Even n) {G A : SimpleGraph (Fin N)} {E : Finset (Sym2 (Fin N))} {x y : Fin N}
    (hxy : A.Adj x y) {z : Fin n → Fin N} (hz : z ∈ remSeq n G A E x y) : Alt A (cyc x z y) := by
  obtain ⟨-, h, -⟩ := (mem_filter.1 hz).2
  intro i
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨h1, h2⟩ := closing_step hn x y z
    rw [h1, cyc_last]
    exact ⟨fun _ => h2, fun _ => hxy.symm⟩
  | cast r =>
    rw [Fin.coeSucc_eq_succ, Fin.val_castSucc]
    constructor
    · intro ha
      by_contra ho
      exact ((h r).1 (Nat.not_odd_iff_even.1 ho)).2 ha
    · intro ho
      exact (h r).2 (Nat.not_even_iff_odd.2 ho)

/-- The exchange along a removal sequence: result. -/
theorem toggle_remSeq (hn : Even n) {G A : SimpleGraph (Fin N)} {k : ℕ} (hA : A ∈ factors G k)
    {E : Finset (Sym2 (Fin N))} (hE : ∀ e ∈ E, e ∈ A.edgeSet) {x y : Fin N} (hxy : A.Adj x y) (hxyE : s(x, y) ∉ E)
    {z : Fin n → Fin N} (hz : z ∈ remSeq n G A E x y) :
    toggle A (cyc x z y) ∈ factors G k ∧ (∀ e ∈ E, e ∈ (toggle A (cyc x z y)).edgeSet) ∧
      ¬(toggle A (cyc x z y)).Adj x y ∧ z ∈ addSeq n G (toggle A (cyc x z y)) x y := by
  have halt := remSeq_alt hn hxy hz
  obtain ⟨hinj, h, hnE⟩ := (mem_filter.1 hz).2
  obtain ⟨hA1, hA2⟩ := mem_factors.1 hA
  have hG : ∀ i, G.Adj (cyc x z y i) (cyc x z y (i + 1)) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨h1, h2⟩ := closing_step hn x y z
      rw [h1, cyc_last]; exact (hA2 hxy).symm
    | cast r =>
      rw [Fin.coeSucc_eq_succ]
      by_cases he : Even r.val
      · exact ((h r).1 he).1
      · exact hA2 ((h r).2 he)
  refine ⟨mem_factors.2 ⟨toggle_mem hn hA1 hinj halt, toggle_le hA2 hG⟩, ?_, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, toggle_adj]
      refine Or.inl ⟨hE _ he, ?_⟩
      intro hc
      simp only [cycG, SimpleGraph.fromRel_adj] at hc
      have key : ∀ i, s(cyc x z y i, cyc x z y (i + 1)) ∉ E := by
        intro i
        induction i using Fin.lastCases with
        | last =>
          obtain ⟨h1, -⟩ := closing_step hn x y z
          rw [h1, cyc_last, Sym2.eq_swap]; exact hxyE
        | cast r => rw [Fin.coeSucc_eq_succ]; exact hnE r
      rcases hc with ⟨-, ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩⟩
      · exact key i he
      · rw [Sym2.eq_swap] at he; exact key i he
  · have h1 := toggle_step (A := A) hinj (Fin.last (n + 1))
    rw [(closing_step hn x y z).1, cyc_last] at h1
    rw [SimpleGraph.adj_comm, h1]
    exact fun h => h hxy.symm
  · refine mem_filter.2 ⟨mem_univ _, fun r => ?_⟩
    have h1 := toggle_step (A := A) hinj r.castSucc
    have h2 := halt r.castSucc
    have h3 := hG r.castSucc
    rw [Fin.coeSucc_eq_succ] at h1 h2 h3
    rw [Fin.val_castSucc] at h2
    refine ⟨fun he => h1.2 fun ha => ?_, fun he => ⟨h3, fun ha => ?_⟩⟩
    · exact (Nat.not_odd_iff_even.2 he) (h2.1 ha)
    · exact (h1.1 ha) (h2.2 (Nat.not_even_iff_odd.1 he))

/-- **Double counting.** `ρ ≥ 0` is a weight on the `k`-factors which changes by a factor at most `M` along the exchanges
of length `n + 2`. -/
theorem switch_count (hn : Even n) {G : SimpleGraph (Fin N)} {k : ℕ} (ρ : SimpleGraph (Fin N) → ℝ)
    (hρ : ∀ A, 0 ≤ ρ A) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ A ∈ factors G k, ∀ c : Fin (n + 2) → Fin N, Function.Injective c → toggle A c ∈ factors G k →
      ρ A ≤ M * ρ (toggle A c))
    (E : Finset (Sym2 (Fin N))) {x y : Fin N} (hxyE : s(x, y) ∉ E) :
    ∑ A ∈ (factors G k).filter (fun A => (∀ e ∈ E, e ∈ A.edgeSet) ∧ A.Adj x y),
        ρ A * (remSeq n G A E x y).card ≤
      M * ∑ A ∈ (factors G k).filter (fun A => (∀ e ∈ E, e ∈ A.edgeSet) ∧ ¬A.Adj x y),
        ρ A * (addSeq n G A x y).card := by
  set S := (factors G k).filter (fun A => (∀ e ∈ E, e ∈ A.edgeSet) ∧ A.Adj x y) with hS
  set S' := (factors G k).filter (fun A => (∀ e ∈ E, e ∈ A.edgeSet) ∧ ¬A.Adj x y) with hS'
  have e1 : ∀ A, ρ A * ((remSeq n G A E x y).card : ℝ) = ∑ z, if z ∈ remSeq n G A E x y then ρ A else 0 := by
    intro A; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  have e2 : ∀ A, ρ A * ((addSeq n G A x y).card : ℝ) = ∑ z, if z ∈ addSeq n G A x y then ρ A else 0 := by
    intro A; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  simp only [e1, e2]
  rw [sum_comm, sum_comm (s := S'), mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum, ← sum_filter, ← sum_filter_of_ne (s := S') (p := fun A => z ∈ addSeq n G A x y)]
  swap
  · intro A _ h; by_contra h'; simp [h'] at h
  have hmaps : ∀ A ∈ S.filter (fun A => z ∈ remSeq n G A E x y),
      toggle A (cyc x z y) ∈ S'.filter (fun A => z ∈ addSeq n G A x y) := by
    intro A hA
    obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
    obtain ⟨hA3, hA4, hA5⟩ := mem_filter.1 hA1
    obtain ⟨h1, h2, h3, h4⟩ := toggle_remSeq hn hA3 hA4 hA5 hxyE hA2
    exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h2, h3⟩, h4⟩
  have hinj : Set.InjOn (fun A => toggle A (cyc x z y)) (S.filter (fun A => z ∈ remSeq n G A E x y) : Set _) := by
    intro A _ B _ h
    have := congrArg (fun A => toggle A (cyc x z y)) h
    simpa [toggle_toggle] using this
  calc ∑ A ∈ S.filter (fun A => z ∈ remSeq n G A E x y), ρ A
      ≤ ∑ A ∈ S.filter (fun A => z ∈ remSeq n G A E x y), M * ρ (toggle A (cyc x z y)) := by
        refine sum_le_sum fun A hA => ?_
        obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
        have h1 := (mem_filter.1 (mem_filter.1 (hmaps A hA)).1).1
        exact hM A (mem_filter.1 hA1).1 _ ((mem_filter.1 hA2).2.1) h1
    _ = ∑ B ∈ (S.filter (fun A => z ∈ remSeq n G A E x y)).image (fun A => toggle A (cyc x z y)), M * ρ B :=
        (sum_image (f := fun B => M * ρ B) hinj).symm
    _ ≤ ∑ B ∈ S'.filter (fun A => z ∈ addSeq n G A x y), M * ρ B := by
        refine sum_le_sum_of_subset_of_nonneg (fun B hB => ?_) fun B hB _ => ?_
        · obtain ⟨A, hA, rfl⟩ := mem_image.1 hB; exact hmaps A hA
        · exact mul_nonneg hM0 (hρ B)
    _ = _ := by
        refine sum_congr rfl fun B hB => ?_
        rw [if_pos (mem_filter.1 hB).2]

end

end DenseHost.Switch
