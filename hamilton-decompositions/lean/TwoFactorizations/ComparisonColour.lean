module

public import TwoFactorizations.SmallDegrees
public import TwoFactorizations.Consistency
public import TwoFactorizations.Gain

/-!
# Injective copies of a fixed graph: a random set of colours

Adapted from `Sequential/Colour.lean` of the library `OneFactorizations`. A colour is a 2-factor. In a uniform injective
copy of `F`, two adjacent edges have the same colour with probability `1 / (N - 2)`, two edges without common vertex
with probability `2 / (N - 2)`.
-/

@[expose] public section

namespace TwoFactorizations.Cmp

open Finset Filter
open OneFactorizations (regs Emu Word)
open OneFactorizations.Sequential (inj Cyc Del Dpairs card_supersets card_adj_pairs card_Dpairs Del_nonneg
  Del_antitone Del_le_pow Del_succ)
open TwoFactorizations.SmallDeg (card_nbr card_darts card_darts')
open scoped Classical

noncomputable section

variable {N v d j k : ℕ}

/-! ## The colour of a pair -/

/-- The colour of a pair in a factorization. -/
def colOf [NeZero d] (T : Fin d → SimpleGraph (Fin N)) (z : Sym2 (Fin N)) : Fin d :=
  if h : ∃ i, z ∈ (T i).edgeSet then h.choose else 0

lemma adj_unique {T : Fin d → SimpleGraph (Fin N)} (hT : IsPartial T) {i k : Fin d} {x y : Fin N}
    (h1 : (T i).Adj x y) (h2 : (T k).Adj x y) : i = k := by
  by_contra h
  exact SimpleGraph.disjoint_left.1 (hT.2 h) x y h1 h2

/-- The data of a factorization. -/
structure Fac (N d : ℕ) where
  T : Fin d → SimpleGraph (Fin N)
  partl : IsPartial T
  total : ∀ x y : Fin N, x ≠ y → ∃ i, (T i).Adj x y

lemma exists_colour {n : ℕ} {T : Fin n → SimpleGraph (Fin (2 * n + 1))} (hT : IsPartial T) {x y : Fin (2 * n + 1)}
    (hxy : x ≠ y) : ∃ i, (T i).Adj x y := by
  rw [← union_adj, union_eq_top hT]
  exact hxy

variable [NeZero d] (Φ : Fac N d) (F : SimpleGraph (Fin v))

lemma Fac.apply_col {x y : Fin N} (hxy : x ≠ y) : (Φ.T (colOf Φ.T s(x, y))).Adj x y := by
  have hE : ∃ i, s(x, y) ∈ (Φ.T i).edgeSet := Φ.total x y hxy
  unfold colOf
  rw [dif_pos hE]
  exact hE.choose_spec

lemma Fac.col_iff {x y : Fin N} (hxy : x ≠ y) (i : Fin d) : colOf Φ.T s(x, y) = i ↔ (Φ.T i).Adj x y := by
  constructor
  · rintro rfl; exact Φ.apply_col hxy
  · intro h; exact adj_unique Φ.partl (Φ.apply_col hxy) h

/-- The colour of the image of an edge of `F`. -/
def ecol (φ : Fin v ↪ Fin N) (e : Sym2 (Fin v)) : Fin d := colOf Φ.T (e.map φ)

/-- The colours used by the copy `φ`. -/
def used (φ : Fin v ↪ Fin N) : Finset (Fin d) := F.edgeFinset.image (ecol Φ φ)

lemma map_le_iff (φ : Fin v ↪ Fin N) (S : Finset (Fin d)) : F.map φ ≤ unionOn Φ.T S ↔ used Φ F φ ⊆ S := by
  rw [SimpleGraph.map_le_iff_le_comap]
  unfold used
  rw [image_subset_iff]
  have key : ∀ a b, F.Adj a b → ((unionOn Φ.T S).Adj (φ a) (φ b) ↔ ecol Φ φ s(a, b) ∈ S) := by
    intro a b h
    have hne : φ a ≠ φ b := φ.injective.ne h.ne
    rw [unionOn_adj]
    unfold ecol
    rw [Sym2.map_mk]
    constructor
    · rintro ⟨i, hi, hT⟩
      rwa [(Φ.col_iff hne i).2 hT]
    · intro h'
      exact ⟨_, h', Φ.apply_col hne⟩
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact (key a b he).1 (h he)
  · intro h a b hab
    exact (key a b hab).2 (h _ (SimpleGraph.mem_edgeFinset.2 hab))

lemma avgSub_inj (hj : j ≤ d) : avgSub j Φ.T (inj F) = ∑ φ : Fin v ↪ Fin N, Del d j (used Φ F φ).card := by
  have h1 : ∀ S : Finset (Fin d), inj F (unionOn Φ.T S)
      = ∑ φ : Fin v ↪ Fin N, if used Φ F φ ⊆ S then (1 : ℝ) else 0 := by
    intro S
    unfold inj
    rw [sum_boole]
    congr 2
    ext φ
    simp only [mem_filter, mem_univ, true_and, map_le_iff]
  unfold avgSub
  simp only [h1]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun φ _ => ?_
  rw [sum_boole, card_supersets _ hj]

/-! ## Restriction of an injective map to a few points -/

lemma card_fibre_le (ι : Fin k ↪ Fin v) (ψ ψ' : Fin k ↪ Fin N) :
    (univ.filter fun φ : Fin v ↪ Fin N => ι.trans φ = ψ).card ≤
      (univ.filter fun φ : Fin v ↪ Fin N => ι.trans φ = ψ').card := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ψ ψ' ψ.injective ψ'.injective
  refine card_le_card_of_injOn (fun φ => φ.trans π.toEmbedding) (fun φ hφ => ?_) fun φ _ φ' _ h => ?_
  · have h := (mem_filter.1 hφ).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    ext i
    have : φ (ι i) = ψ i := DFunLike.congr_fun h i
    change (π (φ (ι i)) : ℕ) = ψ' i
    rw [this, hπ]
  · ext x
    exact congrArg Fin.val (π.injective (DFunLike.congr_fun h x))

/-- A property of the restriction of a uniform injective map to `k` points. -/
lemma card_restrict (ι : Fin k ↪ Fin v) (P : (Fin k ↪ Fin N) → Prop) [DecidablePred P] :
    (univ.filter fun φ : Fin v ↪ Fin N => P (ι.trans φ)).card * Fintype.card (Fin k ↪ Fin N) =
      Fintype.card (Fin v ↪ Fin N) * (univ.filter P).card := by
  rcases isEmpty_or_nonempty (Fin k ↪ Fin N) with h | ⟨⟨ψ0⟩⟩
  · simp
  set c : (Fin k ↪ Fin N) → ℕ := fun ψ => (univ.filter fun φ : Fin v ↪ Fin N => ι.trans φ = ψ).card with hc
  have hcc : ∀ ψ, c ψ = c ψ0 := fun ψ => le_antisymm (card_fibre_le ι _ _) (card_fibre_le ι _ _)
  have h1 : (univ.filter fun φ : Fin v ↪ Fin N => P (ι.trans φ)).card = (univ.filter P).card * c ψ0 := by
    rw [card_eq_sum_card_fiberwise (f := fun φ : Fin v ↪ Fin N => ι.trans φ) (t := univ.filter P)
      (fun φ hφ => by simpa using hφ), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun ψ hψ => ?_
    rw [← hcc ψ, hc]
    congr 1
    ext φ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨(mem_filter.1 hψ).2, rfl⟩
  have h2 : Fintype.card (Fin v ↪ Fin N) = Fintype.card (Fin k ↪ Fin N) * c ψ0 := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun φ : Fin v ↪ Fin N => ι.trans φ) (t := univ)
      (fun _ _ => mem_univ _), ← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun ψ _ => hcc ψ
  rw [h1, h2]; ring

/-! ## Two edges of the same colour -/

/-- The other neighbour. -/
lemma exists_other {G : SimpleGraph (Fin N)} (hG : G ∈ regs N 2) {x y : Fin N} (h : G.Adj x y) :
    ∃ z, z ≠ y ∧ G.Adj x z ∧ ∀ w, w ≠ y → G.Adj x w → w = z := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (card_nbr hG x)
  have mem : ∀ w, G.Adj x w ↔ w = a ∨ w = b := by
    intro w
    have : w ∈ (univ.filter fun w => G.Adj x w) ↔ w ∈ ({a, b} : Finset (Fin N)) := by rw [he]
    simpa using this
  rcases (mem y).1 h with rfl | rfl
  · exact ⟨b, hab.symm, (mem b).2 (Or.inr rfl), fun w h1 h2 => ((mem w).1 h2).resolve_left h1⟩
  · exact ⟨a, hab, (mem a).2 (Or.inl rfl), fun w h1 h2 => ((mem w).1 h2).resolve_right h1⟩

lemma card_offDiag_univ : ((univ : Finset (Fin N)).offDiag).card = N * (N - 1) := by
  rw [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub, mul_one]

lemma count3 : (univ.filter fun ψ : Fin 3 ↪ Fin N =>
    colOf Φ.T s(ψ 0, ψ 1) = colOf Φ.T s(ψ 0, ψ 2)).card = N * (N - 1) := by
  rw [← card_offDiag_univ]
  refine card_bij (fun ψ _ => (ψ 0, ψ 1)) (fun ψ _ => ?_) (fun ψ hψ ψ' hψ' h => ?_) (fun p hp => ?_)
  · rw [mem_offDiag]
    exact ⟨mem_univ _, mem_univ _, ψ.injective.ne (by decide)⟩
  · have h1 := (mem_filter.1 hψ).2
    have h2 := (mem_filter.1 hψ').2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    have a1 := Φ.apply_col (ψ.injective.ne (show (0 : Fin 3) ≠ 1 by decide))
    have a2 := (Φ.col_iff (ψ.injective.ne (show (0 : Fin 3) ≠ 2 by decide)) _).1 h1.symm
    have a3 := (Φ.col_iff (ψ'.injective.ne (show (0 : Fin 3) ≠ 2 by decide)) _).1 h2.symm
    rw [← h3, ← h4] at a3
    obtain ⟨z, -, -, hz⟩ := exists_other (Φ.partl.1 _) a1
    have h5 : ψ 2 = ψ' 2 := (hz _ (ψ.injective.ne (by decide)) a2).trans
      (hz _ (by rw [h4]; exact ψ'.injective.ne (by decide)) a3).symm
    ext i
    refine congrArg Fin.val ?_
    fin_cases i
    · exact h3
    · exact h4
    · exact h5
  · obtain ⟨x, y⟩ := p
    have hxy : x ≠ y := (mem_offDiag.1 hp).2.2
    have a1 := Φ.apply_col hxy
    obtain ⟨z, h1, h2, -⟩ := exists_other (Φ.partl.1 _) a1
    have hin : Function.Injective ![x, y, z] := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢
      · exact hxy h
      · exact h2.ne h
      · exact hxy h.symm
      · exact h1 h.symm
      · exact h2.ne h.symm
      · exact h1 h
    refine ⟨⟨![x, y, z], hin⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    exact ((Φ.col_iff h2.ne _).2 h2).symm

/-- The ordered edges of a 2-factor which avoid the two ends of one of its edges. -/
lemma card_far_darts {G : SimpleGraph (Fin N)} (hG : G ∈ regs N 2) {x y : Fin N} (h : G.Adj x y) :
    (univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ p.1 ∉ ({x, y} : Finset (Fin N)) ∧
      p.2 ∉ ({x, y} : Finset (Fin N))).card + 6 = 2 * N := by
  set B : Finset (Fin N) := {x, y} with hB
  have hBc : B.card = 2 := card_pair h.ne
  set D := univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2 with hD
  have t0 : D.card = 2 * N := by
    have := card_darts hG (univ : Finset (Fin N))
    simpa using this
  have t1 : (D.filter fun p => p.1 ∈ B).card = 4 := by
    have := card_darts hG B
    rw [hBc] at this
    rw [hD, filter_filter]; exact this
  have t2 : (D.filter fun p => p.2 ∈ B).card = 4 := by
    have := card_darts' hG B
    rw [hBc] at this
    rw [hD, filter_filter]; exact this
  have t3 : ((D.filter fun p => p.2 ∈ B).filter fun p => p.1 ∈ B).card = 2 := by
    have : ((D.filter fun p => p.2 ∈ B).filter fun p => p.1 ∈ B) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [hD, hB, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
        · exact absurd rfl h1.ne
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact absurd rfl h1.ne
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨h, Or.inr rfl⟩, Or.inl rfl⟩
        · exact ⟨⟨h.symm, Or.inl rfl⟩, Or.inr rfl⟩
    rw [this, card_pair]
    intro h'
    exact h.ne (Prod.mk.inj h').1
  have s1 := card_filter_add_card_filter_not (s := D) (fun p => p.1 ∈ B)
  have s2 := card_filter_add_card_filter_not (s := D.filter fun p => p.2 ∈ B) (fun p => p.1 ∈ B)
  have s3 := card_filter_add_card_filter_not (s := D.filter fun p => ¬p.1 ∈ B) (fun p => p.2 ∈ B)
  have e1 : (D.filter fun p => ¬p.1 ∈ B).filter (fun p => p.2 ∈ B)
      = (D.filter fun p => p.2 ∈ B).filter fun p => ¬p.1 ∈ B := by
    ext p; simp only [mem_filter]; tauto
  have e2 : (D.filter fun p => ¬p.1 ∈ B).filter (fun p => ¬p.2 ∈ B)
      = univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ p.1 ∉ B ∧ p.2 ∉ B := by
    ext p; simp only [hD, mem_filter]; tauto
  rw [e1, e2] at s3
  omega

lemma count4 : (univ.filter fun ψ : Fin 4 ↪ Fin N =>
    colOf Φ.T s(ψ 0, ψ 1) = colOf Φ.T s(ψ 2, ψ 3)).card = N * (N - 1) * (2 * N - 6) := by
  set S : Fin N × Fin N → Finset (Fin N × Fin N) := fun q =>
    univ.filter fun p => (Φ.T (colOf Φ.T s(q.1, q.2))).Adj p.1 p.2 ∧ p.1 ∉ ({q.1, q.2} : Finset (Fin N)) ∧
      p.2 ∉ ({q.1, q.2} : Finset (Fin N)) with hS
  have h1 : ((univ : Finset (Fin N)).offDiag.sigma S).card = N * (N - 1) * (2 * N - 6) := by
    rw [card_sigma, ← card_offDiag_univ, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun q hq => ?_
    have := card_far_darts (Φ.partl.1 _) (Φ.apply_col (mem_offDiag.1 hq).2.2)
    simp only [hS]
    omega
  rw [← h1]
  refine card_bij (fun ψ _ => ⟨(ψ 0, ψ 1), (ψ 2, ψ 3)⟩) (fun ψ hψ => ?_) (fun ψ hψ ψ' hψ' h => ?_) (fun p hp => ?_)
  · rw [mem_sigma, mem_offDiag]
    refine ⟨⟨mem_univ _, mem_univ _, ψ.injective.ne (by decide)⟩, mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩⟩
    · exact (Φ.col_iff (ψ.injective.ne (by decide)) _).1 (mem_filter.1 hψ).2.symm
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ψ.injective.ne (by decide), ψ.injective.ne (by decide)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ψ.injective.ne (by decide), ψ.injective.ne (by decide)⟩
  · simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
    ext i
    refine congrArg Fin.val ?_
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1
    · exact h.2.2
  · obtain ⟨⟨x, y⟩, ⟨z, w⟩⟩ := p
    rw [mem_sigma, mem_offDiag] at hp
    obtain ⟨⟨-, -, hxy⟩, h2⟩ := hp
    obtain ⟨h3, h4, h5⟩ := (mem_filter.1 h2).2
    simp only [mem_insert, mem_singleton, not_or] at h3 h4 h5 hxy
    have hzw : z ≠ w := h3.ne
    have hin : Function.Injective ![x, y, z, w] := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢
      · exact hxy h
      · exact h4.1 h.symm
      · exact h5.1 h.symm
      · exact hxy h.symm
      · exact h4.2 h.symm
      · exact h5.2 h.symm
      · exact h4.1 h
      · exact h4.2 h
      · exact hzw h
      · exact h5.1 h
      · exact h5.2 h
      · exact hzw h.symm
    refine ⟨⟨![x, y, z, w], hin⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    exact ((Φ.col_iff hzw _).2 h3).symm

/-- Two adjacent edges have the same colour in a proportion `1/(N-2)` of the copies. -/
lemma card_same_adj {a b c : Fin v} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hN : 3 ≤ N) :
    (univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ s(a, b) = ecol Φ φ s(a, c)).card * (N - 2)
      = Fintype.card (Fin v ↪ Fin N) := by
  have hin : Function.Injective ![a, b, c] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    · exact hab h
    · exact hac h
    · exact hab h.symm
    · exact hbc h
    · exact hac h.symm
    · exact hbc h.symm
  have h := card_restrict (N := N) (k := 3) ⟨![a, b, c], hin⟩
    (fun ψ : Fin 3 ↪ Fin N => colOf Φ.T s(ψ 0, ψ 1) = colOf Φ.T s(ψ 0, ψ 2))
  rw [count3 Φ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at h
  have e : N.descFactorial 3 = N * (N - 1) * (N - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring_nf; simp [Nat.mul_comm, Nat.mul_left_comm]
  rw [e] at h
  have hpos : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc _ = (univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ s(a, b) = ecol Φ φ s(a, c)).card *
        (N * (N - 1) * (N - 2)) := by ring
    _ = _ := h

/-- Two edges without common vertex have the same colour in a proportion `2/(N-2)` of the copies. -/
lemma card_same_far {a b c e : Fin v} (hab : a ≠ b) (hce : c ≠ e) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hN : 4 ≤ N) :
    (univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ s(a, b) = ecol Φ φ s(c, e)).card * (N - 2)
      = 2 * Fintype.card (Fin v ↪ Fin N) := by
  have hin : Function.Injective ![a, b, c, e] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    · exact hab h
    · exact hac h
    · exact hae h
    · exact hab h.symm
    · exact hbc h
    · exact hbe h
    · exact hac h.symm
    · exact hbc h.symm
    · exact hce h
    · exact hae h.symm
    · exact hbe h.symm
    · exact hce h.symm
  have h := card_restrict (N := N) (k := 4) ⟨![a, b, c, e], hin⟩
    (fun ψ : Fin 4 ↪ Fin N => colOf Φ.T s(ψ 0, ψ 1) = colOf Φ.T s(ψ 2, ψ 3))
  rw [count4 Φ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at h
  have e1 : N.descFactorial 4 = N * (N - 1) * (N - 3) * (N - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring_nf; simp [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : 2 * N - 6 = 2 * (N - 3) := by omega
  rw [e1, e2] at h
  have hpos : 0 < N * (N - 1) * (N - 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc _ = (univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ s(a, b) = ecol Φ φ s(c, e)).card *
        (N * (N - 1) * (N - 3) * (N - 2)) := by ring
    _ = _ := h
    _ = _ := by ring

/-- Ordered pairs of distinct edges with a common vertex. -/
def Apairs : Finset (Sym2 (Fin v) × Sym2 (Fin v)) :=
  F.edgeFinset.offDiag.filter fun q => ∃ x, x ∈ q.1 ∧ x ∈ q.2

lemma card_Apairs : ((Apairs F).card : ℝ) = 2 * ∑ x, ((F.degree x).choose 2 : ℝ) := by
  have h := card_Dpairs F
  have h1 : (Apairs F).card + (Dpairs F).card = F.edgeFinset.offDiag.card :=
    card_filter_add_card_filter_not (s := F.edgeFinset.offDiag) (fun q => ∃ x, x ∈ q.1 ∧ x ∈ q.2)
  have h2 : ((Apairs F).card : ℝ) + (Dpairs F).card = F.edgeFinset.card * ((F.edgeFinset.card : ℝ) - 1) := by
    rw [← Nat.cast_add, h1, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  linarith

/-- Number of ordered pairs of distinct edges with equal colour. -/
def msame (φ : Fin v ↪ Fin N) : ℕ := (F.edgeFinset.offDiag.filter fun q => ecol Φ φ q.1 = ecol Φ φ q.2).card

lemma sum_msame (hN : 4 ≤ N) : ∑ φ : Fin v ↪ Fin N, (msame Φ F φ : ℝ)
    = ((Apairs F).card + 2 * (Dpairs F).card) * (Fintype.card (Fin v ↪ Fin N) : ℝ) / ((N : ℝ) - 2) := by
  have h3 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [eq_div_iff h3.ne']
  set E : ℝ := (Fintype.card (Fin v ↪ Fin N) : ℝ) with hE
  set g : Sym2 (Fin v) × Sym2 (Fin v) → ℝ := fun q =>
    ((univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ q.1 = ecol Φ φ q.2).card : ℝ) * ((N : ℝ) - 2) with hg
  have e : (∑ φ : Fin v ↪ Fin N, (msame Φ F φ : ℝ)) * ((N : ℝ) - 2) = ∑ q ∈ F.edgeFinset.offDiag, g q := by
    unfold msame
    simp only [← sum_boole, hg]
    rw [sum_comm, sum_mul]
  have cast2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have ga : ∀ q ∈ Apairs F, g q = E := by
    rintro ⟨e1, e2⟩ hq
    simp only [Apairs, mem_filter, mem_offDiag, SimpleGraph.mem_edgeFinset] at hq
    obtain ⟨⟨h1, h2, h12⟩, x, hx1, hx2⟩ := hq
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hx1
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 hx2
    rw [SimpleGraph.mem_edgeSet] at h1 h2
    have := card_same_adj Φ h1.ne h2.ne (fun h => h12 (by rw [h])) (by omega : 3 ≤ N)
    simp only [hg, hE, ← cast2]
    exact_mod_cast this
  have gd : ∀ q ∈ Dpairs F, g q = 2 * E := by
    rintro ⟨e1, e2⟩ hq
    simp only [Dpairs, mem_filter, mem_offDiag, SimpleGraph.mem_edgeFinset] at hq
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := hq
    induction e1 using Sym2.ind with
    | _ a b =>
      induction e2 using Sym2.ind with
      | _ c e =>
        rw [SimpleGraph.mem_edgeSet] at h1 h2
        push Not at h3
        have ha := h3 a (Sym2.mem_mk_left _ _)
        have hb := h3 b (Sym2.mem_mk_right _ _)
        rw [Sym2.mem_iff, not_or] at ha hb
        have := card_same_far Φ h1.ne h2.ne ha.1 ha.2 hb.1 hb.2 hN
        simp only [hg, hE, ← cast2]
        exact_mod_cast this
  rw [e, ← sum_filter_add_sum_filter_not F.edgeFinset.offDiag (fun q => ∃ x, x ∈ q.1 ∧ x ∈ q.2)]
  have s1 : ∑ q ∈ Apairs F, g q = (Apairs F).card * E := by
    rw [sum_congr rfl ga, sum_const, nsmul_eq_mul]
  have s2 : ∑ q ∈ Dpairs F, g q = (Dpairs F).card * (2 * E) := by
    rw [sum_congr rfl gd, sum_const, nsmul_eq_mul]
  change ∑ q ∈ Apairs F, g q + ∑ q ∈ Dpairs F, g q = _
  rw [s1, s2]; ring

lemma msame_of_injOn {φ : Fin v ↪ Fin N} (h : (used Φ F φ).card = F.edgeFinset.card) : msame Φ F φ = 0 := by
  rw [msame, card_eq_zero, filter_eq_empty_iff]
  intro q hq h'
  rw [mem_offDiag] at hq
  exact hq.2.2 (card_image_iff.1 h hq.1 hq.2.1 h')

lemma msame_of_one {φ : Fin v ↪ Fin N} (h : (used Φ F φ).card + 1 = F.edgeFinset.card) : msame Φ F φ = 2 := by
  set f := ecol Φ φ with hf
  have hni : ¬ Set.InjOn f F.edgeFinset := by
    intro hi
    have := card_image_of_injOn hi
    unfold used at h
    rw [← hf] at h
    omega
  obtain ⟨x, hx, y, hy, hxy, hne⟩ : ∃ x ∈ F.edgeFinset, ∃ y ∈ F.edgeFinset, f x = f y ∧ x ≠ y := by
    simp only [Set.InjOn, not_forall] at hni
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hni
    exact ⟨x, hx, y, hy, h1, h2⟩
  have hinj : Set.InjOn f (F.edgeFinset.erase y) := by
    refine card_image_iff.1 ?_
    have : (F.edgeFinset.erase y).image f = used Φ F φ := by
      unfold used
      rw [← hf]
      refine subset_antisymm (image_subset_image (erase_subset _ _)) fun c hc => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hc
      by_cases hzy : z = y
      · exact mem_image.2 ⟨x, mem_erase.2 ⟨hne, hx⟩, by rw [hzy, hxy]⟩
      · exact mem_image_of_mem _ (mem_erase.2 ⟨hzy, hz⟩)
    rw [this, card_erase_of_mem hy]
    omega
  have key : F.edgeFinset.offDiag.filter (fun q => f q.1 = f q.2) = {(x, y), (y, x)} := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hab⟩, hfab⟩
      by_cases h1 : a = y
      · subst h1
        have hb' : b ∈ F.edgeFinset.erase a := mem_erase.2 ⟨Ne.symm hab, hb⟩
        have hx' : x ∈ F.edgeFinset.erase a := mem_erase.2 ⟨hne, hx⟩
        exact Or.inr ⟨rfl, hinj hb' hx' (hfab.symm.trans hxy.symm)⟩
      · have ha' : a ∈ F.edgeFinset.erase y := mem_erase.2 ⟨h1, ha⟩
        by_cases h2 : b = y
        · subst h2
          have hx' : x ∈ F.edgeFinset.erase b := mem_erase.2 ⟨hne, hx⟩
          exact Or.inl ⟨hinj ha' hx' (hfab.trans hxy.symm), rfl⟩
        · have hb' : b ∈ F.edgeFinset.erase y := mem_erase.2 ⟨h2, hb⟩
          exact absurd (hinj ha' hb' hfab) hab
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hx, hy, hne⟩, hxy⟩
      · exact ⟨⟨hy, hx, hne.symm⟩, hxy.symm⟩
  unfold msame
  rw [← hf, key, card_pair]
  intro h
  exact hne (Prod.mk.inj h).1

/-! ## Decomposition of the average -/

/-- The part of `Δ_ν` which is not given by the two main terms. -/
def brk (j : ℕ) (φ : Fin v ↪ Fin N) : ℝ :=
  Del d j (used Φ F φ).card - Del d j F.edgeFinset.card -
    (msame Φ F φ : ℝ) / 2 * (Del d j (F.edgeFinset.card - 1) - Del d j F.edgeFinset.card)

lemma avgSub_inj_decomp (hj : j ≤ d) (hN : 4 ≤ N) :
    avgSub j Φ.T (inj F) = (Fintype.card (Fin v ↪ Fin N) : ℝ) *
        (Del d j F.edgeFinset.card + (((Apairs F).card : ℝ) / 2 + (Dpairs F).card) / ((N : ℝ) - 2) *
          (Del d j (F.edgeFinset.card - 1) - Del d j F.edgeFinset.card))
      + ∑ φ : Fin v ↪ Fin N, brk Φ F j φ := by
  rw [avgSub_inj Φ F hj]
  have e : ∀ φ : Fin v ↪ Fin N, Del d j (used Φ F φ).card
      = Del d j F.edgeFinset.card + (msame Φ F φ : ℝ) *
        ((Del d j (F.edgeFinset.card - 1) - Del d j F.edgeFinset.card) / 2) + brk Φ F j φ := by
    intro φ; unfold brk; ring
  simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
  rw [sum_msame Φ F hN]
  ring

lemma abs_brk_le (hj : j ≤ d) (φ : Fin v ↪ Fin N) :
    |brk Φ F j φ| ≤ if (used Φ F φ).card + 2 ≤ F.edgeFinset.card then
      (1 + (F.edgeFinset.card : ℝ) ^ 2) * Del d j (used Φ F φ).card else 0 := by
  set E := F.edgeFinset.card with hE
  have hν : (used Φ F φ).card ≤ E := card_image_le
  split
  swap
  · rename_i h
    have : (used Φ F φ).card = E ∨ (used Φ F φ).card + 1 = E := by omega
    have hz : brk Φ F j φ = 0 := by
      unfold brk
      rcases this with h1 | h1
      · rw [msame_of_injOn Φ F h1, ← hE, h1]; simp
      · rw [msame_of_one Φ F h1, ← hE, show E - 1 = (used Φ F φ).card by omega]
        push_cast; ring
    rw [hz, abs_zero]
  rename_i h
  have h1 := Del_antitone (d := d) hj (show (used Φ F φ).card ≤ E - 1 by omega)
  have h2 := Del_antitone (d := d) hj (show E - 1 ≤ E by omega)
  have h3 := Del_nonneg d j E
  have hm : (msame Φ F φ : ℝ) ≤ (E : ℝ) ^ 2 := by
    have : msame Φ F φ ≤ E * E := by
      refine (card_filter_le _ _).trans ?_
      rw [offDiag_card, ← hE]; omega
    rw [sq]; exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ msame Φ F φ := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left (show Del d j (E - 1) - Del d j E ≤
    Del d j (used Φ F φ).card by linarith) (show 0 ≤ (msame Φ F φ : ℝ) / 2 by positivity)
  have h5 := mul_nonneg (show 0 ≤ (msame Φ F φ : ℝ) / 2 by positivity)
    (show 0 ≤ Del d j (E - 1) - Del d j E by linarith)
  have h6 := mul_le_mul_of_nonneg_right (show (msame Φ F φ : ℝ) / 2 ≤ (E : ℝ) ^ 2 by
    linarith [sq_nonneg (E : ℝ)]) (Del_nonneg d j (used Φ F φ).card)
  unfold brk
  rw [← hE, abs_le]
  constructor <;> nlinarith

end

end TwoFactorizations.Cmp
