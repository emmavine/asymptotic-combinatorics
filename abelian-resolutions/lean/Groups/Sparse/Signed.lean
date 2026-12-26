module

public import Groups.Steps
public import Groups.Sparse.Lists

/-!
# Dense tables in which the places of value zero are not used

`DenseLists` allows a place of value `0` to be used once with each sign. If only one sign is allowed at each place, this cannot
happen (`fixed`). For general signs we write `[E, 0; 0, 0] = [E⁺, -E⁺; -E⁺, E⁺] + [-E⁻, E⁺; E⁺, -E⁺]`, with a second copy of the rows and
of the columns: two tables with zero margins and fixed signs (`signed`).
-/

@[expose] public section

namespace Groups.Lists

open Finset

lemma ent_pn {R K : Type} [DecidableEq R] [DecidableEq K] {r : Rect R K} (h : r.Ok) (q : R × K) :
    r.ent q = (if r.Pos q then 1 else 0) - if r.Neg q then 1 else 0 := by
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, h1, h2⟩ : ∃ r', r' = r ∧ r'.1.1 ≠ r'.2.1 ∧ r'.1.2 ≠ r'.2.2 := ⟨r, rfl, h⟩
  obtain ⟨i, x⟩ := q
  subst h1
  obtain ⟨h2, h3⟩ := h2
  dsimp only at h2 h3
  simp only [Rect.ent, Rect.Pos, Rect.Neg, Prod.mk.injEq]
  by_cases e1 : i = a <;> by_cases e2 : i = c <;> by_cases e3 : x = b <;> by_cases e4 : x = d <;>
    simp_all

/-- The constant of the dense lists, for the sizes `α`, `β` and a bound `μ` of the logarithms. -/
structure DB {R K : Type} [DecidableEq R] [DecidableEq K] (L : Lst R K) (A : Finset R) (B : Finset K) (C μ : ℝ) : Prop where
  bd : L.Bd C (fun p => if p.1 ∈ A ∧ p.2 ∈ B then C else 0) (fun i => if i ∈ A then C * (B.card * μ) else 0)
    (fun x => if x ∈ B then C * (A.card * μ) else 0) (C * ((A.card + B.card + 1) * μ)) (C * (A.card * B.card * μ ^ 2))

section Fixed

variable {R K : Type} [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K]

lemma sum_support {T : Type} [Fintype T] [DecidableEq T] (A : Finset T) (f : T → ℤ) (h : ∀ t, f t ≠ 0 → t ∈ A) :
    ∑ a : A, f a = ∑ t, f t := by
  rw [sum_coe_sort A f]
  exact sum_subset (subset_univ _) fun t _ ht => by_contra fun h' => ht (h t h')

/-- Dense tables on `A × B` with at most one sign allowed at each place. -/
theorem fixed (dl : DenseLists) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (R K : Type) [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K]
    (A : Finset R) (B : Finset K) (Ap Am : R × K → Prop) (μ : ℝ), 1 ≤ μ → Real.log (2 * A.card) ≤ μ →
    Real.log (2 * B.card) ≤ μ → (∀ p, ¬(Ap p ∧ Am p)) → ∃ L : Lst R K,
      (∀ E : R × K → ℤ, (∀ p, E p = 0 ∨ (E p = 1 ∧ Ap p) ∨ (E p = -1 ∧ Am p)) → (∀ p, E p ≠ 0 → p.1 ∈ A ∧ p.2 ∈ B) →
        ZeroMargins E → L.Gz E) ∧
      L.Sg (fun p => p.1 ∈ A ∧ p.2 ∈ B ∧ Ap p) (fun p => p.1 ∈ A ∧ p.2 ∈ B ∧ Am p) ∧ DB L A B C μ := by
  obtain ⟨C0, hC0⟩ := dl
  refine ⟨|C0|, abs_nonneg _, ?_⟩
  intro R K _ _ _ _ A B Ap Am μ hμ hA hB hpm
  obtain ⟨F, Y, _, _, _, _, l, l1, l2, l3, l4, l5, l6, l7, l8⟩ := hC0 A B (fun p => Ap (p.1, p.2)) fun p => Am (p.1, p.2)
  have C1 : C0 ≤ |C0| := le_abs_self _
  have C2 : 0 ≤ |C0| := abs_nonneg _
  let φ : A ⊕ F → R ⊕ F := Sum.map Subtype.val id
  let ψ : B ⊕ Y → K ⊕ Y := Sum.map Subtype.val id
  have hφ : Function.Injective φ := Subtype.val_injective.sumMap Function.injective_id
  have hψ : Function.Injective ψ := Subtype.val_injective.sumMap Function.injective_id
  have φi : ∀ {i a}, Sum.inl i = φ a → ∃ h : i ∈ A, a = .inl ⟨i, h⟩ := by
    rintro i (a | a) h
    · have h := Sum.inl_injective h
      subst h; exact ⟨a.2, rfl⟩
    · exact absurd h (by simp [φ])
  have ψi : ∀ {i a}, Sum.inl i = ψ a → ∃ h : i ∈ B, a = .inl ⟨i, h⟩ := by
    rintro i (a | a) h
    · have h := Sum.inl_injective h
      subst h; exact ⟨a.2, rfl⟩
    · exact absurd h (by simp [ψ])
  have sgm : ∀ S : Finset (Rect (A ⊕ F) (B ⊕ Y)), ∀ Zp Zn : R × K → Prop,
      (∀ r ∈ S, ∀ (i : A) (x : B), (r.Pos (.inl i, .inl x) → Zp (i, x)) ∧ (r.Neg (.inl i, .inl x) → Zn (i, x))) →
      ∀ ρ ∈ mapL φ ψ S, ∀ i x, (ρ.Pos (.inl i, .inl x) → i ∈ A ∧ x ∈ B ∧ Zp (i, x)) ∧
        (ρ.Neg (.inl i, .inl x) → i ∈ A ∧ x ∈ B ∧ Zn (i, x)) := by
    intro S Zp Zn h ρ hρ i x
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hρ
    constructor <;> intro hp
    · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_pos hφ hψ hp
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨g1, g2⟩ := φi e1
      obtain ⟨g3, g4⟩ := ψi e2
      dsimp only at g2 g4
      subst g2; subst g4
      exact ⟨g1, g3, (h r hr _ _).1 hp⟩
    · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_neg hφ hψ hp
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨g1, g2⟩ := φi e1
      obtain ⟨g3, g4⟩ := ψi e2
      dsimp only at g2 g4
      subst g2; subst g4
      exact ⟨g1, g3, (h r hr _ _).2 hp⟩
  refine ⟨⟨F, Y, mapL φ ψ l, fun ρ h => ?_⟩, ?_, ?_, ⟨?_⟩⟩
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 h
    exact mapR_ok hφ hψ (l1 r hr)
  · intro E hE hsup hz
    have hD : ZeroMargins fun p : A × B => E (p.1, p.2) := by
      constructor
      · intro i
        rw [← hz.1 i]
        exact sum_support B (fun x => E (i, x)) fun x hx => (hsup _ hx).2
      · intro x
        rw [← hz.2 x]
        exact sum_support A (fun i => E (i, x)) fun i hi => (hsup _ hi).1
    obtain ⟨S, hS, hc, hs⟩ := l2 (fun p => E (p.1, p.2)) (fun p => hE _) hD
    -- the places of value zero are not used
    have hz : ∀ r ∈ S, ∀ (i : A) (x : B), (r.Pos (.inl i, .inl x) → E (i, x) = 1) ∧ (r.Neg (.inl i, .inl x) → E (i, x) = -1) := by
      intro r hr i x
      have hq := hs (.inl i, .inl x)
      rw [sum_congr rfl fun r hr => ent_pn (l1 r (hS hr)) _, sum_sub_distrib, sum_boole, sum_boole] at hq
      change _ = E (i, x) at hq
      have a1 := l3 r (hS hr) i x
      constructor <;> intro hp
      · have h0 : (S.filter fun r => r.Neg (.inl i, .inl x)) = ∅ :=
          filter_eq_empty_iff.2 fun r' hr' hn => hpm _ ⟨a1.1 hp, (l3 r' (hS hr') i x).2 hn⟩
        have h1 : 0 < (S.filter fun r => r.Pos (.inl i, .inl x)).card := card_pos.2 ⟨r, mem_filter.2 ⟨hr, hp⟩⟩
        rw [h0, card_empty] at hq
        rcases hE (i, x) with h | h | h
        · omega
        · exact h.1
        · have := h.1; omega
      · have h0 : (S.filter fun r => r.Pos (.inl i, .inl x)) = ∅ :=
          filter_eq_empty_iff.2 fun r' hr' hn => hpm _ ⟨(l3 r' (hS hr') i x).1 hn, a1.2 hp⟩
        have h1 : 0 < (S.filter fun r => r.Neg (.inl i, .inl x)).card := card_pos.2 ⟨r, mem_filter.2 ⟨hr, hp⟩⟩
        rw [h0, card_empty] at hq
        rcases hE (i, x) with h | h | h
        · omega
        · have := h.1; omega
        · exact h.1
    refine ⟨mapL φ ψ S, image_subset_image hS, clean_mapL hφ hψ hc, fun p => ?_, fun ρ hρ i x => ?_⟩
    · rw [sum_mapL hφ hψ]
      by_cases hp : ∃ q : (A ⊕ F) × (B ⊕ Y), p = (φ q.1, ψ q.2)
      · obtain ⟨q, rfl⟩ := hp
        rw [sum_congr rfl fun r _ => mapR_ent hφ hψ r q, hs q]
        obtain ⟨a | a, b | b⟩ := q <;> rfl
      · have hp : ∀ q : (A ⊕ F) × (B ⊕ Y), p ≠ (φ q.1, ψ q.2) := fun q e => hp ⟨q, e⟩
        rw [sum_congr rfl fun r _ => mapR_ent_zero r hp, sum_const_zero]
        obtain ⟨a | a, b | b⟩ := p
        · change 0 = E (a, b)
          by_contra hne
          obtain ⟨h1, h2⟩ := hsup _ (Ne.symm hne)
          exact hp (.inl ⟨a, h1⟩, .inl ⟨b, h2⟩) rfl
        · rfl
        · rfl
        · rfl
    · have := sgm S (fun p => E p = 1) (fun p => E p = -1) hz ρ hρ i x
      exact ⟨fun h => (this.1 h).2.2, fun h => (this.2 h).2.2⟩
  · exact sgm l Ap Am l3
  · have us : ∀ p, (uses (mapL φ ψ l) p : ℝ) ≤ |C0| := by
      intro p
      by_cases hp : ∃ q : (A ⊕ F) × (B ⊕ Y), p = (φ q.1, ψ q.2)
      · obtain ⟨q, rfl⟩ := hp
        exact (Nat.cast_le.2 (uses_mapL hφ hψ l q)).trans ((l4 q).trans C1)
      · rw [uses_mapL_zero hφ hψ l fun q e => hp ⟨q, e⟩, Nat.cast_zero]
        exact C2
    have cA : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have cB : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    rw [Fintype.card_coe] at l7 l8
    rw [Fintype.card_coe] at l5 l8
    have lA : 0 ≤ (A.card : ℝ) * Real.log (2 * A.card) := by
      rcases Nat.eq_zero_or_pos A.card with h | h
      · rw [h]; simp
      · exact mul_nonneg cA (Real.log_nonneg (by have : (1 : ℝ) ≤ A.card := by exact_mod_cast h
                                                 linarith))
    have lB : 0 ≤ (B.card : ℝ) * Real.log (2 * B.card) := by
      rcases Nat.eq_zero_or_pos B.card with h | h
      · rw [h]; simp
      · exact mul_nonneg cB (Real.log_nonneg (by have : (1 : ℝ) ≤ B.card := by exact_mod_cast h
                                                 linarith))
    have mA := mul_le_mul_of_nonneg_left hA cA
    have mB := mul_le_mul_of_nonneg_left hB cB
    have rowB : ∀ a, (rowUses l (.inl a) : ℝ) ≤ |C0| * (B.card * μ) := fun a =>
      (l5 a).trans ((mul_le_mul_of_nonneg_right C1 lB).trans (mul_le_mul_of_nonneg_left mB C2))
    have colB : ∀ b, (colUses l b : ℝ) ≤ |C0| * (A.card * μ) := fun b =>
      (l7 b).trans ((mul_le_mul_of_nonneg_right C1 lA).trans (mul_le_mul_of_nonneg_left mA C2))
    refine ⟨fun f s => us _, fun a y => us _, fun i x => ?_, fun i => ?_, fun f => ?_, fun x => ?_, fun y => ?_, ?_⟩
    · split_ifs with h
      · exact us _
      · have h0 : uses (mapL φ ψ l) (.inl i, .inl x) = 0 := uses_mapL_zero hφ hψ l fun q e => by
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          exact h ⟨(φi e1).1, (ψi e2).1⟩
        change (uses (mapL φ ψ l) (.inl i, .inl x) : ℝ) ≤ 0
        rw [h0, Nat.cast_zero]
    · split_ifs with h
      · exact (Nat.cast_le.2 (rowUses_mapL (ψ := ψ) hφ l (.inl ⟨i, h⟩))).trans (rowB _)
      · have h0 : rowUses (mapL φ ψ l) (.inl i) = 0 := rowUses_mapL_zero l fun a e => h (φi e).1
        change (rowUses (mapL φ ψ l) (.inl i) : ℝ) ≤ 0
        rw [h0, Nat.cast_zero]
    · refine (Nat.cast_le.2 (rowUses_mapL (ψ := ψ) hφ l (.inr f))).trans ((l6 f).trans (C1.trans ?_))
      refine le_mul_of_one_le_right C2 ?_
      nlinarith
    · split_ifs with h
      · exact (Nat.cast_le.2 (colUses_mapL (φ := φ) hψ l (.inl ⟨x, h⟩))).trans (colB _)
      · have h0 : colUses (mapL φ ψ l) (.inl x) = 0 := colUses_mapL_zero l fun a e => h (ψi e).1
        change (colUses (mapL φ ψ l) (.inl x) : ℝ) ≤ 0
        rw [h0, Nat.cast_zero]
    · refine (Nat.cast_le.2 (colUses_mapL (φ := φ) hψ l (.inr y))).trans ((colB _).trans ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) C2
    · refine (Nat.cast_le.2 card_image_le).trans (l8.trans ?_)
      have e : (A.card : ℝ) * B.card * Real.log (2 * A.card) * Real.log (2 * B.card) =
          (A.card * Real.log (2 * A.card)) * (B.card * Real.log (2 * B.card)) := by ring
      have e2 : (A.card : ℝ) * B.card * μ ^ 2 = (A.card * μ) * (B.card * μ) := by ring
      rw [e, e2]
      exact (mul_le_mul_of_nonneg_right C1 (mul_nonneg lA lB)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul mA mB lB (by nlinarith)) C2)

end Fixed

/-! ## General signs -/

section Double

variable {R K : Type}

/-- The four blocks of a table on two copies of the rows and of the columns. -/
def blk {T : Type} (a b c d : R × K → T) : (R ⊕ R) × (K ⊕ K) → T
  | (.inl i, .inl x) => a (i, x)
  | (.inl i, .inr x) => b (i, x)
  | (.inr i, .inl x) => c (i, x)
  | (.inr i, .inr x) => d (i, x)

lemma blk_margins [Fintype R] [Fintype K] {a b c d : R × K → ℤ} (h1 : ∀ i, ∑ x, a (i, x) + ∑ x, b (i, x) = 0)
    (h2 : ∀ i, ∑ x, c (i, x) + ∑ x, d (i, x) = 0) (h3 : ∀ x, ∑ i, a (i, x) + ∑ i, c (i, x) = 0)
    (h4 : ∀ x, ∑ i, b (i, x) + ∑ i, d (i, x) = 0) : ZeroMargins (blk a b c d) := by
  constructor
  · rintro (i | i) <;> rw [Fintype.sum_sum_type]
    exacts [h1 i, h2 i]
  · rintro (x | x) <;> rw [Fintype.sum_sum_type]
    exacts [h3 x, h4 x]

/-- **Dense tables with general signs**: the places of value zero are not used. -/
theorem signed (dl : DenseLists) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (R K : Type) [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K]
    (A : Finset R) (B : Finset K) (Ap Am : R × K → Prop) (μ : ℝ), 1 ≤ μ → Real.log (4 * A.card) ≤ μ →
    Real.log (4 * B.card) ≤ μ → ∃ L : Lst R K,
      (∀ E : R × K → ℤ, (∀ p, E p = 0 ∨ (E p = 1 ∧ Ap p) ∨ (E p = -1 ∧ Am p)) → (∀ p, E p ≠ 0 → p.1 ∈ A ∧ p.2 ∈ B) →
        ZeroMargins E → L.Gz E) ∧
      L.Sg (fun p => p.1 ∈ A ∧ p.2 ∈ B ∧ Ap p) (fun p => p.1 ∈ A ∧ p.2 ∈ B ∧ Am p) ∧ DB L A B C μ := by
  classical
  obtain ⟨C, C0, hC⟩ := fixed dl
  refine ⟨8 * C, by positivity, ?_⟩
  intro R K _ _ _ _ A B Ap Am μ hμ hA hB
  have cA : ((A.disjSum A).card : ℝ) = 2 * A.card := by rw [card_disjSum]; push_cast; ring
  have cB : ((B.disjSum B).card : ℝ) = 2 * B.card := by rw [card_disjSum]; push_cast; ring
  let P : Bool → (R ⊕ R) × (K ⊕ K) → Prop := fun t => if t then blk Ap (fun _ => False) (fun _ => False) (fun _ => True)
    else blk (fun _ => False) (fun _ => True) (fun _ => True) (fun _ => False)
  let Q : Bool → (R ⊕ R) × (K ⊕ K) → Prop := fun t => if t then blk (fun _ => False) (fun _ => True) (fun _ => True) (fun _ => False)
    else blk Am (fun _ => False) (fun _ => False) (fun _ => True)
  have hPQ : ∀ t p, ¬(P t p ∧ Q t p) := by
    rintro (_ | _) ⟨a | a, b | b⟩ ⟨h1, h2⟩
    all_goals first | exact h1 | exact h2
  have ex : ∀ t, _ := fun t => hC (R ⊕ R) (K ⊕ K) (A.disjSum A) (B.disjSum B) (P t) (Q t) μ hμ
    (by rw [cA, ← mul_assoc]; norm_num; exact hA) (by rw [cB, ← mul_assoc]; norm_num; exact hB) (hPQ t)
  choose L g1 g2 g3 using ex
  refine ⟨(Lst.glue L).assoc, ?_, ?_, ⟨?_⟩⟩
  · intro E hE hsup hz
    let U : R × K → ℤ := fun p => if E p = 1 then 1 else 0
    let V : R × K → ℤ := fun p => if E p = -1 then 1 else 0
    have EUV : ∀ p, E p = U p - V p := by
      intro p
      simp only [U, V]
      rcases hE p with h | h | h
      · rw [h]; norm_num
      · rw [h.1]; norm_num
      · rw [h.1]; norm_num
    have r1 : ∀ i, ∑ x, U (i, x) = ∑ x, V (i, x) := by
      intro i
      have := hz.1 i
      rw [sum_congr rfl fun x _ => EUV (i, x), sum_sub_distrib] at this
      linarith
    have r2 : ∀ x, ∑ i, U (i, x) = ∑ i, V (i, x) := by
      intro x
      have := hz.2 x
      rw [sum_congr rfl fun i _ => EUV (i, x), sum_sub_distrib] at this
      linarith
    let W : Bool → (R ⊕ R) × (K ⊕ K) → ℤ := fun t => if t then blk U (-U) (-U) U else blk (-V) U U (-U)
    have w1 : ∀ t, (L t).Gz (W t) := by
      have sU : ∀ p, U p ≠ 0 → E p = 1 := fun p h => by by_contra h'; exact h (if_neg h')
      have sV : ∀ p, V p ≠ 0 → E p = -1 := fun p h => by by_contra h'; exact h (if_neg h')
      have vU : ∀ p, U p = 0 ∨ U p = 1 := fun p => by simp only [U]; split_ifs <;> simp
      have vV : ∀ p, V p = 0 ∨ V p = 1 := fun p => by simp only [V]; split_ifs <;> simp
      have mU : ∀ p, U p ≠ 0 → p.1 ∈ A ∧ p.2 ∈ B := fun p h => hsup p (by rw [sU p h]; norm_num)
      have mV : ∀ p, V p ≠ 0 → p.1 ∈ A ∧ p.2 ∈ B := fun p h => hsup p (by rw [sV p h]; norm_num)
      have aU : ∀ p, U p = 1 → Ap p := fun p h => by
        have h1 := sU p (by rw [h]; norm_num)
        rcases hE p with h2 | h2 | h2
        · rw [h1] at h2; norm_num at h2
        · exact h2.2
        · rw [h1] at h2; norm_num at h2
      have aV : ∀ p, V p = 1 → Am p := fun p h => by
        have h1 := sV p (by rw [h]; norm_num)
        rcases hE p with h2 | h2 | h2
        · rw [h1] at h2; norm_num at h2
        · rw [h1] at h2; norm_num at h2
        · exact h2.2
      have nz : ∀ z : ℤ, -z ≠ 0 → z ≠ 0 := fun z h => neg_ne_zero.1 h
      rintro (_ | _)
      · refine g1 false _ ?_ ?_ ?_
        · rintro ⟨a | a, b | b⟩
          · rcases vV (a, b) with h | h
            · exact Or.inl (by change -V (a, b) = 0; rw [h]; rfl)
            · exact Or.inr (Or.inr ⟨by change -V (a, b) = -1; rw [h], aV _ h⟩)
          · rcases vU (a, b) with h | h
            exacts [Or.inl h, Or.inr (Or.inl ⟨h, trivial⟩)]
          · rcases vU (a, b) with h | h
            exacts [Or.inl h, Or.inr (Or.inl ⟨h, trivial⟩)]
          · rcases vU (a, b) with h | h
            · exact Or.inl (by change -U (a, b) = 0; rw [h]; rfl)
            · exact Or.inr (Or.inr ⟨by change -U (a, b) = -1; rw [h], trivial⟩)
        · rintro ⟨a | a, b | b⟩ h
          · obtain ⟨h1, h2⟩ := mV (a, b) (nz _ h); exact ⟨inl_mem_disjSum.2 h1, inl_mem_disjSum.2 h2⟩
          · obtain ⟨h1, h2⟩ := mU (a, b) h; exact ⟨inl_mem_disjSum.2 h1, inr_mem_disjSum.2 h2⟩
          · obtain ⟨h1, h2⟩ := mU (a, b) h; exact ⟨inr_mem_disjSum.2 h1, inl_mem_disjSum.2 h2⟩
          · obtain ⟨h1, h2⟩ := mU (a, b) (nz _ h); exact ⟨inr_mem_disjSum.2 h1, inr_mem_disjSum.2 h2⟩
        · refine blk_margins (fun i => ?_) (fun i => ?_) (fun x => ?_) (fun x => ?_) <;>
            simp only [Pi.neg_apply, sum_neg_distrib]
          · rw [r1]; ring
          · ring
          · rw [r2]; ring
          · ring
      · refine g1 true _ ?_ ?_ ?_
        · rintro ⟨a | a, b | b⟩
          · rcases vU (a, b) with h | h
            exacts [Or.inl h, Or.inr (Or.inl ⟨h, aU _ h⟩)]
          · rcases vU (a, b) with h | h
            · exact Or.inl (by change -U (a, b) = 0; rw [h]; rfl)
            · exact Or.inr (Or.inr ⟨by change -U (a, b) = -1; rw [h], trivial⟩)
          · rcases vU (a, b) with h | h
            · exact Or.inl (by change -U (a, b) = 0; rw [h]; rfl)
            · exact Or.inr (Or.inr ⟨by change -U (a, b) = -1; rw [h], trivial⟩)
          · rcases vU (a, b) with h | h
            exacts [Or.inl h, Or.inr (Or.inl ⟨h, trivial⟩)]
        · rintro ⟨a | a, b | b⟩ h
          · obtain ⟨h1, h2⟩ := mU (a, b) h; exact ⟨inl_mem_disjSum.2 h1, inl_mem_disjSum.2 h2⟩
          · obtain ⟨h1, h2⟩ := mU (a, b) (nz _ h); exact ⟨inl_mem_disjSum.2 h1, inr_mem_disjSum.2 h2⟩
          · obtain ⟨h1, h2⟩ := mU (a, b) (nz _ h); exact ⟨inr_mem_disjSum.2 h1, inl_mem_disjSum.2 h2⟩
          · obtain ⟨h1, h2⟩ := mU (a, b) h; exact ⟨inr_mem_disjSum.2 h1, inr_mem_disjSum.2 h2⟩
        · refine blk_margins (fun i => ?_) (fun i => ?_) (fun x => ?_) (fun x => ?_) <;>
            simp only [Pi.neg_apply, sum_neg_distrib] <;> ring
    have U2 : ∀ p, U p = 0 ∨ U p = 1 := fun p => by simp only [U]; split_ifs <;> simp
    have V2 : ∀ p, V p = 0 ∨ V p = 1 := fun p => by simp only [V]; split_ifs <;> simp
    have cr : ∀ p, (W true p = 1 → W false p ≠ 1) ∧ (W true p = -1 → W false p ≠ -1) := by
      rintro ⟨a | a, b | b⟩
      · change (U (a, b) = 1 → -V (a, b) ≠ 1) ∧ (U (a, b) = -1 → -V (a, b) ≠ -1)
        rcases U2 (a, b) with h | h <;> rcases V2 (a, b) with h' | h' <;> rw [h, h'] <;> norm_num
      · change (-U (a, b) = 1 → U (a, b) ≠ 1) ∧ (-U (a, b) = -1 → U (a, b) ≠ -1)
        rcases U2 (a, b) with h | h <;> rw [h] <;> norm_num
      · change (-U (a, b) = 1 → U (a, b) ≠ 1) ∧ (-U (a, b) = -1 → U (a, b) ≠ -1)
        rcases U2 (a, b) with h | h <;> rw [h] <;> norm_num
      · change (U (a, b) = 1 → -U (a, b) ≠ 1) ∧ (U (a, b) = -1 → -U (a, b) ≠ -1)
        rcases U2 (a, b) with h | h <;> rw [h] <;> norm_num
    have m := Lst.glue_makes L w1 (by
      rintro p (_ | _) (_ | _) ht
      · exact absurd rfl ht
      · exact ⟨fun h1 h2 => (cr p).1 h2 h1, fun h1 h2 => (cr p).2 h2 h1⟩
      · exact cr p
      · exact absurd rfl ht)
    have sumW : (fun p => ∑ t, W t p) = ext E := by
      funext p
      rw [Fintype.sum_bool]
      obtain ⟨a | a, b | b⟩ := p
      · change U (a, b) + -V (a, b) = E (a, b)
        rw [EUV]; ring
      · change -U (a, b) + U (a, b) = 0; ring
      · change -U (a, b) + U (a, b) = 0; ring
      · change U (a, b) + -U (a, b) = 0; ring
    rw [sumW] at m
    obtain ⟨S, hS, hc, hs, hz⟩ := Lst.assoc_makes _ m
    refine ⟨S, hS, hc, hs, fun r hr i x => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · obtain ⟨t, ht⟩ := (hz r hr i x).1 hp
      cases t
      · change -V (i, x) = 1 at ht
        rcases V2 (i, x) with h | h <;> rw [h] at ht <;> norm_num at ht
      · change U (i, x) = 1 at ht
        by_contra h'; simp only [U, if_neg h'] at ht; norm_num at ht
    · obtain ⟨t, ht⟩ := (hz r hr i x).2 hp
      cases t
      · change -V (i, x) = -1 at ht
        by_contra h'; simp only [V, if_neg h'] at ht; norm_num at ht
      · change U (i, x) = -1 at ht
        rcases U2 (i, x) with h | h <;> rw [h] at ht <;> norm_num at ht
  · have s := Lst.assoc_sg _ (Lst.glue_sg L g2)
    intro r hr i x
    constructor <;> intro hp
    · obtain ⟨t, h1, h2, h3⟩ := (s r hr i x).1 hp
      cases t
      · exact absurd h3 id
      · exact ⟨inl_mem_disjSum.1 h1, inl_mem_disjSum.1 h2, h3⟩
    · obtain ⟨t, h1, h2, h3⟩ := (s r hr i x).2 hp
      cases t
      · exact ⟨inl_mem_disjSum.1 h1, inl_mem_disjSum.1 h2, h3⟩
      · exact absurd h3 id
  · have a0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have μ0 : 0 ≤ μ := by linarith
    have aμ : 0 ≤ C * (A.card * μ) := by positivity
    have bμ : 0 ≤ C * (B.card * μ) := by positivity
    have gb := (Lst.glue_bd L C0 fun t => (g3 t).bd).mono
      (υ' := fun p => if p.1 ∈ A.disjSum A ∧ p.2 ∈ B.disjSum B then 8 * C else 0)
      (ρ' := fun i => if i ∈ A.disjSum A then 8 * C * (B.card * μ) else 0)
      (χ' := fun x => if x ∈ B.disjSum B then 8 * C * (A.card * μ) else 0)
      (B' := 8 * C * ((A.card + B.card + 1) * μ)) (N' := 8 * C * (A.card * B.card * μ ^ 2)) le_rfl
      (fun p => by
        simp only [Fintype.sum_bool]
        split_ifs <;> linarith)
      (fun i => by
        simp only [Fintype.sum_bool, cB]
        split_ifs <;> linarith)
      (fun x => by
        simp only [Fintype.sum_bool, cA]
        split_ifs <;> linarith)
      (by
        rw [cA, cB]
        have : 0 ≤ C * μ := by positivity
        linarith)
      (by
        simp only [Fintype.sum_bool, cA, cB]
        exact le_of_eq (by ring))
    have C8 : 0 ≤ 8 * C := by positivity
    have fin := Lst.assoc_bd _ gb (show C ≤ 8 * C by linarith) (fun p => by split_ifs <;> linarith)
      (fun g => by
        split_ifs
        · have : 0 ≤ C * μ := by positivity
          linarith
        · positivity)
      (fun g => by
        split_ifs
        · have : 0 ≤ C * μ := by positivity
          linarith
        · positivity)
    simpa only [inl_mem_disjSum] using fin

end Double

end Groups.Lists
