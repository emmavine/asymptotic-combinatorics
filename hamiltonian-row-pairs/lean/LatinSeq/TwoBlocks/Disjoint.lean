module

public import LatinSeq.Counting.Few

@[expose] public section

/-!
# Two independent relabellings make two sparse graphs meet

`disjoint_le`: for two `b`-regular bipartite graphs `G`, `H` and independent uniform permutations `σ` of the columns and
`τ` of the symbols, the probability that no edge of `H` is sent to an edge of `G` is at most `exp (-b² + 16 b⁴ / n)`.
The `(n b)²` events "`σ p = r` and `τ q = s`" (`p q ∈ H`, `r s ∈ G`) are excluded one at a time.

Origin. The idea of separating two blocks of rows by a random relabelling is in Mira, preprint hexagon:2612.02237v1,
Lemma 5.1; the proof is different.
-/

namespace LatinSeq.TwoBlocks

open Finset Equiv LatinSeq LatinSeq.Counting
open scoped Classical

noncomputable section

variable {n b l : ℕ}

/-- If the fibres of `A` over the first permutation are sets of permutations avoiding a sparse relation, a prescribed
value of the second one, among at most `M`, has conditional probability at most `2 M / n`. -/
lemma cond_bound (A : Finset (Perm (Fin n) × Perm (Fin n))) (R : Perm (Fin n) → Fin n → Fin n → Prop)
    (hA : ∀ σ τ, (σ, τ) ∈ A ↔ ∀ y, ¬ R σ y (τ y)) (h1 : ∀ σ y, (univ.filter (R σ y)).card ≤ l)
    (h2 : ∀ σ s, (univ.filter fun y => R σ y s).card ≤ l) (hl : 8 * (l + 1) ≤ n)
    (S : Perm (Fin n) → Finset (Fin n × Fin n)) {M : ℕ} (hS : ∀ σ, (S σ).card ≤ M) :
    ((A.filter fun p => ∃ q ∈ S p.1, p.2 q.1 = q.2).card : ℝ) ≤ M * (2 / n) * A.card := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have fib : ∀ (P : Perm (Fin n) × Perm (Fin n) → Prop) [DecidablePred P], ((A.filter P).card : ℝ) =
      ∑ σ, (((avB (R σ)).filter fun τ => P (σ, τ)).card : ℝ) := by
    intro P _
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_univ _, Nat.cast_sum]
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    refine card_bij' (fun p _ => p.2) (fun τ _ => (σ, τ)) (fun p hp => ?_) (fun τ hτ => ?_) (fun p hp => ?_)
      (fun _ _ => rfl)
    · obtain ⟨σ', τ⟩ := p
      rw [mem_filter, mem_filter] at hp
      obtain ⟨⟨h, hP⟩, rfl⟩ := hp
      exact mem_filter.2 ⟨mem_avB.2 ((hA _ _).1 h), hP⟩
    · rw [mem_filter, mem_avB] at hτ
      exact mem_filter.2 ⟨mem_filter.2 ⟨(hA _ _).2 hτ.1, hτ.2⟩, rfl⟩
    · exact Prod.ext (mem_filter.1 hp).2.symm rfl
  have hA0 := fib fun _ => True
  rw [filter_true] at hA0
  rw [fib, hA0, mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [filter_true]
  have hsub : (avB (R σ)).filter (fun τ => ∃ q ∈ S σ, τ q.1 = q.2) ⊆
      (S σ).biUnion fun q => (avB (R σ)).filter fun τ => τ q.1 = q.2 := by
    intro τ hτ
    obtain ⟨h, q, hq, e⟩ := mem_filter.1 hτ
    exact mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨h, e⟩⟩
  have hc : ((((avB (R σ)).filter fun τ => ∃ q ∈ S σ, τ q.1 = q.2).card : ℕ) : ℝ) ≤
      ∑ q ∈ S σ, (((avB (R σ)).filter fun τ => τ q.1 = q.2).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine le_trans (le_of_eq (by congr)) (hc.trans ?_)
  have hlr : 8 * ((l : ℝ) + 1) ≤ n := by exact_mod_cast hl
  have one : ∀ q ∈ S σ, (((avB (R σ)).filter fun τ => τ q.1 = q.2).card : ℝ) ≤ 2 / n * (avB (R σ)).card := by
    intro q _
    have h := (edge_estimate (B := R σ) (x := q.1) (y := q.2) (l := l) (fun x => by convert h1 σ x)
      (fun y => by convert h2 σ y) (by rw [Fintype.card_fin]; exact hl)).1
    rw [Fintype.card_fin] at h
    refine le_trans (by convert h) (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have e : 2 / (n : ℝ) - (1 / n + 4 * (l + 1) / (n : ℝ) ^ 2) = (n - 4 * (l + 1)) / (n : ℝ) ^ 2 := by
      field_simp; ring
    have : 0 ≤ 2 / (n : ℝ) - (1 / n + 4 * (l + 1) / (n : ℝ) ^ 2) := by
      rw [e]; exact div_nonneg (by linarith) (by positivity)
    linarith
  refine (sum_le_sum one).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  have : ((S σ).card : ℝ) ≤ M := by exact_mod_cast hS σ
  gcongr

/-- The same bound with the two permutations exchanged. -/
lemma cond_bound' (A : Finset (Perm (Fin n) × Perm (Fin n))) (R : Perm (Fin n) → Fin n → Fin n → Prop)
    (hA : ∀ σ τ, (σ, τ) ∈ A ↔ ∀ x, ¬ R τ x (σ x)) (h1 : ∀ τ x, (univ.filter (R τ x)).card ≤ l)
    (h2 : ∀ τ r, (univ.filter fun x => R τ x r).card ≤ l) (hl : 8 * (l + 1) ≤ n)
    (S : Perm (Fin n) → Finset (Fin n × Fin n)) {M : ℕ} (hS : ∀ τ, (S τ).card ≤ M) :
    ((A.filter fun p => ∃ q ∈ S p.2, p.1 q.1 = q.2).card : ℝ) ≤ M * (2 / n) * A.card := by
  have h := cond_bound (A.map (Equiv.prodComm _ _).toEmbedding) R (fun τ σ => by
    rw [mem_map_equiv]; exact hA σ τ) h1 h2 hl S hS
  rw [card_map] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [filter_map, card_map]
  rfl

/-- The events. -/
def Ev (G H : Bip n) : Finset ((Fin n × Fin n) × Fin n × Fin n) :=
  univ.filter fun t => H t.1.1 t.1.2 ∧ G t.2.1 t.2.2

/-- The pairs of permutations for which no event of `D` occurs. -/
def Av (D : Finset ((Fin n × Fin n) × Fin n × Fin n)) : Finset (Perm (Fin n) × Perm (Fin n)) :=
  univ.filter fun p => ∀ t ∈ D, ¬ (p.1 t.1.1 = t.2.1 ∧ p.2 t.1.2 = t.2.2)

variable {G H : Bip n} {D : Finset ((Fin n × Fin n) × Fin n × Fin n)}

lemma mem_Av {σ τ : Perm (Fin n)} : (σ, τ) ∈ Av D ↔ ∀ t ∈ D, ¬ (σ t.1.1 = t.2.1 ∧ τ t.1.2 = t.2.2) := by simp [Av]

/-- The values forbidden to `τ`, given `σ`. -/
def R1 (D : Finset ((Fin n × Fin n) × Fin n × Fin n)) (σ : Perm (Fin n)) (y s : Fin n) : Prop :=
  ∃ x, ((x, y), (σ x, s)) ∈ D

/-- The values forbidden to `σ`, given `τ`. -/
def R2 (D : Finset ((Fin n × Fin n) × Fin n × Fin n)) (τ : Perm (Fin n)) (x r : Fin n) : Prop :=
  ∃ y, ((x, y), (r, τ y)) ∈ D

lemma mem_Av1 (σ τ : Perm (Fin n)) : (σ, τ) ∈ Av D ↔ ∀ y, ¬ R1 D σ y (τ y) := by
  rw [mem_Av]
  constructor
  · rintro h y ⟨x, hx⟩; exact h _ hx ⟨rfl, rfl⟩
  · rintro h ⟨⟨x, y⟩, r, s⟩ ht ⟨e1, e2⟩
    dsimp only at e1 e2
    exact h y ⟨x, by rw [e1, e2]; exact ht⟩

lemma mem_Av2 (σ τ : Perm (Fin n)) : (σ, τ) ∈ Av D ↔ ∀ x, ¬ R2 D τ x (σ x) := by
  rw [mem_Av]
  constructor
  · rintro h x ⟨y, hy⟩; exact h _ hy ⟨rfl, rfl⟩
  · rintro h ⟨⟨x, y⟩, r, s⟩ ht ⟨e1, e2⟩
    dsimp only at e1 e2
    exact h x ⟨y, by rw [e1, e2]; exact ht⟩

/-- Two steps of degree `b` reach at most `b²` vertices. -/
lemma card_two_steps (P : Finset (Fin n)) (Q : Fin n → Finset (Fin n)) (hP : P.card ≤ b) (hQ : ∀ x, (Q x).card ≤ b)
    (T : Finset (Fin n)) (h : ∀ s ∈ T, ∃ x ∈ P, s ∈ Q x) : T.card ≤ b * b := by
  have : T ⊆ P.biUnion Q := fun s hs => by
    obtain ⟨x, hx, h'⟩ := h s hs; exact mem_biUnion.2 ⟨x, hx, h'⟩
  exact ((card_le_card this).trans (card_biUnion_le_card_mul _ _ b fun x _ => hQ x)).trans
    (Nat.mul_le_mul_right _ hP)

variable (hG : G ∈ regs n b) (hH : H ∈ regs n b) (hD : D ⊆ Ev G H)
include hG hH hD

lemma R1_deg (σ : Perm (Fin n)) (y : Fin n) : (univ.filter (R1 D σ y)).card ≤ b * b := by
  rw [mem_regs] at hG hH
  refine card_two_steps (univ.filter fun x => H x y) (fun x => univ.filter (G (σ x))) (hH.2 y).le
    (fun x => (hG.1 _).le) _ fun s hs => ?_
  obtain ⟨x, hx⟩ := (mem_filter.1 hs).2
  have := (mem_filter.1 (hD hx)).2
  exact ⟨x, mem_filter.2 ⟨mem_univ _, this.1⟩, mem_filter.2 ⟨mem_univ _, this.2⟩⟩

lemma R1_deg' (σ : Perm (Fin n)) (s : Fin n) : (univ.filter fun y => R1 D σ y s).card ≤ b * b := by
  rw [mem_regs] at hG hH
  refine card_two_steps ((univ.filter fun r => G r s).image σ.symm) (fun x => univ.filter (H x))
    (card_image_le.trans (hG.2 s).le) (fun x => (hH.1 _).le) _ fun y hy => ?_
  obtain ⟨x, hx⟩ := (mem_filter.1 hy).2
  have := (mem_filter.1 (hD hx)).2
  exact ⟨x, mem_image.2 ⟨σ x, mem_filter.2 ⟨mem_univ _, this.2⟩, by simp⟩, mem_filter.2 ⟨mem_univ _, this.1⟩⟩

lemma R2_deg (τ : Perm (Fin n)) (x : Fin n) : (univ.filter (R2 D τ x)).card ≤ b * b := by
  rw [mem_regs] at hG hH
  refine card_two_steps (univ.filter (H x)) (fun y => univ.filter fun r => G r (τ y)) (hH.1 x).le
    (fun y => (hG.2 _).le) _ fun r hr => ?_
  obtain ⟨y, hy⟩ := (mem_filter.1 hr).2
  have := (mem_filter.1 (hD hy)).2
  exact ⟨y, mem_filter.2 ⟨mem_univ _, this.1⟩, mem_filter.2 ⟨mem_univ _, this.2⟩⟩

lemma R2_deg' (τ : Perm (Fin n)) (r : Fin n) : (univ.filter fun x => R2 D τ x r).card ≤ b * b := by
  rw [mem_regs] at hG hH
  refine card_two_steps ((univ.filter (G r)).image τ.symm) (fun y => univ.filter fun x => H x y)
    (card_image_le.trans (hG.1 r).le) (fun y => (hH.2 _).le) _ fun x hx => ?_
  obtain ⟨y, hy⟩ := (mem_filter.1 hx).2
  have := (mem_filter.1 (hD hy)).2
  exact ⟨y, mem_image.2 ⟨τ y, mem_filter.2 ⟨mem_univ _, this.2⟩, by simp⟩, mem_filter.2 ⟨mem_univ _, this.1⟩⟩

/-- One step: the conditional probability of a new event is at least `(1 - 8 b (b+1) / n) / n²`. -/
lemma step (hb : 8 * (b * b + 1) ≤ n) {p q r s : Fin n} (ht : ((p, q), (r, s)) ∈ Ev G H) (htD : ((p, q), (r, s)) ∉ D) :
    (1 - 8 * (b * (b + 1)) / n) / (n : ℝ) ^ 2 * (Av D).card ≤
      (((Av D).filter fun z => z.1 p = r ∧ z.2 q = s).card : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hG' := mem_regs.1 hG
  have hH' := mem_regs.1 hH
  -- the switching
  set f : Perm (Fin n) × Perm (Fin n) → Perm (Fin n) × Perm (Fin n) := fun z =>
    (sw p (z.1.symm r) z.1, sw q (z.2.symm s) z.2) with hf
  have hins : ∀ (y : Fin n) (T : Finset (Fin n)), T.card = b → (insert y T).card ≤ b + 1 := fun y T h =>
    (card_insert_le _ _).trans (by rw [h])
  have hM : ∀ (P Q : Finset (Fin n)), P.card = b → Q.card ≤ b + 1 → (P ×ˢ Q).card ≤ b * (b + 1) := by
    intro P Q h1 h2; rw [card_product, h1]; exact Nat.mul_le_mul_left _ h2
  -- the four bad events
  set S1 : Perm (Fin n) → Finset (Fin n × Fin n) := fun _ => univ.filter (H p) ×ˢ insert s (univ.filter (G r)) with hS1
  set S2 : Perm (Fin n) → Finset (Fin n × Fin n) := fun σ =>
    univ.filter (H (σ.symm r)) ×ˢ insert s (univ.filter (G (σ p))) with hS2
  set S3 : Perm (Fin n) → Finset (Fin n × Fin n) := fun _ =>
    (univ.filter fun x => H x q) ×ˢ insert r (univ.filter fun a => G a s) with hS3
  set S4 : Perm (Fin n) → Finset (Fin n × Fin n) := fun τ =>
    (univ.filter fun x => H x (τ.symm s)) ×ˢ insert r (univ.filter fun a => G a (τ q)) with hS4
  have B1 := cond_bound (Av D) (R1 D) mem_Av1 (R1_deg hG hH hD) (R1_deg' hG hH hD) hb S1
    (M := b * (b + 1)) fun σ => hM _ _ (hH'.1 p) (hins _ _ (hG'.1 r))
  have B2 := cond_bound (Av D) (R1 D) mem_Av1 (R1_deg hG hH hD) (R1_deg' hG hH hD) hb S2
    (M := b * (b + 1)) fun σ => hM _ _ (hH'.1 _) (hins _ _ (hG'.1 _))
  have B3 := cond_bound' (Av D) (R2 D) mem_Av2 (R2_deg hG hH hD) (R2_deg' hG hH hD) hb S3
    (M := b * (b + 1)) fun τ => hM _ _ (hH'.2 q) (hins _ _ (hG'.2 s))
  have B4 := cond_bound' (Av D) (R2 D) mem_Av2 (R2_deg hG hH hD) (R2_deg' hG hH hD) hb S4
    (M := b * (b + 1)) fun τ => hM _ _ (hH'.2 _) (hins _ _ (hG'.2 _))
  -- the good pairs
  have good : ((Av D).filter fun z => f z ∈ Av D).card ≤
      ((Av D).filter fun z => z.1 p = r ∧ z.2 q = s).card * (n * n) := by
    have e : n * n = (univ : Finset (Fin n × Fin n)).card := by rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [e, ← card_product]
    refine card_le_card_of_injOn (fun z => (f z, z.1.symm r, z.2.symm s)) (fun z hz => ?_) fun z _ z' _ h => ?_
    · rw [mem_coe, mem_product]
      refine ⟨mem_filter.2 ⟨(mem_filter.1 hz).2, ?_, ?_⟩, mem_univ _⟩
      · change sw p (z.1.symm r) z.1 p = r
        rw [sw_left, apply_symm_apply]
      · change sw q (z.2.symm s) z.2 q = s
        rw [sw_left, apply_symm_apply]
    · simp only [hf, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      rw [h3] at h1
      rw [h4] at h2
      have a1 := congrArg (sw p (z'.1.symm r)) h1
      have a2 := congrArg (sw q (z'.2.symm s)) h2
      rw [sw_sw, sw_sw] at a1 a2
      exact Prod.ext a1 a2
  have cover : (Av D) ⊆ ((Av D).filter fun z => f z ∈ Av D) ∪
      (((Av D).filter fun z => ∃ c ∈ S1 z.1, z.2 c.1 = c.2) ∪ (((Av D).filter fun z => ∃ c ∈ S2 z.1, z.2 c.1 = c.2) ∪
        (((Av D).filter fun z => ∃ c ∈ S3 z.2, z.1 c.1 = c.2) ∪
          ((Av D).filter fun z => ∃ c ∈ S4 z.2, z.1 c.1 = c.2)))) := by
    rintro ⟨σ, τ⟩ hz
    simp only [mem_union, mem_filter, hz, true_and]
    by_contra hc
    push Not at hc
    obtain ⟨c0, c1, c2, c3, c4⟩ := hc
    refine c0 (mem_Av.2 ?_)
    rintro ⟨⟨x, y⟩, a, c⟩ hmem ⟨e1, e2⟩
    dsimp only at e1 e2
    obtain ⟨hxy, hac⟩ := (mem_filter.1 (hD hmem)).2
    dsimp only at hxy hac
    -- the values of the switched permutations
    by_cases hx1 : x = p
    · subst hx1
      rw [sw_left, apply_symm_apply] at e1
      subst e1
      by_cases hy1 : y = q
      · subst hy1
        rw [sw_left, apply_symm_apply] at e2
        subst e2
        exact htD hmem
      by_cases hy2 : y = τ.symm s
      · exact c1 (y, s) (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hxy⟩, mem_insert_self _ _⟩)
          (by rw [hy2, apply_symm_apply])
      · rw [sw_ne τ hy1 hy2] at e2
        exact c1 (y, c) (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hxy⟩,
          mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hac⟩)⟩) e2
    by_cases hx2 : x = σ.symm r
    · by_cases hy1 : y = q
      · subst hy1
        exact c3 (x, r) (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hxy⟩, mem_insert_self _ _⟩)
          (by rw [hx2, apply_symm_apply])
      by_cases hy2 : y = τ.symm s
      · exact c2 (y, s) (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, by rw [← hx2]; exact hxy⟩, mem_insert_self _ _⟩)
          (by rw [hy2, apply_symm_apply])
      · rw [sw_ne τ hy1 hy2] at e2
        rw [hx2, sw_right] at e1
        exact c2 (y, c) (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, by rw [← hx2]; exact hxy⟩,
          mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, by rw [e1]; exact hac⟩)⟩) e2
    rw [sw_ne σ hx1 hx2] at e1
    by_cases hy1 : y = q
    · subst hy1
      rw [sw_left, apply_symm_apply] at e2
      subst e2
      exact c3 (x, a) (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hxy⟩,
        mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hac⟩)⟩) e1
    by_cases hy2 : y = τ.symm s
    · rw [hy2, sw_right] at e2
      exact c4 (x, a) (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, by rw [← hy2]; exact hxy⟩,
        mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, by rw [e2]; exact hac⟩)⟩) e1
    rw [sw_ne τ hy1 hy2] at e2
    exact mem_Av.1 hz _ hmem ⟨e1, e2⟩
  have c := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)) _))
  have c' : ((Av D).card : ℝ) ≤ ((Av D).filter fun z => f z ∈ Av D).card +
      (((Av D).filter fun z => ∃ c ∈ S1 z.1, z.2 c.1 = c.2).card + (((Av D).filter fun z => ∃ c ∈ S2 z.1, z.2 c.1 = c.2).card +
        (((Av D).filter fun z => ∃ c ∈ S3 z.2, z.1 c.1 = c.2).card +
          ((Av D).filter fun z => ∃ c ∈ S4 z.2, z.1 c.1 = c.2).card))) := by exact_mod_cast c
  have good' : (((Av D).filter fun z => f z ∈ Av D).card : ℝ) ≤
      ((Av D).filter fun z => z.1 p = r ∧ z.2 q = s).card * (n : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast good
  push_cast at B1 B2 B3 B4
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_trans ?_ good'
  have e : (1 - 8 * ((b : ℝ) * (b + 1)) / n) * (Av D).card =
      (Av D).card - 4 * ((b : ℝ) * (b + 1) * (2 / n) * (Av D).card) := by ring
  rw [e]
  linarith

lemma card_Av_le (hb : 8 * (b * b + 1) ≤ n) (hb' : 8 * (b * (b + 1)) ≤ n) :
    ((Av D).card : ℝ) ≤ Real.exp (-(D.card * ((1 - 8 * (b * (b + 1)) / n) / (n : ℝ) ^ 2))) * (n.factorial : ℝ) ^ 2 := by
  induction D using Finset.induction with
  | empty =>
    simp only [card_empty, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
    have : (Av (∅ : Finset ((Fin n × Fin n) × Fin n × Fin n))).card ≤ n.factorial ^ 2 := by
      refine (card_le_univ _).trans_eq ?_
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]
    exact_mod_cast this
  | insert t D htD ih =>
    obtain ⟨htE, hDE⟩ := insert_subset_iff.1 hD
    specialize ih hDE
    obtain ⟨⟨p, q⟩, r, s⟩ := t
    have st := step hG hH hDE hb htE htD
    have hsplit : (Av (insert ((p, q), (r, s)) D)).card + ((Av D).filter fun z => z.1 p = r ∧ z.2 q = s).card
        = (Av D).card := by
      have h1 : Av (insert ((p, q), (r, s)) D) = (Av D).filter fun z => ¬ (z.1 p = r ∧ z.2 q = s) := by
        ext ⟨σ, τ⟩
        rw [mem_filter, mem_Av, mem_Av, forall_mem_insert]
        exact and_comm
      rw [h1, add_comm]
      exact card_filter_add_card_filter_not (s := Av D) (fun z => z.1 p = r ∧ z.2 q = s)
    have hR : ((Av (insert ((p, q), (r, s)) D)).card : ℝ) = (Av D).card -
        ((Av D).filter fun z => z.1 p = r ∧ z.2 q = s).card := by rw [← hsplit]; push_cast; ring
    set w : ℝ := (1 - 8 * (b * (b + 1)) / n) / (n : ℝ) ^ 2 with hw
    have h2 : 1 - w ≤ Real.exp (-w) := by have := Real.add_one_le_exp (-w); linarith
    rw [card_insert_of_notMem htD, hR]
    push_cast
    have hX : (0 : ℝ) ≤ (Av D).card := Nat.cast_nonneg _
    calc ((Av D).card : ℝ) - ((Av D).filter fun z => z.1 p = r ∧ z.2 q = s).card
        ≤ (1 - w) * (Av D).card := by rw [sub_mul, one_mul]; linarith
      _ ≤ Real.exp (-w) * (Av D).card := mul_le_mul_of_nonneg_right h2 hX
      _ ≤ Real.exp (-w) * (Real.exp (-(D.card * w)) * (n.factorial : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

omit hD in
/-- **Two relabelled sparse graphs meet**, except with probability `exp (-b² + 16 b⁴ / n)`. -/
theorem disjoint_le (hb1 : 1 ≤ b) (hb : 16 * b ^ 2 ≤ n) :
    ((univ.filter fun z : Perm (Fin n) × Perm (Fin n) => ∀ p q, H p q → ¬ G (z.1 p) (z.2 q)).card : ℝ) ≤
      Real.exp (-(b : ℝ) ^ 2 + 16 * (b : ℝ) ^ 4 / n) * (n.factorial : ℝ) ^ 2 := by
  have hbb : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
  have hb2 : 1 ≤ b ^ 2 := hb1.trans hbb
  have h1 : 8 * (b * b + 1) ≤ n := by nlinarith
  have h2 : 8 * (b * (b + 1)) ≤ n := by nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : (univ.filter fun z : Perm (Fin n) × Perm (Fin n) => ∀ p q, H p q → ¬ G (z.1 p) (z.2 q)) = Av (Ev G H) := by
    ext ⟨σ, τ⟩
    rw [mem_Av, mem_filter]
    constructor
    · rintro ⟨_, h⟩ ⟨⟨p, q⟩, r, s⟩ ht ⟨e1, e2⟩
      dsimp only at e1 e2
      obtain ⟨h3, h4⟩ := (mem_filter.1 ht).2
      exact h p q h3 (by dsimp only; rw [e1, e2]; exact h4)
    · intro h
      exact ⟨mem_univ _, fun p q h3 h4 => h ((p, q), (σ p, τ q)) (mem_filter.2 ⟨mem_univ _, h3, h4⟩) ⟨rfl, rfl⟩⟩
  have edges : ∀ K ∈ regs n b, (univ.filter fun e : Fin n × Fin n => K e.1 e.2).card = n * b := by
    intro K hK
    rw [mem_regs] at hK
    have : (univ.filter fun e : Fin n × Fin n => K e.1 e.2).card = ∑ x, (univ.filter (K x)).card := by
      rw [card_filter, ← univ_product_univ, sum_product]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    rw [this, sum_congr rfl fun x _ => hK.1 x, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hcard : (Ev G H).card = (n * b) * (n * b) := by
    have : Ev G H = (univ.filter fun e : Fin n × Fin n => H e.1 e.2) ×ˢ (univ.filter fun e : Fin n × Fin n => G e.1 e.2) := by
      ext t; simp [Ev]
    rw [this, card_product, edges G hG, edges H hH]
  rw [e]
  refine (card_Av_le hG hH Finset.Subset.rfl h1 h2).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (by positivity))
  rw [hcard]
  push_cast
  have e2 : -((n : ℝ) * b * (n * b) * ((1 - 8 * (b * (b + 1)) / n) / (n : ℝ) ^ 2)) =
      -(b : ℝ) ^ 2 + 8 * ((b : ℝ) ^ 3 * (b + 1)) / n := by field_simp; ring
  rw [e2]
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have h3 : 8 * ((b : ℝ) ^ 3 * (b + 1)) ≤ 16 * (b : ℝ) ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hbr (show (0 : ℝ) ≤ (b : ℝ) ^ 3 by positivity)]
  have := div_le_div_of_nonneg_right h3 hn.le
  linarith

end

end LatinSeq.TwoBlocks
