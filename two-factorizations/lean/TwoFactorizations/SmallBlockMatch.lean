module

public import OneFactorizations.Common.Matchings

/-!
# One cell: prescribed edges and double edges in a uniform matching of half-edges

`avB S B` (library `OneFactorizations`) is the set of the perfect matchings on `S` avoiding the relation `B`.
The half-edges are the pairs `(v, ε)`, `v` a vertex, `ε : Fin 2`. `no_double` bounds from above the number of the
matchings of `avB S B` without a double edge.
-/

@[expose] public section

namespace TwoFactorizations.Cell

open Finset Equiv
open OneFactorizations.Common (mOn avB mem_mOn mem_avB mOn_apply_mem mOn_eq_iff swap_mul_mem swap_mul_mem' edge_estimate)
open scoped Classical

noncomputable section

section general

variable {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α} {B : α → α → Prop} {l : ℕ}

/-- `1/m - 4(l+1)/m²`, the lower bound of `edge_estimate`. -/
def lo (l m : ℕ) : ℝ := 1 / (m : ℝ) - 4 * (l + 1) / (m : ℝ) ^ 2

lemma lo_nonneg {m : ℕ} (hm : 8 * (l + 1) ≤ m) : 0 ≤ lo l m := by
  have h : 8 * ((l : ℝ) + 1) ≤ m := by exact_mod_cast hm
  have h0 : (0 : ℝ) < m := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    linarith
  unfold lo
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) h0, one_mul, sq]
  refine mul_le_mul_of_nonneg_right ?_ h0.le
  have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  linarith

/-- An edge outside `S` is never used. -/
lemma edge_mem {σ : Perm α} (h : σ ∈ mOn S) {x y : α} (hxy : x ≠ y) (e : σ x = y) : x ∈ S ∧ y ∈ S := by
  have hx : x ∈ S := ((mem_mOn.1 h).2 x).1 (by rw [e]; exact hxy.symm)
  exact ⟨hx, e ▸ mOn_apply_mem h hx⟩

lemma edge_lower (hs : ∀ v w, B v w → B w v) (hdeg : ∀ v, (S.filter (B v)).card ≤ l)
    (hm : 8 * (l + 1) ≤ S.card) {x y : α} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) (hB : ¬B x y) :
    lo l S.card * (avB S B).card ≤ (((avB S B).filter fun σ => σ x = y).card : ℝ) :=
  (edge_estimate hs hdeg hm hxy hx hy).2 hB

lemma edge_upper {μ : ℝ} (hs : ∀ v w, B v w → B w v) (hdeg : ∀ v, (S.filter (B v)).card ≤ l)
    (hm : 8 * (l + 1) ≤ S.card) (hμ0 : 0 < μ) (hμ : μ ≤ S.card) {x y : α} (hxy : x ≠ y) :
    (((avB S B).filter fun σ => σ x = y).card : ℝ) ≤ 2 / μ * (avB S B).card := by
  by_cases h : x ∈ S ∧ y ∈ S
  swap
  · have : (avB S B).filter (fun σ => σ x = y) = ∅ :=
      filter_eq_empty_iff.2 fun σ hσ e => h (edge_mem (mem_avB.1 hσ).1 hxy e)
    rw [this, card_empty, Nat.cast_zero]
    positivity
  refine (edge_estimate hs hdeg hm hxy h.1 h.2).1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h8 : 8 * ((l : ℝ) + 1) ≤ S.card := by exact_mod_cast hm
  have hS0 : (0 : ℝ) < S.card := hμ0.trans_le hμ
  refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) hμ0 hμ)
  have e : (2 : ℝ) / S.card = 1 / S.card + (S.card : ℝ) / (S.card : ℝ) ^ 2 := by field_simp; norm_num
  rw [e]
  have : 4 * ((l : ℝ) + 1) / (S.card : ℝ) ^ 2 ≤ (S.card : ℝ) / (S.card : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by positivity)
  linarith

/-- A prescribed edge is removed from `S`. -/
lemma card_edge (hs : ∀ v w, B v w → B w v) (hirr : ∀ v, ¬B v v) {x y : α} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    (hB : ¬B x y) (s : Finset (α × α)) (hd : ∀ e ∈ s, e.1 ≠ x ∧ e.1 ≠ y) :
    ((avB S B).filter fun σ => σ x = y ∧ ∀ e ∈ s, σ e.1 = e.2).card =
      ((avB (S \ {x, y}) B).filter fun σ => ∀ e ∈ s, σ e.1 = e.2).card := by
  have off : ∀ σ ∈ mOn S, σ x = y → ∀ v, v ≠ x → v ≠ y → (swap x y * σ) v = σ v := by
    intro σ hσ e v h1 h2
    have e' : σ y = x := (mOn_eq_iff hσ).1 e
    rw [Perm.mul_apply]
    exact swap_apply_of_ne_of_ne (fun h => h2 (σ.injective (h.trans e'.symm))) fun h => h1 (σ.injective (h.trans e.symm))
  have off' : ∀ τ ∈ mOn (S \ {x, y}), ∀ v, v ≠ x → v ≠ y → (swap x y * τ) v = τ v := by
    intro τ hτ v h1 h2
    have fx : τ x = x := by
      by_contra hc
      have := ((mem_mOn.1 hτ).2 x).1 hc
      simp at this
    have fy : τ y = y := by
      by_contra hc
      have := ((mem_mOn.1 hτ).2 y).1 hc
      simp at this
    rw [Perm.mul_apply]
    exact swap_apply_of_ne_of_ne (fun h => h1 (τ.injective (h.trans fx.symm))) fun h => h2 (τ.injective (h.trans fy.symm))
  refine card_bij' (fun σ _ => swap x y * σ) (fun τ _ => swap x y * τ) (fun σ hσ => ?_) (fun τ hτ => ?_)
    (fun σ _ => swap_mul_self_mul x y σ) (fun τ _ => swap_mul_self_mul x y τ)
  · rw [mem_filter, mem_avB] at hσ
    obtain ⟨⟨hm, hav⟩, e, hE⟩ := hσ
    have e' : σ y = x := (mOn_eq_iff hm).1 e
    have o := off σ hm e
    rw [mem_filter, mem_avB]
    refine ⟨⟨swap_mul_mem hm hxy hx e, fun v => ?_⟩, fun t ht => ?_⟩
    · by_cases h1 : v = x
      · rw [h1, Perm.mul_apply, e, swap_apply_right]; exact hirr x
      by_cases h2 : v = y
      · rw [h2, Perm.mul_apply, e', swap_apply_left]; exact hirr y
      rw [o v h1 h2]; exact hav v
    · rw [o _ (hd t ht).1 (hd t ht).2]; exact hE t ht
  · rw [mem_filter, mem_avB] at hτ
    obtain ⟨⟨hm, hav⟩, hE⟩ := hτ
    have o := off' τ hm
    obtain ⟨hm', e⟩ := swap_mul_mem' hxy hx hy hm
    have e' := (mOn_eq_iff hm').1 e
    rw [mem_filter, mem_avB]
    refine ⟨⟨hm', fun v => ?_⟩, e, fun t ht => ?_⟩
    · by_cases h1 : v = x
      · rw [h1, e]; exact hB
      by_cases h2 : v = y
      · rw [h2, e']; exact fun h => hB (hs _ _ h)
      rw [o v h1 h2]; exact hav v
    · rw [o _ (hd t ht).1 (hd t ht).2]; exact hE t ht

lemma card_edge' (hs : ∀ v w, B v w → B w v) (hirr : ∀ v, ¬B v v) {x y : α} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    (hB : ¬B x y) : ((avB S B).filter fun σ => σ x = y).card = (avB (S \ {x, y}) B).card := by
  have := card_edge hs hirr hxy hx hy hB ∅ (by simp)
  simpa using this

lemma card_sdiff_pair {x y : α} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) : (S \ {x, y}).card = S.card - 2 := by
  rw [card_sdiff_of_subset (by intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
    card_pair hxy]

lemma deg_sdiff (hdeg : ∀ v, (S.filter (B v)).card ≤ l) (T : Finset α) (v : α) : ((S \ T).filter (B v)).card ≤ l :=
  (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg v)

/-- Two prescribed disjoint allowed edges, lower bound. -/
lemma pair_lower (hs : ∀ v w, B v w → B w v) (hirr : ∀ v, ¬B v v) (hdeg : ∀ v, (S.filter (B v)).card ≤ l)
    (hm : 8 * (l + 1) + 2 ≤ S.card) {x y z w : α} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) (hB : ¬B x y)
    (hzw : z ≠ w) (hz : z ∈ S) (hw : w ∈ S) (hB' : ¬B z w) (h1 : z ≠ x) (h2 : z ≠ y) (h3 : w ≠ x) (h4 : w ≠ y) :
    lo l S.card * lo l (S.card - 2) * (avB S B).card ≤
      (((avB S B).filter fun σ => σ x = y ∧ σ z = w).card : ℝ) := by
  have e := card_edge hs hirr hxy hx hy hB {(z, w)} (by simpa using ⟨h1, h2⟩)
  simp only [mem_singleton, forall_eq] at e
  have hc := card_sdiff_pair hxy hx hy
  have a1 := edge_lower (S := S \ {x, y}) hs (deg_sdiff hdeg _) (by omega) hzw (by simp [hz, h1, h2])
    (by simp [hw, h3, h4]) hB'
  have a2 := edge_lower hs hdeg (by omega) hxy hx hy hB
  rw [card_edge' hs hirr hxy hx hy hB] at a2
  rw [e]
  rw [hc] at a1
  refine le_trans ?_ a1
  have := mul_le_mul_of_nonneg_left a2 (lo_nonneg (l := l) (m := S.card - 2) (by omega))
  linarith

/-- A second edge, given a first one, upper bound. -/
lemma pair_upper {μ : ℝ} (hs : ∀ v w, B v w → B w v) (hirr : ∀ v, ¬B v v) (hdeg : ∀ v, (S.filter (B v)).card ≤ l)
    (hm : 8 * (l + 1) + 2 ≤ S.card) (hμ0 : 0 < μ) (hμ : μ + 2 ≤ S.card) {x y z w : α} (hxy : x ≠ y) (hzw : z ≠ w)
    (h1 : ¬(z = x ∧ w = y)) (h2 : ¬(z = y ∧ w = x)) :
    (((avB S B).filter fun σ => σ x = y ∧ σ z = w).card : ℝ) ≤
      2 / μ * ((avB S B).filter fun σ => σ x = y).card := by
  have triv : (avB S B).filter (fun σ => σ x = y ∧ σ z = w) = ∅ →
      (((avB S B).filter fun σ => σ x = y ∧ σ z = w).card : ℝ) ≤
        2 / μ * ((avB S B).filter fun σ => σ x = y).card := by
    intro h
    rw [h, card_empty, Nat.cast_zero]; positivity
  by_cases hS : x ∈ S ∧ y ∈ S
  swap
  · exact triv (filter_eq_empty_iff.2 fun σ hσ e => hS (edge_mem (mem_avB.1 hσ).1 hxy e.1))
  obtain ⟨hx, hy⟩ := hS
  by_cases hB : B x y
  · exact triv (filter_eq_empty_iff.2 fun σ hσ e => (mem_avB.1 hσ).2 x (by rw [e.1]; exact hB))
  by_cases hzx : z = x
  · refine triv (filter_eq_empty_iff.2 fun σ hσ e => h1 ⟨hzx, ?_⟩)
    rw [← e.2, hzx, e.1]
  by_cases hzy : z = y
  · refine triv (filter_eq_empty_iff.2 fun σ hσ e => h2 ⟨hzy, ?_⟩)
    rw [← e.2, hzy]; exact (mOn_eq_iff (mem_avB.1 hσ).1).1 e.1
  have e := card_edge hs hirr hxy hx hy hB {(z, w)} (by simpa using ⟨hzx, hzy⟩)
  simp only [mem_singleton, forall_eq] at e
  rw [e, card_edge' hs hirr hxy hx hy hB]
  have hc := card_sdiff_pair hxy hx hy
  have h2S : 2 ≤ S.card := by omega
  refine edge_upper (S := S \ {x, y}) hs (deg_sdiff hdeg _) (by omega) hμ0 ?_ hzw
  rw [hc, Nat.cast_sub h2S]; push_cast; linarith

/-- Several prescribed disjoint edges, upper bound. -/
lemma multi_upper {μ : ℝ} (hs : ∀ v w, B v w → B w v) (hirr : ∀ v, ¬B v v) (hμ0 : 0 < μ) (s : Finset (α × α)) :
    ∀ S : Finset α, (∀ v, (S.filter (B v)).card ≤ l) → 8 * (l + 1) + 2 * s.card ≤ S.card →
      μ + 2 * s.card ≤ S.card → (∀ e ∈ s, e.1 ≠ e.2) →
      (∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2) →
      (((avB S B).filter fun σ => ∀ e ∈ s, σ e.1 = e.2).card : ℝ) ≤ (2 / μ) ^ s.card * (avB S B).card := by
  induction s using Finset.induction with
  | empty => intro S _ _ _ _ _; simp
  | insert t s hts ih =>
    intro S hdeg hm hμ hne hdis
    obtain ⟨x, y⟩ := t
    have hxy : x ≠ y := hne (x, y) (mem_insert_self _ _)
    rw [card_insert_of_notMem hts] at hm hμ ⊢
    simp only [forall_mem_insert]
    have triv : (avB S B).filter (fun σ => σ x = y ∧ ∀ e ∈ s, σ e.1 = e.2) = ∅ →
        (((avB S B).filter fun σ => σ x = y ∧ ∀ e ∈ s, σ e.1 = e.2).card : ℝ) ≤
          (2 / μ) ^ (s.card + 1) * (avB S B).card := by
      intro h
      rw [h, card_empty, Nat.cast_zero]; positivity
    by_cases hS : x ∈ S ∧ y ∈ S
    swap
    · exact triv (filter_eq_empty_iff.2 fun σ hσ e => hS (edge_mem (mem_avB.1 hσ).1 hxy e.1))
    obtain ⟨hx, hy⟩ := hS
    by_cases hB : B x y
    · exact triv (filter_eq_empty_iff.2 fun σ hσ e => (mem_avB.1 hσ).2 x (by rw [e.1]; exact hB))
    have hd : ∀ e ∈ s, e.1 ≠ x ∧ e.1 ≠ y := fun e he =>
      hdis e (mem_insert_of_mem he) (x, y) (mem_insert_self _ _) (fun h => hts (h ▸ he))
    have hc := card_sdiff_pair hxy hx hy
    have h2S : 2 ≤ S.card := by omega
    push_cast at hμ
    have a := ih (S \ {x, y}) (deg_sdiff hdeg _) (by omega)
      (by rw [hc, Nat.cast_sub h2S]; push_cast; linarith)
      (fun e he => hne e (mem_insert_of_mem he))
      (fun e he e' he' => hdis e (mem_insert_of_mem he) e' (mem_insert_of_mem he'))
    rw [← card_edge hs hirr hxy hx hy hB s hd, ← card_edge' hs hirr hxy hx hy hB] at a
    refine a.trans ?_
    have hs0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have b := edge_upper hs hdeg (by omega) hμ0 (by linarith) hxy
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left b (by positivity)

end general

/-! ## Sums over ordered pairs -/

lemma sum_lt {N : ℕ} (g : Fin N → ℝ) :
    2 * ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), g p.1 * g p.2 =
      (∑ v, g v) ^ 2 - ∑ v, g v ^ 2 := by
  have h : (∑ v, g v) ^ 2 = ∑ p : Fin N × Fin N, g p.1 * g p.2 := by
    rw [sq, sum_mul_sum, ← Fintype.sum_prod_type']
  have h1 : ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1), g p.1 * g p.2 =
      ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), g p.1 * g p.2 := by
    refine sum_equiv (Equiv.prodComm _ _) (fun p => by simp) fun p _ => ?_
    simp [mul_comm]
  have h2 : ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 = p.2), g p.1 * g p.2 = ∑ v, g v ^ 2 := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    dsimp only
    rw [sum_ite_eq, if_pos (mem_univ _), sq]
  have h3 : ∑ p : Fin N × Fin N, g p.1 * g p.2 =
      ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), g p.1 * g p.2 +
        (∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1), g p.1 * g p.2 +
          ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 = p.2), g p.1 * g p.2) := by
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [h, h3, h1, h2]
  ring

/-! ## Double edges -/

variable {N : ℕ} {S : Finset (Fin N × Fin 2)} {B : Fin N × Fin 2 → Fin N × Fin 2 → Prop} {l : ℕ}

/-- The vertices with two half-edges in `S`. -/
def Two (S : Finset (Fin N × Fin 2)) : Finset (Fin N) := univ.filter fun v => (v, 0) ∈ S ∧ (v, 1) ∈ S

/-- No double edge in the matching `σ` of the half-edges `S`. -/
def NoDbl (S : Finset (Fin N × Fin 2)) (σ : Perm (Fin N × Fin 2)) : Prop :=
  ∀ v ∈ Two S, (σ (v, 0)).1 ≠ (σ (v, 1)).1

/-- The atomic double edges: `u < v`, and one of the two ways to join their half-edges. -/
def J (S : Finset (Fin N × Fin 2)) : Finset ((Fin N × Fin N) × Fin 2) :=
  univ.filter fun j => (j.1.1 < j.1.2) ∧ j.1.1 ∈ Two S ∧ j.1.2 ∈ Two S

def Dj (j : (Fin N × Fin N) × Fin 2) (σ : Perm (Fin N × Fin 2)) : Prop :=
  σ (j.1.1, 0) = (j.1.2, j.2) ∧ σ (j.1.1, 1) = (j.1.2, j.2 + 1)

lemma card_J (S : Finset (Fin N × Fin 2)) : ((J S).card : ℝ) = ((Two S).card : ℝ) ^ 2 - (Two S).card := by
  have h := sum_lt (N := N) (fun v => if v ∈ Two S then 1 else 0)
  have e1 : ∑ v : Fin N, (if v ∈ Two S then (1 : ℝ) else 0) = (Two S).card := by
    rw [sum_boole]; congr 2; ext; simp
  have e2 : ∑ v : Fin N, (if v ∈ Two S then (1 : ℝ) else 0) ^ 2 = (Two S).card := by
    rw [← e1]; refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [e1, e2] at h
  rw [← h]
  have e3 : J S = ((univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2 ∧ p.1 ∈ Two S ∧ p.2 ∈ Two S) ×ˢ
      (univ : Finset (Fin 2)) := by
    ext j; simp [J]
  rw [e3, card_product, card_univ, Fintype.card_fin, ← filter_filter, card_filter]
  push_cast
  rw [mul_comm]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases h1 : p.1 ∈ Two S <;> by_cases h2 : p.2 ∈ Two S <;> simp [h1, h2]

lemma fin2 : ∀ γ δ : Fin 2, γ = δ ∨ γ = δ + 1 := by decide

/-- The four edges of two disjoint double edges. -/
def four (u v u' v' : Fin N) (ε ε' : Fin 2) : Finset ((Fin N × Fin 2) × (Fin N × Fin 2)) :=
  {((u, 0), (v, ε)), ((u, 1), (v, ε + 1)), ((u', 0), (v', ε')), ((u', 1), (v', ε' + 1))}

lemma four_card {u v u' v' : Fin N} (n1 : u ≠ u') (ε ε' : Fin 2) : (four u v u' v' ε ε').card = 4 := by
  unfold four
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp
  · simp [n1]
  · simp [n1]

lemma four_disj {u v u' v' : Fin N} (a1 : u ≠ v) (a1' : u' ≠ v') (n1 : u ≠ u') (n3 : u ≠ v') (n4 : v ≠ u')
    (ε ε' : Fin 2) : ∀ e ∈ four u v u' v' ε ε', ∀ e' ∈ four u v u' v' ε ε', e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 := by
  have n1' := n1.symm
  have n4' := n4.symm
  unfold four
  simp only [mem_insert, mem_singleton]
  rintro e (rfl | rfl | rfl | rfl) e' (rfl | rfl | rfl | rfl) hne <;>
    first
    | exact absurd rfl hne
    | (constructor <;> simp only [Ne, Prod.mk.injEq, not_and_or] <;> first | exact Or.inl (by assumption) | exact Or.inr (by decide))

/-- Two different double edges are disjoint. -/
lemma Dj_disjoint {σ : Perm (Fin N × Fin 2)} (hσ : σ ∈ mOn S) {j j' : (Fin N × Fin N) × Fin 2} (hj : j ∈ J S)
    (hj' : j' ∈ J S) (h : Dj j σ) (h' : Dj j' σ) (hne : j ≠ j') :
    j.1.1 ≠ j'.1.1 ∧ j.1.1 ≠ j'.1.2 ∧ j.1.2 ≠ j'.1.1 ∧ j.1.2 ≠ j'.1.2 := by
  obtain ⟨⟨u, v⟩, ε⟩ := j
  obtain ⟨⟨u', v'⟩, ε'⟩ := j'
  have huv : u < v := (mem_filter.1 hj).2.1
  have huv' : u' < v' := (mem_filter.1 hj').2.1
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  dsimp only at h1 h2 h3 h4 ⊢
  have cl : ∀ {a b : Fin N} {δ : Fin 2}, σ (a, 0) = (b, δ) → σ (a, 1) = (b, δ + 1) → ∀ γ, (σ (b, γ)).1 = a := by
    intro a b δ e1 e2 γ
    have e1' := (mOn_eq_iff hσ).1 e1
    have e2' := (mOn_eq_iff hσ).1 e2
    have : γ = δ ∨ γ = δ + 1 := fin2 γ δ
    rcases this with rfl | rfl
    · rw [e1']
    · rw [e2']
  have ne1 : u ≠ u' := by
    rintro rfl
    rw [h1, Prod.mk.injEq] at h3
    exact hne (by rw [h3.1, h3.2])
  refine ⟨ne1, ?_, ?_, ?_⟩
  · rintro rfl
    have := cl h3 h4 0
    rw [h1] at this
    dsimp only at this
    subst this
    exact absurd huv huv'.not_gt
  · rintro rfl
    have := cl h1 h2 0
    rw [h3] at this
    dsimp only at this
    subst this
    exact absurd huv huv'.not_gt
  · rintro rfl
    exact ne1 ((cl h1 h2 0).symm.trans (cl h3 h4 0))

/-- One allowed double edge, lower bound. -/
lemma dbl_lower (hs : ∀ v w, B v w → B w v) (hirr : ∀ v, ¬B v v) (hdeg : ∀ v, (S.filter (B v)).card ≤ l)
    (hm : 8 * (l + 1) + 2 ≤ S.card) {j : (Fin N × Fin N) × Fin 2} (a1 : j.1.1 ≠ j.1.2) (a2 : (j.1.1, (0 : Fin 2)) ∈ S)
    (a3 : (j.1.1, (1 : Fin 2)) ∈ S) (a4 : (j.1.2, j.2) ∈ S) (a5 : (j.1.2, j.2 + 1) ∈ S)
    (h2 : ¬B (j.1.1, 0) (j.1.2, j.2)) (h3 : ¬B (j.1.1, 1) (j.1.2, j.2 + 1)) :
    lo l S.card * lo l (S.card - 2) * (avB S B).card ≤ (((avB S B).filter (Dj j)).card : ℝ) := by
  obtain ⟨⟨u, v⟩, ε⟩ := j
  dsimp only at a1 a2 a3 a4 a5 h2 h3
  have c1 : ((u, 0) : Fin N × Fin 2) ≠ (v, ε) := fun h => a1 (Prod.mk.inj h).1
  have c2 : ((u, 1) : Fin N × Fin 2) ≠ (v, ε + 1) := fun h => a1 (Prod.mk.inj h).1
  have c3 : ((u, 1) : Fin N × Fin 2) ≠ (u, 0) := by simp
  have c4 : ((u, 1) : Fin N × Fin 2) ≠ (v, ε) := fun h => a1 (Prod.mk.inj h).1
  have c5 : ((v, ε + 1) : Fin N × Fin 2) ≠ (u, 0) := fun h => a1 (Prod.mk.inj h).1.symm
  have c6 : ((v, ε + 1) : Fin N × Fin 2) ≠ (v, ε) := by simp
  have key := pair_lower hs hirr hdeg hm c1 a2 a4 h2 c2 a3 a5 h3 c3 c4 c5 c6
  refine key.trans (le_of_eq ?_)
  refine congrArg (fun s : Finset (Perm (Fin N × Fin 2)) => ((card s : ℕ) : ℝ)) ?_
  ext τ
  simp only [mem_filter, Dj]

/-- The lower bound `q` for the probability of a double edge. -/
def qD (l n2 m : ℕ) (μ : ℝ) : ℝ :=
  ((n2 : ℝ) ^ 2 - n2 - 2 * (n2 * l)) * (lo l m * lo l (m - 2)) - ((n2 : ℝ) ^ 2) ^ 2 * (2 / μ) ^ 4 / 2

/-- **Double edges.** Among the matchings avoiding `B`, the proportion without double edge is at most `1 - q`. -/
theorem no_double {μ : ℝ} (hs : ∀ v w, B v w → B w v) (hirr : ∀ v, ¬B v v) (hdeg : ∀ v, (S.filter (B v)).card ≤ l)
    (hm : 8 * (l + 1) + 8 ≤ S.card) (hμ0 : 0 < μ) (hμ : μ + 8 ≤ S.card) :
    (((avB S B).filter (NoDbl S)).card : ℝ) ≤ (1 - qD l (Two S).card S.card μ) * (avB S B).card := by
  set A := avB S B with hA
  set n2 := (Two S).card with hn2
  -- allowed atomic double edges
  set J' := (J S).filter fun j => ¬B (j.1.1, 0) (j.1.2, j.2) ∧ ¬B (j.1.1, 1) (j.1.2, j.2 + 1) with hJ'
  have hJ : ∀ j ∈ J S, (j.1.1 ≠ j.1.2) ∧ (j.1.1, (0 : Fin 2)) ∈ S ∧ (j.1.1, (1 : Fin 2)) ∈ S ∧
      ∀ γ : Fin 2, (j.1.2, γ) ∈ S := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hj).2
    have h2 := (mem_filter.1 h2).2
    have h3 := (mem_filter.1 h3).2
    exact ⟨h1.ne, h2.1, h2.2, fun γ => by fin_cases γ; exacts [h3.1, h3.2]⟩
  have cardJ' : ((n2 : ℝ) ^ 2 - n2 - 2 * (n2 * l)) ≤ (J'.card : ℝ) := by
    have side : ∀ (δ : Fin 2) (f : Fin 2 → Fin 2), Function.Injective f →
        ((J S).filter fun j => B (j.1.1, δ) (j.1.2, f j.2)).card ≤ n2 * l := by
      intro δ f hf
      have : ((J S).filter fun j => B (j.1.1, δ) (j.1.2, f j.2)).card ≤
          ((Two S).sigma fun u => S.filter (B (u, δ))).card := by
        refine card_le_card_of_injOn (fun j => ⟨j.1.1, (j.1.2, f j.2)⟩) (fun j hj => ?_) (fun i _ j _ h => ?_)
        · obtain ⟨h1, h2⟩ := mem_filter.1 hj
          rw [mem_coe, mem_sigma]
          exact ⟨((mem_filter.1 h1).2.2.1), mem_filter.2 ⟨(hJ j h1).2.2.2 _, h2⟩⟩
        · obtain ⟨⟨a, b⟩, c⟩ := i
          obtain ⟨⟨a', b'⟩, c'⟩ := j
          simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
          rw [h.1, h.2.1, hf h.2.2]
      refine this.trans ?_
      rw [card_sigma, hn2, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun u _ => hdeg _
    have s0 := side 0 id Function.injective_id
    have s1 := side 1 (fun ε => ε + 1) (fun a b h => add_right_cancel h)
    have cov : J S ⊆ (J' ∪ (J S).filter fun j => B (j.1.1, 0) (j.1.2, id j.2)) ∪
        (J S).filter fun j => B (j.1.1, 1) (j.1.2, j.2 + 1) := by
      intro j hj
      simp only [mem_union, hJ', mem_filter, id]
      tauto
    have c := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have c' : ((J S).card : ℝ) ≤ J'.card + 2 * (n2 * l) := by
      have : (J S).card ≤ J'.card + 2 * (n2 * l) := by omega
      exact_mod_cast this
    rw [card_J] at c'
    linarith
  -- the first moment
  have first : ((n2 : ℝ) ^ 2 - n2 - 2 * (n2 * l)) * (lo l S.card * lo l (S.card - 2)) * A.card ≤
      ∑ j ∈ J S, ((A.filter (Dj j)).card : ℝ) := by
    have hlo : 0 ≤ lo l S.card * lo l (S.card - 2) :=
      mul_nonneg (lo_nonneg (by omega)) (lo_nonneg (by omega))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : J' ⊆ J S) fun _ _ _ => Nat.cast_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cardJ' hlo) (Nat.cast_nonneg _)) ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hj
    obtain ⟨a1, a2, a3, a4⟩ := hJ j h1
    exact dbl_lower hs hirr hdeg (by omega) a1 a2 a3 (a4 _) (a4 _) h2 h3
  -- the second moment
  have second : ∑ p ∈ (J S).offDiag, ((A.filter fun σ => Dj p.1 σ ∧ Dj p.2 σ).card : ℝ) ≤
      ((n2 : ℝ) ^ 2) ^ 2 * (2 / μ) ^ 4 * A.card := by
    have one : ∀ p ∈ (J S).offDiag, ((A.filter fun σ => Dj p.1 σ ∧ Dj p.2 σ).card : ℝ) ≤ (2 / μ) ^ 4 * A.card := by
      rintro ⟨j, j'⟩ hp
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
      dsimp only at h1 h2 h3 ⊢
      rcases (A.filter fun σ => Dj j σ ∧ Dj j' σ).eq_empty_or_nonempty with he | ⟨σ, hσ⟩
      · rw [he, card_empty, Nat.cast_zero]; positivity
      obtain ⟨hσ, d, d'⟩ := mem_filter.1 hσ
      obtain ⟨n1, n3, n4, n5⟩ := Dj_disjoint (mem_avB.1 hσ).1 h1 h2 d d' h3
      have a1 := (hJ j h1).1
      have a1' := (hJ j' h2).1
      obtain ⟨⟨u, v⟩, ε⟩ := j
      obtain ⟨⟨u', v'⟩, ε'⟩ := j'
      dsimp only at n1 n3 n4 n5 a1 a1'
      have hc := four_card (v := v) (v' := v') n1 ε ε'
      have m := multi_upper (l := l) hs hirr hμ0 (four u v u' v' ε ε') S hdeg (by omega)
        (by rw [hc]; push_cast; linarith) (by simp [four, a1, a1']) (four_disj a1 a1' n1 n3 n4 ε ε')
      rw [hc] at m
      refine le_trans (le_of_eq ?_) m
      refine congrArg (fun s : Finset (Perm (Fin N × Fin 2)) => ((card s : ℕ) : ℝ)) ?_
      ext τ
      rw [mem_filter, mem_filter]
      simp only [four, forall_mem_insert, mem_singleton, forall_eq, Dj]
      tauto
    refine (sum_le_sum one).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have c1 : (((J S).offDiag).card : ℝ) ≤ ((J S).card : ℝ) ^ 2 := by
      rw [offDiag_card, sq]
      exact_mod_cast Nat.sub_le _ _
    refine c1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2)
    rw [card_J]
    linarith [Nat.cast_nonneg (α := ℝ) (Two S).card]
  -- Bonferroni
  have bonf : 2 * ∑ j ∈ J S, ((A.filter (Dj j)).card : ℝ) ≤ 2 * ((A.filter fun σ => ¬NoDbl S σ).card : ℝ) +
      ∑ p ∈ (J S).offDiag, ((A.filter fun σ => Dj p.1 σ ∧ Dj p.2 σ).card : ℝ) := by
    have e1 : ∑ j ∈ J S, (A.filter (Dj j)).card = ∑ σ ∈ A, ((J S).filter fun j => Dj j σ).card := by
      simp only [card_filter]; rw [sum_comm]
    have e2 : ∑ p ∈ (J S).offDiag, (A.filter fun σ => Dj p.1 σ ∧ Dj p.2 σ).card =
        ∑ σ ∈ A, ((J S).offDiag.filter fun p => Dj p.1 σ ∧ Dj p.2 σ).card := by
      simp only [card_filter]; rw [sum_comm]
    have key : 2 * ∑ j ∈ J S, (A.filter (Dj j)).card ≤ 2 * (A.filter fun σ => ¬NoDbl S σ).card +
        ∑ p ∈ (J S).offDiag, (A.filter fun σ => Dj p.1 σ ∧ Dj p.2 σ).card := by
      rw [e1, e2, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun σ _ => ?_
      have e3 : ((J S).offDiag.filter fun p => Dj p.1 σ ∧ Dj p.2 σ) = ((J S).filter fun j => Dj j σ).offDiag := by
        ext p; simp only [mem_filter, mem_offDiag]; tauto
      rw [e3, offDiag_card]
      set X := (J S).filter fun j => Dj j σ with hX
      rcases X.eq_empty_or_nonempty with he | ⟨j, hj⟩
      · simp [he]
      · obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
        have : ¬NoDbl S σ := by
          intro h
          refine h j.1.1 ((mem_filter.1 hj1).2.2.1) ?_
          rw [hj2.1, hj2.2]
        rw [if_pos this]
        have hX1 : 1 ≤ X.card := card_pos.2 ⟨j, hj⟩
        obtain ⟨c, hc⟩ : ∃ c, X.card = c + 1 := ⟨X.card - 1, by omega⟩
        rw [hc]
        have : (c + 1) * (c + 1) - (c + 1) = (c + 1) * c := by
          rw [Nat.mul_succ]; omega
        rw [this]
        rcases c with _ | c
        · omega
        · nlinarith
    exact_mod_cast key
  have hsplit : ((A.filter (NoDbl S)).card : ℝ) + ((A.filter fun σ => ¬NoDbl S σ).card : ℝ) = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (NoDbl S)
  unfold qD
  linarith

end

end TwoFactorizations.Cell
