module

public import HamBip.Cmp.Rows
public import HamBip.Const.Rigid

/-!
# The weight of a copy, to the first order

* `avgSubH_inj`: the mean number of copies of `H` in the union of `m` random colours is `∑ f, wt f`;
* `wt_main`: `wt f = θ_e (1 - s) + (c / 2) (θ_{e-1} - θ_e)`, where `s` edges are in the single matching and `c` ordered pairs have the same
  colour, except if there are at most `e - 2` colours, or if `s` and `c` are both positive;
* `double`: the last case has a proportion `O(n⁻²)`;
* `first_order`: the mean of the main part is `p^e (1 - ϰ (1/j - 1/n) + O(j⁻²))`, the value for a random regular graph.
-/

@[expose] public section

namespace HamBip.Cmp

open Finset Equiv
open LatinSeq (Bip IsPartial Pat inj IsCopy cherries)
open LatinSeq.Compare (Fac Em Dpairs main_terms card_Dpairs)
open OneFactorizations.Sequential (Del card_supersets Del_nonneg Del_antitone Del_le_pow Del_expand)
open scoped Classical

noncomputable section

variable {n t L v w m : ℕ} (Λ : Lst n t L) (H : Pat v w)

/-- The colours of a copy. -/
def usd (f : Em v w n) : Finset ℕ := H.image (ck Λ f)

/-- The probability that the copy is in the union of `m` random colours. -/
def wt (m : ℕ) (f : Em v w n) : ℝ := if sg1 Λ H f = 0 then Del L m (usd Λ H f).card else 0

theorem copy_uni (f : Em v w n) (S : Finset (Fin L)) : IsCopy H f.1 f.2 (uni Λ.P S) ↔ ∀ e ∈ H, ∃ a ∈ S, ck Λ f e = a.val := by
  refine forall₂_congr fun e _ => ?_
  refine exists_congr fun a => and_congr_right fun _ => ?_
  exact Λ.ed a _ _

theorem avgSubH_inj (hL : 0 < L) (hm : m ≤ L) : avgSubH m Λ.P (inj H) = ∑ f : Em v w n, wt Λ H m f := by
  have : NeZero L := ⟨hL.ne'⟩
  have h1 : ∀ S : Finset (Fin L), inj H (uni Λ.P S) = ∑ f : Em v w n, if IsCopy H f.1 f.2 (uni Λ.P S) then (1 : ℝ) else 0 := by
    intro S; unfold inj; rw [sum_boole]
  unfold avgSubH
  simp only [h1]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun f _ => ?_
  unfold wt
  split_ifs with h0
  · -- no edge in the single matching
    have lt : ∀ e ∈ H, ck Λ f e < L := fun e he => lt_of_le_of_ne (Λ.k_le _ _) fun q => by
      have := card_eq_zero.1 h0
      exact absurd (mem_filter.2 ⟨he, q⟩) (by rw [this]; exact notMem_empty _)
    set U : Finset (Fin L) := univ.filter fun a => a.val ∈ usd Λ H f with hU
    have cU : U.card = (usd Λ H f).card := by
      have : U.map Fin.valEmbedding = usd Λ H f := by
        ext c
        rw [Finset.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact (mem_filter.1 ha).2
        · intro hc
          obtain ⟨e, he, rfl⟩ := mem_image.1 hc
          exact ⟨⟨_, lt e he⟩, mem_filter.2 ⟨mem_univ _, hc⟩, rfl⟩
      rw [← this, card_map]
    rw [← cU, ← card_supersets U hm, sum_boole]
    congr 3
    refine filter_congr fun S _ => ?_
    rw [copy_uni]
    constructor
    · intro h a ha
      obtain ⟨e, he, q⟩ := mem_image.1 (mem_filter.1 ha).2
      obtain ⟨a', ha', q'⟩ := h e he
      have : a = a' := Fin.ext (q.symm.trans q')
      rw [this]; exact ha'
    · intro h e he
      exact ⟨⟨_, lt e he⟩, h (mem_filter.2 ⟨mem_univ _, mem_image_of_mem _ he⟩), rfl⟩
  · -- an edge in the single matching
    obtain ⟨e, he⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    obtain ⟨he, q⟩ := mem_filter.1 he
    rw [sum_eq_zero, zero_div]
    intro S _
    rw [if_neg]
    rw [copy_uni]
    intro h
    obtain ⟨a, _, q'⟩ := h e he
    have := a.isLt; omega

/-! ## The main part -/

/-- One coincidence. -/
theorem pairs_of_one {α : Type*} (H : Finset α) (g : α → ℕ) (h : (H.image g).card + 1 = H.card) :
    (H.offDiag.filter fun q => g q.1 = g q.2).card = 2 := by
  have hni : ¬Set.InjOn g H := by
    intro hi
    have := card_image_of_injOn hi
    omega
  obtain ⟨x, hx, y, hy, hxy, hne⟩ : ∃ x ∈ H, ∃ y ∈ H, g x = g y ∧ x ≠ y := by
    simp only [Set.InjOn, not_forall] at hni
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hni
    exact ⟨x, hx, y, hy, h1, h2⟩
  have hinj : Set.InjOn g (H.erase y) := by
    refine card_image_iff.1 ?_
    have : (H.erase y).image g = H.image g := by
      refine subset_antisymm (image_subset_image (erase_subset _ _)) fun c hc => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hc
      by_cases hzy : z = y
      · exact mem_image.2 ⟨x, mem_erase.2 ⟨hne, hx⟩, by rw [hzy, hxy]⟩
      · exact mem_image_of_mem _ (mem_erase.2 ⟨hzy, hz⟩)
    rw [this, card_erase_of_mem hy]
    omega
  have key : H.offDiag.filter (fun q => g q.1 = g q.2) = {(x, y), (y, x)} := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hab⟩, hfab⟩
      by_cases h1 : a = y
      · subst h1
        have hb' : b ∈ H.erase a := mem_erase.2 ⟨Ne.symm hab, hb⟩
        have hx' : x ∈ H.erase a := mem_erase.2 ⟨hne, hx⟩
        exact Or.inr ⟨rfl, hinj hb' hx' (hfab.symm.trans hxy.symm)⟩
      · have ha' : a ∈ H.erase y := mem_erase.2 ⟨h1, ha⟩
        by_cases h2 : b = y
        · subst h2
          have hx' : x ∈ H.erase b := mem_erase.2 ⟨hne, hx⟩
          exact Or.inl ⟨hinj ha' hx' (hfab.trans hxy.symm), rfl⟩
        · have hb' : b ∈ H.erase y := mem_erase.2 ⟨h2, hb⟩
          exact absurd (hinj ha' hb' hfab) hab
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hx, hy, hne⟩, hxy⟩
      · exact ⟨⟨hy, hx, hne.symm⟩, hxy.symm⟩
  rw [key, card_pair]
  intro h
  exact hne (Prod.mk.inj h).1

/-- The main part of the weight. -/
def mn (m : ℕ) (f : Em v w n) : ℝ :=
  Del L m H.card * (1 - sg1 Λ H f) + (cp Λ H f : ℝ) / 2 * (Del L m (H.card - 1) - Del L m H.card)

theorem cp_le (f : Em v w n) : (cp Λ H f : ℝ) ≤ (H.card : ℝ) ^ 2 := by
  have : cp Λ H f ≤ H.card * H.card := by
    refine (card_filter_le _ _).trans ?_
    rw [offDiag_card]; omega
  rw [_root_.sq]; exact_mod_cast this

theorem wt_main (hL : 0 < L) (hm : m ≤ L) (f : Em v w n) : |wt Λ H m f - mn Λ H m f| ≤
    (if sg1 Λ H f = 0 ∧ (usd Λ H f).card + 2 ≤ H.card then (1 + (H.card : ℝ) ^ 2) * Del L m (usd Λ H f).card else 0) +
      if sg1 Λ H f ≠ 0 ∧ cp Λ H f ≠ 0 then (H.card + (H.card : ℝ) ^ 2) * Del L m (H.card - 1) else 0 := by
  have : NeZero L := ⟨hL.ne'⟩
  set e := H.card with he
  have us : (usd Λ H f).card ≤ e := card_image_le
  have a1 := Del_antitone (d := L) hm (Nat.sub_le e 1)
  have a2 := Del_nonneg L m e
  have a3 := Del_nonneg L m (e - 1)
  have c0 : (0 : ℝ) ≤ cp Λ H f := Nat.cast_nonneg _
  have c1 := cp_le Λ H f
  rw [← he] at c1
  have c2 : 0 ≤ (cp Λ H f : ℝ) / 2 * (Del L m (e - 1) - Del L m e) := mul_nonneg (by positivity) (by linarith)
  have c3 : (cp Λ H f : ℝ) / 2 * (Del L m (e - 1) - Del L m e) ≤ (e : ℝ) ^ 2 * Del L m (e - 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  by_cases h0 : sg1 Λ H f = 0
  · rw [if_neg (show ¬(sg1 Λ H f ≠ 0 ∧ cp Λ H f ≠ 0) from fun h => h.1 h0), add_zero]
    unfold wt mn
    rw [if_pos h0, h0, Nat.cast_zero, sub_zero, mul_one, ← he]
    by_cases h2 : (usd Λ H f).card + 2 ≤ e
    · rw [if_pos ⟨rfl, h2⟩]
      have a4 := Del_antitone (d := L) hm (show (usd Λ H f).card ≤ e - 1 by omega)
      have a5 := mul_le_mul_of_nonneg_left a4 (sq_nonneg (e : ℝ))
      rw [abs_le]; constructor <;> nlinarith
    · rw [if_neg fun h => h2 h.2]
      have : (usd Λ H f).card = e ∨ (usd Λ H f).card + 1 = e := by omega
      refine le_of_eq (abs_eq_zero.2 ?_)
      rcases this with h1 | h1
      · have : cp Λ H f = 0 := by
          refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq q' => ?_)
          have hq := mem_offDiag.1 hq
          exact hq.2.2 (card_image_iff.1 h1 hq.1 hq.2.1 q')
        rw [h1, this]; simp
      · have : cp Λ H f = 2 := pairs_of_one H (ck Λ f) h1
        rw [this, show e - 1 = (usd Λ H f).card by omega]; push_cast; ring
  · rw [if_neg (show ¬(sg1 Λ H f = 0 ∧ (usd Λ H f).card + 2 ≤ e) from fun h => h0 h.1), zero_add]
    unfold wt mn
    rw [if_neg h0, ← he]
    have s1 : (1 : ℝ) ≤ sg1 Λ H f := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have s2 : (sg1 Λ H f : ℝ) ≤ e := by exact_mod_cast card_filter_le _ _
    by_cases h1 : cp Λ H f = 0
    · rw [if_neg fun h => h.2 h1, h1]
      have : sg1 Λ H f = 1 := by
        by_contra ne
        obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (show 1 < (H.filter fun e => ck Λ f e = L).card by change 1 < sg1 Λ H f; omega)
        have ha := mem_filter.1 ha
        have hb := mem_filter.1 hb
        exact absurd (mem_filter.2 ⟨mem_offDiag.2 ⟨ha.1, hb.1, ab⟩, ha.2.trans hb.2.symm⟩ : (a, b) ∈ H.offDiag.filter fun q => ck Λ f q.1 = ck Λ f q.2)
          (by rw [card_eq_zero.1 h1]; exact notMem_empty _)
      rw [this]; simp
    · rw [if_pos ⟨h0, h1⟩]
      have a4 : Del L m e * (sg1 Λ H f - 1) ≤ e * Del L m (e - 1) := by
        calc Del L m e * (sg1 Λ H f - 1) ≤ Del L m (e - 1) * e := mul_le_mul a1 (by linarith) (by linarith) a3
          _ = _ := by ring
      have a5 : 0 ≤ Del L m e * (sg1 Λ H f - 1) := mul_nonneg a2 (by linarith)
      rw [abs_le]; constructor <;> nlinarith

/-! ## An edge in the single matching and two edges with the same colour -/

def ex (f : Em v w n) : Fin v ⊕ Fin w → Fin n := Sum.elim f.1 f.2

theorem ex_inj {f f' : Em v w n} (h : ∀ x, ex f x = ex f' x) : f = f' := by
  refine Prod.ext ?_ ?_
  · ext u; exact congrArg Fin.val (h (.inl u))
  · ext u; exact congrArg Fin.val (h (.inr u))

/-- Two vertices are determined by the others, up to a factor two. -/
theorem solve2 (S : Finset (Em v w n)) {a b : Fin v ⊕ Fin w} (ne : a ≠ b) (ε : Em v w n → Fin 2)
    (h1 : ∀ f ∈ S, ∀ f' ∈ S, (∀ x, x ≠ a → x ≠ b → ex f x = ex f' x) → ex f b = ex f' b)
    (h2 : ∀ f ∈ S, ∀ f' ∈ S, ε f = ε f' → (∀ x, x ≠ a → ex f x = ex f' x) → ex f a = ex f' a) : S.card * n ^ 2 ≤ 2 * n ^ (v + w) := by
  have c : Fintype.card {x : Fin v ⊕ Fin w // x ≠ a ∧ x ≠ b} + 2 = v + w := by
    rw [Fintype.card_subtype]
    have : (univ.filter fun x : Fin v ⊕ Fin w => x ≠ a ∧ x ≠ b) = (univ.erase b).erase a := by ext x; simp
    have q : (univ : Finset (Fin v ⊕ Fin w)).card = v + w := by rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have two : 2 ≤ (univ : Finset (Fin v ⊕ Fin w)).card := one_lt_card.2 ⟨a, mem_univ _, b, mem_univ _, ne⟩
    rw [this, card_erase_of_mem (mem_erase.2 ⟨ne, mem_univ _⟩), card_erase_of_mem (mem_univ _)]
    omega
  have h : S.card ≤ (univ : Finset (({x : Fin v ⊕ Fin w // x ≠ a ∧ x ≠ b} → Fin n) × Fin 2)).card := by
    refine card_le_card_of_injOn (fun f => (fun x => ex f x.1, ε f)) (fun _ _ => mem_univ _) fun f hf f' hf' q => ?_
    obtain ⟨q1, q2⟩ := Prod.mk.inj q
    have r1 : ∀ x, x ≠ a → x ≠ b → ex f x = ex f' x := fun x xa xb => congrFun q1 ⟨x, xa, xb⟩
    have r2 : ∀ x, x ≠ a → ex f x = ex f' x := fun x xa => by
      by_cases xb : x = b
      · subst xb; exact h1 f hf f' hf' r1
      · exact r1 x xa xb
    refine ex_inj fun x => ?_
    by_cases xa : x = a
    · subst xa; exact h2 f hf f' hf' q2 r2
    · exact r2 x xa
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  calc S.card * n ^ 2 ≤ (n ^ Fintype.card {x : Fin v ⊕ Fin w // x ≠ a ∧ x ≠ b} * 2) * n ^ 2 := Nat.mul_le_mul_right _ h
    _ = 2 * n ^ (Fintype.card {x : Fin v ⊕ Fin w // x ≠ a ∧ x ≠ b} + 2) := by ring
    _ = _ := by rw [c]

/-- The row of an edge of the single matching. -/
theorem row_last {x y x' y' : Fin n} (h : Λ.k x y = L) (h' : Λ.k x' y' = L) : Λ.Φ.col x y = Λ.Φ.col x' y' := by
  have h1 := Λ.h; have h2 := Λ.ht
  have a := (Λ.Φ.col x y).isLt; have b := (Λ.Φ.col x' y').isLt
  unfold Lst.k at h h'
  exact Fin.ext (by omega)

/-- The parity of a row, and its colour, determine the row. -/
def par (r : Fin n) : Fin 2 := ⟨r.val % 2, Nat.mod_lt _ (by norm_num)⟩

theorem row_eq {x y x' y' : Fin n} (h : Λ.k x y = Λ.k x' y') (h' : par (Λ.Φ.col x y) = par (Λ.Φ.col x' y')) : Λ.Φ.col x y = Λ.Φ.col x' y' := by
  have := congrArg Fin.val h'
  unfold Lst.k at h
  unfold par at this
  simp only at this
  exact Fin.ext (by omega)

theorem left_of_row {x x' y : Fin n} (h : Λ.Φ.col x y = Λ.Φ.col x' y) : x = x' := (col_bij_left Λ.Φ y).injective h
theorem right_of_row {x y y' : Fin n} (h : Λ.Φ.col x y = Λ.Φ.col x y') : y = y' := (col_bij_right Λ.Φ x).injective h

/-- The left end of the second edge is not in the edge of the single matching. -/
theorem double_left {a x₁ x₂ : Fin v} {c y₁ y₂ : Fin w} (h1 : x₁ ≠ x₂) (h2 : x₂ ≠ a) :
    (univ.filter fun f : Em v w n => ck Λ f (a, c) = L ∧ ck Λ f (x₁, y₁) = ck Λ f (x₂, y₂)).card * n ^ 2 ≤ 2 * n ^ (v + w) := by
  refine solve2 _ (a := .inl x₂) (b := .inl a) (fun e => h2 (Sum.inl.inj e)) (fun f => par (Λ.Φ.col (f.1 x₂) (f.2 y₂))) ?_ ?_
  · intro f hf f' hf' h
    have q1 := (mem_filter.1 hf).2.1
    have q2 := (mem_filter.1 hf').2.1
    have c1 : f.2 c = f'.2 c := h (.inr c) (by simp) (by simp)
    have r := row_last Λ q1 q2
    dsimp only at r
    rw [c1] at r
    exact left_of_row Λ r
  · intro f hf f' hf' hε h
    have q1 := (mem_filter.1 hf).2.2
    have q2 := (mem_filter.1 hf').2.2
    have c1 : f.2 y₁ = f'.2 y₁ := h (.inr y₁) (by simp)
    have c2 : f.2 y₂ = f'.2 y₂ := h (.inr y₂) (by simp)
    have c3 : f.1 x₁ = f'.1 x₁ := h (.inl x₁) (fun e => h1 (Sum.inl.inj e))
    have s : ck Λ f (x₁, y₁) = ck Λ f' (x₁, y₁) := by unfold ck; dsimp only; rw [c1, c3]
    have r := row_eq Λ (q1.symm.trans (s.trans q2)) hε
    dsimp only at r
    rw [c2] at r
    exact left_of_row Λ r

theorem double_right {a x₁ x₂ : Fin v} {c y₁ y₂ : Fin w} (h1 : y₁ ≠ y₂) (h2 : y₂ ≠ c) :
    (univ.filter fun f : Em v w n => ck Λ f (a, c) = L ∧ ck Λ f (x₁, y₁) = ck Λ f (x₂, y₂)).card * n ^ 2 ≤ 2 * n ^ (v + w) := by
  refine solve2 _ (a := .inr y₂) (b := .inr c) (fun e => h2 (Sum.inr.inj e)) (fun f => par (Λ.Φ.col (f.1 x₂) (f.2 y₂))) ?_ ?_
  · intro f hf f' hf' h
    have q1 := (mem_filter.1 hf).2.1
    have q2 := (mem_filter.1 hf').2.1
    have c1 : f.1 a = f'.1 a := h (.inl a) (by simp) (by simp)
    have r := row_last Λ q1 q2
    dsimp only at r
    rw [c1] at r
    exact right_of_row Λ r
  · intro f hf f' hf' hε h
    have q1 := (mem_filter.1 hf).2.2
    have q2 := (mem_filter.1 hf').2.2
    have c1 : f.1 x₁ = f'.1 x₁ := h (.inl x₁) (by simp)
    have c2 : f.1 x₂ = f'.1 x₂ := h (.inl x₂) (by simp)
    have c3 : f.2 y₁ = f'.2 y₁ := h (.inr y₁) (fun e => h1 (Sum.inr.inj e))
    have s : ck Λ f (x₁, y₁) = ck Λ f' (x₁, y₁) := by unfold ck; dsimp only; rw [c1, c3]
    have r := row_eq Λ (q1.symm.trans (s.trans q2)) hε
    dsimp only at r
    rw [c2] at r
    exact right_of_row Λ r

/-- **A proportion `O(n⁻²)`.** -/
theorem double : (univ.filter fun f : Em v w n => sg1 Λ H f ≠ 0 ∧ cp Λ H f ≠ 0).card * n ^ 2 ≤ H.card ^ 3 * (2 * n ^ (v + w)) := by
  have sub : (univ.filter fun f : Em v w n => sg1 Λ H f ≠ 0 ∧ cp Λ H f ≠ 0) ⊆ (H ×ˢ H.offDiag).biUnion fun q =>
      univ.filter fun f : Em v w n => ck Λ f q.1 = L ∧ ck Λ f q.2.1 = ck Λ f q.2.2 := by
    intro f hf
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hf
    obtain ⟨a, ha⟩ := card_pos.1 (Nat.pos_of_ne_zero h1)
    obtain ⟨q, hq⟩ := card_pos.1 (Nat.pos_of_ne_zero h2)
    have ha := mem_filter.1 ha
    have hq := mem_filter.1 hq
    exact mem_biUnion.2 ⟨(a, q), mem_product.2 ⟨ha.1, hq.1⟩, mem_filter.2 ⟨mem_univ _, ha.2, hq.2⟩⟩
  have each : ∀ q ∈ H ×ˢ H.offDiag, (univ.filter fun f : Em v w n => ck Λ f q.1 = L ∧ ck Λ f q.2.1 = ck Λ f q.2.2).card * n ^ 2 ≤ 2 * n ^ (v + w) := by
    rintro ⟨⟨a, c⟩, ⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq
    have ne := (mem_offDiag.1 (mem_product.1 hq).2).2.2
    dsimp only at ne ⊢
    have sym : (univ.filter fun f : Em v w n => ck Λ f (a, c) = L ∧ ck Λ f (x₁, y₁) = ck Λ f (x₂, y₂)) =
        univ.filter fun f : Em v w n => ck Λ f (a, c) = L ∧ ck Λ f (x₂, y₂) = ck Λ f (x₁, y₁) :=
      filter_congr fun f _ => and_congr_right fun _ => eq_comm
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ y₂ := fun e => ne (by rw [hx, e])
      by_cases h : y₂ = c
      · rw [sym]; exact double_right Λ hy.symm (h ▸ hy)
      · exact double_right Λ hy h
    · by_cases h : x₂ = a
      · rw [sym]; exact double_left Λ (Ne.symm hx) (h ▸ hx)
      · exact double_left Λ hx h
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum each).trans ?_
  rw [sum_const, smul_eq_mul, card_product, offDiag_card]
  refine Nat.mul_le_mul_right _ ?_
  calc H.card * (H.card * H.card - H.card) ≤ H.card * (H.card * H.card) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := by ring

end

end HamBip.Cmp
