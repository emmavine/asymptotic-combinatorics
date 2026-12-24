module

public import TwoFactorizations.Steps
public import OneFactorizations.Inclusion.Basic

/-!
# The number of 2-factors: the recurrence

`tc n` satisfies `tc (n+1) = n tc n + C(n,2) tc (n-2)` (removal of one vertex: either its two neighbours are adjacent
and it lies in a triangle, or the vertex is contracted), and `tc N` is the number of 2-regular graphs on `N` vertices.
-/

@[expose] public section

namespace TwoFactorizations.TFC

open Finset
open OneFactorizations (regs)
open OneFactorizations.Inclusion (symmDiff_adj' card_symmDiff_nbrs card_symmDiff_same)
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The graphs of degree 2 on `S` and 0 outside. -/
def Tg (S : Finset (Fin N)) : Finset (SimpleGraph (Fin N)) :=
  univ.filter fun F => ∀ v, (univ.filter (F.Adj v)).card = if v ∈ S then 2 else 0

lemma mem_Tg {S : Finset (Fin N)} {F : SimpleGraph (Fin N)} :
    F ∈ Tg S ↔ ∀ v, (univ.filter (F.Adj v)).card = if v ∈ S then 2 else 0 := by simp [Tg]

/-- The triangle. -/
def tri (x u w : Fin N) : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet {s(x, u), s(x, w), s(u, w)}

lemma tri_adj {x u w : Fin N} (h1 : x ≠ u) (h2 : x ≠ w) (h3 : u ≠ w) :
    (∀ y, (tri x u w).Adj x y ↔ y = u ∨ y = w) ∧ (∀ y, (tri x u w).Adj u y ↔ y = x ∨ y = w) ∧
      (∀ y, (tri x u w).Adj w y ↔ y = x ∨ y = u) ∧
        ∀ z, z ≠ x → z ≠ u → z ≠ w → ∀ y, ¬(tri x u w).Adj z y := by
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  simp only [tri, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun z a b c y => ?_⟩ <;> grind

lemma card_symmDiff_add (G H : SimpleGraph (Fin N)) (z p q : Fin N) (hpq : p ≠ q)
    (hH : ∀ y, H.Adj z y ↔ y = p ∨ y = q) (hp : ¬G.Adj z p) (hq : ¬G.Adj z q) :
    (univ.filter ((symmDiff G H).Adj z)).card = (univ.filter (G.Adj z)).card + 2 := by
  have : univ.filter ((symmDiff G H).Adj z) = insert p (insert q (univ.filter (G.Adj z))) := by
    ext y
    rw [mem_insert, mem_insert, mem_filter, mem_filter]
    simp only [mem_univ, true_and, symmDiff_adj', hH]
    by_cases h1 : y = p
    · subst h1; simp [hp]
    by_cases h2 : y = q
    · subst h2; simp [hq]
    simp [h1, h2]
  rw [this, card_insert_of_notMem (by simp [hpq, hp]), card_insert_of_notMem (by simp [hq])]

lemma card_symmDiff_rem (G H : SimpleGraph (Fin N)) (z p q : Fin N) (hpq : p ≠ q)
    (hH : ∀ y, H.Adj z y ↔ y = p ∨ y = q) (hp : G.Adj z p) (hq : G.Adj z q) :
    (univ.filter ((symmDiff G H).Adj z)).card + 2 = (univ.filter (G.Adj z)).card := by
  have h := card_symmDiff_add (symmDiff G H) H z p q hpq hH (by rw [symmDiff_adj', hH]; simp [hp])
    (by rw [symmDiff_adj', hH]; simp [hq])
  rw [symmDiff_symmDiff_cancel_right] at h
  rw [h]

lemma card_symmDiff_swap (G H : SimpleGraph (Fin N)) (z p q : Fin N)
    (hH : ∀ y, H.Adj z y ↔ y = p ∨ y = q) (h : (G.Adj z p ∧ ¬G.Adj z q) ∨ (G.Adj z q ∧ ¬G.Adj z p)) :
    (univ.filter ((symmDiff G H).Adj z)).card = (univ.filter (G.Adj z)).card := by
  rcases h with h | h
  · exact card_symmDiff_nbrs G H z p q hH h.1 h.2
  · exact card_symmDiff_nbrs G H z q p (fun y => (hH y).trans or_comm) h.1 h.2

lemma not_adj_of {S : Finset (Fin N)} {F : SimpleGraph (Fin N)} (hF : F ∈ Tg S) {v : Fin N} (hv : v ∉ S) (y : Fin N) :
    ¬F.Adj v y := by
  have := mem_Tg.1 hF v
  rw [if_neg hv, card_eq_zero, filter_eq_empty_iff] at this
  exact this (mem_univ y)

/-- The contraction of `x`, whose neighbours `u, w` are not adjacent. -/
lemma card_contract {S : Finset (Fin N)} {x u w : Fin N} (hx : x ∉ S) (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w) :
    ((Tg (insert x S)).filter fun F => (F.Adj x u ∧ F.Adj x w) ∧ ¬F.Adj u w).card =
      ((Tg S).filter fun F => F.Adj u w).card := by
  have h1 : x ≠ u := fun h => hx (h ▸ hu)
  have h2 : x ≠ w := fun h => hx (h ▸ hw)
  obtain ⟨t1, t2, t3, t4⟩ := tri_adj h1 h2 huw
  set T := tri x u w
  refine card_bij' (fun F _ => symmDiff F T) (fun F _ => symmDiff F T) (fun F hF => ?_) (fun F hF => ?_)
    (fun F _ => symmDiff_symmDiff_cancel_right T F) (fun F _ => symmDiff_symmDiff_cancel_right T F)
  · rw [mem_filter] at hF ⊢
    obtain ⟨hF, ⟨a1, a2⟩, a3⟩ := hF
    refine ⟨mem_Tg.2 fun v => ?_, by rw [symmDiff_adj', t2]; simp [a3]⟩
    have hv := mem_Tg.1 hF v
    by_cases e1 : v = x
    · subst e1
      have := card_symmDiff_rem F T v u w huw t1 a1 a2
      rw [hv, if_pos (mem_insert_self _ _)] at this
      rw [if_neg hx]; omega
    by_cases e2 : v = u
    · subst e2
      rw [card_symmDiff_swap F T v x w t2 (Or.inl ⟨a1.symm, a3⟩), hv, if_pos (mem_insert_of_mem hu), if_pos hu]
    by_cases e3 : v = w
    · subst e3
      rw [card_symmDiff_swap F T v x u t3 (Or.inl ⟨a2.symm, fun h => a3 h.symm⟩), hv, if_pos (mem_insert_of_mem hw),
        if_pos hw]
    rw [card_symmDiff_same F T v (t4 v e1 e2 e3), hv]
    simp [e1]
  · rw [mem_filter] at hF ⊢
    obtain ⟨hF, a3⟩ := hF
    have nx := not_adj_of hF hx
    refine ⟨mem_Tg.2 fun v => ?_, ⟨by rw [symmDiff_adj', t1]; simp [nx], by rw [symmDiff_adj', t1]; simp [nx]⟩,
      by rw [symmDiff_adj', t2]; simp [a3]⟩
    have hv := mem_Tg.1 hF v
    by_cases e1 : v = x
    · subst e1
      rw [card_symmDiff_add F T v u w huw t1 (nx _) (nx _), hv, if_neg hx, if_pos (mem_insert_self _ _)]
    by_cases e2 : v = u
    · subst e2
      rw [card_symmDiff_swap F T v x w t2 (Or.inr ⟨a3, fun h => nx _ h.symm⟩), hv, if_pos (mem_insert_of_mem hu), if_pos hu]
    by_cases e3 : v = w
    · subst e3
      rw [card_symmDiff_swap F T v x u t3 (Or.inr ⟨a3.symm, fun h => nx _ h.symm⟩), hv, if_pos (mem_insert_of_mem hw),
        if_pos hw]
    rw [card_symmDiff_same F T v (t4 v e1 e2 e3), hv]
    simp [e1]

/-- The removal of a triangle. -/
lemma card_triangle {S : Finset (Fin N)} {x u w : Fin N} (hx : x ∉ S) (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w) :
    ((Tg (insert x S)).filter fun F => (F.Adj x u ∧ F.Adj x w) ∧ F.Adj u w).card = (Tg (S \ {u, w})).card := by
  have h1 : x ≠ u := fun h => hx (h ▸ hu)
  have h2 : x ≠ w := fun h => hx (h ▸ hw)
  obtain ⟨t1, t2, t3, t4⟩ := tri_adj h1 h2 huw
  set T := tri x u w
  have mS : ∀ v, v ∈ S \ {u, w} ↔ v ∈ S ∧ v ≠ u ∧ v ≠ w := fun v => by
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
  refine card_bij' (fun F _ => symmDiff F T) (fun F _ => symmDiff F T) (fun F hF => ?_) (fun F hF => ?_)
    (fun F _ => symmDiff_symmDiff_cancel_right T F) (fun F _ => symmDiff_symmDiff_cancel_right T F)
  · rw [mem_filter] at hF
    obtain ⟨hF, ⟨a1, a2⟩, a3⟩ := hF
    refine mem_Tg.2 fun v => ?_
    have hv := mem_Tg.1 hF v
    by_cases e1 : v = x
    · subst e1
      have := card_symmDiff_rem F T v u w huw t1 a1 a2
      rw [hv, if_pos (mem_insert_self _ _)] at this
      rw [if_neg (fun h => hx ((mS _).1 h).1)]; omega
    by_cases e2 : v = u
    · subst e2
      have := card_symmDiff_rem F T v x w h2 t2 a1.symm a3
      rw [hv, if_pos (mem_insert_of_mem hu)] at this
      rw [if_neg (fun h => ((mS _).1 h).2.1 rfl)]; omega
    by_cases e3 : v = w
    · subst e3
      have := card_symmDiff_rem F T v x u h1 t3 a2.symm a3.symm
      rw [hv, if_pos (mem_insert_of_mem hw)] at this
      rw [if_neg (fun h => ((mS _).1 h).2.2 rfl)]; omega
    rw [card_symmDiff_same F T v (t4 v e1 e2 e3), hv]
    simp [e1, e2, e3]
  · have nx := not_adj_of hF (v := x) (fun h => hx ((mS _).1 h).1)
    have nu := not_adj_of hF (v := u) (fun h => ((mS _).1 h).2.1 rfl)
    have nw := not_adj_of hF (v := w) (fun h => ((mS _).1 h).2.2 rfl)
    rw [mem_filter]
    refine ⟨mem_Tg.2 fun v => ?_, ⟨by rw [symmDiff_adj', t1]; simp [nx], by rw [symmDiff_adj', t1]; simp [nx]⟩,
      by rw [symmDiff_adj', t2]; simp [nu]⟩
    have hv := mem_Tg.1 hF v
    by_cases e1 : v = x
    · subst e1
      rw [card_symmDiff_add F T v u w huw t1 (nx _) (nx _), hv, if_neg (fun h => hx ((mS _).1 h).1),
        if_pos (mem_insert_self _ _)]
    by_cases e2 : v = u
    · subst e2
      rw [card_symmDiff_add F T v x w h2 t2 (nu _) (nu _), hv, if_neg (fun h => ((mS _).1 h).2.1 rfl),
        if_pos (mem_insert_of_mem hu)]
    by_cases e3 : v = w
    · subst e3
      rw [card_symmDiff_add F T v x u h1 t3 (nw _) (nw _), hv, if_neg (fun h => ((mS _).1 h).2.2 rfl),
        if_pos (mem_insert_of_mem hw)]
    rw [card_symmDiff_same F T v (t4 v e1 e2 e3), hv]
    simp [e1, e2, e3]

/-- The recurrence, for the ordered pairs of neighbours of `x`. -/
lemma card_Tg_insert {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S) :
    2 * (Tg (insert x S)).card = 2 * S.card * (Tg S).card + ∑ p ∈ S.offDiag, (Tg (S \ {p.1, p.2})).card := by
  -- the ordered pairs of neighbours
  have nb : ∀ F ∈ Tg (insert x S), (S.offDiag.filter fun p => F.Adj x p.1 ∧ F.Adj x p.2).card = 2 := by
    intro F hF
    have hc := mem_Tg.1 hF x
    rw [if_pos (mem_insert_self _ _)] at hc
    have e : (S.offDiag.filter fun p => F.Adj x p.1 ∧ F.Adj x p.2) = (univ.filter (F.Adj x)).offDiag := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_offDiag, mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, _, h⟩, h1, h2⟩; exact ⟨h1, h2, h⟩
      · rintro ⟨h1, h2, h⟩
        have inS : ∀ y, F.Adj x y → y ∈ S := by
          intro y hy
          by_contra hyS
          have : y ∉ insert x S := by
            rw [mem_insert, not_or]; exact ⟨hy.ne', hyS⟩
          exact not_adj_of hF this x hy.symm
        exact ⟨⟨inS a h1, inS b h2, h⟩, h1, h2⟩
    rw [e, offDiag_card, hc]
  have dart : ∀ F ∈ Tg S, (S.offDiag.filter fun p => F.Adj p.1 p.2).card = 2 * S.card := by
    intro F hF
    have e : (S.offDiag.filter fun p => F.Adj p.1 p.2) = (S.sigma fun a => univ.filter (F.Adj a)).map
        (Equiv.sigmaEquivProd _ _).toEmbedding := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_offDiag, mem_map_equiv, Equiv.sigmaEquivProd_symm_apply, mem_sigma, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _, _⟩, h⟩; exact ⟨h1, h⟩
      · rintro ⟨h1, h⟩
        refine ⟨⟨h1, ?_, h.ne⟩, h⟩
        by_contra hb
        exact not_adj_of hF hb a h.symm
    rw [e, card_map, card_sigma, sum_congr rfl fun a ha => by rw [mem_Tg.1 hF a, if_pos ha], sum_const, smul_eq_mul,
      mul_comm]
  have l : ∑ p ∈ S.offDiag, ((Tg (insert x S)).filter fun F => F.Adj x p.1 ∧ F.Adj x p.2).card =
      2 * (Tg (insert x S)).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    rw [sum_congr rfl nb, sum_const, smul_eq_mul, mul_comm]
  have r : ∑ p ∈ S.offDiag, ((Tg S).filter fun F => F.Adj p.1 p.2).card = 2 * S.card * (Tg S).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    rw [sum_congr rfl dart, sum_const, smul_eq_mul, mul_comm]
  rw [← l, ← r, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
  rw [← card_contract hx h1 h2 h3, ← card_triangle hx h1 h2 h3]
  have := card_filter_add_card_filter_not (s := (Tg (insert x S)).filter fun F => F.Adj x p.1 ∧ F.Adj x p.2)
    (fun F => F.Adj p.1 p.2)
  rw [filter_filter, filter_filter] at this
  rw [← this, add_comm]

/-- The number of 2-regular graphs on `n` vertices, by the recurrence. -/
def tc : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => (n + 2) * tc (n + 2) + (n + 2) * (n + 1) / 2 * tc n

lemma card_Tg (n : ℕ) : ∀ S : Finset (Fin N), S.card = n → (Tg S).card = tc n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
    · rw [card_empty] at hS
      subst hS
      have : Tg (∅ : Finset (Fin N)) = {⊥} := by
        ext F
        rw [mem_singleton]
        constructor
        · intro hF
          ext a b
          simp only [SimpleGraph.bot_adj, iff_false]
          exact not_adj_of hF (notMem_empty a) b
        · rintro rfl
          rw [mem_Tg]; intro v; simp
      rw [this, card_singleton, tc]
    · set S' := S.erase x with hS'
      have hx : x ∉ S' := notMem_erase x S
      have hins : insert x S' = S := insert_erase hxS
      have hc : S'.card + 1 = n := by rw [hS', card_erase_of_mem hxS, hS]; have := card_pos.2 ⟨x, hxS⟩; omega
      have key := card_Tg_insert hx
      rw [hins, ih S'.card (by omega) S' rfl] at key
      have hsum : ∑ p ∈ S'.offDiag, (Tg (S' \ {p.1, p.2})).card = (S'.card * S'.card - S'.card) * tc (S'.card - 2) := by
        rw [← offDiag_card, ← smul_eq_mul, ← sum_const]
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
        refine ih _ (by omega) _ ?_
        rw [card_sdiff_of_subset (by
          intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption), card_pair h3]
      rw [hsum] at key
      generalize S'.card = s at key hc
      subst hc
      match s with
      | 0 => simp at key; simp [tc, key]
      | 1 => simp [tc] at key; simp [tc, key]
      | s + 2 =>
        have e1 : (s + 2) * (s + 2) - (s + 2) = 2 * ((s + 2) * (s + 1) / 2) := by
          have h2 : 2 ∣ (s + 2) * (s + 1) := by
            rw [mul_comm]; exact (Nat.even_mul_succ_self (s + 1)).two_dvd
          rw [Nat.mul_div_cancel' h2]
          have : (s + 2) * (s + 2) = (s + 2) * (s + 1) + (s + 2) := by ring
          omega
        rw [e1, show s + 2 - 2 = s by omega] at key
        rw [show s + 2 + 1 = s + 3 by ring, tc]
        have : 2 * (Tg S).card = 2 * ((s + 2) * tc (s + 2) + (s + 2) * (s + 1) / 2 * tc s) := by
          rw [key]; ring
        omega

theorem numTwoFactors_eq_tc (N : ℕ) : numTwoFactors N = tc N := by
  rw [numTwoFactors_eq, ← card_Tg N (univ : Finset (Fin N)) (by rw [card_univ, Fintype.card_fin])]
  congr 1
  ext F
  rw [mem_regs, mem_Tg]
  simp

/-- `tc (n+1) = n tc n + n(n-1)/2 tc (n-2)`, in real form. -/
lemma tc_rec (n : ℕ) : (tc (n + 3) : ℝ) = (n + 2) * tc (n + 2) + (n + 2) * (n + 1) / 2 * tc n := by
  have h2 : 2 ∣ (n + 2) * (n + 1) := by
    rw [mul_comm]; exact (Nat.even_mul_succ_self (n + 1)).two_dvd
  rw [tc]
  push_cast [Nat.cast_div h2 (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
  ring

end

end TwoFactorizations.TFC
