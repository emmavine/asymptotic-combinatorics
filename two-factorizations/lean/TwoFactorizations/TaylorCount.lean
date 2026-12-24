module

public import TwoFactorizations.TwoFactorCountRec

/-!
# The number of 2-factors which contain a given graph

For a graph `H` of maximal degree 2 with `2 p₁` vertices on isolated edges, `2 p₂` ends of longer paths and `v` vertices
in all, the number of 2-regular graphs on `S` which contain `H` is `(T₁^p₁ T₂^p₂ a) (|S| - v)`, where `a n = tc n`,
`T₁ g n = 2 g (n+1) + n g (n-1)` and `T₂ = T₁ + 1`.
-/

@[expose] public section

namespace TwoFactorizations.Taylor

open Finset
open TwoFactorizations.TFC
open OneFactorizations.Inclusion (symmDiff_adj' card_symmDiff_nbrs card_symmDiff_same)
open scoped Classical

noncomputable section

/-! ## The operators -/

/-- `T₁ g n = 2 g (n+1) + n g (n-1)`. -/
def T1 : Module.End ℝ (ℕ → ℝ) where
  toFun g n := 2 * g (n + 1) + n * g (n - 1)
  map_add' f g := by funext n; simp only [Pi.add_apply]; ring
  map_smul' c g := by funext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The number of completions with `n` free vertices, `p` isolated edges and `q` longer paths. -/
def val (p q n : ℕ) : ℝ := ((T1 ^ p * (T1 + 1) ^ q) fun n => (tc n : ℝ)) n

lemma val_zero (n : ℕ) : val 0 0 n = tc n := by simp [val]

lemma val_succ_left (p q n : ℕ) : val (p + 1) q n = 2 * val p q (n + 1) + n * val p q (n - 1) := by
  unfold val
  rw [pow_succ', mul_assoc]
  rfl

lemma val_succ_right (p q n : ℕ) : val p (q + 1) n = val (p + 1) q n + val p q n := by
  unfold val
  have : T1 ^ p * (T1 + 1) ^ (q + 1) = T1 ^ (p + 1) * (T1 + 1) ^ q + T1 ^ p * (T1 + 1) ^ q := by
    rw [pow_succ' (T1 + 1), pow_succ T1]
    noncomm_ring
  rw [this]
  rfl

/-! ## The two bijections, with prescribed edges -/

variable {N : ℕ}

/-- The degree. -/
def nb (H : SimpleGraph (Fin N)) (z : Fin N) : ℕ := (univ.filter (H.Adj z)).card

/-- The number of 2-regular graphs on `S` which contain `K`. -/
def cnt (S : Finset (Fin N)) (K : SimpleGraph (Fin N)) : ℕ := ((Tg S).filter fun F => K ≤ F).card

lemma le_symmDiff {K F T : SimpleGraph (Fin N)} (hK : ∀ a b, K.Adj a b → ¬T.Adj a b) (h : K ≤ F) :
    K ≤ symmDiff F T := fun a b hab => (symmDiff_adj' F T a b).2 (Or.inl ⟨h hab, hK a b hab⟩)

lemma card_contract {S : Finset (Fin N)} {x u w : Fin N} (hx : x ∉ S) (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w)
    {K : SimpleGraph (Fin N)} (hK : ∀ a b, K.Adj a b → ¬(tri x u w).Adj a b) :
    ((Tg (insert x S)).filter fun F => K ≤ F ∧ (F.Adj x u ∧ F.Adj x w) ∧ ¬F.Adj u w).card =
      ((Tg S).filter fun F => K ≤ F ∧ F.Adj u w).card := by
  have h1 : x ≠ u := fun h => hx (h ▸ hu)
  have h2 : x ≠ w := fun h => hx (h ▸ hw)
  obtain ⟨t1, t2, t3, t4⟩ := tri_adj h1 h2 huw
  set T := tri x u w
  refine card_bij' (fun F _ => symmDiff F T) (fun F _ => symmDiff F T) (fun F hF => ?_) (fun F hF => ?_)
    (fun F _ => symmDiff_symmDiff_cancel_right T F) (fun F _ => symmDiff_symmDiff_cancel_right T F)
  · rw [mem_filter] at hF ⊢
    obtain ⟨hF, hKF, ⟨a1, a2⟩, a3⟩ := hF
    refine ⟨mem_Tg.2 fun v => ?_, le_symmDiff hK hKF, by rw [symmDiff_adj', t2]; simp [a3]⟩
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
    obtain ⟨hF, hKF, a3⟩ := hF
    have nx := not_adj_of hF hx
    refine ⟨mem_Tg.2 fun v => ?_, le_symmDiff hK hKF,
      ⟨by rw [symmDiff_adj', t1]; simp [nx], by rw [symmDiff_adj', t1]; simp [nx]⟩,
      by rw [symmDiff_adj', t2]; simp [a3]⟩
    have hv := mem_Tg.1 hF v
    by_cases e1 : v = x
    · subst e1
      rw [card_symmDiff_add F T v u w huw t1 (nx _) (nx _), hv, if_neg hx, if_pos (mem_insert_self _ _)]
    by_cases e2 : v = u
    · subst e2
      rw [card_symmDiff_swap F T v x w t2 (Or.inr ⟨a3, fun h => nx _ h.symm⟩), hv, if_pos (mem_insert_of_mem hu),
        if_pos hu]
    by_cases e3 : v = w
    · subst e3
      rw [card_symmDiff_swap F T v x u t3 (Or.inr ⟨a3.symm, fun h => nx _ h.symm⟩), hv,
        if_pos (mem_insert_of_mem hw), if_pos hw]
    rw [card_symmDiff_same F T v (t4 v e1 e2 e3), hv]
    simp [e1]

lemma card_triangle {S : Finset (Fin N)} {x u w : Fin N} (hx : x ∉ S) (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w)
    {K : SimpleGraph (Fin N)} (hK : ∀ a b, K.Adj a b → ¬(tri x u w).Adj a b) :
    ((Tg (insert x S)).filter fun F => K ≤ F ∧ (F.Adj x u ∧ F.Adj x w) ∧ F.Adj u w).card =
      cnt (S \ {u, w}) K := by
  have h1 : x ≠ u := fun h => hx (h ▸ hu)
  have h2 : x ≠ w := fun h => hx (h ▸ hw)
  obtain ⟨t1, t2, t3, t4⟩ := tri_adj h1 h2 huw
  set T := tri x u w
  have mS : ∀ v, v ∈ S \ {u, w} ↔ v ∈ S ∧ v ≠ u ∧ v ≠ w := fun v => by
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
  refine card_bij' (fun F _ => symmDiff F T) (fun F _ => symmDiff F T) (fun F hF => ?_) (fun F hF => ?_)
    (fun F _ => symmDiff_symmDiff_cancel_right T F) (fun F _ => symmDiff_symmDiff_cancel_right T F)
  · rw [mem_filter] at hF
    obtain ⟨hF, hKF, ⟨a1, a2⟩, a3⟩ := hF
    refine mem_filter.2 ⟨mem_Tg.2 fun v => ?_, le_symmDiff hK hKF⟩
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
  · obtain ⟨hF, hKF⟩ := mem_filter.1 hF
    have nx := not_adj_of hF (v := x) (fun h => hx ((mS _).1 h).1)
    have nu := not_adj_of hF (v := u) (fun h => ((mS _).1 h).2.1 rfl)
    have nw := not_adj_of hF (v := w) (fun h => ((mS _).1 h).2.2 rfl)
    rw [mem_filter]
    refine ⟨mem_Tg.2 fun v => ?_, le_symmDiff hK hKF,
      ⟨by rw [symmDiff_adj', t1]; simp [nx], by rw [symmDiff_adj', t1]; simp [nx]⟩,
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

/-! ## The classes of vertices -/

/-- The vertices of the isolated edges. -/
def D1 (H : SimpleGraph (Fin N)) : Finset (Fin N) := univ.filter fun z => nb H z = 1 ∧ ∃ y, H.Adj z y ∧ nb H y = 1

/-- The ends of the longer paths. -/
def D1' (H : SimpleGraph (Fin N)) : Finset (Fin N) := univ.filter fun z => nb H z = 1 ∧ ∃ y, H.Adj z y ∧ nb H y = 2

/-- The vertices of degree 2. -/
def D2 (H : SimpleGraph (Fin N)) : Finset (Fin N) := univ.filter fun z => nb H z = 2

lemma mem_D1 {H : SimpleGraph (Fin N)} {z} : z ∈ D1 H ↔ nb H z = 1 ∧ ∃ y, H.Adj z y ∧ nb H y = 1 := by simp [D1]
lemma mem_D1' {H : SimpleGraph (Fin N)} {z} : z ∈ D1' H ↔ nb H z = 1 ∧ ∃ y, H.Adj z y ∧ nb H y = 2 := by simp [D1']
lemma mem_D2 {H : SimpleGraph (Fin N)} {z} : z ∈ D2 H ↔ nb H z = 2 := by simp [D2]

lemma cls_congr {H K : SimpleGraph (Fin N)} {z : Fin N} (h1 : ∀ y, H.Adj z y ↔ K.Adj z y)
    (h2 : ∀ y, H.Adj z y → nb H y = nb K y) :
    (z ∈ D1 H ↔ z ∈ D1 K) ∧ (z ∈ D1' H ↔ z ∈ D1' K) ∧ (z ∈ D2 H ↔ z ∈ D2 K) := by
  have h0 : nb H z = nb K z := by
    unfold nb
    exact congrArg card (filter_congr fun y _ => h1 y)
  rw [mem_D1, mem_D1, mem_D1', mem_D1', mem_D2, mem_D2, h0]
  refine ⟨and_congr_right fun _ => exists_congr fun y => ?_, and_congr_right fun _ => exists_congr fun y => ?_, Iff.rfl⟩
  all_goals
    rw [← h1]
    exact and_congr_right fun h => by rw [h2 y h]

lemma nb_eq_zero {H : SimpleGraph (Fin N)} {z : Fin N} : nb H z = 0 ↔ ∀ y, ¬H.Adj z y := by
  unfold nb
  rw [card_eq_zero, filter_eq_empty_iff]
  exact ⟨fun h y => h (mem_univ y), fun h y _ => h y⟩

lemma nb_pos {H : SimpleGraph (Fin N)} {z y : Fin N} (h : H.Adj z y) : 0 < nb H z :=
  card_pos.2 ⟨y, by simpa using h⟩

lemma nb_one {H : SimpleGraph (Fin N)} {z y : Fin N} (h : nb H z = 1) (hy : H.Adj z y) {y' : Fin N}
    (hy' : H.Adj z y') : y' = y :=
  card_le_one.1 h.le _ (by simpa using hy') _ (by simpa using hy)

lemma nb_two {H : SimpleGraph (Fin N)} {z : Fin N} (h : nb H z = 2) :
    ∃ u w, u ≠ w ∧ ∀ y, H.Adj z y ↔ y = u ∨ y = w := by
  obtain ⟨u, w, huw, e⟩ := card_eq_two.1 h
  refine ⟨u, w, huw, fun y => ?_⟩
  have : y ∈ univ.filter (H.Adj z) ↔ y ∈ ({u, w} : Finset (Fin N)) := by rw [e]
  simpa using this

lemma nb_two' {H : SimpleGraph (Fin N)} {z u w : Fin N} (h : nb H z ≤ 2) (huw : u ≠ w) (hu : H.Adj z u)
    (hw : H.Adj z w) (y : Fin N) : H.Adj z y ↔ y = u ∨ y = w := by
  have hs : ({u, w} : Finset (Fin N)) ⊆ univ.filter (H.Adj z) := by
    intro a ha
    rw [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> simpa
  have e := eq_of_subset_of_card_le hs (by rw [card_pair huw]; exact h)
  have : y ∈ ({u, w} : Finset (Fin N)) ↔ y ∈ univ.filter (H.Adj z) := by rw [e]
  simpa using this.symm

lemma cnt_zero {S : Finset (Fin N)} {K : SimpleGraph (Fin N)} {z : Fin N} (hz : z ∉ S) (h : nb K z ≠ 0) :
    cnt S K = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro F hF hKF
  exact h (nb_eq_zero.2 fun y hy => not_adj_of hF hz y (hKF hy))

/-- The statement for one graph. -/
def Good (S : Finset (Fin N)) (H : SimpleGraph (Fin N)) : Prop :=
  Even (D1 H).card ∧ Even (D1' H).card ∧ (D1 H).card + (D1' H).card + (D2 H).card ≤ S.card ∧
    (cnt S H : ℝ) = val ((D1 H).card / 2) ((D1' H).card / 2) (S.card - ((D1 H).card + (D1' H).card + (D2 H).card))

lemma classes_le {S : Finset (Fin N)} {H : SimpleGraph (Fin N)} (hS : ∀ z ∉ S, nb H z = 0) :
    (D1 H).card + (D1' H).card + (D2 H).card ≤ S.card := by
  have d1 : Disjoint (D1 H) (D1' H) := disjoint_left.2 fun z h1 h2 => by
    obtain ⟨a, y, hy, b⟩ := mem_D1.1 h1
    obtain ⟨_, y', hy', b'⟩ := mem_D1'.1 h2
    rw [nb_one a hy hy', b] at b'
    omega
  have d2 : Disjoint (D1 H ∪ D1' H) (D2 H) := disjoint_left.2 fun z h1 h2 => by
    have a := mem_D2.1 h2
    rcases mem_union.1 h1 with h | h
    · have := (mem_D1.1 h).1; omega
    · have := (mem_D1'.1 h).1; omega
  rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
  refine card_le_card fun z hz => ?_
  by_contra h
  have h0 := hS z h
  rcases mem_union.1 hz with hz | hz
  · rcases mem_union.1 hz with hz | hz
    · have := (mem_D1.1 hz).1; omega
    · have := (mem_D1'.1 hz).1; omega
  · have := mem_D2.1 hz; omega

end

end TwoFactorizations.Taylor
