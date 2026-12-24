module

public import GrayFine.Room.Positions
public import GrayFine.Room.Weighted
public import GrayFine.Contacts.Tail
public import GrayFine.Cycles.Asymp
public import RS.McDiarmid

/-!
# Random choices leave room

One element is chosen for every index `c`; it covers at most two vertices. If the vertices that can be covered from `c` are few, disjoint for
different `c`, and if every vertex outside a sparse set is avoided with probability at least `1/3`, then some choice covers a set
that has room. The proof uses bounded differences for one edge, and the local lemma for all edges.
-/

@[expose] public section

open Finset Filter
open RuskeySavage (V FinProd)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Rm

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ c, Fintype (Ω c)] [∀ c, DecidableEq (Ω c)]
  [∀ c, Nonempty (Ω c)]

/-- Independent uniform choices. -/
def uprod (Ω : ι → Type) [∀ c, Fintype (Ω c)] [∀ c, DecidableEq (Ω c)] [∀ c, Nonempty (Ω c)] : FinProd where
  ι := ι
  Ω := Ω
  p := fun c _ => (Fintype.card (Ω c) : ℝ)⁻¹
  p_nonneg := fun _ _ => by positivity
  p_sum := fun c => by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

variable (e : ∀ c, Ω c → Finset (V d))

/-- The vertices that can be covered from `c`. -/
def act (c : ι) : Finset (V d) := univ.biUnion (e c)

/-- The covered set. -/
def covered (ω : ∀ c, Ω c) : Finset (V d) := univ.biUnion fun c => e c (ω c)

/-- The hypotheses of the statement. -/
structure Sparse (Z : Finset (V d)) (D : ℕ) : Prop where
  dis : ∀ c c', c ≠ c' → Disjoint (act e c) (act e c')
  six : ∀ c, (act e c).card ≤ 6
  nbr : ∀ w, (nbrs Z w).card ≤ D
  third : ∀ v ∉ Z, ∀ c, 3 * (univ.filter fun a => v ∈ e c a).card ≤ 2 * Fintype.card (Ω c)

/-- Two vertices covered from the same index. -/
def rel (u w : V d) : Prop := ∃ c, u ∈ act e c ∧ w ∈ act e c

variable {e} {Z : Finset (V d)} {D : ℕ}

lemma Sparse.uniq (h : Sparse e Z D) {u : V d} {c c' : ι} (hc : u ∈ act e c) (hc' : u ∈ act e c') : c = c' := by
  by_contra hne
  exact disjoint_left.mp (h.dis c c' hne) hc hc'

lemma Sparse.rel_card (h : Sparse e Z D) (w : V d) : (univ.filter fun u => rel e u w).card ≤ 6 := by
  by_cases hw : ∃ c, w ∈ act e c
  · obtain ⟨c, hc⟩ := hw
    refine (card_le_card fun u hu => ?_).trans (h.six c)
    obtain ⟨c', h1, h2⟩ := (mem_filter.mp hu).2
    rwa [h.uniq hc h2]
  · rw [filter_eq_empty_iff.mpr fun u _ ⟨c, _, h2⟩ => hw ⟨c, h2⟩]
    simp

/-- The good triples for an edge. -/
def good (e : ∀ c, Ω c → Finset (V d)) (Z : Finset (V d)) (v : V d) (i : Fin d) : Finset (Tri d) :=
  univ.filter fun t => (t 0, t 1, t 2) ∈ triples i ∧ (∀ p, posn v i p t ∉ Z) ∧
    ∀ p q, p ≠ q → ¬ rel e (posn v i p t) (posn v i q t)

lemma good_card (h : Sparse e Z D) (v : V d) (i : Fin d) : d ^ 3 ≤ (good e Z v i).card + (222 + 6 * D) * d ^ 2 := by
  have hsub : (univ : Finset (Tri d)) ⊆ good e Z v i ∪ ((univ.filter fun t : Tri d => (t 0, t 1, t 2) ∉ triples i) ∪
      ((univ.biUnion fun p => univ.filter fun t => posn v i p t ∈ Z) ∪
        ((univ ×ˢ univ).filter fun x : Fin 6 × Fin 6 => x.1 ≠ x.2).biUnion fun x =>
          univ.filter fun t => rel e (posn v i x.1 t) (posn v i x.2 t))) := by
    intro t _
    by_cases h1 : (t 0, t 1, t 2) ∈ triples i
    · by_cases h2 : ∀ p, posn v i p t ∉ Z
      · by_cases h3 : ∀ p q, p ≠ q → ¬ rel e (posn v i p t) (posn v i q t)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1, h2, h3⟩)
        · push Not at h3
          obtain ⟨p, q, hpq, hr⟩ := h3
          exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
            ⟨(p, q), mem_filter.mpr ⟨mem_univ _, hpq⟩, mem_filter.mpr ⟨mem_univ _, hr⟩⟩)))
      · push Not at h2
        obtain ⟨p, hp⟩ := h2
        exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
          ⟨p, mem_univ _, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
  have h1 := card_le_card hsub
  have h2 : (univ : Finset (Tri d)).card = d ^ 3 := by rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h3 := count_degenerate i
  have h4 : (univ.biUnion fun p => univ.filter fun t => posn v i p t ∈ Z).card ≤ 6 * (D * d ^ 2) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun p _ => count_in v i p Z h.nbr).trans (le_of_eq ?_))
    simp
  have h5 : (((univ ×ˢ univ).filter fun x : Fin 6 × Fin 6 => x.1 ≠ x.2).biUnion fun x =>
          univ.filter fun t => rel e (posn v i x.1 t) (posn v i x.2 t)).card ≤ 36 * (6 * d ^ 2) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (6 * d ^ 2) fun x hx => ?_).trans ?_)
    · exact count_related v i (mem_filter.mp hx).2 (rel e) (fun _ _ ⟨c, h1, h2⟩ => ⟨c, h2, h1⟩) h.rel_card
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (le_of_eq ?_))
      simp
  rw [h2] at h1
  refine h1.trans ((card_union_le _ _).trans ?_)
  have h6 := card_union_le (univ.filter fun t : Tri d => (t 0, t 1, t 2) ∉ triples i)
      ((univ.biUnion fun p => univ.filter fun t => posn v i p t ∈ Z) ∪
        ((univ ×ˢ univ).filter fun x : Fin 6 × Fin 6 => x.1 ≠ x.2).biUnion fun x =>
          univ.filter fun t => rel e (posn v i x.1 t) (posn v i x.2 t))
  have h7 := card_union_le (univ.biUnion fun p => univ.filter fun t => posn v i p t ∈ Z)
      (((univ ×ˢ univ).filter fun x : Fin 6 × Fin 6 => x.1 ≠ x.2).biUnion fun x =>
          univ.filter fun t => rel e (posn v i x.1 t) (posn v i x.2 t))
  have h8 : (222 + 6 * D) * d ^ 2 = 6 * d ^ 2 + (6 * (D * d ^ 2) + 36 * (6 * d ^ 2)) := by ring
  rw [h8]
  omega

/-- The number of the good triples that avoid the covered set. -/
def free (e : ∀ c, Ω c → Finset (V d)) (Z : Finset (V d)) (v : V d) (i : Fin d) (ω : ∀ c, Ω c) : ℝ :=
  (((good e Z v i).filter fun t => ∀ c p, posn v i p t ∉ e c (ω c)).card : ℝ)

/-- The influence of the index `c`. -/
def infl (e : ∀ c, Ω c → Finset (V d)) (v : V d) (i : Fin d) (c : ι) : ℕ :=
  ∑ p : Fin 6, (univ.filter fun t => posn v i p t ∈ act e c).card

lemma infl_le (h : Sparse e Z D) (v : V d) (i : Fin d) (c : ι) : infl e v i c ≤ 36 * d ^ 2 := by
  refine (sum_le_card_nsmul _ _ (6 * d ^ 2) fun p _ => ?_).trans (le_of_eq ?_)
  · have h1 : (univ.filter fun t => posn v i p t ∈ act e c) ⊆ (act e c).biUnion fun u => univ.filter fun t => posn v i p t = u := by
      intro t ht
      exact mem_biUnion.mpr ⟨_, (mem_filter.mp ht).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun u _ => count_at v i p u).trans ?_))
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h.six c)
  · simp
    ring

lemma infl_sum (h : Sparse e Z D) (v : V d) (i : Fin d) : ∑ c, infl e v i c ≤ 6 * d ^ 3 := by
  unfold infl
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (d ^ 3) fun p _ => ?_).trans (le_of_eq (by simp))
  have h1 := card_biUnion (s := (univ : Finset ι)) (t := fun c => univ.filter fun t => posn v i p t ∈ act e c)
    fun c _ c' _ hne => disjoint_left.mpr fun t ht ht' => hne (h.uniq (mem_filter.mp ht).2 (mem_filter.mp ht').2)
  rw [← h1]
  refine (card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Bounded differences. -/
lemma free_diff (v : V d) (i : Fin d) : (uprod Ω).BoundedDiff (free e Z v i) fun c => (infl e v i c : ℝ) := by
  intro c ω η hωη
  have key : ∀ ω η : ∀ c, Ω c, (∀ c', c' ≠ c → ω c' = η c') → free e Z v i ω ≤ free e Z v i η + infl e v i c := by
    intro ω η h
    have hsub : ((good e Z v i).filter fun t => ∀ c p, posn v i p t ∉ e c (ω c)) ⊆
        ((good e Z v i).filter fun t => ∀ c p, posn v i p t ∉ e c (η c)) ∪
          univ.biUnion fun p => univ.filter fun t => posn v i p t ∈ act e c := by
      intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      by_cases h3 : ∃ p, posn v i p t ∈ act e c
      · obtain ⟨p, hp⟩ := h3
        exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_univ _, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)
      · refine mem_union_left _ (mem_filter.mpr ⟨h1, fun c' p hp => ?_⟩)
        by_cases hc : c' = c
        · subst hc
          exact h3 ⟨p, mem_biUnion.mpr ⟨_, mem_univ _, hp⟩⟩
        · exact h2 c' p (by rwa [h c' hc])
    have h4 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    unfold free infl
    exact_mod_cast h4
  have h1 := key ω η hωη
  have h2 := key η ω fun c' hc => (hωη c' hc).symm
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr h1, sub_le_iff_le_add'.mpr h2⟩

/-- The probability that a good triple avoids the covered set. -/
lemma good_prob (h : Sparse e Z D) (v : V d) (i : Fin d) {t : Tri d} (ht : t ∈ good e Z v i) :
    (1 / 3 : ℝ) ^ 6 ≤ (uprod Ω).prob fun ω : ∀ c, Ω c => ∀ c p, posn v i p t ∉ e c (ω c) := by
  obtain ⟨-, h1, h2⟩ := (mem_filter.mp ht).2
  let g : ∀ c, Ω c → ℝ := fun c a => if ∀ p, posn v i p t ∉ e c a then 1 else 0
  have h3 : (uprod Ω).prob (fun ω : ∀ c, Ω c => ∀ c p, posn v i p t ∉ e c (ω c)) =
      (uprod Ω).expect fun ω : ∀ c, Ω c => ∏ c, g c (ω c) := by
    unfold FinProd.prob FinProd.expect
    refine sum_congr rfl fun ω _ => ?_
    by_cases hω : ∀ c p, posn v i p t ∉ e c (ω c)
    · have : ∏ c, g c (ω c) = 1 := prod_eq_one fun c _ => ite_eq_left (hω c)
      rw [ite_eq_left hω]
      change _ = _ * ∏ c, g c (ω c)
      rw [this, mul_one]
    · rw [ite_eq_right hω]
      push Not at hω
      obtain ⟨c, p, hp⟩ := hω
      have : ∏ c, g c (ω c) = 0 := prod_eq_zero (mem_univ c) (ite_eq_right fun h => h p hp)
      change _ = _ * ∏ c, g c (ω c)
      rw [this, mul_zero]
  rw [h3, show (uprod Ω).expect (fun ω : ∀ c, Ω c => ∏ c, g c (ω c)) = ∏ c, ∑ a, (Fintype.card (Ω c) : ℝ)⁻¹ * g c a from
    Sat.expect_prod (uprod Ω) g]
  set I := univ.filter fun c => ∃ p, posn v i p t ∈ act e c
  have hI : I.card ≤ 6 := by
    have hex : ∀ c ∈ I, ∃ p, posn v i p t ∈ act e c := fun c hc => (mem_filter.mp hc).2
    choose! f hf using hex
    refine (card_le_card_of_injOn (t := (univ : Finset (Fin 6))) f (fun _ _ => mem_univ _) fun c hc c' hc' hff => ?_).trans (by simp)
    have h4 := hf c hc
    rw [hff] at h4
    exact h.uniq h4 (hf c' hc')
  have h4 : ∀ c, (if c ∈ I then (1 / 3 : ℝ) else 1) ≤ ∑ a, (Fintype.card (Ω c) : ℝ)⁻¹ * g c a := by
    intro c
    have hn : (0 : ℝ) < Fintype.card (Ω c) := by exact_mod_cast Fintype.card_pos
    rw [← mul_sum, sum_boole, inv_mul_eq_div, le_div_iff₀ hn]
    split
    · next hc =>
      obtain ⟨p, hp⟩ := (mem_filter.mp hc).2
      have h5 := h.third _ (h1 p) c
      have h6 : Fintype.card (Ω c) ≤ (univ.filter fun a => ∀ q, posn v i q t ∉ e c a).card + (univ.filter fun a => posn v i p t ∈ e c a).card := by
        rw [← card_univ]
        refine (card_le_card fun a _ => ?_).trans (card_union_le _ _)
        by_cases ha : posn v i p t ∈ e c a
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ha⟩)
        · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, fun q hq => ?_⟩)
          by_cases hqp : q = p
          · exact ha (hqp ▸ hq)
          · exact h2 q p hqp ⟨c, mem_biUnion.mpr ⟨a, mem_univ _, hq⟩, hp⟩
      have h7 : (Fintype.card (Ω c) : ℝ) ≤ 3 * (univ.filter fun a => ∀ q, posn v i q t ∉ e c a).card := by
        exact_mod_cast (by omega : Fintype.card (Ω c) ≤ 3 * (univ.filter fun a => ∀ q, posn v i q t ∉ e c a).card)
      linarith
    · next hc =>
      have h5 : (univ.filter fun a => ∀ q, posn v i q t ∉ e c a) = univ :=
        filter_true_of_mem fun a _ q hq => hc (mem_filter.mpr ⟨mem_univ _, q, mem_biUnion.mpr ⟨a, mem_univ _, hq⟩⟩)
      rw [h5, card_univ, one_mul]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun c _ => by split <;> norm_num) fun c _ => h4 c)
  rw [← prod_filter, prod_const]
  have h5 : (univ.filter fun c => c ∈ I).card ≤ 6 := by rw [filter_mem_eq_inter, univ_inter]; exact hI
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h5

lemma free_expect (h : Sparse e Z D) (v : V d) (i : Fin d) :
    ((good e Z v i).card : ℝ) * (1 / 3) ^ 6 ≤ (uprod Ω).expect (free e Z v i) := by
  have h1 : (uprod Ω).expect (free e Z v i) = ∑ t ∈ good e Z v i,
      (uprod Ω).prob fun ω : ∀ c, Ω c => ∀ c p, posn v i p t ∉ e c (ω c) := by
    unfold FinProd.expect FinProd.prob
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    unfold free
    rw [card_filter]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h1 h2 h2
    · exact mul_one _
    · exact absurd h1 h2
    · exact absurd h2 h1
    · exact mul_zero _
  rw [h1, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun t ht => good_prob h v i ht

/-- The indices on which the edge `(v, i)` depends. -/
def sup (e : ∀ c, Ω c → Finset (V d)) (x : V d × Fin d) : Finset ι := univ.filter fun c => ∃ p t, posn x.1 x.2 p t ∈ act e c

lemma free_dep (v : V d) (i : Fin d) : (uprod Ω).DependsOn (free e Z v i) ((sup e (v, i) : Finset ι) : Set ι) := by
  intro ω η h
  unfold free
  congr 2
  refine filter_congr fun t _ => forall_congr' fun (c : ι) => forall_congr' fun p => ?_
  by_cases hc : posn v i p t ∈ act e c
  · rw [h c (mem_filter.mpr ⟨mem_univ _, p, t, hc⟩)]
  · have h1 : ∀ a : Ω c, posn v i p t ∉ e c a := fun a ha => hc (mem_biUnion.mpr ⟨a, mem_univ _, ha⟩)
    exact iff_of_true (h1 _) (h1 _)

/-- Few edges depend on a common index. -/
lemma sup_card (h : Sparse e Z D) (x : V d × Fin d) :
    (univ.filter fun y : V d × Fin d => ¬ Disjoint (sup e x) (sup e y)).card ≤ 216 * d ^ 7 := by
  by_cases hι : IsEmpty ι
  · have : (univ.filter fun y : V d × Fin d => ¬ Disjoint (sup e x) (sup e y)) = ∅ :=
      filter_eq_empty_iff.mpr fun y _ h => h (by
        rw [eq_empty_of_isEmpty (sup e x)]
        exact disjoint_empty_left _)
    rw [this]
    simp
  -- a covered vertex, and the flips that lead to the second edge
  let U (q : Fin 6 × Tri d) : Finset (V d) := univ.filter fun u => rel e u (posn x.1 x.2 q.1 q.2)
  have hU (q) : (U q).card ≤ 6 := h.rel_card _
  let g (q : Fin 6 × Tri d) (u : V d) (z : (Fin 6 × Tri d) × Fin d) : V d × Fin d :=
    (if z.1.1.val < 3 then mvs (iset z.1.1) z.1.2 u else bitFlip z.2 (mvs (iset z.1.1) z.1.2 u), z.2)
  have hsub : (univ.filter fun y : V d × Fin d => ¬ Disjoint (sup e x) (sup e y)) ⊆
      univ.biUnion fun q => (U q).biUnion fun u => univ.image (g q u) := by
    intro y hy
    obtain ⟨c, hc, hc'⟩ := not_disjoint_iff.mp (mem_filter.mp hy).2
    obtain ⟨p, t, hp⟩ := (mem_filter.mp hc).2
    obtain ⟨p', t', hp'⟩ := (mem_filter.mp hc').2
    refine mem_biUnion.mpr ⟨(p, t), mem_univ _, mem_biUnion.mpr ⟨posn y.1 y.2 p' t', mem_filter.mpr ⟨mem_univ _, c, hp', hp⟩, ?_⟩⟩
    refine mem_image.mpr ⟨((p', t'), y.2), mem_univ _, ?_⟩
    simp only [g, posn, mvs_mvs, base]
    refine Prod.ext ?_ rfl
    simp only
    split
    · rfl
    · exact RuskeySavage.flip_flip _ _
  have hc1 : Fintype.card (Fin 6 × Tri d) = 6 * d ^ 3 := by simp
  refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (6 * (6 * d ^ 3 * d)) fun q _ => ?_).trans ?_))
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (6 * d ^ 3 * d) fun u _ => ?_).trans ?_)
    · refine card_image_le.trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_prod, hc1, Fintype.card_fin]
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hU q)
  · rw [card_univ, hc1, smul_eq_mul]
    exact le_of_eq (by ring)

/-- Enough free triples give room. -/
lemma room_of_free {ω : ∀ c, Ω c} (h : ∀ v i, alpha * d ^ 3 ≤ free e Z v i ω) : HasRoom (covered e ω) := by
  intro v i
  refine (h v i).trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun t => (t 0, t 1, t 2)) (fun t ht => ?_) fun t _ t' _ hh => ?_))
  · obtain ⟨h1, h2⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨(mem_filter.mp h1).2.1, disjoint_left.mpr fun u hu hu' => ?_⟩
    obtain ⟨p, rfl⟩ := six_sub v i t u hu
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp hu'
    exact h2 c p hc
  · have h1 := congrArg Prod.fst hh
    have h2 := congrArg (fun x => x.2.1) hh
    have h3 := congrArg (fun x => x.2.2) hh
    funext a
    fin_cases a
    · exact h1
    · exact h2
    · exact h3

/-- **Some choice leaves room.** -/
theorem exists_room : ∀ᶠ d : ℕ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Ω : ι → Type) [∀ c, Fintype (Ω c)]
    [∀ c, DecidableEq (Ω c)] [∀ c, Nonempty (Ω c)] (e : ∀ c, Ω c → Finset (V d)) (Z : Finset (V d)) (D : ℕ),
    Sparse e Z D → 100 * D ≤ d → ∃ ω : ∀ c, Ω c, HasRoom (covered e ω) := by
  filter_upwards [eventually_ge_atTop 10000, Cycles.ev_exp (a := 1) (c := alpha ^ 2 / 108) (-17) (by norm_num) (by unfold alpha; norm_num),
    Cycles.ev_const (a := -9) (b := 0) 432 (by norm_num)] with d hd e1 e2
  intro ι _ _ Ω _ _ _ e Z D h hD
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd4 : (10000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  rw [Real.rpow_one] at e1
  rw [Real.rpow_zero] at e2
  have hal : (0 : ℝ) < alpha := by unfold alpha; norm_num
  let A : V d × Fin d → (uprod Ω).Outcome → Prop := fun x ω => free e Z x.1 x.2 ω < alpha * d ^ 3
  set x : ℝ := (d : ℝ) ^ (-16 : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hx17 : (d : ℝ) ^ (-17 : ℝ) = x / d := by
    rw [hx, show (-17 : ℝ) = -16 - 1 by norm_num, Real.rpow_sub hdr, Real.rpow_one]
  have hprob : ∀ y, (uprod Ω).prob (A y) ≤ x / 2 := by
    rintro ⟨v, i⟩
    have h1 := free_expect h v i
    have h2 : (d : ℝ) ^ 3 / 2 ≤ (good e Z v i).card := by
      have h3 : (d : ℝ) ^ 3 ≤ (good e Z v i).card + (222 + 6 * D) * d ^ 2 := by exact_mod_cast good_card h v i
      have h4 : (222 + 6 * (D : ℝ)) * d ^ 2 ≤ d ^ 3 / 2 := by
        have h5 : 100 * (D : ℝ) ≤ d := by exact_mod_cast hD
        have h6 : 222 + 6 * (D : ℝ) ≤ d / 2 := by linarith
        calc (222 + 6 * (D : ℝ)) * d ^ 2 ≤ d / 2 * d ^ 2 := by gcongr
          _ = _ := by ring
      linarith
    have h3 : 2 * (alpha * d ^ 3) ≤ (uprod Ω).expect (free e Z v i) := by
      refine le_trans ?_ h1
      have h4 : (d : ℝ) ^ 3 / 2 * (1 / 3) ^ 6 ≤ (good e Z v i).card * (1 / 3) ^ 6 := by gcongr
      refine le_trans ?_ h4
      unfold alpha
      have : (0 : ℝ) < d ^ 3 := by positivity
      linarith
    have hpos : 0 < alpha * (d : ℝ) ^ 3 := by positivity
    by_cases hz : ∑ c, ((infl e v i c : ℝ)) ^ 2 = 0
    · -- no choice has an influence
      have hz' : ∀ c, infl e v i c = 0 := by
        intro c
        have := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).mp hz c (mem_univ c)
        exact_mod_cast pow_eq_zero_iff two_ne_zero |>.mp this
      have hfree : ∀ ω : ∀ c, Ω c, free e Z v i ω = (good e Z v i).card := by
        intro ω
        unfold free
        rw [filter_true_of_mem]
        intro t _ c p hp
        have h8 := (sum_eq_zero_iff.mp (hz' c)) p (mem_univ p)
        rw [card_eq_zero, filter_eq_empty_iff] at h8
        exact h8 (mem_univ t) (mem_biUnion.mpr ⟨_, mem_univ _, hp⟩)
      have h9 : (uprod Ω).prob (A (v, i)) = 0 := by
        unfold FinProd.prob
        refine sum_eq_zero fun ω _ => ite_eq_right fun hω => ?_
        have hω' : free e Z v i ω < alpha * d ^ 3 := hω
        have h11 : ((good e Z v i).card : ℝ) < alpha * d ^ 3 := lt_of_eq_of_lt (hfree ω).symm hω'
        have : alpha * (d : ℝ) ^ 3 ≤ d ^ 3 / 2 := by
          unfold alpha
          have : (0 : ℝ) < d ^ 3 := by positivity
          linarith
        linarith
      rw [h9]
      positivity
    have hsum0 : 0 < ∑ c, ((infl e v i c : ℝ)) ^ 2 := lt_of_le_of_ne (sum_nonneg fun c _ => sq_nonneg _) (Ne.symm hz)
    have h4 : (uprod Ω).prob (A (v, i)) ≤ (uprod Ω).prob
        (fun ω => alpha * d ^ 3 ≤ |free e Z v i ω - (uprod Ω).expect (free e Z v i)|) := by
      refine FinProd.prob_mono _ fun ω hω => ?_
      have hω' : free e Z v i ω < alpha * d ^ 3 := hω
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    refine h4.trans (((uprod Ω).concentration (free_diff v i) hpos).trans ?_)
    have h5 : ∑ c, ((infl e v i c : ℝ)) ^ 2 ≤ 216 * d ^ 5 := by
      have h6 : ∑ c, (infl e v i c : ℝ) ≤ 6 * d ^ 3 := by exact_mod_cast infl_sum h v i
      calc ∑ c, ((infl e v i c : ℝ)) ^ 2 ≤ ∑ c, 36 * d ^ 2 * (infl e v i c : ℝ) := by
            refine sum_le_sum fun c _ => ?_
            rw [pow_two]
            have : (infl e v i c : ℝ) ≤ 36 * d ^ 2 := by exact_mod_cast infl_le h v i c
            gcongr
        _ = 36 * d ^ 2 * ∑ c, (infl e v i c : ℝ) := by rw [mul_sum]
        _ ≤ 36 * d ^ 2 * (6 * d ^ 3) := by gcongr
        _ = _ := by ring
    have h6 : Real.exp (-2 * (alpha * d ^ 3) ^ 2 / ∑ c, ((infl e v i c : ℝ)) ^ 2) ≤ Real.exp (-(alpha ^ 2 / 108 * d)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ hsum0]
      have h8 : alpha ^ 2 / 108 * d * ∑ c, ((infl e v i c : ℝ)) ^ 2 ≤ alpha ^ 2 / 108 * d * (216 * d ^ 5) := by gcongr
      have h9 : alpha ^ 2 / 108 * d * (216 * d ^ 5) = 2 * (alpha * (d : ℝ) ^ 3) ^ 2 := by ring
      linarith
    have h7 : 2 * Real.exp (-2 * (alpha * d ^ 3) ^ 2 / ∑ c, ((infl e v i c : ℝ)) ^ 2) ≤ 2 * (d : ℝ) ^ (-17 : ℝ) := by
      have := h6.trans e1
      linarith
    refine h7.trans ?_
    rw [hx17, mul_div_assoc', div_le_div_iff₀ hdr (by norm_num)]
    nlinarith
  have hall := Contact.avoid_all (uprod Ω) A (fun y => (sup e y : Finset ι))
    (fun y => fun ω η hη => congrArg (fun r : ℝ => r < alpha * (d : ℝ) ^ 3) (free_dep (Z := Z) y.1 y.2 ω η hη)) hx0.le (216 * d ^ 7) ?_ ?_ (fun y => sup_card h y) hprob
  · have hpos := lt_of_lt_of_le (Real.exp_pos _) hall
    have hex : ∃ ω : (uprod Ω).Outcome, ∀ y, ¬ A y ω := by
      by_contra hno
      push Not at hno
      have : (uprod Ω).prob (fun ω => ∀ y, ¬ A y ω) = 0 := by
        unfold FinProd.prob
        refine sum_eq_zero fun ω _ => ite_eq_right fun h => ?_
        obtain ⟨y, hy⟩ := hno ω
        exact h y hy
      rw [this] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨ω, hω⟩ := hex
    exact ⟨ω, room_of_free fun v i => not_lt.mp (hω (v, i))⟩
  · push_cast
    have h1 : (d : ℝ) ^ 7 * x = (d : ℝ) ^ (-9 : ℝ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_add hdr]; norm_num
    rw [mul_assoc, h1]
    linarith
  · have h1 : x ≤ (d : ℝ) ^ (-9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    linarith [show (0 : ℝ) < (d : ℝ) ^ (-9 : ℝ) by positivity]

end GrayFine.Rm
