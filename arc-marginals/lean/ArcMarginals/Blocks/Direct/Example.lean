module

public import ArcMarginals.Blocks.Direct.Main
public import ArcMarginals.Blocks.Examples

@[expose] public section

/-!
# Tests of the criterion for direct arcs

1. Imposable sets leave in every block with passages a transition which is not imposed.
2. Two copies of an admissible matrix exchanging two vertices joined by an arc: a system with direct arcs of
   positive weight, satisfying (NC0), at every large rank.
-/

namespace Blocks.Direct

open Finset Filter Topology Realization Blocks

/-! ## A free transition in each block -/

/-- If `F` is imposable, every block which is not alone has a passage vertex entering it which ends a chain. -/
lemma free_transition {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] {a B D : ℝ}
    {nn : ℕ → ℕ} {n : ℕ} {row col : V → S} {W : V → V → ℝ} (h : Analytic a B D nn n row col W)
    {F : Finset (V × V)} (hF : Imposable row col F) {s t : S} (hst : s ≠ t) :
    ∃ x, row x = s ∧ col x ≠ row x ∧ ∀ y, ¬ Arc F x y := by
  classical
  by_contra hcon
  push Not at hcon
  set X := univ.filter fun x => row x = s ∧ x ∉ F.image Prod.fst with hX
  set Y := univ.filter fun y => col y = s ∧ y ∉ F.image Prod.snd with hY
  have hXi : ∀ x ∈ X, col x = s := fun x hx => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    by_contra c
    obtain ⟨y, hy⟩ := hcon x h1 (h1 ▸ c)
    exact h2 (mem_dom.2 ⟨y, hy⟩)
  have sub : X ⊆ Y := fun x hx => by
    refine mem_filter.2 ⟨mem_univ _, hXi x hx, fun hc => ?_⟩
    obtain ⟨w, hw⟩ := mem_img.1 hc
    exact (hF.direct _ _ hw).2.1 (by rw [(mem_filter.1 hx).2.1, hXi x hx])
  have card : Y.card ≤ X.card := by
    have c1 : ((F.filter fun p => row p.1 = s).image Prod.fst).card = (F.filter fun p => row p.1 = s).card :=
      card_image_of_injOn fun p hp q hq e => Prod.ext e
        ((hF.matching p (mem_filter.1 hp).1 q (mem_filter.1 hq).1).1 e)
    have c2 : ((F.filter fun p => row p.1 = s).image Prod.snd).card = (F.filter fun p => row p.1 = s).card :=
      card_image_of_injOn fun p hp q hq e => Prod.ext
        ((hF.matching p (mem_filter.1 hp).1 q (mem_filter.1 hq).1).2 e) e
    have eX : X = (univ.filter fun x => row x = s) \ (F.filter fun p => row p.1 = s).image Prod.fst := by
      ext z
      simp only [hX, mem_filter, mem_univ, true_and, Finset.mem_sdiff, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun ⟨p, ⟨hp, _⟩, e⟩ => h2 ⟨p, hp, e⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun ⟨p, hp, e⟩ => h2 ⟨p, ⟨hp, e ▸ h1⟩, e⟩⟩
    have eY : Y = (univ.filter fun y => col y = s) \ (F.filter fun p => row p.1 = s).image Prod.snd := by
      ext z
      simp only [hY, mem_filter, mem_univ, true_and, Finset.mem_sdiff, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun ⟨p, ⟨hp, _⟩, e⟩ => h2 ⟨p, hp, e⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun ⟨p, hp, e⟩ => h2 ⟨p, ⟨hp, ?_⟩, e⟩⟩
        rw [(hF.direct p.1 p.2 hp).2.2, e, h1]
    have s1 : (F.filter fun p => row p.1 = s).image Prod.fst ⊆ univ.filter fun x => row x = s := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩
    have s2 : (F.filter fun p => row p.1 = s).image Prod.snd ⊆ univ.filter fun y => col y = s := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_univ _, (hF.direct p.1 p.2 h1).2.2 ▸ h2⟩
    have hc : (univ.filter fun x => row x = s).card = (univ.filter fun y => col y = s).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact block_card h s
    rw [eX, eY, card_sdiff_of_subset s1, card_sdiff_of_subset s2, c1, c2, hc]
  have XY : X = Y := eq_of_subset_of_card_le sub card
  have loop : ∀ u z, IsChain F u z → (col u = s ∨ row z = s) → col u = s ∧ row z = s := by
    intro u z hc hs
    have key : ∀ x ∈ X, u = x ∨ z = x → col u = s ∧ row z = s := by
      intro x hx huz
      have h1 := (mem_filter.1 hx).2
      have hnd : ∀ w, ¬ Arc F x w := fun w hw => h1.2 (mem_dom.2 ⟨w, hw⟩)
      have hni : ∀ w, ¬ Arc F w x := fun w hw =>
        (mem_filter.1 (XY ▸ hx)).2.2 (mem_img.2 ⟨w, hw⟩)
      have e : u = z := by
        rcases huz with rfl | rfl
        · rcases Relation.ReflTransGen.cases_head hc.path with e | ⟨w, hw, -⟩
          exacts [e, absurd hw (hnd w)]
        · rcases Relation.ReflTransGen.cases_tail hc.path with e | ⟨w, -, hw⟩
          exacts [e.symm, absurd hw (hni w)]
      have ex : u = x := by
        rcases huz with h | h
        exacts [h, e.trans h]
      rw [← e, ex]
      exact ⟨hXi x hx, h1.1⟩
    rcases hs with c | c
    · exact key u (XY ▸ mem_filter.2 ⟨mem_univ _, c, fun hi => by
        obtain ⟨w, hw⟩ := mem_img.1 hi
        exact hc.start w hw⟩) (Or.inl rfl)
    · exact key z (mem_filter.2 ⟨mem_univ _, c, fun hi => by
        obtain ⟨w, hw⟩ := mem_dom.1 hi
        exact hc.stop w hw⟩) (Or.inr rfl)
  obtain ⟨w⟩ := hF.connected s t
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart {s} rfl (Ne.symm hst)
  rw [Set.mem_singleton_iff] at hd1 hd2
  have hadj := d.adj
  rw [hd1] at hadj
  rcases hadj.2 with ⟨u, z, hc, h1, h2⟩ | ⟨u, z, hc, h1, h2⟩
  · exact hd2 (h2.symm.trans (loop u z hc (Or.inl h1)).2)
  · exact hd2 (h1.symm.trans (loop u z hc (Or.inr h2)).1)

/-! ## Two copies exchanging two vertices -/

section Glued

variable {V0 : Type} [Fintype V0] [DecidableEq V0] (v0 v1 : V0) (W0 : V0 → V0 → ℝ)

/-- The block in which a vertex of the two copies is a row: exchanged at `v0` and `v1`. -/
def row2 (x : V0 × Bool) : Bool := if x.1 = v0 ∨ x.1 = v1 then !x.2 else x.2

def W2 (x y : V0 × Bool) : ℝ := if row2 v0 v1 x = y.2 then W0 x.1 y.1 else 0

def emb2 (s : Bool) : V0 ↪ V0 × Bool :=
  ⟨fun v => (v, if v = v0 ∨ v = v1 then !s else s), fun _ _ h => congrArg Prod.fst h⟩

lemma row2_iff (s : Bool) (x : V0 × Bool) : row2 v0 v1 x = s ↔ emb2 v0 v1 s x.1 = x := by
  obtain ⟨v, b⟩ := x
  unfold row2 emb2
  by_cases h : v = v0 ∨ v = v1 <;> cases b <;> cases s <;> simp [h] <;> tauto

lemma row2_emb (s : Bool) (v : V0) : row2 v0 v1 (emb2 v0 v1 s v) = s := (row2_iff v0 v1 s _).2 rfl

lemma W2_emb (s : Bool) (v w : V0) : W2 v0 v1 W0 (emb2 v0 v1 s v) (colEmb s w) = W0 v w := by
  unfold W2
  rw [if_pos (by rw [row2_emb]; rfl)]
  rfl

lemma row2_passage (x : V0 × Bool) : x.2 ≠ row2 v0 v1 x ↔ x.1 = v0 ∨ x.1 = v1 := by
  unfold row2
  split_ifs with h
  · simp [h]
  · simp [h]

lemma analytic2 {a B D : ℝ} {nn : ℕ → ℕ} {n : ℕ} {cls : V0 → ZMod 1} (h : Admissible a B D nn n W0 1 cls) :
    Analytic a B D nn n (row2 v0 v1) Prod.snd (W2 v0 v1 W0) := by
  have hu : ∀ i : ZMod 1, classOf cls i = univ := fun i => by
    ext x
    simp [classOf, Subsingleton.elim (cls x) i]
  have hsupp : ∀ x y, W2 v0 v1 W0 x y ≠ 0 → row2 v0 v1 x = y.2 ∧ W0 x.1 y.1 ≠ 0 := by
    intro x y hxy
    unfold W2 at hxy
    split_ifs at hxy with hc
    · exact ⟨hc, hxy⟩
    · exact absurd rfl hxy
  have frow : ∀ s, (univ.filter fun x => row2 v0 v1 x = s) = univ.map (emb2 v0 v1 s) := by
    intro s
    ext x
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
    constructor
    · exact fun h => ⟨x.1, (row2_iff v0 v1 s x).1 h⟩
    · rintro ⟨v, rfl⟩
      exact row2_emb v0 v1 s v
  have fcol : ∀ s : Bool, (univ.filter fun y : V0 × Bool => y.2 = s) = univ.map (colEmb s) := by
    intro s
    ext y
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
    constructor
    · exact fun h => ⟨y.1, Prod.ext rfl h.symm⟩
    · rintro ⟨v, rfl⟩
      rfl
  refine
    { nonneg := fun x y => by
        unfold W2
        split_ifs
        exacts [h.bisto.nonneg _ _, le_rfl]
      row_sum := fun x => ?_
      col_sum := fun y => ?_
      support := fun x y hxy => (hsupp x y hxy).1
      size := fun s => by
        rw [frow, card_map, card_univ]
        exact h.size
      gap := fun s f g => ?_
      floor := fun x y hxy => by
        obtain ⟨hc, h0⟩ := hsupp x y hxy
        unfold W2
        rw [if_pos hc]
        exact h.floor _ _ h0
      localNorm := fun s E hE P Q hPs hQs hP hQ f g => ?_ }
  · rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun w _ => ?_).trans (h.bisto.row x.1)
    cases hx : row2 v0 v1 x <;> simp [W2, hx]
  · rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun v _ => ?_).trans (h.bisto.col y.1)
    obtain ⟨w, c⟩ := y
    by_cases hv : v = v0 ∨ v = v1 <;> cases c <;> simp [W2, row2, hv]
  · obtain ⟨m, hm⟩ := h.gap 0 (fun v => f (emb2 v0 v1 s v)) (fun w => g (colEmb s w))
    refine ⟨m, ?_⟩
    rw [hu, hu] at hm
    rw [frow, fcol]
    simp only [sum_map, W2_emb]
    exact hm
  · have hPe : ∀ x ∈ P, emb2 v0 v1 s x.1 = x := fun x hx => (row2_iff v0 v1 s x).1 (hPs x hx)
    have hQe : ∀ y ∈ Q, colEmb s y.1 = y := fun y hy => Prod.ext rfl (hQs y hy).symm
    have injP : Set.InjOn Prod.fst (P : Set (V0 × Bool)) := fun x hx y hy e => by
      rw [← hPe x hx, ← hPe y hy, e]
    have injQ : Set.InjOn Prod.fst (Q : Set (V0 × Bool)) := fun x hx y hy e => by
      rw [← hQe x hx, ← hQe y hy, e]
    have key := h.localNorm E hE (P.image Prod.fst) (Q.image Prod.fst)
      (by rwa [card_image_of_injOn injP]) (by rwa [card_image_of_injOn injQ])
      (fun v => f (emb2 v0 v1 s v)) (fun w => g (colEmb s w))
    simp only [sum_image injP, sum_image injQ] at key
    have e1 : ∑ x ∈ P, f (emb2 v0 v1 s x.1) ^ 2 = ∑ x ∈ P, f x ^ 2 :=
      sum_congr rfl fun x hx => by rw [hPe x hx]
    have e2 : ∑ y ∈ Q, g (colEmb s y.1) ^ 2 = ∑ y ∈ Q, g y ^ 2 :=
      sum_congr rfl fun y hy => by rw [hQe y hy]
    have e3 : ∑ x ∈ P, ∑ y ∈ Q, W0 x.1 y.1 * f (emb2 v0 v1 s x.1) * g (colEmb s y.1)
        = ∑ x ∈ P, ∑ y ∈ Q, W2 v0 v1 W0 x y * f x * g y :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
        rw [← W2_emb v0 v1 W0 s x.1 y.1, hPe x hx, hQe y hy]
    rwa [e1, e2, e3] at key

end Glued

/-! ## Non-vacuity -/

set_option maxHeartbeats 2000000 in
/-- The hypotheses of the criterion and the condition on direct arcs hold, at every large rank, for a system which has a direct arc of
positive weight; hence its matrix is realizable. -/
theorem nonvacuous_direct : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (row col : V → Bool) (W : V → V → ℝ),
      System (1 / 4) (1 / 8) 4 2 (Applications.Products.prodNN 3) n row col W ∧
      (∃ x y, col x ≠ row x ∧ row y ≠ col y ∧ W x y ≠ 0) ∧ DirectCondition row col W ∧ Realizable W := by
  obtain ⟨n₁, _, _, h⟩ := direct_theorem (1 / 4) (1 / 8) 4 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Applications.Products.prodNN 3)
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 exists_one_class
  refine ⟨max (max n₁ n₂) (max 256 (Applications.Products.prodNN 3 0)), fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := by omega
  have hn256 : 256 ≤ n := by omega
  have hnn : Applications.Products.prodNN 3 0 ≤ n := by omega
  obtain ⟨W0, hW0⟩ := h2 n (by omega)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have big : (256 : ℝ) ≤ n := by exact_mod_cast hn256
  have p4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have e : (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num,
        show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    exact le_of_eq_of_le e (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 256) big
      (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have p2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have e : (2 : ℝ) = (256 : ℝ) ^ (1 / 8 : ℝ) := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
        show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    exact le_of_eq_of_le e (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 256) big
      (by norm_num : (0 : ℝ) ≤ 1 / 8))
  set v0 : Fin n → Fin 3 := fun _ => 0 with hv0
  obtain ⟨v1, -, hv1⟩ : ∃ v1 ∈ univ, W0 v0 v1 ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero (by rw [hW0.bisto.row]; exact one_ne_zero)
  have h01 : v0 ≠ v1 := fun e => hv1 (e ▸ hW0.diag v0)
  set row := row2 v0 v1 with hrow
  set W := W2 v0 v1 W0 with hW
  have han := analytic2 v0 v1 W0 hW0
  have pass : ∀ x : (Fin n → Fin 3) × Bool, x.2 ≠ row x ↔ x.1 = v0 ∨ x.1 = v1 := row2_passage v0 v1
  have hsys : System (1 / 4) (1 / 8) 4 2 (Applications.Products.prodNN 3) n row Prod.snd W := by
    refine { toAnalytic := han, diag := fun x => ?_, nonempty := fun s => ?_, passages := fun s => ?_ }
    · show W2 v0 v1 W0 x x = 0
      unfold W2
      split_ifs
      exacts [hW0.diag _, rfl]
    · exact ⟨emb2 v0 v1 s v0, row2_emb v0 v1 s v0⟩
    · refine le_trans ?_ p2
      have sub : (univ.filter fun x => row x = s ∧ x.2 ≠ row x) ⊆ {emb2 v0 v1 s v0, emb2 v0 v1 s v1} := by
        intro x hx
        obtain ⟨-, h1, h3⟩ := mem_filter.1 hx
        have e := (row2_iff v0 v1 s x).1 h1
        rw [mem_insert, mem_singleton]
        rcases (pass x).1 h3 with c | c
        · exact Or.inl (by rw [c] at e; exact e.symm)
        · exact Or.inr (by rw [c] at e; exact e.symm)
      exact_mod_cast (card_le_card sub).trans card_le_two
  -- the four direct arcs of positive weight
  set p : Bool → Fin n → Fin 3 := fun i => bif i then v1 else v0 with hp
  set q : Bool → Fin n → Fin 3 := fun i => bif i then v0 else v1 with hq
  set e : Bool × Bool → ((Fin n → Fin 3) × Bool) × ((Fin n → Fin 3) × Bool) :=
    fun k => ((p k.2, !k.1), (q k.2, k.1)) with he
  have hpq : ∀ i, p i ≠ q i := by
    intro i; cases i
    exacts [h01, h01.symm]
  have pP : ∀ i, p i = v0 ∨ p i = v1 := by
    intro i; cases i
    exacts [Or.inl rfl, Or.inr rfl]
  have qP : ∀ i, q i = v0 ∨ q i = v1 := by
    intro i; cases i
    exacts [Or.inr rfl, Or.inl rfl]
  have einj : Function.Injective e := by
    rintro ⟨s, i⟩ ⟨s', i'⟩ h'
    simp only [he, Prod.mk.injEq] at h'
    obtain ⟨⟨h1, -⟩, -, h4⟩ := h'
    subst h4
    refine Prod.ext rfl ?_
    cases i <;> cases i'
    exacts [rfl, absurd h1 h01, absurd h1 h01.symm, rfl]
  have eW : ∀ k, W (e k).1 (e k).2 = W0 (p k.2) (q k.2) := by
    intro k
    have : row (e k).1 = (e k).2.2 := by
      show row2 v0 v1 (p k.2, !k.1) = k.1
      unfold row2
      rw [if_pos (pP k.2)]
      exact Bool.not_not _
    exact if_pos this
  set w : Bool × Bool → ℝ := fun k => W (e k).1 (e k).2 with hw
  have wsum : ∑ k, w k ≤ 1 := by
    have h1 : ∀ k, w k ≤ 1 / 4 := by
      intro k
      refine (entry_le han hnn _ _).trans ?_
      rw [Real.rpow_neg n0.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) p4
    refine (sum_le_sum fun k _ => h1 k).trans_eq ?_
    simp
  set G : Option (Bool × Bool) → Finset (((Fin n → Fin 3) × Bool) × ((Fin n → Fin 3) × Bool)) :=
    fun o => o.elim ∅ fun k => {e k} with hG
  set μ : Option (Bool × Bool) → ℝ := fun o => o.elim (1 - ∑ k, w k) w with hμ
  have μ0 : ∀ o, 0 ≤ μ o := by
    rintro (_ | k)
    · exact sub_nonneg.2 wsum
    · exact han.nonneg _ _
  -- both `∅` and a single direct arc are imposable
  have trivialChain : ∀ (F : Finset (((Fin n → Fin 3) × Bool) × ((Fin n → Fin 3) × Bool))) u,
      (∀ z, ¬ Arc F z u) → (∀ z, ¬ Arc F u z) → u.1 = v0 ∨ u.1 = v1 →
      (contractedGraph row Prod.snd F).Preconnected := by
    intro F u h1 h3 hu
    have ne : u.2 ≠ row u := (pass u).2 hu
    have adj : (contractedGraph row Prod.snd F).Adj u.2 (row u) :=
      ⟨ne, Or.inl ⟨u, u, ⟨h1, h3, Relation.ReflTransGen.refl⟩, rfl, rfl⟩⟩
    have all : ∀ b : Bool, b = u.2 ∨ b = row u := fun b => by
      revert ne
      generalize row u = c
      cases b <;> cases c <;> cases u.2 <;> simp
    intro s t
    rcases all s with rfl | rfl <;> rcases all t with rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, adj.reachable, adj.reachable.symm, SimpleGraph.Reachable.refl _]
  have imp : ∀ o, Imposable row Prod.snd (G o) := by
    rintro (_ | k)
    · have no : ∀ x y, ¬ Arc (G none) x y := fun x y h' => by simp [Arc, hG] at h'
      refine
        { direct := fun x y h' => absurd h' (no x y)
          matching := fun x hx => by simp [hG] at hx
          acyclic := fun x hx => ?_
          connected := trivialChain _ (v0, false) (fun z => no _ _) (fun z => no _ _) (Or.inl rfl) }
      obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hx
      exact no _ _ hc
    · have arc : ∀ x y, Arc (G (some k)) x y ↔ x = (e k).1 ∧ y = (e k).2 := fun x y => by
        simp [Arc, hG, Prod.ext_iff]
      have pas1 : (e k).1.2 ≠ row (e k).1 := (pass _).2 (pP k.2)
      have pas2 : row (e k).2 ≠ (e k).2.2 := Ne.symm ((pass _).2 (qP k.2))
      have rc : row (e k).1 = (e k).2.2 := by
        show row2 v0 v1 (p k.2, !k.1) = k.1
        unfold row2
        rw [if_pos (pP k.2)]
        exact Bool.not_not _
      have ne12 : (e k).1 ≠ (e k).2 := fun c => hpq k.2 (congrArg Prod.fst c)
      refine
        { direct := fun x y h' => ?_
          matching := fun x hx y hy => ?_
          acyclic := fun x hx => ?_
          connected := trivialChain _ (p k.2, k.1) (fun z h' => ?_) (fun z h' => ?_) (pP k.2) }
      · obtain ⟨rfl, rfl⟩ := (arc x y).1 h'
        exact ⟨pas1, pas2, rc⟩
      · simp only [hG, Option.elim, mem_singleton] at hx hy
        subst hx hy
        simp
      · obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hx
        obtain ⟨d, -, hd⟩ := Relation.TransGen.tail'_iff.1 hx
        exact ne12 (((arc _ _).1 hc).1.symm.trans ((arc _ _).1 hd).2)
      · have c := congrArg Prod.fst ((arc _ _).1 h').2
        exact hpq k.2 c
      · have c := congrArg Prod.snd ((arc _ _).1 h').1
        have c' : k.1 = !k.1 := c
        cases hk : k.1 <;> rw [hk] at c' <;> exact Bool.noConfusion c'
  have cond : DirectCondition row Prod.snd W := by
    refine ⟨push G μ, push_nonneg G μ0, ?_, fun F hF => ?_, fun x y hx hy => ?_⟩
    · rw [sum_push, Fintype.sum_option]
      simp only [hμ, Option.elim]
      ring
    · obtain ⟨o, rfl, -⟩ := push_ne_zero hF
      exact imp o
    have e0 : ∑ F ∈ univ.filter (fun F => (x, y) ∈ F), push G μ F = prob (push G μ) (fun F => (x, y) ∈ F) := by
      rw [sum_filter, sum_ite_eq_prob]
    rw [e0, prob_push, ← sum_ite_eq_prob, Fintype.sum_option]
    have hnone : (x, y) ∉ G none := by simp [hG]
    rw [if_neg hnone, zero_add]
    have hsome : ∀ k, ((x, y) ∈ G (some k)) ↔ (x, y) = e k := fun k => by simp [hG]
    simp only [hsome, hμ, Option.elim]
    by_cases hex : ∃ k, (x, y) = e k
    · obtain ⟨k, hk⟩ := hex
      rw [sum_eq_single k]
      · rw [if_pos hk, hw]
        simp only [← hk]
      · exact fun k' _ hk' => if_neg fun c => hk' (einj (c.symm.trans hk))
      · simp
    · rw [sum_eq_zero fun k _ => if_neg fun c => hex ⟨k, c⟩]
      symm
      show W2 v0 v1 W0 x y = 0
      unfold W2
      split_ifs with hc
      swap
      · rfl
      have hx1 := (pass x).1 hx
      have hy1 := (pass y).1 (Ne.symm hy)
      have hx2 : x.2 = !y.2 := by
        have h' : row2 v0 v1 x = !x.2 := if_pos hx1
        rw [h'] at hc
        rw [← hc, Bool.not_not]
      by_cases hxy : x.1 = y.1
      · rw [hxy]; exact hW0.diag _
      refine absurd ?_ hex
      have mk : ∀ i, x.1 = p i → y.1 = q i → ∃ k, (x, y) = e k := fun i c1 c2 =>
        ⟨(y.2, i), Prod.ext (Prod.ext c1 hx2) (Prod.ext c2 rfl)⟩
      rcases hx1 with c1 | c1 <;> rcases hy1 with c2 | c2
      · exact absurd (c1.trans c2.symm) hxy
      · exact mk false c1 c2
      · exact mk true c1 c2
      · exact absurd (c1.trans c2.symm) hxy
  have direct : ∃ x y : (Fin n → Fin 3) × Bool, x.2 ≠ row x ∧ row y ≠ y.2 ∧ W x y ≠ 0 := by
    refine ⟨(e (false, false)).1, (e (false, false)).2, (pass _).2 (pP false), Ne.symm ((pass _).2 (qP false)), ?_⟩
    rw [eW]
    exact hv1
  exact ⟨_, inferInstance, inferInstance, row, Prod.snd, W, hsys, direct, cond,
    ((h n hn1 _ Bool row Prod.snd W hsys).1).2 cond⟩

end Blocks.Direct
