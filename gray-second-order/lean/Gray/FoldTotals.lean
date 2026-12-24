module

public import Gray.FoldVertical

/-!
# Counting the edges of all directions in a family of joined cycles
-/

@[expose] public section

namespace GrayFold.Vertical

open CycleLists Splicing LadderCycle ProductBound SimpleGraph Finset

variable {V Y I : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq Y]

abbrev Index (Y : Type*) := Y × Fin 4

structure Layout (X : SimpleGraph V) (G : SimpleGraph Y) (t : List V) (y : Y) where
  C : List (V × Index Y)
  α : Index Y
  β : Index Y
  lp : List (Index Y × Index Y)
  different : α ≠ β
  left : α.1 = y
  right : β.1 = y
  base : IsCycOn (X □ (G □ cycleGraph 4)) {p | p.2.1 = y} C
  copies : Twice t C
  rung : ∀ u, s((u,α),(u,β)) ∈ cE C
  nonempty : lp ≠ []
  simple : (flat lp).Nodup
  path : (flat lp).IsChain (G □ cycleGraph 4).Adj
  first : (G □ cycleGraph 4).Adj α (lp.head nonempty).1
  last : (G □ cycleGraph 4).Adj (lp.getLast nonempty).2 β
  layers : ∀ i, i ∈ flat lp ↔ i.1 ≠ y

theorem chooseLayout (X : SimpleGraph V) (Ygr : SimpleGraph Y)
    (tX : List V) (htX : tX ≠ []) (htXnd : tX.Nodup) (htXch : tX.IsChain X.Adj)
    (htXcov : ∀ x, x ∈ tX)
    (y0 : Y) (ty : List Y) (hty : ty ≠ []) (hYnd : (y0 :: ty).Nodup)
    (hYch : (y0 :: ty).IsChain Ygr.Adj) (hYcov : ∀ y, y ∈ y0 :: ty) :
    ∃ L : Layout X Ygr tX y0, (flat L.lp).length = 4 * ty.length := by
  classical
  set Λ := Ygr □ cycleGraph 4 with hΛ

  have hΛ01 : Λ.Adj (y0, 0) (y0, 1) := by simp [hΛ, boxProd_adj, C4_01]
  have hΛ12 : Λ.Adj (y0, 1) (y0, 2) := by simp [hΛ, boxProd_adj, C4_12]
  have hΛ23 : Λ.Adj (y0, 2) (y0, 3) := by simp [hΛ, boxProd_adj, C4_23]
  have hΛ30 : Λ.Adj (y0, 3) (y0, 0) := by simp [hΛ, boxProd_adj, C4_30]
  obtain ⟨C0, hC0, hrung0, -, ht⟩ := ladderTwice X Λ hΛ01 hΛ12 hΛ23 hΛ30 (by simp) (by simp)
    tX htX htXnd htXch
  set I0 : Set (Y × Fin 4) := {i | i.1 = y0} with hI0
  have hC0' : IsCycOn (X □ Λ) {p | p.2 ∈ I0} C0 := by
    convert hC0 using 1
    ext ⟨x, y, k⟩
    simp only [hI0, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro rfl
      refine ⟨htXcov x, ?_⟩
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp
    · rintro ⟨-, h | h | h | h⟩ <;> exact h.1

  rw [List.nodup_cons] at hYnd
  rw [List.isChain_cons] at hYch
  obtain ⟨y1, ty', rfl⟩ := List.exists_cons_of_ne_nil hty
  have hy01 : Ygr.Adj y0 y1 := hYch.1 y1 (by simp)
  obtain ⟨C1, hC1, hrung1, -⟩ := ladder Ygr (cycleGraph 4) C4_01 C4_12 C4_23 C4_30
    (by decide) (by decide) (y1 :: ty') (by simp) hYnd.2 hYch.2
  obtain ⟨m, r, hm, -, hform⟩ := exists_rotation hC1 (hrung1 y1 (by simp))

  have hmnd : m.Nodup := hm.nodup
  have hmch : m.IsChain Λ.Adj := hm.chain.left_of_append
  have hmmem : ∀ i : Y × Fin 4, i ∈ m ↔ i.1 ∈ y1 :: ty' := by
    rintro ⟨y, k⟩
    rw [hm.mem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, fin4_cases k⟩
  have hmlen : m.length = 4 * (y1 :: ty').length := by
    rw [← List.toFinset_card_of_nodup hmnd]
    have : m.toFinset = (y1 :: ty').toFinset ×ˢ (Finset.univ : Finset (Fin 4)) := by
      ext ⟨y, k⟩
      simp [hmmem]
    rw [this, Finset.card_product, List.toFinset_card_of_nodup hYnd.2, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  have heven : Even m.length := by rw [hmlen]; exact even_two_mul 2 |>.mul_right _
  set lp := pairUp m with hlp
  have hflat : flat lp = m := flat_pairUp m heven
  have hne : lp ≠ [] := by
    intro h
    have : m = [] := by rw [← hflat, h]; rfl
    rw [this] at hmlen
    simp at hmlen
  have hlayers : ∀ i, i ∈ flat lp ↔ i ∉ I0 := by
    rintro ⟨y, k⟩
    rw [hflat, hmmem]
    simp only [hI0, Set.mem_ofPred_eq]
    constructor
    · rintro h rfl; exact hYnd.1 h
    · intro h
      rcases List.mem_cons.mp (hYcov y) with h' | h'
      · exact absurd h' h
      · exact h'
  have hhead := flat_head lp hne
  have hlast := flat_getLast lp hne
  rw [hflat] at hhead hlast
  have finish : ∀ {α β : Y × Fin 4}, α ≠ β → α ∈ I0 → β ∈ I0 →
      (∀ u, s((u, α), (u, β)) ∈ cE C0) →
      Λ.Adj α (lp.head hne).1 → Λ.Adj (lp.getLast hne).2 β →
      ∃ L : Layout X Ygr tX y0, (flat L.lp).length = 4 * (y1 :: ty').length := by
    intro α β hneAB hα hβ hr hf hl
    exact ⟨⟨C0,α,β,lp,hneAB,hα,hβ,hC0',ht,hr,hne,hflat ▸ hmnd,hflat ▸ hmch,hf,hl,hlayers⟩,
      (congrArg List.length hflat).trans hmlen⟩
  rcases hform with rfl | rfl
  ·
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons, List.getLast?_append,
      Option.some_or, Option.some.injEq] at hlast
    refine finish (α := (y0, 1)) (β := (y0, 0)) (by simp) rfl rfl (fun u => ?_) ?_ ?_
    · rw [Sym2.eq_swap]; exact hrung0 u (htXcov u)
    · rw [← hhead]; simp [hΛ, boxProd_adj, hy01]
    · rw [← hlast]; simp [hΛ, boxProd_adj, hy01.symm]
  ·
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons, List.getLast?_append,
      Option.some_or, Option.some.injEq] at hlast
    refine finish (α := (y0, 0)) (β := (y0, 1)) (by simp) rfl rfl (fun u => hrung0 u (htXcov u)) ?_ ?_
    · rw [← hhead]; simp [hΛ, boxProd_adj, hy01]
    · rw [← hlast]; simp [hΛ, boxProd_adj, hy01.symm]

variable {X : SimpleGraph V} {G : SimpleGraph Y} {t : List V} {y : Y}
  {U : Finset V} {pt : V → V}

lemma layoutCube (X : SimpleGraph V) (t : List V) (hne : t ≠ []) (hnd : t.Nodup)
    (hch : t.IsChain X.Adj) (hcov : ∀ x, x ∈ t) (b : ℕ) (hb : 1 ≤ b) :
    ∃ (y : Bits b) (L : Layout X (Gray3.Q b) t y),
      (flat L.lp).length = 4 * (2^b - 1) ∧ (pE (detour L.lp L.α L.β)).length =
        4 * (2^b - 1) + 1 := by
  obtain ⟨y,ty,hne',hnd',hch',hcov'⟩ := Gray3.Q_hamPath' b hb
  obtain ⟨L,hL⟩ := chooseLayout X (Gray3.Q b) t hne hnd hch hcov _ _ hne' hnd' hch' hcov'
  have he : (y :: ty).toFinset = univ := by ext x; rw [List.mem_toFinset,iff_true_intro (hcov' x),iff_true_intro (mem_univ x)]
  have hc := List.toFinset_card_of_nodup hnd'
  rw [he,card_univ,List.length_cons] at hc
  have hh : Fintype.card (Bits b) = 2 ^ b := by simp [Bits]
  rw [hh] at hc
  have hlen : (flat L.lp).length = 4 * (2^b - 1) := by omega
  refine ⟨y,L,hlen,?_⟩
  rw [Gray3.pE_eq_zipWith,List.length_zipWith,detour,List.length_tail,List.length_append,
    List.length_cons,List.length_singleton]
  omega

variable [Fintype V] [Fintype Y]

def rowTotal (E : Finset (Sym2 (V × I))) (w : Sym2 V → ℕ) (k : I) :=
  ∑ e : Sym2 V, if Sym2.map (·,k) e ∈ E then w e else 0

def horizontalTotal [Fintype I] (E : Finset (Sym2 (V × I))) (w : Sym2 V → ℕ) :=
  ∑ k : I, rowTotal E w k

lemma rowWeight (E : Finset (Sym2 V)) (w : Sym2 V → ℕ) :
    (∑ e : Sym2 V, if e ∈ E then w e else 0) = ∑ e ∈ E, w e := by
  rw [← sum_filter]
  simp

lemma twiceTotal (L : Layout X G t y) (w : Sym2 V → ℕ) :
    horizontalTotal (cE L.C).toFinset w = 2 * ∑ e ∈ (pE t).toFinset, w e := by
  unfold horizontalTotal rowTotal
  rw [sum_comm,← rowWeight (pE t).toFinset w,mul_sum]
  apply sum_congr rfl
  intro e _
  obtain ⟨a,b,hab,h⟩ := L.copies e
  simp only [List.mem_toFinset,h]
  by_cases he : e ∈ pE t
  · simp only [he,true_and,↓reduceIte]
    rw [← sum_filter]
    have hi : univ.filter (fun k : Index Y => k = a ∨ k = b) = {a,b} := by ext; simp
    rw [hi,sum_pair hab,two_mul]
  · simp [he]

omit [DecidableEq V] [DecidableEq Y] [Fintype V] [Fintype Y] in
lemma noOutside (L : Layout X G t y) (k : Index Y) (hk : k.1 ≠ y) (e : Sym2 V) :
    Sym2.map (·,k) e ∉ cE L.C := by
  intro h
  have hx : (e.out.1,k) ∈ Sym2.map (·,k) e :=
    Sym2.mem_map.mpr ⟨_,Sym2.out_fst_mem _,rfl⟩
  have hm : (e.out.1,k) ∈ L.C ++ L.C.take 1 := mem_of_mem_pE h hx
  exact hk ((L.base.mem _).mp ((List.mem_append.mp hm).elim id (fun h => List.mem_of_mem_take h)))

theorem weighted (L : Layout X G t y) (c : Index Y → PathCover X U pt) :
    ∃ l, IsCycOn (X □ (G □ cycleGraph 4)) Set.univ l ∧
      Accounting L.lp L.α L.β L.C l U.card ∧
      (∀ k ∈ flat L.lp, ∀ e : Sym2 V, Sym2.map (·,k) e ∈ cE l ↔ e ∈ (c k).edges) ∧
      ∀ w : Sym2 V → ℕ, horizontalTotal (cE l).toFinset w =
        2 * (∑ e ∈ (pE t).toFinset, w e) +
          ∑ k ∈ (flat L.lp).toFinset, ∑ e ∈ (c k).edges, w e := by
  obtain ⟨l,hl,hacc,hbase,hfree⟩ := spliceMass (I0 := {i : Index Y | i.1 = y}) c
    L.different L.left L.right L.base (fun u _ => L.rung u) L.nonempty L.simple
    L.path L.first L.last L.layers
  refine ⟨l,hl,hacc,hfree,fun w => ?_⟩
  have hrow : ∀ k : Index Y, rowTotal (cE l).toFinset w k =
      rowTotal (cE L.C).toFinset w k +
      (if k ∈ (flat L.lp).toFinset then ∑ e ∈ (c k).edges, w e else 0) := by
    intro k
    by_cases hk : k ∈ (flat L.lp).toFinset
    · have hkl := List.mem_toFinset.mp hk
      have hky := (L.layers k).mp hkl
      rw [ite_eq_left hk,rowTotal,rowTotal]
      simp only [List.mem_toFinset,hfree k hkl,noOutside L k hky,↓reduceIte,sum_const_zero,
        zero_add]
      exact rowWeight _ _
    · have hky : k.1 = y := by
        by_contra hn
        exact hk (List.mem_toFinset.mpr ((L.layers k).mpr hn))
      simp only [rowTotal,List.mem_toFinset,hbase k hky, L.layers, hky, ne_eq, not_true,
        ↓reduceIte, add_zero]
  rw [← twiceTotal L w,horizontalTotal,horizontalTotal,sum_congr rfl (fun k _ => hrow k),
    sum_add_distrib,← sum_filter]
  rw [show univ.filter (fun k => k ∈ (flat L.lp).toFinset) = (flat L.lp).toFinset by ext; simp]

theorem commonCounts (L : Layout X G t y) (c c' : Index Y → PathCover X U pt) :
    ∃ l l', IsCycOn (X □ (G □ cycleGraph 4)) Set.univ l ∧
      IsCycOn (X □ (G □ cycleGraph 4)) Set.univ l' ∧
      (∀ w : Sym2 (Index Y) → ℕ, (∀ i, w s(i,i) = 0) →
        mass (liftWeight w) (cE l) = mass (liftWeight w) (cE l')) ∧
      (∀ w : Sym2 V → ℕ, (∀ k ∈ flat L.lp,
          ∑ e ∈ (c k).edges, w e = ∑ e ∈ (c' k).edges, w e) →
        horizontalTotal (cE l).toFinset w = horizontalTotal (cE l').toFinset w) ∧
      (∀ k ∈ flat L.lp, (c k).edges ≠ (c' k).edges → (cE l).toFinset ≠ (cE l').toFinset) := by
  obtain ⟨l,hl,hv,hr,hh⟩ := weighted L c
  obtain ⟨l',hl',hv',hr',hh'⟩ := weighted L c'
  refine ⟨l,l',hl,hl',?_,?_,?_⟩
  · intro w hw
    exact Nat.add_right_cancel ((hv w hw).trans (hv' w hw).symm)
  · intro w hw
    rw [hh,hh',sum_congr rfl (fun k hk => hw k (List.mem_toFinset.mp hk))]
  · intro k hk hne he
    apply hne
    ext e
    rw [← hr k hk,← hr' k hk,← List.mem_toFinset,← List.mem_toFinset,he]

def verticalTotal (E : Finset (Sym2 (V × I))) (w : Sym2 I → ℕ) :=
  ∑ e ∈ E, liftWeight w e

omit [Fintype V] in
lemma massFinset (w : Sym2 V → ℕ) (l : List (Sym2 V)) (hn : l.Nodup) :
    mass w l = ∑ e ∈ l.toFinset, w e := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hn
    rw [mass_cons,List.toFinset_cons,sum_insert (by simpa using hn.1),ih hn.2]

theorem weightedFamily (L : Layout X G t y) (A : Finset (PathCover X U pt))
    (hne : A.Nonempty) (hi : Set.InjOn PathCover.edges (A : Set (PathCover X U pt))) :
    ∃ B : Set (Finset (Sym2 (V × Index Y))),
      B ⊆ hamCycleSet (X □ (G □ cycleGraph 4)) ∧ B.ncard = A.card ^ (flat L.lp).length ∧
      (∀ w : Sym2 (Index Y) → ℕ, (∀ i, w s(i,i) = 0) → ∀ E ∈ B,
        verticalTotal E w + U.card * w s(L.α,L.β) =
          verticalTotal (cE L.C).toFinset w + U.card * mass w (pE (detour L.lp L.α L.β))) ∧
      (∀ (w : Sym2 V → ℕ) (r : ℕ), (∀ a ∈ A, ∑ e ∈ a.edges, w e = r) →
        ∀ E ∈ B, horizontalTotal E w =
          2 * (∑ e ∈ (pE t).toFinset, w e) + (flat L.lp).length * r) := by
  classical
  obtain ⟨defaultChoice,hdef⟩ := hne
  let T := (flat L.lp).toFinset
  let c : (T → A) → Index Y → PathCover X U pt :=
    fun f k => if h : k ∈ T then (f ⟨k,h⟩).val else defaultChoice
  choose l hl hv hr hh using fun f => weighted L (c f)
  let Φ := fun f => (cE (l f)).toFinset
  have hΦ : Function.Injective Φ := by
    intro f g he
    funext ⟨k,hk⟩
    have hm := List.mem_toFinset.mp hk
    have h : (c f k).edges = (c g k).edges := by
      ext e
      rw [← hr f k hm,← hr g k hm,← List.mem_toFinset,← List.mem_toFinset]
      change _ ∈ Φ f ↔ _ ∈ Φ g
      rw [he]
    apply Subtype.ext
    apply hi (f ⟨k,hk⟩).property (g ⟨k,hk⟩).property
    simpa [c,hk] using h
  refine ⟨Set.range Φ,?_,?_,?_,?_⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨l f,hl f,rfl⟩
  · rw [Set.ncard_range_of_injective hΦ,Nat.card_fun,Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_coe]
    exact congrArg (A.card ^ ·) (List.toFinset_card_of_nodup L.simple)
  · rintro w hw _ ⟨f,rfl⟩
    have h := hv f w hw
    rw [massFinset _ _ (cycleNodup (hl f).nodup (hl f).len),
      massFinset _ _ (cycleNodup L.base.nodup L.base.len)] at h
    exact h
  · rintro w r h _ ⟨f,rfl⟩
    change horizontalTotal (cE (l f)).toFinset w = _
    rw [hh]
    have hc : ∀ k, c f k ∈ A := by
      intro k
      unfold c
      split
      · exact Subtype.property _
      · exact hdef
    rw [sum_congr rfl (fun k _ => h _ (hc k)),sum_const,smul_eq_mul,
      List.toFinset_card_of_nodup L.simple]

end GrayFold.Vertical
