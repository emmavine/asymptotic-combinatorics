module

public import Gray.FoldLayers

/-!
# Joining layers with a variable base cycle
-/

@[expose] public section

namespace GrayFold

open CycleLists Splicing LadderCycle ProductBound SimpleGraph Gray3

variable {V Yt : Type*}

lemma pathNodup : ∀ {t : List V}, t.Nodup → (pE t).Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | x :: y :: t, h => by
    rw [pE_cons_cons, List.nodup_cons]
    exact ⟨fun hm => (List.nodup_cons.mp h).1 (mem_of_mem_pE hm (Sym2.mem_mk_left _ _)),
      pathNodup (List.nodup_cons.mp h).2⟩

lemma cycleNodup {t : List V} (h : t.Nodup) (hlen : 3 ≤ t.length) : (cE t).Nodup := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil (show t ≠ [] by intro he; simp [he] at hlen)
  have hn : t ≠ [] := by intro he; simp [he] at hlen
  obtain ⟨r,b,hr⟩ : ∃ (r : List V) (b : V), t = r ++ [b] :=
    ⟨t.dropLast, t.getLast hn, (List.dropLast_append_getLast hn).symm⟩
  subst t
  rw [cE_cons_append, List.nodup_append]
  refine ⟨pathNodup h, by simp, ?_⟩
  have ha := (List.nodup_cons.mp h).1
  obtain ⟨x,r,rfl⟩ := List.exists_cons_of_ne_nil (show r ≠ [] by intro he; simp [he] at hlen)
  intro e he f hm hf
  subst f
  obtain rfl := List.mem_singleton.mp hm
  rw [List.cons_append, pE_cons_cons, List.mem_cons] at he
  rcases he with he | he
  · have hx := (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
    rcases Sym2.eq_iff.mp he with ⟨he,_⟩ | ⟨he,_⟩
    · exact ha (by simp [← he])
    · exact hx (by simp [← he])
  · exact ha (mem_of_mem_pE he (Sym2.mem_mk_right _ _))

def start : Bool → Fin 4
  | false => 2
  | true => 3

def inner : Bool → Fin 4
  | false => 1
  | true => 0

def expand (y : Yt) : Bool → List V → List (V × Yt × Fin 4)
  | _, [] => []
  | d, x :: t => (x,y,start d) :: (x,y,inner d) :: (x,y,inner (!d)) ::
      (x,y,start (!d)) :: expand y (!d) t

lemma memExpand (y : Yt) (d : Bool) (t : List V) (x : V) (i : Yt) (k : Fin 4) :
    (x,i,k) ∈ expand y d t ↔ x ∈ t ∧ i = y := by
  induction t generalizing d with
  | nil => simp [expand]
  | cons a t ih =>
    rw [expand, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, ih]
    cases d <;> fin_cases k <;> simp [start, inner, or_and_right]

lemma ndExpand (y : Yt) (d : Bool) {t : List V} (ht : t.Nodup) :
    (expand y d t).Nodup := by
  induction t generalizing d with
  | nil => simp [expand]
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp ht
    cases d <;> simp [expand, start, inner, memExpand, hx, ih _ ht]

def run (y : Yt) (z : V) (d : Bool) (t : List V) :=
  expand y d t ++ [(z,y,start (if Even t.length then d else !d))]

lemma runCons (y : Yt) (z x : V) (d : Bool) (t : List V) :
    run y z d (x :: t) = (x,y,start d) :: (x,y,inner d) :: (x,y,inner (!d)) ::
      (x,y,start (!d)) :: run y z (!d) t := by
  by_cases h : Even t.length <;> simp [run, expand, Nat.even_add_one, h]

lemma runHead (y : Yt) (z x : V) (d : Bool) (t : List V)
    (hx : x :: (t ++ [z]).tail = t ++ [z]) :
    ∃ r, run y z d t = (x,y,start d) :: r := by
  cases t with
  | nil => simp at hx; simp [run, expand, hx]
  | cons a t => simp at hx; simp [runCons,hx]

variable [DecidableEq V] [DecidableEq Yt]

lemma runSpec (X : SimpleGraph V) (Y : SimpleGraph Yt) (y : Yt) (z : V)
    (d : Bool) (t : List V) (hc : (t ++ [z]).IsChain X.Adj)
    (hn : (pE (t ++ [z])).Nodup) :
    (run y z d t).IsChain (X □ (Y □ cycleGraph 4)).Adj ∧
    (∀ x ∈ t, s((x,y,0), (x,y,1)) ∈ pE (run y z d t)) ∧
    (∀ e : Sym2 V, ∃ i : Fin 4, ∀ k : Fin 4,
      Sym2.map (·, (y,k)) e ∈ pE (run y z d t) ↔ e ∈ pE (t ++ [z]) ∧ k = i) := by
  induction t generalizing d with
  | nil =>
    refine ⟨by simp [run,expand], by simp, fun e => ⟨0,fun k => by simp [run,expand]⟩⟩
  | cons x t ih =>
    obtain ⟨w,r,hwr⟩ := List.exists_cons_of_ne_nil (show t ++ [z] ≠ [] by simp)
    obtain ⟨u,hu⟩ := runHead y z w (!d) t (by simp [hwr])
    rw [List.cons_append,hwr,List.isChain_cons_cons] at hc
    rw [List.cons_append,hwr,pE_cons_cons,List.nodup_cons] at hn
    obtain ⟨h1,h2,h3⟩ := ih (!d) (hwr.symm ▸ hc.2) (by rw [hwr]; exact hn.2)
    rw [runCons]
    refine ⟨?_,?_,?_⟩
    · rw [hu] at h1 ⊢
      cases d <;> simp [start,inner, List.isChain_cons_cons] at h1 ⊢ <;>
        simp [C4_01,C4_01.symm,C4_12,C4_12.symm,C4_30,C4_30.symm,hc.1,h1]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · cases d <;> simp [start,inner]
      · rw [hu] at h2 ⊢
        simp [h2 _ ha]
    · intro e
      obtain ⟨i,hi⟩ := h3 e
      rw [List.cons_append,hwr,pE_cons_cons x w r]
      have hstep : ∀ k : Fin 4, Sym2.map (·, (y,k)) e ∈
          pE ((x,y,start d) :: (x,y,inner d) :: (x,y,inner (!d)) ::
            (x,y,start (!d)) :: run y z (!d) t) ↔
          (e = s(x,w) ∧ k = start (!d)) ∨ (e ∈ pE (w :: r) ∧ k = i) := by
        intro k
        rw [← hwr, ← hi k, hu]
        have hneq1 : (y,start d) ≠ (y,inner d) := by cases d <;> simp [start,inner]
        have hneq2 : (y,inner d) ≠ (y,inner (!d)) := by cases d <;> simp [inner]
        have hneq3 : (y,inner (!d)) ≠ (y,start (!d)) := by cases d <;> simp [start,inner]
        simp only [pE_cons_cons, List.mem_cons, horizontal_ne hneq1,
          horizontal_ne hneq2, horizontal_ne hneq3, false_or]
        refine or_congr ?_ Iff.rfl
        constructor
        · intro he
          obtain ⟨hk,he⟩ := map_layer_inj (e' := s(x,w)) (k' := (y,start (!d))) he
          exact ⟨he, (Prod.mk.inj hk).2⟩
        · rintro ⟨rfl,rfl⟩; rfl
      by_cases he : e = s(x,w)
      · subst e
        exact ⟨start (!d), fun k => by rw [hstep]; simp [hn.1]⟩
      · exact ⟨i, fun k => by rw [hstep]; simp [he]⟩

lemma sampleBase (X : SimpleGraph V) (Y : SimpleGraph Yt) (y : Yt)
    (t : List V) (ht : IsCycOn X Set.univ t) (hev : Even t.length) :
    ∃ C, IsCycOn (X □ (Y □ cycleGraph 4)) {p | p.2.1 = y} C ∧
      (∀ x, s((x,y,0), (x,y,1)) ∈ cE C) ∧
      (∀ e : Sym2 V, ∃ i : Fin 4, ∀ k : Fin 4,
        Sym2.map (·, (y,k)) e ∈ cE C ↔ e ∈ cE t ∧ k = i) := by
  obtain ⟨z,t,rfl⟩ := List.exists_cons_of_ne_nil (show t ≠ [] by
    have := ht.len
    intro he
    simp [he] at this)
  have he : run y z false (z :: t) =
      expand y false (z :: t) ++ (expand y false (z :: t)).take 1 := by
    simp only [run, hev, ↓reduceIte]
    rfl
  obtain ⟨hc,hr,hm⟩ := runSpec X Y y z false (z :: t) ht.chain (cycleNodup ht.nodup ht.len)
  rw [he] at hc hr hm
  have hcvr : ∀ x, x ∈ z :: t := fun x => (ht.mem x).mpr trivial
  refine ⟨_, ⟨ndExpand y false ht.nodup, ?_, hc, ?_⟩, fun x => hr x (hcvr x), hm⟩
  · rintro ⟨x,i,k⟩
    rw [memExpand]
    exact and_iff_right (hcvr x)
  · simp [expand]

theorem assembleSample (X : SimpleGraph V) (Ygr : SimpleGraph Yt)
    {U : Finset V} {pt : V → V}
    (c : Yt × Fin 4 → PathCover X U pt)
    (tX : List V) (htX : IsCycOn X Set.univ tX) (hev : Even tX.length)
    (y0 : Yt) (ty : List Yt) (hty : ty ≠ []) (hYnd : (y0 :: ty).Nodup)
    (hYch : (y0 :: ty).IsChain Ygr.Adj) (hYcov : ∀ y, y ∈ y0 :: ty) :
    ∃ l, IsCycOn (X □ (Ygr □ cycleGraph 4)) Set.univ l ∧
      (∀ k : Yt × Fin 4, k.1 ≠ y0 → ∀ e : Sym2 V,
        Sym2.map (·, k) e ∈ cE l ↔ e ∈ (c k).edges) ∧
      (∀ e : Sym2 V, ∃ a : Fin 4, ∀ k : Fin 4,
        Sym2.map (·, (y0, k)) e ∈ cE l ↔ e ∈ cE tX ∧ k = a) := by
  classical
  set Λ := Ygr □ cycleGraph 4 with hΛ
  set I0 : Set (Yt × Fin 4) := {i | i.1 = y0} with hI0
  obtain ⟨C0,hC0',hrung0,ht⟩ := sampleBase X Ygr y0 tX htX hev

  rw [List.nodup_cons] at hYnd
  rw [List.isChain_cons] at hYch
  obtain ⟨y1, ty', rfl⟩ := List.exists_cons_of_ne_nil hty
  have hy01 : Ygr.Adj y0 y1 := hYch.1 y1 (by simp)
  obtain ⟨C1, hC1, hrung1, -⟩ := ladder Ygr (cycleGraph 4) C4_01 C4_12 C4_23 C4_30
    (by decide) (by decide) (y1 :: ty') (by simp) hYnd.2 hYch.2
  obtain ⟨m, r, hm, -, hform⟩ := exists_rotation hC1 (hrung1 y1 (by simp))

  have hmnd : m.Nodup := hm.nodup
  have hmch : m.IsChain Λ.Adj := hm.chain.left_of_append
  have hmmem : ∀ i : Yt × Fin 4, i ∈ m ↔ i.1 ∈ y1 :: ty' := by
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
  have finish : ∀ {α β : Yt × Fin 4}, α ≠ β → α ∈ I0 → β ∈ I0 →
      (∀ u ∈ U, s((u, α), (u, β)) ∈ cE C0) →
      Λ.Adj α (lp.head hne).1 → Λ.Adj (lp.getLast hne).2 β →
      ∃ l, IsCycOn (X □ Λ) Set.univ l ∧
        (∀ k : Yt × Fin 4, k.1 ≠ y0 → ∀ e : Sym2 V,
          Sym2.map (·, k) e ∈ cE l ↔ e ∈ (c k).edges) ∧
        (∀ e : Sym2 V, ∃ a : Fin 4, ∀ k : Fin 4,
          Sym2.map (·, (y0, k)) e ∈ cE l ↔ e ∈ cE tX ∧ k = a) := by
    intro α β hneAB hα hβ hr hf hl
    obtain ⟨l, hc, h0, h1⟩ := splice (I0 := I0) (Λ := Λ) c hneAB hα hβ hC0' hr hne
      (hflat ▸ hmnd) (hflat ▸ hmch) hf hl hlayers
    refine ⟨l, hc, fun k hk => h1 k ((hlayers k).mpr hk), ?_⟩
    intro e
    obtain ⟨i,hi⟩ := ht e
    exact ⟨i, fun k => (h0 (y0,k) rfl e).trans (hi k)⟩
  rcases hform with rfl | rfl
  ·
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons, List.getLast?_append,
      Option.some_or, Option.some.injEq] at hlast
    refine finish (α := (y0, 1)) (β := (y0, 0)) (by simp) rfl rfl (fun u _ => ?_) ?_ ?_
    · rw [Sym2.eq_swap]; exact hrung0 u
    · rw [← hhead]; simp [hΛ, boxProd_adj, hy01]
    · rw [← hlast]; simp [hΛ, boxProd_adj, hy01.symm]
  ·
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons, List.getLast?_append,
      Option.some_or, Option.some.injEq] at hlast
    refine finish (α := (y0, 0)) (β := (y0, 1)) (by simp) rfl rfl (fun u _ => hrung0 u) ?_ ?_
    · rw [← hhead]; simp [hΛ, boxProd_adj, hy01]
    · rw [← hlast]; simp [hΛ, boxProd_adj, hy01.symm]

variable {b : ℕ}

def SampleReads {X : SimpleGraph V} {U : Finset V} {pt : V → V}
    (B : Finset (Sym2 V)) (y₀ : Bits b) (c : Layers y₀ → PathCover X U pt)
    (E : EdgeSet V b) : Prop :=
  (∀ k : Layers y₀, ∀ e : Sym2 V,
    Sym2.map (·, (k.1, k.2.val)) e ∈ E ↔ e ∈ (c k).edges) ∧
  (∀ e : Sym2 V, ∃ i : Bits 2, ∀ k : Bits 2,
    Sym2.map (·, (k, y₀)) e ∈ E ↔ e ∈ B ∧ k = i)

theorem sampleChoices [Fintype V] (hb : 1 ≤ b) (X : SimpleGraph V) {U : Finset V} {pt : V → V}
    (hev : Even (Fintype.card V)) :
    ∃ y₀ : Bits b, ∀ B ∈ hamCycleSet X, ∀ c : Layers y₀ → PathCover X U pt,
      ∃ E ∈ hamCycleSet (X □ (Q 2 □ Q b)), SampleReads B y₀ c E := by
  obtain ⟨y₀, ty, hty, hynd, hych, hycov⟩ := Q_hamPath' b hb
  obtain ⟨y₁, ys, rfl⟩ := List.exists_cons_of_ne_nil hty
  have hd : y₁ ≠ y₀ := fun h => (List.nodup_cons.mp hynd).1 (by simp [h])
  refine ⟨y₀, ?_⟩
  rintro _ ⟨t,ht,rfl⟩ c
  have htuniv : t.toFinset = Finset.univ := by
    ext x
    simp [ht.mem]
  have he : Even t.length := by
    rw [← List.toFinset_card_of_nodup ht.nodup, htuniv, Finset.card_univ]
    exact hev
  let d : Bits b × Fin 4 → PathCover X U pt := fun k =>
    if h : k.1 ≠ y₀ then c (c4Iso k.2, ⟨k.1,h⟩) else c (c4Iso 0, ⟨y₁,hd⟩)
  obtain ⟨l, hl, hfree, hbase⟩ := assembleSample X (Q b) d t ht he y₀ _
    hty hynd hych hycov
  obtain ⟨E, hE, hread⟩ := moveLayers (squareFirst b) hl
  change ∀ k : Bits b × Fin 4, ∀ e : Sym2 V,
    Sym2.map (·, (c4Iso k.2, k.1)) e ∈ E ↔ Sym2.map (·, k) e ∈ cE l at hread
  refine ⟨E, hE, ?_, ?_⟩
  · rintro ⟨i,y,hy⟩ e
    obtain ⟨k,rfl⟩ := c4Iso.surjective i
    exact (hread (y,k) e).trans ((hfree (y,k) hy e).trans (by simp [d,hy]))
  · intro e
    obtain ⟨i,hi⟩ := hbase e
    refine ⟨c4Iso i, fun k => ?_⟩
    obtain ⟨a,rfl⟩ := c4Iso.surjective k
    exact (hread (y₀,a) e).trans ((hi a).trans (by simp only [List.mem_toFinset, c4Iso.injective.eq_iff]))

theorem foldSample [Fintype V] (hb : 1 ≤ b) (X : SimpleGraph V) {U : Finset V} {pt : V → V}
    (hev : Even (Fintype.card V))
    (A : Finset (PathCover X U pt)) (hA : Set.InjOn PathCover.edges (A : Set (PathCover X U pt))) :
    ∃ (y₀ : Bits b) (Φ : (hamCycleSet X × (Layers y₀ → A)) → EdgeSet V b),
      Function.Injective Φ ∧
      (∀ f, Φ f ∈ hamCycleSet (X □ (Q 2 □ Q b)) ∧
        SampleReads f.1.val y₀ (fun k => (f.2 k).val) (Φ f)) ∧
      (hamCycleSet X).ncard * A.card ^ (4 * (2 ^ b - 1)) ≤
        (hamCycleSet (X □ (Q 2 □ Q b))).ncard := by
  classical
  obtain ⟨y₀,h⟩ := sampleChoices (U := U) (pt := pt) hb X hev
  choose Φ hmem hr using fun f : (hamCycleSet X × (Layers y₀ → A)) =>
    h f.1.val f.1.property (fun k => (f.2 k).val)
  have readBase : ∀ f e, e ∈ f.1.val ↔
      ∃ k : Bits 2, Sym2.map (·, (k,y₀)) e ∈ Φ f := by
    intro f e
    obtain ⟨i,hi⟩ := (hr f).2 e
    exact ⟨fun hm => ⟨i, (hi i).mpr ⟨hm,rfl⟩⟩, fun ⟨k,hk⟩ => ((hi k).mp hk).1⟩
  have hi : Function.Injective Φ := by
    intro f g hfg
    apply Prod.ext
    · apply Subtype.ext
      ext e
      rw [readBase f e, readBase g e, hfg]
    · funext k
      apply Subtype.ext
      apply hA (f.2 k).property (g.2 k).property
      ext e
      rw [← (hr f).1 k e, ← (hr g).1 k e, hfg]
  have hc : (Set.range Φ).ncard = (hamCycleSet X).ncard * A.card ^ (4 * (2 ^ b - 1)) := by
    rw [Set.ncard_range_of_injective hi, Nat.card_prod, Nat.card_fun,
      @Nat.card_eq_fintype_card (↥A) _, @Nat.card_eq_fintype_card (Layers y₀) _,
      Fintype.card_coe, layersCard, Nat.card_coe_set_eq]
  refine ⟨y₀, Φ, hi, fun f => ⟨hmem f, hr f⟩, ?_⟩
  rw [← hc]
  apply Set.ncard_le_ncard
  · rintro _ ⟨f,rfl⟩
    exact hmem f
  · exact Set.toFinite _

end GrayFold
