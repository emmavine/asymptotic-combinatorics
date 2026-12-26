module

public import Groups.StatementMain

/-!
# Prescribed cells (corollary D of the article)

Prescribed partial transversals `F i` are gaps: the names covered by `F i` are balanced, and the partitions which contain the cells
`F i` in the class `i` are the completions of the other cells. 
-/

@[expose] public section

namespace Groups

open Finset

variable {α : Type}

theorem IsPartial.eq {L : α → α → α} {T : Set (α × α)} (h : IsPartial L T) {c d : α × α} (hc : c ∈ T) (hd : d ∈ T) (k : Fin 3)
    (e : nm L c k = nm L d k) : c = d := by
  by_contra ne
  obtain ⟨a, b, s⟩ := h c hc d hd ne
  fin_cases k
  exacts [a e, b e, s e]

/-- `latinGraph L` has a colouring with `m` colours if and only if the cells can be divided into `m` partial transversals. -/
theorem colorable_iff (L : α → α → α) (m : ℕ) :
    (latinGraph L).Colorable m ↔ ∃ f : α × α → Fin m, ∀ i, IsPartial L {c | f c = i} := by
  constructor
  · rintro ⟨col⟩
    refine ⟨col, fun i c hc d hd ne => ?_⟩
    have h := fun a : (latinGraph L).Adj c d => col.valid a (Eq.trans hc (Eq.symm hd))
    exact ⟨fun e => h ⟨ne, 0, e⟩, fun e => h ⟨ne, 1, e⟩, fun e => h ⟨ne, 2, e⟩⟩
  · rintro ⟨f, h⟩
    refine ⟨SimpleGraph.Coloring.mk f fun {c d} adj e => ?_⟩
    obtain ⟨ne, k, q⟩ := adj
    exact ne ((h (f d)).eq (c := c) (d := d) e rfl k q)

namespace PrescribedProof

theorem trans_iff (L : α → α → α) (T : Set (α × α)) :
    IsTransversal L T ↔ ∀ (k : Fin 3) (x : α), ∃! c, c ∈ T ∧ nm L c k = x := by
  constructor
  · rintro ⟨a, b, s⟩ k x
    fin_cases k
    exacts [a x, b x, s x]
  · exact fun h => ⟨h 0, h 1, h 2⟩

section Prescribed
open scoped Classical

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] (F : ι → Finset (G × G))

noncomputable def EE : Finset (G × G) := univ.filter fun c => ∀ i, c ∉ F i
noncomputable def UU (i : ι) : Finset (Name G) := univ.filter fun v => ∃ c ∈ F i, nm (fun x y : G => x * y) c v.1 = v.2

variable {F} (part : ∀ i, IsPartial (fun x y : G => x * y) (F i : Set (G × G))) (disj : ∀ i j c, c ∈ F i → c ∈ F j → i = j)

theorem mem_UU {i : ι} {v : Name G} : v ∈ UU F i ↔ ∃ c ∈ F i, nm (fun x y : G => x * y) c v.1 = v.2 := by simp [UU]
theorem notMem_EE {c : G × G} : c ∉ EE F ↔ ∃ i, c ∈ F i := by simp [EE]

theorem filt (i : ι) (k : Fin 3) :
    (UU F i).filter (fun v => v.1 = k) = (F i).image fun c => (k, nm (fun x y : G => x * y) c k) := by
  ext ⟨k', x⟩
  rw [mem_filter, mem_UU, mem_image]
  constructor
  · rintro ⟨⟨c, hc, e⟩, h⟩
    have h : k' = k := h
    subst h
    exact ⟨c, hc, Prod.ext rfl e⟩
  · rintro ⟨c, hc, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨⟨c, hc, rfl⟩, rfl⟩

include part

theorem inj_name (i : ι) (k : Fin 3) :
    Set.InjOn (fun c => ((k, nm (fun x y : G => x * y) c k) : Name G)) (F i : Set (G × G)) :=
  fun _ hc _ hd e => (part i).eq hc hd k (Prod.mk.inj e).2

theorem balanced (h : ∏ g : G, Abelianization.of g = 1) (i : ι) : ProdBalanced (UU F i) := by
  have p : ∀ k : Fin 3, ∏ v ∈ (UU F i).filter (fun v => v.1 = k), Abelianization.of v.2 =
      ∏ c ∈ F i, Abelianization.of (nm (fun x y : G => x * y) c k) := fun k => by
    rw [filt, prod_image (inj_name part i k)]
  unfold ProdBalanced
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have e : (∏ c ∈ F i, Abelianization.of (nm (fun x y : G => x * y) c 0)) *
      ∏ c ∈ F i, Abelianization.of (nm (fun x y : G => x * y) c 1) =
        ∏ c ∈ F i, Abelianization.of (nm (fun x y : G => x * y) c 2) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun c _ => (map_mul _ _ _).symm
  rw [h, mul_one]
  convert e

include disj

theorem gaps (K : ℕ) (hι : Fintype.card ι = Fintype.card G) (small : ∀ i, (F i).card ≤ K)
    (few : ∀ v : Name G, (univ.filter fun c : G × G => (∃ i, c ∈ F i) ∧ nm (fun x y : G => x * y) c v.1 = v.2).card ≤ K) :
    Gaps K (fun x y : G => x * y) (EE F) (UU F) := by
  have name : ∀ v : Name G, Nat.card {c : G × G // c ∉ EE F ∧ nm (fun x y : G => x * y) c v.1 = v.2} =
      Nat.card {i // v ∈ UU F i} := by
    intro v
    symm
    choose cc hc hn using fun i : {i // v ∈ UU F i} => mem_UU.1 i.2
    refine Nat.card_congr (Equiv.ofBijective (fun i => ⟨cc i, notMem_EE.2 ⟨_, hc i⟩, hn i⟩) ⟨fun i j e => ?_, ?_⟩)
    · have e : cc i = cc j := congrArg Subtype.val e
      exact Subtype.ext (disj _ _ _ (hc i) (e ▸ hc j))
    · rintro ⟨c, out, e⟩
      obtain ⟨i, hi⟩ := notMem_EE.1 out
      refine ⟨⟨i, mem_UU.2 ⟨c, hi, e⟩⟩, Subtype.ext ?_⟩
      exact (part i).eq (hc _) hi v.1 ((hn _).trans e.symm)
  have kind : ∀ i k, ((UU F i).filter fun v => v.1 = k).card = (F i).card := fun i k => by
    rw [filt, card_image_of_injOn (inj_name part i k)]
  refine ⟨hι, name, fun v => ?_, fun i k => ?_, fun i => ?_⟩
  · rw [← name, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans (card_le_card fun c hc => ?_) (few v)
    have h := (mem_filter.1 hc).2
    exact mem_filter.2 ⟨mem_univ _, notMem_EE.1 h.1, h.2⟩
  · have a := kind i k
    have b := kind i 0
    convert a.trans b.symm
  · have b := (kind i 0).trans_le (small i)
    convert b

theorem count_eq : numPrescribed (fun x y : G => x * y) F = numCompletions (fun x y : G => x * y) (EE F) (UU F) := by
  unfold numPrescribed numCompletions
  refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨fun c => f.1 c.1, fun i v => ⟨fun hv => ?_, fun hv c hc e => ?_⟩⟩)
    ⟨fun f g e => ?_, ?_⟩)
  · obtain ⟨c, ⟨h1, h2⟩, u⟩ := (trans_iff _ _).1 (f.2.1 i) v.1 v.2
    have hE : c ∈ EE F := by
      by_contra out
      obtain ⟨j, hj⟩ := notMem_EE.1 out
      have : j = i := (f.2.2 j c hj).symm.trans h1
      exact hv (mem_UU.2 ⟨c, this ▸ hj, h2⟩)
    exact ⟨⟨c, hE⟩, ⟨h1, h2⟩, fun d hd => Subtype.ext (u d.1 hd)⟩
  · obtain ⟨d, hd, e'⟩ := mem_UU.1 hv
    have := ((trans_iff _ _).1 (f.2.1 i) v.1 v.2).unique (y₁ := c.1) (y₂ := d) ⟨hc, e⟩ ⟨f.2.2 i d hd, e'⟩
    exact notMem_EE.2 ⟨i, hd⟩ (this ▸ c.2)
  · refine Subtype.ext (funext fun c => ?_)
    by_cases h : c ∈ EE F
    · exact congrFun (congrArg Subtype.val e) ⟨c, h⟩
    · obtain ⟨i, hi⟩ := notMem_EE.1 h
      rw [f.2.2 i c hi, g.2.2 i c hi]
  · rintro ⟨g, hg⟩
    choose own hown using fun c : {c // c ∉ EE F} => notMem_EE.1 c.2
    set f : G × G → ι := fun c => if h : c ∈ EE F then g ⟨c, h⟩ else own ⟨c, h⟩ with hf
    have fin : ∀ c (h : c ∈ EE F), f c = g ⟨c, h⟩ := fun c h => dif_pos h
    have fout : ∀ i, ∀ c ∈ F i, f c = i := fun i c hc => by
      have h : c ∉ EE F := notMem_EE.2 ⟨i, hc⟩
      exact (dif_neg h).trans (disj _ _ c (hown ⟨c, h⟩) hc)
    have back : ∀ c, c ∉ EE F → c ∈ F (f c) := fun c h => by
      have e : f c = own ⟨c, h⟩ := dif_neg h
      rw [e]; exact hown ⟨c, h⟩
    refine ⟨⟨f, fun i => (trans_iff _ _).2 fun k x => ?_, fout⟩, Subtype.ext (funext fun c => fin c.1 c.2)⟩
    by_cases hv : ((k, x) : Name G) ∈ UU F i
    · obtain ⟨c, hc, e⟩ := mem_UU.1 hv
      refine ⟨c, ⟨fout i c hc, e⟩, fun d hd => ?_⟩
      by_cases h : d ∈ EE F
      · exact absurd hd.2 ((hg i (k, x)).2 hv ⟨d, h⟩ ((fin d h).symm.trans hd.1))
      · have := back d h
        rw [show f d = i from hd.1] at this
        exact (part i).eq this hc k (hd.2.trans e.symm)
    · obtain ⟨c, ⟨h1, h2⟩, u⟩ := (hg i (k, x)).1 hv
      refine ⟨c.1, ⟨(fin c.1 c.2).trans h1, h2⟩, fun d hd => ?_⟩
      by_cases h : d ∈ EE F
      · exact congrArg Subtype.val (u ⟨d, h⟩ ⟨(fin d h).symm.trans hd.1, hd.2⟩)
      · have := back d h
        rw [show f d = i from hd.1] at this
        exact absurd (mem_UU.2 ⟨d, this, hd.2⟩) hv

end Prescribed

/-- The number of extensions is a number of completions with balanced gaps. -/
theorem to_completion {G ι : Type} [Group G] [Fintype G] [Fintype ι] {K : ℕ} {F : ι → Finset (G × G)}
    (s : ∏ g : G, Abelianization.of g = 1) (P : Prescribed K (fun x y : G => x * y) F) :
    ∃ (E : Finset (G × G)) (U : ι → Finset (Name G)), Gaps K (fun x y : G => x * y) E U ∧ (∀ i, ProdBalanced (U i)) ∧
      numPrescribed (fun x y : G => x * y) F = numCompletions (fun x y : G => x * y) E U := by
  classical
  have disj : ∀ i j c, c ∈ F i → c ∈ F j → i = j := fun i j c hi hj => by
    by_contra ne
    exact disjoint_left.1 (P.disj i j ne) hi hj
  refine ⟨EE F, UU F, gaps P.partial_ disj K P.card P.size fun v => ?_, balanced P.partial_ s, count_eq P.partial_ disj⟩
  have := P.name_le v
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  convert this

end PrescribedProof

end Groups
