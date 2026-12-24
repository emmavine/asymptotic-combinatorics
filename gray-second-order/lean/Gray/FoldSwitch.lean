module

public import Gray.FoldLayers
public import Gray.FoldTree

/-!
# Merging cycles along the auxiliary tree by exchanges in squares
-/

@[expose] public section

namespace GrayFold.Ports

open CycleLists Splicing SimpleGraph

variable {W : Type*} {G : SimpleGraph W}

lemma breakCycle {S : Set W} {l : List W} {a b : W}
    (hl : IsCycOn G S l) (hab : s(a,b) ∈ cE l) :
    ∃ P, IsPathOn G S P ∧ P.head? = some a ∧ P.getLast? = some b ∧
      (∀ e ∈ pE P, e ∈ cE l) ∧ (∀ e ∈ cE l, e ≠ s(a,b) → e ∈ pE P) := by
  obtain ⟨m,r,hm,he,h | h⟩ := exists_rotation hl hab
  · subst m
    have hp : IsPathOn G S (b :: (r ++ [a])) :=
      ⟨hm.nodup,hm.mem,hm.chain.left_of_append⟩
    refine ⟨_,hp.reverse,by simp,by rw [List.getLast?_reverse]; rfl,?_,?_⟩
    · intro e h
      rw [pE_reverse,List.mem_reverse] at h
      rw [← he e,cE_cons_append]
      exact List.mem_append_left _ h
    · intro e h hn
      rw [← he e,cE_cons_append,List.mem_append,List.mem_singleton] at h
      rw [pE_reverse,List.mem_reverse]
      exact h.resolve_right hn
  · subst m
    have hp : IsPathOn G S (a :: (r ++ [b])) :=
      ⟨hm.nodup,hm.mem,hm.chain.left_of_append⟩
    refine ⟨_,hp,rfl,by simp [List.getLast?_cons,List.getLast?_append],?_,?_⟩
    · intro e h
      rw [← he e,cE_cons_append]
      exact List.mem_append_left _ h
    · intro e h hn
      rw [← he e,cE_cons_append,List.mem_append,List.mem_singleton] at h
      exact h.resolve_right (fun h => hn (h.trans Sym2.eq_swap))

variable {N E : Type*}

namespace Forest

structure Plan (T : Forest N E) (G : SimpleGraph W) where
  a : E → W
  b : E → W
  p : E → W
  q : E → W
  left : ∀ e, G.Adj (a e) (p e)
  right : ∀ e, G.Adj (q e) (b e)

variable {T : Forest N E} (D : Plan T G)

def Plan.outEdge (e : E) := s(D.a e, D.b e)

def Plan.inEdge (e : E) := s(D.p e, D.q e)

def Plan.joins (e : E) (z : Sym2 W) :=
  z = s(D.a e,D.p e) ∨ z = s(D.q e,D.b e)

def Plan.survives (z : Sym2 W) :=
  ∀ e, z ≠ D.outEdge e ∧ z ≠ D.inEdge e

structure Available (S : N → Set W) (C : N → List W) : Prop where
  cycle : ∀ v, IsCycOn G (S v) (C v)
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  cover : ∀ x, ∃ v, x ∈ S v
  src : ∀ e, D.outEdge e ∈ cE (C (T.src e))
  dst : ∀ e, D.inEdge e ∈ cE (C (T.dst e))
  distinct : Function.Injective D.outEdge
  compatible : ∀ e f, T.src e = T.dst f → D.outEdge e ≠ D.inEdge f

structure Stage (S : N → Set W) (C : N → List W) (B : Finset N) (l : List W) : Prop where
  cycle : IsCycOn G {x | ∃ v ∈ B, x ∈ S v} l
  future : ∀ e, T.src e ∈ B → T.dst e ∉ B → D.outEdge e ∈ cE l
  keep : ∀ v ∈ B, ∀ z ∈ cE (C v), D.survives z → z ∈ cE l
  bridges : ∀ e, T.dst e ∈ B → ∀ z, D.joins e z → z ∈ cE l
  only : ∀ z ∈ cE l, (∃ v ∈ B, z ∈ cE (C v)) ∨ ∃ e, T.dst e ∈ B ∧ D.joins e z

variable {S : N → Set W} {C : N → List W}

lemma grow [DecidableEq N] (ha : Available D S C)
    (hj : ∀ e z, D.joins e z → D.survives z)
    {B : Finset N} {l : List W} (hl : Stage D S C B l)
    (e : E) (he : T.src e ∈ B) (hn : T.dst e ∉ B) :
    ∃ l', Stage D S C (insert (T.dst e) B) l' := by
  obtain ⟨P,hP,hp,hq,hsub,hretain⟩ := breakCycle (ha.cycle _) (ha.dst e)
  have hd : Disjoint {x | ∃ v ∈ B, x ∈ S v} (S (T.dst e)) := by
    rw [Set.disjoint_left]
    rintro x ⟨v,hv,hx⟩ h
    exact Set.disjoint_left.mp (ha.disjoint v (T.dst e) (fun h => hn (h ▸ hv))) hx h
  obtain ⟨l',hc,honly,hkeep,hnew,hleft,hright⟩ := insertBridges hl.cycle
    (hl.future e he hn) hP hp hq hd (D.left e) (D.right e)
  refine ⟨l',?_,?_,?_,?_,?_⟩
  · convert hc using 1
    ext x
    simp only [Set.mem_ofPred_eq,Finset.mem_insert,Set.mem_union]
    constructor
    · rintro ⟨v,hv|hv,hx⟩
      · exact Or.inr (hv ▸ hx)
      · exact Or.inl ⟨v,hv,hx⟩
    · rintro (⟨v,hv,hx⟩ | hx)
      · exact ⟨v,Or.inr hv,hx⟩
      · exact ⟨_,Or.inl rfl,hx⟩
  · intro f hf hnot
    rw [Finset.mem_insert,not_or] at hnot
    rcases Finset.mem_insert.mp hf with h | h
    · apply hnew
      apply hretain _ _ (ha.compatible _ _ h)
      rw [← h]
      exact ha.src f
    · exact hkeep _ (hl.future f h hnot.2) (fun hh => hnot.1 (congrArg T.dst (ha.distinct hh)))
  · intro v hv z hz hs
    rcases Finset.mem_insert.mp hv with h | h
    · subst v
      exact hnew _ (hretain z hz (hs e).2)
    · exact hkeep _ (hl.keep v h z hz hs) (hs e).1
  · intro f hf z hz
    rcases Finset.mem_insert.mp hf with h | h
    · obtain rfl := T.unique h
      rcases hz with rfl | rfl
      · exact hleft
      · exact hright
    · exact hkeep _ (hl.bridges f h z hz) (hj f z hz e).1
  · intro z hz
    rcases honly _ hz with h | h | h | h
    · rcases hl.only z h with ⟨v,hv,hm⟩ | ⟨f,hf,hj⟩
      · exact Or.inl ⟨v,Finset.mem_insert_of_mem hv,hm⟩
      · exact Or.inr ⟨f,Finset.mem_insert_of_mem hf,hj⟩
    · exact Or.inr ⟨e,Finset.mem_insert_self _ _,Or.inl h⟩
    · exact Or.inr ⟨e,Finset.mem_insert_self _ _,Or.inr h⟩
    · exact Or.inl ⟨_,Finset.mem_insert_self _ _,hsub z h⟩

theorem switchTree [Fintype N] (ha : Available D S C)
    (hj : ∀ e z, D.joins e z → D.survives z)
    (root : N) (hr : ∀ e, T.dst e ≠ root)
    (parent : ∀ v, v ≠ root → ∃ e, T.dst e = v) :
    ∃ l, IsCycOn G Set.univ l ∧
      ∀ z, D.survives z → (z ∈ cE l ↔ (∃ v, z ∈ cE (C v)) ∨ ∃ e, D.joins e z) := by
  classical
  have aux : ∀ B : Finset N, root ∈ B → (∀ e, T.dst e ∈ B → T.src e ∈ B) →
      ∃ l, Stage D S C B l := by
    intro B
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      intro hb hclosed
      by_cases h : (B.erase root).Nonempty
      · obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image (B.erase root) T.rank h
        obtain ⟨hvr,hvb⟩ := Finset.mem_erase.mp hv
        obtain ⟨e,he⟩ := parent v hvr
        subst v
        have hsmall : B.erase (T.dst e) ⊂ B := Finset.erase_ssubset hvb
        have hp : ∀ f, T.dst f ∈ B.erase (T.dst e) → T.src f ∈ B.erase (T.dst e) := by
          intro f hf
          have hm := (Finset.mem_erase.mp hf).2
          refine Finset.mem_erase.mpr ⟨?_,hclosed f hm⟩
          intro h
          have hlt := T.inc f
          rw [h] at hlt
          exact (not_lt_of_ge (hmax _ (Finset.mem_erase.mpr ⟨hr f,hm⟩))) hlt
        obtain ⟨l,hl⟩ := ih _ hsmall (Finset.mem_erase.mpr ⟨hvr.symm,hb⟩) hp
        have hsrc : T.src e ∈ B.erase (T.dst e) :=
          Finset.mem_erase.mpr ⟨fun h => (T.inc e).ne (congrArg T.rank h),hclosed e hvb⟩
        simpa only [Finset.insert_erase hvb] using
          grow D ha hj hl e hsrc (Finset.notMem_erase _ _)
      · have hb' : B = {root} := by
          ext x
          rw [Finset.mem_singleton]
          exact ⟨fun hx => Classical.byContradiction fun hn => h ⟨x,Finset.mem_erase.mpr ⟨hn,hx⟩⟩,
            fun he => he.symm ▸ hb⟩
        subst B
        refine ⟨C root,?_,?_,?_,?_,?_⟩
        · simpa using ha.cycle root
        · intro e he _
          have := ha.src e
          rwa [Finset.mem_singleton.mp he] at this
        · intro v hv z hz _
          rwa [Finset.mem_singleton.mp hv] at hz
        · intro e he
          exact (hr e (Finset.mem_singleton.mp he)).elim
        · exact fun z hz => Or.inl ⟨_,Finset.mem_singleton_self _,hz⟩
  obtain ⟨l,hl⟩ := aux Finset.univ (Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
  have he : {x | ∃ v ∈ (Finset.univ : Finset N), x ∈ S v} = Set.univ := by
    ext x
    simp [ha.cover x]
  refine ⟨l,he ▸ hl.cycle,fun z hs => ⟨fun h => ?_,fun h => ?_⟩⟩
  · simpa using hl.only z h
  · rcases h with ⟨v,hv⟩ | ⟨e,hj⟩
    · exact hl.keep v (Finset.mem_univ _) z hv hs
    · exact hl.bridges e (Finset.mem_univ _) z hj

variable {V : Type*} {X : SimpleGraph V} (u v : E → V) (c : E → Layer)
    (hadj : ∀ e, X.Adj (u e) (v e))

def squarePlan (T : Forest N E) (hadj : ∀ e, X.Adj (u e) (v e)) :
    Plan T (X □ cycleGraph 4) where
  a e := (u e,c e)
  b e := (u e,c e + 1)
  p e := (v e,c e)
  q e := (v e,c e + 1)
  left e := by simp [hadj e]
  right e := by simp [(hadj e).symm]

lemma horizontalSurvives [DecidableEq V] (k : Layer) (z : Sym2 V) :
    (squarePlan u v c T hadj).survives (Sym2.map (·,k) z) := by
  intro e
  exact ⟨horizontal_ne (colourAdj (c e)).ne _ _ _ _,horizontal_ne (colourAdj (c e)).ne _ _ _ _⟩

lemma horizontalJoins [DecidableEq V] (k : Layer) (z : Sym2 V) (e : E) :
    (squarePlan u v c T hadj).joins e (Sym2.map (·,k) z) ↔
      z = s(u e,v e) ∧ k ∈ colourEdge (c e) := by
  rw [colourEdge,Sym2.mem_iff]
  constructor
  · rintro (h|h)
    · obtain ⟨h1,h2⟩ := map_layer_inj (k' := c e) (e' := s(u e,v e)) h
      exact ⟨h2,Or.inl h1⟩
    · obtain ⟨h1,h2⟩ := map_layer_inj (k' := c e + 1) (e' := s(v e,u e)) h
      exact ⟨h2.trans Sym2.eq_swap,Or.inr h1⟩
  · rintro ⟨rfl,rfl|rfl⟩
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap

theorem squareSwitch [Fintype N] [DecidableEq V]
    {S : N → Set (V × Layer)} {C : N → List (V × Layer)}
    (ha : Available (squarePlan u v c T hadj) S C)
    (root : N) (hr : ∀ e, T.dst e ≠ root)
    (parent : ∀ n, n ≠ root → ∃ e, T.dst e = n) :
    ∃ H ∈ hamCycleSet (X □ cycleGraph 4), ∀ k : Layer, ∀ z : Sym2 V,
      Sym2.map (·,k) z ∈ H ↔ (∃ n, Sym2.map (·,k) z ∈ cE (C n)) ∨
        ∃ e, z = s(u e,v e) ∧ k ∈ colourEdge (c e) := by
  have hj : ∀ e z, (squarePlan u v c T hadj).joins e z →
      (squarePlan u v c T hadj).survives z := by
    intro e z hz
    rcases hz with rfl | rfl
    · exact horizontalSurvives u v c hadj (c e) s(u e,v e)
    · exact horizontalSurvives u v c hadj (c e + 1) s(v e,u e)
  obtain ⟨l,hl,hread⟩ := switchTree _ ha hj root hr parent
  refine ⟨_,⟨l,hl,rfl⟩,fun k z => ?_⟩
  rw [List.mem_toFinset, hread _ (horizontalSurvives u v c hadj k z)]
  simp only [horizontalJoins]

end Forest

end GrayFold.Ports
