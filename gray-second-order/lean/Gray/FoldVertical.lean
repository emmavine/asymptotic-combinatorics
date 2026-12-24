module

public import Gray.FoldSample

/-!
# Counting the vertical edges of a joined cycle
-/

@[expose] public section

namespace GrayFold.Vertical

open CycleLists Splicing LadderCycle ProductBound SimpleGraph

variable {W V I : Type*}

def mass (w : Sym2 W → ℕ) (es : List (Sym2 W)) : ℕ := (es.map w).sum

@[simp] lemma mass_nil (w : Sym2 W → ℕ) : mass w [] = 0 := rfl
@[simp] lemma mass_cons (w : Sym2 W → ℕ) (e : Sym2 W) (es : List (Sym2 W)) :
    mass w (e :: es) = w e + mass w es := by simp [mass]
@[simp] lemma mass_append (w : Sym2 W → ℕ) (l r : List (Sym2 W)) :
    mass w (l ++ r) = mass w l + mass w r := by simp [mass]
@[simp] lemma mass_rev (w : Sym2 W → ℕ) (l : List (Sym2 W)) :
    mass w l.reverse = mass w l := by simp [mass]

lemma pathJoin (w : Sym2 W → ℕ) {l r : List W} {a b : W}
    (ha : l.getLast? = some a) (hb : r.head? = some b) :
    mass w (pE (l ++ r)) = mass w (pE l) + w s(a,b) + mass w (pE r) := by
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hb
  rw [List.append_assoc,List.singleton_append,pE_append_two,mass_append,mass_cons,add_assoc]

lemma wrapMass (w : Sym2 W → ℕ) {P : List W} {a b p q : W} {r : List W}
    (hp : P.head? = some p) (hq : P.getLast? = some q) :
    mass w (cE ((b :: (r ++ [a])) ++ P)) + w s(a,b) =
      mass w (cE (b :: (r ++ [a]))) + w s(a,p) + mass w (pE P) + w s(q,b) := by
  have hh : (b :: (r ++ [a]) ++ P).getLast? = some q := by
    rw [List.getLast?_append,hq]; rfl
  have hl : (b :: (r ++ [a])).getLast? = some a := by
    simp [List.getLast?_cons,List.getLast?_append]
  rw [cE,show (b :: (r ++ [a]) ++ P).take 1 = [b] from rfl,
    pathJoin w hh (b := b) rfl,pathJoin w hl hp,cE_cons_append]
  simp
  omega

lemma rotated {l m : List W} {G : SimpleGraph W} {S : Set W}
    (hl : IsCycOn G S l) (hm : IsCycOn G S m)
    (he : ∀ e, e ∈ cE m ↔ e ∈ cE l) (w : Sym2 W → ℕ) :
    mass w (cE m) = mass w (cE l) := by
  have hp := List.perm_ext_iff_of_nodup (cycleNodup hm.nodup hm.len)
    (cycleNodup hl.nodup hl.len)
  exact ((hp.mpr he).map w).sum_eq

theorem insertMass {G : SimpleGraph W} {S T : Set W} {l P : List W} {a b p q : W}
    (hl : IsCycOn G S l) (hab : s(a, b) ∈ cE l) (hP : IsPathOn G T P)
    (hp : P.head? = some p) (hq : P.getLast? = some q) (hdisj : Disjoint S T)
    (hap : G.Adj a p) (hqb : G.Adj q b) :
    ∃ l', IsCycOn G (S ∪ T) l' ∧
      (∀ e ∈ cE l', e ∈ cE l ∨ e = s(a, p) ∨ e = s(q, b) ∨ e ∈ pE P) ∧
      (∀ e ∈ cE l, e ≠ s(a, b) → e ∈ cE l') ∧
      (∀ e ∈ pE P, e ∈ cE l') ∧
      (∀ w : Sym2 W → ℕ, mass w (cE l') + w s(a,b) =
        mass w (cE l) + w s(a,p) + mass w (pE P) + w s(q,b)) := by
  obtain ⟨l₁, r, hl₁, hE, hform | hform⟩ := exists_rotation hl hab
  · subst hform
    have hcl := cE_cons_append b r a
    obtain ⟨hc, hEe⟩ := insert_wrap hl₁ hP hp hq hdisj hap hqb
    refine ⟨_, hc, fun e he => ?_, fun e he hne => ?_, fun e he => ?_, ?_⟩
    · rcases (hEe e).mp he with h | h | h | h
      · left; rw [← hE e, hcl]; exact List.mem_append_left _ h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [← hE e, hcl, List.mem_append, List.mem_singleton] at he
      rcases he with h | h
      · exact (hEe e).mpr (Or.inl h)
      · exact absurd h hne
    · exact (hEe e).mpr (Or.inr (Or.inr (Or.inl he)))
    · intro w
      rw [← rotated hl hl₁ hE w]
      exact wrapMass w hp hq
  · subst hform
    have hcl := cE_cons_append a r b
    have hp' : P.reverse.head? = some q := by rw [List.head?_reverse, hq]
    have hq' : P.reverse.getLast? = some p := by rw [List.getLast?_reverse, hp]
    obtain ⟨hc, hEe⟩ := insert_wrap hl₁ hP.reverse hp' hq' hdisj hqb.symm hap.symm
    refine ⟨_, hc, fun e he => ?_, fun e he hne => ?_, fun e he => ?_, ?_⟩
    · rcases (hEe e).mp he with h | h | h | h
      · left; rw [← hE e, hcl]; exact List.mem_append_left _ h
      · right; right; left; rw [h, Sym2.eq_swap]
      · rw [pE_reverse, List.mem_reverse] at h; exact Or.inr (Or.inr (Or.inr h))
      · right; left; rw [h, Sym2.eq_swap]
    · rw [← hE e, hcl, List.mem_append, List.mem_singleton] at he
      rcases he with h | h
      · exact (hEe e).mpr (Or.inl h)
      · exact absurd (h.trans Sym2.eq_swap) hne
    · refine (hEe e).mpr (Or.inr (Or.inr (Or.inl ?_)))
      rw [pE_reverse, List.mem_reverse]; exact he
    · intro w
      rw [← rotated hl hl₁ hE w]
      have h := wrapMass w (a := b) (b := a) (r := r) hp' hq'
      rw [pE_reverse,mass_rev,Sym2.eq_swap (a := b) (b := a),
        Sym2.eq_swap (a := b) (b := q),Sym2.eq_swap (a := p) (b := a)] at h
      omega

def liftWeight (w : Sym2 I → ℕ) (e : Sym2 (V × I)) := w (Sym2.map Prod.snd e)

lemma horizontal (w : Sym2 I → ℕ) (hw : ∀ i, w s(i,i) = 0)
    (k : I) (l : List V) :
    mass (liftWeight w) (pE (l.map (·,k))) = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      simp only [List.map_cons,pE_cons_cons,mass_cons,liftWeight,Sym2.map_mk,hw,zero_add] at ih ⊢
      exact ih

variable [DecidableEq V] [DecidableEq I]
variable {X : SimpleGraph V} {Λ : SimpleGraph I} {U : Finset V} {pt : V → V}

omit [DecidableEq V] [DecidableEq I] in
lemma blockMass (w : Sym2 I → ℕ) (hw : ∀ i, w s(i,i) = 0)
    (c : I → PathCover X U pt) (u : V) (hu : u ∈ U) (q : I × I) :
    mass (liftWeight w) (pE (block c u q)) = w s(q.1,q.2) := by
  have ha : (((c q.1).path u).map (·,q.1)).getLast? = some (pt u,q.1) := by
    rw [List.getLast?_map,(c q.1).last u hu]; rfl
  have hb : (((c q.2).path u).reverse.map (·,q.2)).head? = some (pt u,q.2) := by
    rw [List.head?_map,List.head?_reverse,(c q.2).last u hu]; rfl
  rw [block,List.append_eq,pathJoin _ ha hb,horizontal w hw,horizontal w hw,zero_add,add_zero]
  rfl

lemma zigMass (w : Sym2 I → ℕ) (hw : ∀ i, w s(i,i) = 0)
    (c : I → PathCover X U pt) (u : V) (hu : u ∈ U) :
    ∀ lp, (flat lp).IsChain Λ.Adj →
      mass (liftWeight w) (pE (zig c u lp)) = mass w (pE (flat lp))
  | [],_ => by simp
  | [q],_ => by simp [blockMass w hw c u hu]
  | q :: q' :: lp,h => by
    rw [flat_cons,List.isChain_cons_cons] at h
    have hh := (block_spec (c := c) hu h.1).2.2
    have ht := (zig_spec (c := c) hu (q' :: lp) (by simp) h.2.tail).2.1
    rw [zig_cons,pathJoin _ hh ht,blockMass w hw c u hu,
      zigMass w hw c u hu (q' :: lp) h.2.tail,add_assoc]
    rfl

def detour (lp : List (I × I)) (α β : I) := (α :: flat lp) ++ [β]

lemma detourMass (w : Sym2 I → ℕ) {lp : List (I × I)} (hne : lp ≠ []) (α β : I) :
    mass w (pE (detour lp α β)) = w s(α,(lp.head hne).1) + mass w (pE (flat lp)) +
      w s((lp.getLast hne).2,β) := by
  have hh := flat_head lp hne
  have ht := flat_getLast lp hne
  have hlast : (α :: flat lp).getLast? = some (lp.getLast hne).2 := by
    simp [List.getLast?_cons,ht]
  rw [detour,pathJoin w hlast (b := β) rfl]
  obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp hh
  rw [hr,pE_cons_cons,mass_cons,pE_single,mass_nil,add_zero]

def Accounting (lp : List (I × I)) (α β : I) (C0 l : List (V × I)) (n : ℕ) :=
  ∀ w : Sym2 I → ℕ, (∀ i, w s(i,i) = 0) →
    mass (liftWeight w) (cE l) + n * w s(α,β) =
    mass (liftWeight w) (cE C0) + n * mass w (pE (detour lp α β))

theorem spliceMass (c : I → PathCover X U pt) {I0 : Set I} {α β : I}
    (hneAB : α ≠ β) (hα : α ∈ I0) (hβ : β ∈ I0)
    {C0 : List (V × I)} (hC0 : IsCycOn (X □ Λ) {p | p.2 ∈ I0} C0)
    (hrung : ∀ u ∈ U, s((u, α), (u, β)) ∈ cE C0)
    {lp : List (I × I)} (hne : lp ≠ []) (hnd : (flat lp).Nodup)
    (hch : (flat lp).IsChain Λ.Adj)
    (hfirst : Λ.Adj α (lp.head hne).1) (hlast : Λ.Adj (lp.getLast hne).2 β)
    (hlayers : ∀ i, i ∈ flat lp ↔ i ∉ I0) :
    ∃ l, IsCycOn (X □ Λ) Set.univ l ∧
      Accounting lp α β C0 l U.card ∧
      (∀ k ∈ I0, ∀ e : Sym2 V, Sym2.map (·, k) e ∈ cE l ↔ Sym2.map (·, k) e ∈ cE C0) ∧
      (∀ k ∈ flat lp, ∀ e' : Sym2 V, Sym2.map (·, k) e' ∈ cE l ↔ e' ∈ (c k).edges) := by
  have key : ∀ U' : Finset V, U' ⊆ U → ∃ l,
      IsCycOn (X □ Λ) ({p | p.2 ∈ I0} ∪ {p | ∃ u ∈ U', p ∈ zig c u lp}) l ∧
      Accounting lp α β C0 l U'.card ∧
      (∀ e ∈ cE l, e ∈ cE C0 ∨ ∃ u ∈ U', e = s((u, α), (u, (lp.head hne).1)) ∨
          e = s((u, (lp.getLast hne).2), (u, β)) ∨ e ∈ pE (zig c u lp)) ∧
      (∀ u ∈ U, u ∉ U' → s((u, α), (u, β)) ∈ cE l) ∧
      (∀ k : I, ∀ e : Sym2 V, Sym2.map (·, k) e ∈ cE C0 → Sym2.map (·, k) e ∈ cE l) ∧
      (∀ u ∈ U', ∀ e ∈ pE (zig c u lp), e ∈ cE l) := by
    intro U'
    induction U' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨C0, by simpa using hC0, by simp [Accounting], fun e he => Or.inl he, fun u hu _ => hrung u hu, fun _ _ h => h, by simp⟩
    | insert u U' hu ih =>
      intro hsub
      have huU : u ∈ U := hsub (Finset.mem_insert_self u U')
      obtain ⟨l, hl, hm, hE, hR, hK, hZ⟩ := ih ((Finset.subset_insert u U').trans hsub)
      obtain ⟨z1, z2, z3⟩ := zig_spec (c := c) huU lp hne hch
      have hP : IsPathOn (X □ Λ) {p | p ∈ zig c u lp} (zig c u lp) :=
        ⟨nodup_zig huU hnd, fun w => Iff.rfl, z1⟩
      have hdisj : Disjoint ({p : V × I | p.2 ∈ I0} ∪ {p | ∃ u' ∈ U', p ∈ zig c u' lp})
          {p | p ∈ zig c u lp} := by
        rw [Set.disjoint_left]
        rintro ⟨x, k⟩ h1 h2
        simp only [Set.mem_ofPred_eq, mem_zig] at h2
        rcases h1 with h1 | ⟨u', hu', h1⟩
        · exact (hlayers k).mp h2.1 h1
        · rw [mem_zig] at h1
          have hne' : u' ≠ u := fun h => hu (h ▸ hu')
          exact (c k).disj u' (hsub (Finset.mem_insert_of_mem hu')) u huU hne' x h1.2 h2.2
      have hap : (X □ Λ).Adj (u, α) (u, (lp.head hne).1) := by simp [boxProd_adj, hfirst]
      have hqb : (X □ Λ).Adj (u, (lp.getLast hne).2) (u, β) := by simp [boxProd_adj, hlast]
      obtain ⟨l', hl', hE', hkeep, hnew, hadd⟩ := insertMass hl (hR u huU hu) hP z2 z3 hdisj hap hqb
      refine ⟨l', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · convert hl' using 1
        ext p
        simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert]
        constructor
        · rintro (h | ⟨u', rfl | hu', h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨u', hu', h⟩)
        · rintro ((h | ⟨u', hu', h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨u', Or.inr hu', h⟩
          · exact Or.inr ⟨u, Or.inl rfl, h⟩
      · intro w hw
        have h := hadd (liftWeight w)
        rw [zigMass w hw c u huU lp hch] at h
        change mass (liftWeight w) (cE l') + w s(α,β) =
          mass (liftWeight w) (cE l) + w s(α,(lp.head hne).1) +
            mass w (pE (flat lp)) + w s((lp.getLast hne).2,β) at h
        rw [Finset.card_insert_of_notMem hu,add_mul,add_mul,one_mul,one_mul]
        have hstep := detourMass w hne α β
        have hprev := hm w hw
        omega
      · intro e he
        rcases hE' e he with h | h | h | h
        · rcases hE e h with h' | ⟨u', hu', h'⟩
          · exact Or.inl h'
          · exact Or.inr ⟨u', Finset.mem_insert_of_mem hu', h'⟩
        · exact Or.inr ⟨u, Finset.mem_insert_self u U', Or.inl h⟩
        · exact Or.inr ⟨u, Finset.mem_insert_self u U', Or.inr (Or.inl h)⟩
        · exact Or.inr ⟨u, Finset.mem_insert_self u U', Or.inr (Or.inr h)⟩
      · intro u'' hu'' hnot
        rw [Finset.mem_insert, not_or] at hnot
        refine hkeep _ (hR u'' hu'' hnot.2) ?_
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hnot.1 (congrArg Prod.fst h1)
        · exact hnot.1 (congrArg Prod.fst h1)
      · exact fun k e h => hkeep _ (hK k e h) (horizontal_ne hneAB _ _ _ _)
      · intro u' hu' e he
        rw [Finset.mem_insert] at hu'
        rcases hu' with rfl | hu'
        · exact hnew e he
        · refine hkeep e (hZ u' hu' e he) ?_
          intro h
          subst h
          have hmem : ((u, α) : V × I) ∈ zig c u' lp := mem_of_mem_pE he (Sym2.mem_mk_left _ _)
          rw [mem_zig] at hmem
          exact (hlayers α).mp hmem.1 hα
  obtain ⟨l, hl, hm, hE, -, hK, hZ⟩ := key U subset_rfl
  have huniv : ({p : V × I | p.2 ∈ I0} ∪ {p | ∃ u ∈ U, p ∈ zig c u lp}) = Set.univ := by
    ext ⟨x, k⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hk : k ∈ I0
    · exact Or.inl hk
    · obtain ⟨u, hu, hx⟩ := (c k).cover x
      exact Or.inr ⟨u, hu, mem_zig.mpr ⟨(hlayers k).mpr hk, hx⟩⟩
  refine ⟨l, huniv ▸ hl, hm, ?_, fun k hk e' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · intro k hk e
    refine ⟨fun h => ?_, hK k e⟩
    rcases hE _ h with h | ⟨u, hu, h | h | h⟩
    · exact h
    · exact (horizontal_ne hfirst.ne _ _ _ _ h).elim
    · exact (horizontal_ne hlast.ne _ _ _ _ h).elim
    · obtain ⟨x, hx⟩ : ∃ x, x ∈ e := by
        induction e using Sym2.ind with
        | h x y => exact ⟨x, Sym2.mem_mk_left _ _⟩
      have hm : (x, k) ∈ zig c u lp := mem_of_mem_pE h (Sym2.mem_map.mpr ⟨x, hx, rfl⟩)
      exact ((hlayers k).mp (mem_zig.mp hm).1 hk).elim
  · have hk0 : k ∉ I0 := (hlayers k).mp hk
    obtain ⟨a0, ha0⟩ : ∃ a, a ∈ e' := by
      induction e' using Sym2.ind with
      | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩
    have hpt : ((a0, k) : V × I) ∈ Sym2.map (·, k) e' := Sym2.mem_map.mpr ⟨a0, ha0, rfl⟩
    rcases hE _ h with h' | ⟨u, hu, h' | h' | h'⟩
    · have h1 : ((a0, k) : V × I) ∈ C0 ++ C0.take 1 := mem_of_mem_pE h' hpt
      rw [List.mem_append] at h1
      have h2 : ((a0, k) : V × I) ∈ C0 := h1.elim id (fun h => List.mem_of_mem_take h)
      exact (hk0 ((hC0.mem _).mp h2)).elim
    · have h1 : ((u, α) : V × I) ∈ Sym2.map (·, k) e' := h' ▸ Sym2.mem_mk_left _ _
      have h2 : α = k := layer_of_mem_map h1
      exact (hk0 (h2 ▸ hα)).elim
    · have h1 : ((u, β) : V × I) ∈ Sym2.map (·, k) e' := h' ▸ Sym2.mem_mk_right _ _
      have h2 : β = k := layer_of_mem_map h1
      exact (hk0 (h2 ▸ hβ)).elim
    · rcases mem_pE_zig (c := c) hu lp hch _ h' with ⟨k', hk', e'', he'', heq⟩ |
        ⟨x, i, j, hij, heq⟩
      · obtain ⟨rfl, rfl⟩ := map_layer_inj heq
        exact Finset.mem_biUnion.mpr ⟨u, hu, List.mem_toFinset.mpr he''⟩
      · have h1 : ((x, i) : V × I) ∈ Sym2.map (·, k) e' := heq ▸ Sym2.mem_mk_left _ _
        have h2 : ((x, j) : V × I) ∈ Sym2.map (·, k) e' := heq ▸ Sym2.mem_mk_right _ _
        have hi : i = k := layer_of_mem_map h1
        have hj : j = k := layer_of_mem_map h2
        subst hi hj
        exact absurd hij (Λ.irrefl)
  · obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.mp h
    exact hZ u hu _ (pE_zig_of_mem lp k hk e' (List.mem_toFinset.mp he))

end GrayFold.Vertical
