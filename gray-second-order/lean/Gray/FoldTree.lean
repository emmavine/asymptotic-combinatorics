module

public import Gray.FoldPorts

/-!
# Colouring the edges of the auxiliary tree
-/

@[expose] public section

namespace GrayFold.Ports

open SimpleGraph

def colourEdge (i : Layer) := s(i, i + 1)

lemma colourAdj : ∀ i : Layer, (cycleGraph 4).Adj i (i + 1) := by decide

lemma distinctColours : Function.Injective colourEdge := by
  unfold Function.Injective
  decide

def pairing (i : Layer) := decide (i.val % 2 = 1)

lemma pairedColour : ∀ i : Layer, mate (pairing i) i = i + 1 := by decide

lemma spareColour : ∀ a c : Layer, ∃ i : Layer, a ∈ colourEdge i ∧ i ≠ c := by decide

variable {E N : Type*}

lemma markColours [Finite E] (s : Set E) (hd : s.ncard ≤ 4) (special : Set E)
    (hs : (s ∩ special).Subsingleton) (a : Layer)
    (incoming : Set E) (hi : incoming ⊆ s) (hu : incoming.Subsingleton)
    (old : E → Layer) (ho : ∀ e ∈ incoming, e ∈ special → a ∈ colourEdge (old e)) :
    ∃ c : E → Layer, s.InjOn c ∧ Set.EqOn c old incoming ∧
      ∀ e ∈ s, e ∈ special → a ∈ colourEdge (c e) := by
  classical
  let : Fintype s := Fintype.ofFinite _
  obtain ⟨f⟩ : Nonempty (s ↪ Layer) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
    simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using hd
  let c : E → Layer := fun e => if h : e ∈ s then f ⟨e,h⟩ else 0
  have hc : s.InjOn c := by
    intro x hx y hy he
    simp [c,hx,hy] at he
    exact he
  obtain ⟨g,hg,hgo⟩ : ∃ g : E → Layer, s.InjOn g ∧ Set.EqOn g old incoming := by
    by_cases h : incoming.Nonempty
    · obtain ⟨e,he⟩ := h
      let τ := Equiv.swap (c e) (old e)
      refine ⟨τ ∘ c, fun _ hx _ hy heq => hc hx hy (τ.injective heq), ?_⟩
      intro i hi'
      rw [hu hi' he]
      exact Equiv.swap_apply_left _ _
    · exact ⟨c,hc,fun i hi' => (h ⟨i,hi'⟩).elim⟩
  by_cases h : ∀ e ∈ s, e ∈ special → a ∈ colourEdge (g e)
  · exact ⟨g,hg,hgo,h⟩
  push Not at h
  obtain ⟨e,he,hsp,hbad⟩ := h
  have hn : e ∉ incoming := fun h => hbad (hgo h ▸ ho e h hsp)
  obtain ⟨j,hj,hji⟩ : ∃ j, a ∈ colourEdge j ∧ ∀ i ∈ incoming, j ≠ g i := by
    by_cases h : incoming.Nonempty
    · obtain ⟨i,hi'⟩ := h
      obtain ⟨j,hj,hne⟩ := spareColour a (g i)
      exact ⟨j,hj,fun i' hi'' => by rw [hu hi'' hi']; exact hne⟩
    · obtain ⟨j,hj,-⟩ := spareColour a 0
      exact ⟨j,hj,fun i hi' => (h ⟨i,hi'⟩).elim⟩
  let τ := Equiv.swap (g e) j
  refine ⟨τ ∘ g, fun _ hx _ hy heq => hg hx hy (τ.injective heq), ?_, ?_⟩
  · intro i hi'
    have hne : g i ≠ g e := fun h => hn (hg (hi hi') he h ▸ hi')
    exact (Equiv.swap_apply_of_ne_of_ne hne (hji i hi').symm).trans (hgo hi')
  · intro i hi' his
    rw [hs (show i ∈ s ∩ special from ⟨hi',his⟩) ⟨he,hsp⟩]
    simpa [τ] using hj

lemma componentColours {P : Type*} [Fintype P] (M : Pairings P)
    (s : Set E) (contact : s → P) (incoming : Set E)
    (hi : incoming ⊆ s) (hu : incoming.Subsingleton) (old : E → Layer) :
    ∃ (c : E → Layer) (d : P → Bool), Set.EqOn c old incoming ∧
      (∀ x y i j, Circuit M d (x,i) (y,j) ↔ Linked M x y) ∧
      ∀ e : s, pairing (c e) = d (contact e) := by
  classical
  obtain ⟨d,hc,hpres⟩ : ∃ d : P → Bool,
      (∀ x y i j, Circuit M d (x,i) (y,j) ↔ Linked M x y) ∧
      ∀ e : s, e.val ∈ incoming → pairing (old e) = d (contact e) := by
    by_cases h : incoming.Nonempty
    · obtain ⟨e,he⟩ := h
      let i : s := ⟨e,hi he⟩
      have hs : Sparse M {contact i} := fun _ hx _ hy _ => hx.trans (Eq.symm hy)
      obtain ⟨d,hpres,hc⟩ := oneCircuit M hs (fun _ => pairing (old e))
      refine ⟨d,hc,fun j hj => ?_⟩
      rw [show j = i from Subtype.ext (hu hj he)]
      exact (hpres (Set.mem_singleton _)).symm
    · have hs : Sparse M ∅ := by simp [Sparse]
      obtain ⟨d,-,hc⟩ := oneCircuit M hs (fun _ => false)
      exact ⟨d,hc,fun e he => (h ⟨e,he⟩).elim⟩
  let c : E → Layer := fun e => if e ∈ incoming then old e else
    if h : e ∈ s then (if d (contact ⟨e,h⟩) then 1 else 0) else 0
  refine ⟨c,d,fun e he => by simp [c,he],hc,?_⟩
  rintro ⟨e,he⟩
  by_cases h : e ∈ incoming
  · simpa [c,h] using hpres ⟨e,he⟩ h
  · cases hbit : d (contact ⟨e,he⟩) <;> simp [c,h,he,hbit,pairing]

structure Forest (N E : Type*) where
  src : E → N
  dst : E → N
  rank : N → ℕ
  inc : ∀ e, rank (src e) < rank (dst e)
  unique : Function.Injective dst

namespace Forest

variable (T : Forest N E)

def incident (v : N) : Set E := {e | T.src e = v ∨ T.dst e = v}

def incoming (v : N) : Set E := {e | T.dst e = v}

lemma incoming_sub (v : N) : T.incoming v ⊆ T.incident v :=
  fun _ h => Or.inr h

lemma incoming_unique (v : N) : (T.incoming v).Subsingleton :=
  fun _ h _ h' => T.unique (Eq.trans h (Eq.symm h'))

lemma propagate [Fintype N] (valid : E → Layer → Prop)
    (ok : N → (E → Layer) → Prop)
    (extend : ∀ v (old : E → Layer), (∀ e ∈ T.incoming v, valid e (old e)) →
      ∃ g, ok v g ∧ Set.EqOn g old (T.incoming v) ∧
        ∀ e ∈ T.incident v, valid e (g e)) :
    ∃ (g : N → E → Layer) (c : E → Layer), (∀ v, ok v (g v)) ∧
      (∀ v, Set.EqOn (g v) c (T.incident v)) ∧ ∀ e, valid e (c e) := by
  classical
  have aux : ∀ n : ℕ, ∃ g : N → E → Layer, ∀ v, T.rank v < n →
      ok v (g v) ∧ (∀ e ∈ T.incident v, valid e (g v e)) ∧
      ∀ e ∈ T.incoming v, g v e = g (T.src e) e := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ => 0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨f,hf⟩ := ih
      let old := fun e => f (T.src e) e
      have step : ∀ v, ∃ g : E → Layer,
          (T.rank v < n → g = f v) ∧
          (T.rank v ≤ n → ok v g ∧ (∀ e ∈ T.incident v, valid e (g e)) ∧
            Set.EqOn g old (T.incoming v)) := by
        intro v
        by_cases h : T.rank v < n
        · exact ⟨f v,fun _ => rfl,fun _ => ⟨(hf v h).1,(hf v h).2.1,
            fun e he => (hf v h).2.2 e he⟩⟩
        by_cases h' : T.rank v ≤ n
        · have hv : ∀ e ∈ T.incoming v, valid e (old e) := by
            intro e he
            have hl : T.rank (T.src e) < n := by
              have hh := T.inc e
              rw [show T.dst e = v from he] at hh
              omega
            exact (hf _ hl).2.1 e (Or.inl rfl)
          obtain ⟨g,hg,hgo,hgv⟩ := extend v old hv
          exact ⟨g,fun h0 => (h h0).elim,fun _ => ⟨hg,hgv,hgo⟩⟩
        · exact ⟨f v,fun _ => rfl,fun h0 => (h' h0).elim⟩
      choose g hkeep hnew using step
      refine ⟨g,fun v hv => ?_⟩
      obtain ⟨hg,hgv,hgo⟩ := hnew v (Nat.le_of_lt_succ hv)
      refine ⟨hg,hgv,fun e he => ?_⟩
      have hh := T.inc e
      rw [show T.dst e = v from he] at hh
      rw [hkeep (T.src e) (by omega)]
      exact hgo he
  obtain ⟨g,hg⟩ := aux (Finset.univ.sup T.rank + 1)
  have hall := fun v => hg v (Nat.lt_succ_of_le (Finset.le_sup (f := T.rank) (Finset.mem_univ v)))
  refine ⟨g, fun e => g (T.src e) e, fun v => (hall v).1, ?_,
    fun e => (hall (T.src e)).2.1 e (Or.inl rfl)⟩
  intro v e he
  rcases he with he | he
  · subst v; rfl
  · exact (hall v).2.2 e he

theorem colourTree [Fintype N] [Finite E]
    (nodes : Set N) (R : Set E) (a : Layer)
    (P : N → Type*) [∀ n, Fintype (P n)]
    (M : ∀ n, n ∉ nodes → Pairings (P n))
    (contact : ∀ n, n ∉ nodes → T.incident n → P n)
    (deg : ∀ n ∈ nodes, (T.incident n).ncard ≤ 4)
    (matchR : ∀ n ∈ nodes, (T.incident n ∩ R).Subsingleton)
    (markR : ∀ n, n ∉ nodes → ∀ e ∈ T.incident n, e ∉ R) :
    ∃ c : E → Layer, (∀ e ∈ R, a ∈ colourEdge (c e)) ∧
      (∀ n ∈ nodes, (T.incident n).InjOn (colourEdge ∘ c)) ∧
      ∀ n (h : n ∉ nodes), ∃ d : P n → Bool,
        (∀ x y i j, Circuit (M n h) d (x,i) (y,j) ↔ Linked (M n h) x y) ∧
        ∀ e : T.incident n, mate (d (contact n h e)) (c e) = c e + 1 := by
  classical
  let valid := fun e i => e ∈ R → a ∈ colourEdge i
  let ok := fun n (g : E → Layer) =>
    (n ∈ nodes → (T.incident n).InjOn g) ∧
    ∀ h : n ∉ nodes, ∃ d : P n → Bool,
      (∀ x y i j, Circuit (M n h) d (x,i) (y,j) ↔ Linked (M n h) x y) ∧
      ∀ e : T.incident n, pairing (g e) = d (contact n h e)
  have extend : ∀ n (old : E → Layer), (∀ e ∈ T.incoming n, valid e (old e)) →
      ∃ g, ok n g ∧ Set.EqOn g old (T.incoming n) ∧
        ∀ e ∈ T.incident n, valid e (g e) := by
    intro n old ho
    by_cases h : n ∈ nodes
    · obtain ⟨g,hg,hgo,hgv⟩ := markColours _ (deg n h) R (matchR n h) a _
        (T.incoming_sub n) (T.incoming_unique n) old ho
      exact ⟨g,⟨fun _ => hg,fun hn => (hn h).elim⟩,hgo,hgv⟩
    · obtain ⟨g,d,hgo,hc,hpres⟩ := componentColours (M n h) _ (contact n h) _
        (T.incoming_sub n) (T.incoming_unique n) old
      exact ⟨g,⟨fun hn => (h hn).elim,fun _ => ⟨d,hc,hpres⟩⟩,hgo,
        fun e he hr => (markR n h e he hr).elim⟩
  obtain ⟨g,c,hg,he,hv⟩ := T.propagate valid ok extend
  refine ⟨c,fun e hr => hv e hr,?_,?_⟩
  · intro n hn i hi j hj hij
    apply (hg n).1 hn hi hj
    rw [he n hi,he n hj]
    exact distinctColours hij
  · intro n hn
    obtain ⟨d,hc,hpres⟩ := (hg n).2 hn
    refine ⟨d,hc,fun e => ?_⟩
    rw [← hpres e,he n e.property]
    exact pairedColour _

end Forest

end GrayFold.Ports
