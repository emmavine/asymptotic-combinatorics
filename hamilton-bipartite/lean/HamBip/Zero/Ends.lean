module

public import HamBip.Zero.Cluster
public import HamBip.Steps

/-!
# The ends of the paths

For a set `E` of arcs without cycle, `IsEnd E e`: `e v` is the last vertex of the path which starts at `v`. Adding an arc `(a, b)` from
an end to a start creates a cycle if and only if `e b = a` (`good_iff`); otherwise the new ends are given by `IsEnd.insert`.
-/

@[expose] public section

namespace HamBip.Zero

open Finset
open HamiltonDecompositions (PInj Closed acArcs mem_acArcs)
open LatinSeq.ZeroFree (lft rgt side_cases lft_ne_rgt lft_inj rgt_inj)
open scoped Classical

noncomputable section

section general
variable {N : ℕ} {E : Finset (Fin N × Fin N)} {e : Fin N → Fin N} {a b : Fin N}

structure IsEnd (E : Finset (Fin N × Fin N)) (e : Fin N → Fin N) : Prop where
  out : ∀ v w, (e v, w) ∉ E
  step : ∀ v w, (v, w) ∈ E → e v = e w
  self : ∀ v, (∀ w, (v, w) ∉ E) → e v = v
  inj : ∀ a b, (∀ v, (v, a) ∉ E) → (∀ v, (v, b) ∉ E) → e a = e b → a = b

theorem acArcs_mono {E' : Finset (Fin N × Fin N)} (h : E ∈ acArcs) (hs : E' ⊆ E) : E' ∈ acArcs := by
  obtain ⟨h1, h2⟩ := mem_acArcs.1 h
  refine mem_acArcs.2 ⟨h1.mono hs, fun R hR => h2 R fun v hv => ?_⟩
  obtain ⟨w, hw, he⟩ := hR v hv
  exact ⟨w, hw, hs he⟩

theorem IsEnd.insert (h : IsEnd E e) (ha : ∀ w, (a, w) ∉ E) (hb : ∀ v, (v, b) ∉ E) (hg : e b ≠ a) :
    IsEnd (insert (a, b) E) fun v => if e v = a then e b else e v where
  out v w := by
    rw [mem_insert, not_or, Prod.mk.injEq]
    split_ifs with q
    · exact ⟨fun x => hg x.1, h.out _ _⟩
    · exact ⟨fun x => q x.1, h.out _ _⟩
  step v w hvw := by
    rcases mem_insert.1 hvw with q | q
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
      rw [if_pos (h.self _ ha), if_neg hg]
    · rw [h.step v w q]
  self v hv := by
    have h1 : v ≠ a := fun q => hv b (mem_insert.2 (.inl (by rw [q])))
    have h2 := h.self v fun w hw => hv w (mem_insert_of_mem hw)
    rw [h2, if_neg h1]
  inj x y hx hy hxy := by
    have x1 : ∀ v, (v, x) ∉ E := fun v q => hx v (mem_insert_of_mem q)
    have y1 : ∀ v, (v, y) ∉ E := fun v q => hy v (mem_insert_of_mem q)
    have x2 : x ≠ b := fun q => hx a (mem_insert.2 (.inl (by rw [q])))
    have y2 : y ≠ b := fun q => hy a (mem_insert.2 (.inl (by rw [q])))
    split_ifs at hxy with p q q
    · exact h.inj _ _ x1 y1 (p.trans q.symm)
    · exact absurd (h.inj _ _ hb y1 hxy).symm y2
    · exact absurd (h.inj _ _ x1 hb hxy) x2
    · exact h.inj _ _ x1 y1 hxy

/-- If `e b = a`, the vertices whose path ends at `a` form a closed set of `E ∪ {(a, b)}`. -/
theorem closed_bad (h : IsEnd E e) (hg : e b = a) : Closed (Insert.insert (a, b) E) (univ.filter fun v => e v = a) := by
  intro v hv
  have hv := (mem_filter.1 hv).2
  by_cases q : ∃ w, (v, w) ∈ E
  · obtain ⟨w, hw⟩ := q
    exact ⟨w, mem_filter.2 ⟨mem_univ _, by rw [← h.step v w hw]; exact hv⟩, mem_insert_of_mem hw⟩
  · push Not at q
    have : v = a := (h.self v q).symm.trans hv
    subst this
    exact ⟨b, mem_filter.2 ⟨mem_univ _, hg⟩, mem_insert_self _ _⟩

/-- **When is there a cycle?** -/
theorem good_iff (hE : E ∈ acArcs) (h : IsEnd E e) (ha : ∀ w, (a, w) ∉ E) (hb : ∀ v, (v, b) ∉ E) :
    Insert.insert (a, b) E ∈ acArcs ↔ e b ≠ a := by
  obtain ⟨p, cl⟩ := mem_acArcs.1 hE
  constructor
  · intro h1 h2
    have := (mem_acArcs.1 h1).2 _ (closed_bad h h2)
    have hb' : b ∈ univ.filter fun v => e v = a := mem_filter.2 ⟨mem_univ _, h2⟩
    rw [this] at hb'; exact notMem_empty _ hb'
  · intro hg
    have ea := h.self a ha
    have ab : a ≠ b := fun q => hg (by rw [← q]; exact ea)
    refine mem_acArcs.2 ⟨⟨fun q hq => ?_, ?_, ?_⟩, fun R hR => ?_⟩
    · rcases mem_insert.1 hq with rfl | hq
      exacts [ab, p.1 q hq]
    · intro q hq r hr hqr
      rcases mem_insert.1 (mem_coe.1 hq) with rfl | hq <;> rcases mem_insert.1 (mem_coe.1 hr) with rfl | hr
      · rfl
      · exact absurd (show (a, r.2) ∈ E by rw [show a = r.1 from hqr]; exact hr) (ha _)
      · exact absurd (show (a, q.2) ∈ E by rw [show a = q.1 from hqr.symm]; exact hq) (ha _)
      · exact p.2.1 (mem_coe.2 hq) (mem_coe.2 hr) hqr
    · intro q hq r hr hqr
      rcases mem_insert.1 (mem_coe.1 hq) with rfl | hq <;> rcases mem_insert.1 (mem_coe.1 hr) with rfl | hr
      · rfl
      · exact absurd (show (r.1, b) ∈ E by rw [show b = r.2 from hqr]; exact hr) (hb _)
      · exact absurd (show (q.1, b) ∈ E by rw [show b = q.2 from hqr.symm]; exact hq) (hb _)
      · exact p.2.2 (mem_coe.2 hq) (mem_coe.2 hr) hqr
    · -- the vertices of `R` whose path does not end at `a`
      have h1 : (R.filter fun v => e v ≠ a) = ∅ := by
        refine cl _ fun v hv => ?_
        obtain ⟨hv, hva⟩ := mem_filter.1 hv
        obtain ⟨w, hw, he⟩ := hR v hv
        have he : (v, w) ∈ E := by
          rcases mem_insert.1 he with q | q
          · exact absurd (by rw [show v = a from (Prod.mk.inj q).1]; exact ea) hva
          · exact q
        exact ⟨w, mem_filter.2 ⟨hw, by rw [← h.step v w he]; exact hva⟩, he⟩
      have h2 : ∀ v ∈ R, e v = a := fun v hv => by
        by_contra q
        have : v ∈ R.filter fun v => e v ≠ a := mem_filter.2 ⟨hv, q⟩
        rw [h1] at this; exact notMem_empty _ this
      refine cl R fun v hv => ?_
      obtain ⟨w, hw, he⟩ := hR v hv
      rcases mem_insert.1 he with q | q
      · exact absurd (h2 b (by rw [← (Prod.mk.inj q).2]; exact hw)) hg
      · exact ⟨w, hw, q⟩

theorem isEnd_empty : IsEnd (∅ : Finset (Fin N × Fin N)) id where
  out _ _ := notMem_empty _
  step _ _ h := absurd h (notMem_empty _)
  self _ _ := rfl
  inj _ _ _ _ h := h

theorem exists_end : ∀ (k : ℕ) (E : Finset (Fin N × Fin N)), E.card = k → E ∈ acArcs → ∃ e, IsEnd E e := by
  intro k
  induction k with
  | zero => intro E hE _; rw [card_eq_zero.1 hE]; exact ⟨id, isEnd_empty⟩
  | succ k ih =>
    intro E hE hac
    obtain ⟨⟨a, b⟩, hq⟩ := card_pos.1 (by omega : 0 < E.card)
    have p := (mem_acArcs.1 hac).1
    have hac' := acArcs_mono hac (erase_subset (a, b) E)
    obtain ⟨e, he⟩ := ih (E.erase (a, b)) (by rw [card_erase_of_mem hq, hE]; rfl) hac'
    have ha : ∀ w, (a, w) ∉ E.erase (a, b) := fun w hw => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hw
      exact h1 (p.2.1 (mem_coe.2 h2) (mem_coe.2 hq) rfl)
    have hb : ∀ v, (v, b) ∉ E.erase (a, b) := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hv
      exact h1 (p.2.2 (mem_coe.2 h2) (mem_coe.2 hq) rfl)
    have hg := (good_iff hac' he ha hb).1 (by rw [insert_erase hq]; exact hac)
    have := he.insert ha hb hg
    rw [insert_erase hq] at this
    exact ⟨_, this⟩

/-- The ends of the paths. -/
def en (E : Finset (Fin N × Fin N)) : Fin N → Fin N := if h : ∃ e, IsEnd E e then h.choose else id

theorem en_spec (hE : E ∈ acArcs) : IsEnd E (en E) := by
  have h := exists_end _ E rfl hE
  unfold en; rw [dif_pos h]; exact h.choose_spec

/-- There is only one map. -/
theorem IsEnd.unique {e' : Fin N → Fin N} (hE : E ∈ acArcs) (h : IsEnd E e) (h' : IsEnd E e') : e = e' := by
  have : (univ.filter fun v => e v ≠ e' v) = ∅ := by
    refine (mem_acArcs.1 hE).2 _ fun v hv => ?_
    have hv := (mem_filter.1 hv).2
    by_cases q : ∃ w, (v, w) ∈ E
    · obtain ⟨w, hw⟩ := q
      exact ⟨w, mem_filter.2 ⟨mem_univ _, by rw [← h.step v w hw, ← h'.step v w hw]; exact hv⟩, hw⟩
    · push Not at q
      exact absurd ((h.self v q).trans (h'.self v q).symm) hv
  funext v
  by_contra q
  have hv : v ∈ univ.filter fun v => e v ≠ e' v := mem_filter.2 ⟨mem_univ _, q⟩
  rw [this] at hv; exact notMem_empty _ hv

theorem en_insert (hE : E ∈ acArcs) (ha : ∀ w, (a, w) ∉ E) (hb : ∀ v, (v, b) ∉ E) (hg : en E b ≠ a) :
    en (Insert.insert (a, b) E) = fun v => if en E v = a then en E b else en E v :=
  IsEnd.unique ((good_iff hE (en_spec hE) ha hb).2 hg) (en_spec ((good_iff hE (en_spec hE) ha hb).2 hg)) ((en_spec hE).insert ha hb hg)

end general

/-! ## Two sides -/

section sides
variable {n : ℕ} {E : Finset (Fin (n + n) × Fin (n + n))}

/-- Every arc joins the two sides. -/
def Bi (E : Finset (Fin (n + n) × Fin (n + n))) : Prop :=
  ∀ q ∈ E, (∃ c s, q = (lft c, rgt s)) ∨ ∃ s c, q = (rgt s, lft c)

theorem Bi.mono {E' : Finset (Fin (n + n) × Fin (n + n))} (h : Bi E) (hs : E' ⊆ E) : Bi E' := fun q hq => h q (hs hq)

/-- The vertices without arc out or without arc in, on the two sides. -/
def o1 (E : Finset (Fin (n + n) × Fin (n + n))) : Finset (Fin n) := univ.filter fun c => ∀ w, (lft c, w) ∉ E
def i1 (E : Finset (Fin (n + n) × Fin (n + n))) : Finset (Fin n) := univ.filter fun s => ∀ v, (v, rgt s) ∉ E
def o2 (E : Finset (Fin (n + n) × Fin (n + n))) : Finset (Fin n) := univ.filter fun s => ∀ w, (rgt s, w) ∉ E
def i2 (E : Finset (Fin (n + n) × Fin (n + n))) : Finset (Fin n) := univ.filter fun c => ∀ v, (v, lft c) ∉ E

theorem mem_o1 {c : Fin n} : c ∈ o1 E ↔ ∀ w, (lft c, w) ∉ E := by simp [o1]
theorem mem_i1 {s : Fin n} : s ∈ i1 E ↔ ∀ v, (v, rgt s) ∉ E := by simp [i1]
theorem mem_o2 {s : Fin n} : s ∈ o2 E ↔ ∀ w, (rgt s, w) ∉ E := by simp [o2]
theorem mem_i2 {c : Fin n} : c ∈ i2 E ↔ ∀ v, (v, lft c) ∉ E := by simp [i2]

/-- The arcs of the two colours. -/
def E1 (E : Finset (Fin (n + n) × Fin (n + n))) : Finset (Fin (n + n) × Fin (n + n)) := E.filter fun q => ∃ c, q.1 = lft c
def E2 (E : Finset (Fin (n + n) × Fin (n + n))) : Finset (Fin (n + n) × Fin (n + n)) := E.filter fun q => ∃ s, q.1 = rgt s

theorem mem_E1 (h : Bi E) {q : Fin (n + n) × Fin (n + n)} : q ∈ E1 E ↔ q ∈ E ∧ ∃ c s, q = (lft c, rgt s) := by
  unfold E1; rw [mem_filter]
  refine and_congr_right fun hq => ⟨fun ⟨c, hc⟩ => ?_, fun ⟨c, s, e⟩ => ⟨c, by rw [e]⟩⟩
  rcases h q hq with ⟨c', s', e⟩ | ⟨s', c', e⟩
  · exact ⟨c', s', e⟩
  · rw [e] at hc; exact absurd hc.symm (lft_ne_rgt _ _)

theorem mem_E2 (h : Bi E) {q : Fin (n + n) × Fin (n + n)} : q ∈ E2 E ↔ q ∈ E ∧ ∃ s c, q = (rgt s, lft c) := by
  unfold E2; rw [mem_filter]
  refine and_congr_right fun hq => ⟨fun ⟨c, hc⟩ => ?_, fun ⟨c, s, e⟩ => ⟨c, by rw [e]⟩⟩
  rcases h q hq with ⟨c', s', e⟩ | ⟨s', c', e⟩
  · rw [e] at hc; exact absurd hc (lft_ne_rgt _ _)
  · exact ⟨s', c', e⟩

/-- A set of vertices of one side and the arcs of one colour. -/
theorem card_free {P : Finset (Fin n)} {A : Finset (Fin (n + n) × Fin (n + n))} (f : Fin (n + n) × Fin (n + n) → Fin (n + n))
    (g : Fin n → Fin (n + n)) (hg : Function.Injective g) (hinj : Set.InjOn f (A : Set _)) (h1 : ∀ q ∈ A, ∃ x, f q = g x)
    (hP : ∀ x, x ∈ P ↔ ∀ q ∈ A, f q ≠ g x) : P.card + A.card = n := by
  have e : (univ \ P).card = A.card := by
    symm
    refine card_bij (fun q hq => (h1 q hq).choose) (fun q hq => ?_) (fun q hq r hr h => ?_) fun x hx => ?_
    · exact mem_sdiff.2 ⟨mem_univ _, fun h => (hP _).1 h q hq (h1 q hq).choose_spec⟩
    · refine hinj (mem_coe.2 hq) (mem_coe.2 hr) ?_
      rw [(h1 q hq).choose_spec, (h1 r hr).choose_spec, h]
    · have := (mem_sdiff.1 hx).2
      rw [hP] at this; push Not at this
      obtain ⟨q, hq, e⟩ := this
      exact ⟨q, hq, hg ((h1 q hq).choose_spec.symm.trans e)⟩
  have := card_sdiff_add_card_eq_card (subset_univ P)
  rw [e, card_univ, Fintype.card_fin] at this
  omega

theorem card_o1 (h : Bi E) (p : PInj E) : (o1 E).card + (E1 E).card = n := by
  refine card_free Prod.fst lft (fun _ _ => lft_inj) (p.2.1.mono (coe_subset.2 (filter_subset _ _))) (fun q hq => (mem_filter.1 hq).2) fun x => ?_
  rw [mem_o1]
  refine ⟨fun a q hq e => a q.2 ?_, fun a w hw => a _ (mem_filter.2 ⟨hw, x, rfl⟩) rfl⟩
  rw [← e]; exact (mem_filter.1 hq).1

theorem card_o2 (h : Bi E) (p : PInj E) : (o2 E).card + (E2 E).card = n := by
  refine card_free Prod.fst rgt (fun _ _ => rgt_inj) (p.2.1.mono (coe_subset.2 (filter_subset _ _))) (fun q hq => (mem_filter.1 hq).2) fun x => ?_
  rw [mem_o2]
  refine ⟨fun a q hq e => a q.2 ?_, fun a w hw => a _ (mem_filter.2 ⟨hw, x, rfl⟩) rfl⟩
  rw [← e]; exact (mem_filter.1 hq).1

theorem card_i1 (h : Bi E) (p : PInj E) : (i1 E).card + (E1 E).card = n := by
  refine card_free Prod.snd rgt (fun _ _ => rgt_inj) (p.2.2.mono (coe_subset.2 (filter_subset _ _))) (fun q hq => ?_) fun x => ?_
  · obtain ⟨_, c, s, e⟩ := (mem_E1 h).1 hq; exact ⟨s, by rw [e]⟩
  · rw [mem_i1]
    refine ⟨fun a q hq e => a q.1 (by rw [← e]; exact (mem_filter.1 hq).1), fun a v hv => a _ ((mem_E1 h).2 ⟨hv, ?_⟩) rfl⟩
    rcases h _ hv with ⟨c, s, e⟩ | ⟨s, c, e⟩
    · exact ⟨c, s, e⟩
    · exact absurd (Prod.mk.inj e).2.symm (lft_ne_rgt _ _)

theorem card_i2 (h : Bi E) (p : PInj E) : (i2 E).card + (E2 E).card = n := by
  refine card_free Prod.snd lft (fun _ _ => lft_inj) (p.2.2.mono (coe_subset.2 (filter_subset _ _))) (fun q hq => ?_) fun x => ?_
  · obtain ⟨_, s, c, e⟩ := (mem_E2 h).1 hq; exact ⟨c, by rw [e]⟩
  · rw [mem_i2]
    refine ⟨fun a q hq e => a q.1 (by rw [← e]; exact (mem_filter.1 hq).1), fun a v hv => a _ ((mem_E2 h).2 ⟨hv, ?_⟩) rfl⟩
    rcases h _ hv with ⟨c, s, e⟩ | ⟨s, c, e⟩
    · exact absurd (Prod.mk.inj e).2 (lft_ne_rgt _ _)
    · exact ⟨s, c, e⟩

/-- The paths from a symbol to a column, from a column to a symbol. -/
def sc (E : Finset (Fin (n + n) × Fin (n + n))) : Finset (Fin n) := (i1 E).filter fun s => ∃ c, en E (rgt s) = lft c
def cs (E : Finset (Fin (n + n) × Fin (n + n))) : Finset (Fin n) := (i2 E).filter fun c => ∃ s, en E (lft c) = rgt s

theorem side (v : Fin (n + n)) : (∃ c, v = lft c) ∨ ∃ s, v = rgt s :=
  side_cases (P := fun v => (∃ c, v = lft c) ∨ ∃ s, v = rgt s) (fun c => .inl ⟨c, rfl⟩) (fun s => .inr ⟨s, rfl⟩) v

/-- **The number of the paths from a column to a column is `|o1| - |sc| = |o2| - |cs|`.** -/
theorem balance (hE : E ∈ acArcs) (hb : Bi E) : (o1 E).card + (cs E).card = (o2 E).card + (sc E).card := by
  have p := (mem_acArcs.1 hE).1
  have he := en_spec hE
  have h1 := card_o1 hb p
  have h2 := card_i1 hb p
  have h3 := card_o2 hb p
  have h4 := card_i2 hb p
  -- the starts whose path ends in a column
  set A := (i2 E).filter fun c => ∃ d, en E (lft c) = lft d with hA
  have e1 : A.card + (cs E).card = (i2 E).card := by
    rw [hA]; unfold cs
    rw [← card_filter_add_card_filter_not (s := i2 E) fun c => ∃ d, en E (lft c) = lft d]
    congr 1
    refine congrArg card (filter_congr fun c _ => ⟨fun ⟨s, hs⟩ ⟨d, hd⟩ => lft_ne_rgt d s (hd.symm.trans hs), fun q => ?_⟩)
    exact (side _).resolve_left q
  -- all the ends in the columns are attained
  have up : ∀ (B : Finset (Fin n)) (g : Fin n → Fin (n + n)) (O : Finset (Fin n)) (f : Fin n → Fin (n + n)),
      Function.Injective g → (∀ x ∈ B, ∀ v, (v, g x) ∉ E) → (∀ x ∈ B, ∃ c, en E (g x) = f c) → Function.Injective f → (∀ c, (∀ w, (f c, w) ∉ E) → c ∈ O) →
        ∃ φ : Fin n → Fin n, (∀ x ∈ B, φ x ∈ O ∧ en E (g x) = f (φ x)) := by
    intro B g O f _ _ h3 _ h5
    refine ⟨fun x => if q : ∃ c, en E (g x) = f c then q.choose else x, fun x hx => ?_⟩
    have q := h3 x hx
    dsimp only
    rw [dif_pos q]
    exact ⟨h5 _ fun w => by rw [← q.choose_spec]; exact he.out _ _, q.choose_spec⟩
  have ub : A.card + (sc E).card ≤ (o1 E).card := by
    obtain ⟨φ, hφ⟩ := up A lft (o1 E) lft (fun _ _ => lft_inj) (fun x hx => mem_i2.1 (mem_filter.1 hx).1) (fun x hx => (mem_filter.1 hx).2)
      (fun _ _ => lft_inj) fun c hc => mem_o1.2 hc
    obtain ⟨φ', hφ'⟩ := up (sc E) rgt (o1 E) lft (fun _ _ => rgt_inj) (fun x hx => mem_i1.1 (mem_filter.1 hx).1) (fun x hx => (mem_filter.1 hx).2)
      (fun _ _ => lft_inj) fun c hc => mem_o1.2 hc
    have inj1 : Set.InjOn φ (A : Set (Fin n)) := fun x hx y hy q => lft_inj (he.inj _ _ (mem_i2.1 (mem_filter.1 hx).1) (mem_i2.1 (mem_filter.1 hy).1)
      (by rw [(hφ x hx).2, (hφ y hy).2, q]))
    have inj2 : Set.InjOn φ' (sc E : Set (Fin n)) := fun x hx y hy q => rgt_inj (he.inj _ _ (mem_i1.1 (mem_filter.1 hx).1) (mem_i1.1 (mem_filter.1 hy).1)
      (by rw [(hφ' x hx).2, (hφ' y hy).2, q]))
    rw [← card_image_of_injOn inj1, ← card_image_of_injOn inj2, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun y hy => ?_) fun y hy => ?_)
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact (hφ x hx).1
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact (hφ' x hx).1
    · rw [disjoint_left]
      intro y hy hy'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨x', hx', q⟩ := mem_image.1 hy'
      exact lft_ne_rgt x x' (he.inj _ _ (mem_i2.1 (mem_filter.1 hx).1) (mem_i1.1 (mem_filter.1 hx').1) (by rw [(hφ x hx).2, (hφ' x' hx').2, q]))
  set A' := (i1 E).filter fun s => ∃ d, en E (rgt s) = rgt d with hA'
  have e2 : A'.card + (sc E).card = (i1 E).card := by
    rw [hA']; unfold sc
    rw [← card_filter_add_card_filter_not (s := i1 E) fun s => ∃ d, en E (rgt s) = rgt d]
    congr 1
    refine congrArg card (filter_congr fun c _ => ⟨fun ⟨s, hs⟩ ⟨d, hd⟩ => lft_ne_rgt s d (hs.symm.trans hd), fun q => ?_⟩)
    exact (side _).resolve_right q
  have ub' : A'.card + (cs E).card ≤ (o2 E).card := by
    obtain ⟨φ, hφ⟩ := up A' rgt (o2 E) rgt (fun _ _ => rgt_inj) (fun x hx => mem_i1.1 (mem_filter.1 hx).1) (fun x hx => (mem_filter.1 hx).2)
      (fun _ _ => rgt_inj) fun c hc => mem_o2.2 hc
    obtain ⟨φ', hφ'⟩ := up (cs E) lft (o2 E) rgt (fun _ _ => lft_inj) (fun x hx => mem_i2.1 (mem_filter.1 hx).1) (fun x hx => (mem_filter.1 hx).2)
      (fun _ _ => rgt_inj) fun c hc => mem_o2.2 hc
    have inj1 : Set.InjOn φ (A' : Set (Fin n)) := fun x hx y hy q => rgt_inj (he.inj _ _ (mem_i1.1 (mem_filter.1 hx).1) (mem_i1.1 (mem_filter.1 hy).1)
      (by rw [(hφ x hx).2, (hφ y hy).2, q]))
    have inj2 : Set.InjOn φ' (cs E : Set (Fin n)) := fun x hx y hy q => lft_inj (he.inj _ _ (mem_i2.1 (mem_filter.1 hx).1) (mem_i2.1 (mem_filter.1 hy).1)
      (by rw [(hφ' x hx).2, (hφ' y hy).2, q]))
    rw [← card_image_of_injOn inj1, ← card_image_of_injOn inj2, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun y hy => ?_) fun y hy => ?_)
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact (hφ x hx).1
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact (hφ' x hx).1
    · rw [disjoint_left]
      intro y hy hy'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨x', hx', q⟩ := mem_image.1 hy'
      exact lft_ne_rgt x' x (he.inj _ _ (mem_i2.1 (mem_filter.1 hx').1) (mem_i1.1 (mem_filter.1 hx).1) (by rw [(hφ x hx).2, (hφ' x' hx').2, q]))
  omega

end sides

end

end HamBip.Zero
