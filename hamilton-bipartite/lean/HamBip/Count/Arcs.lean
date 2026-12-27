module

public import HamBip.Zero.Count

/-!
# The Hamiltonian pairs which contain a set of edges

A set `S` of edges is coloured by the subset `T` of the edges which go to the first matching; `arcE S T` is the corresponding set of
arcs, and `Zero.count` gives the number of the pairs. All the colourings are summed here.
-/

@[expose] public section

namespace HamBip.Count

open Finset Equiv
open HamiltonDecompositions (PInj Closed acArcs mem_acArcs)
open LatinSeq.ZeroFree (lft rgt side_cases lft_ne_rgt lft_inj rgt_inj)
open HamBip.Zero
open scoped Classical

noncomputable section

variable {n : ℕ} {S T : Finset (Fin n × Fin n)}

def arcE (S T : Finset (Fin n × Fin n)) : Finset (Fin (n + n) × Fin (n + n)) :=
  (T.image fun e => (lft e.1, rgt e.2)) ∪ (S \ T).image fun e => (rgt e.2, lft e.1)

theorem mem1 {c s : Fin n} : (lft c, rgt s) ∈ arcE S T ↔ (c, s) ∈ T := by
  unfold arcE
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨e, h, q⟩ | ⟨e, _, q⟩)
    · obtain ⟨a, b⟩ := Prod.mk.inj q
      rwa [← lft_inj a, ← rgt_inj b]
    · exact absurd (Prod.mk.inj q).1.symm (lft_ne_rgt _ _)
  · exact fun h => .inl ⟨_, h, rfl⟩

theorem mem2 {c s : Fin n} : (rgt s, lft c) ∈ arcE S T ↔ (c, s) ∈ S \ T := by
  unfold arcE
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨e, _, q⟩ | ⟨e, h, q⟩)
    · exact absurd (Prod.mk.inj q).1 (lft_ne_rgt _ _)
    · obtain ⟨a, b⟩ := Prod.mk.inj q
      rwa [← rgt_inj a, ← lft_inj b]
  · exact fun h => .inr ⟨_, h, rfl⟩

theorem bi (S T : Finset (Fin n × Fin n)) : Bi (arcE S T) := by
  intro q hq
  rcases mem_union.1 hq with h | h <;> obtain ⟨e, _, rfl⟩ := mem_image.1 h
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

theorem cont_iff {p : Pr n} : Zero.Cont (arcE S T) p ↔ (∀ e ∈ T, p.1 e.1 = e.2) ∧ ∀ e ∈ S \ T, p.2 e.1 = e.2 := by
  unfold Zero.Cont
  simp only [mem1, mem2]
  exact ⟨fun h => ⟨fun e he => h.1 _ _ he, fun e he => h.2 _ _ he⟩, fun h => ⟨fun _ _ he => h.1 _ he, fun _ _ he => h.2 _ he⟩⟩

def NhT (S T : Finset (Fin n × Fin n)) : ℕ := Nh (arcE S T)

/-- Every pair which contains `S` contains it with exactly one colouring. -/
theorem sum_NhT (hn : 2 ≤ n) (S : Finset (Fin n × Fin n)) :
    ((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card = ∑ T ∈ S.powerset, NhT S T := by
  set A := (hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2 with hA
  have maps : ∀ p ∈ A, (S.filter fun e => p.1 e.1 = e.2) ∈ S.powerset := fun p _ => mem_powerset.2 (filter_subset _ _)
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun T hT => ?_
  have hTS := mem_powerset.1 hT
  unfold NhT Nh
  congr 1
  ext p
  rw [mem_filter, mem_filter, mem_filter, cont_iff]
  constructor
  · rintro ⟨⟨hp, h⟩, rfl⟩
    refine ⟨hp, fun e he => (mem_filter.1 he).2, fun e he => ?_⟩
    obtain ⟨eS, ne⟩ := mem_sdiff.1 he
    exact (h e eS).resolve_left fun q => ne (mem_filter.2 ⟨eS, q⟩)
  · rintro ⟨hp, h1, h2⟩
    have ap := (mem_filter.1 hp).2.apart hn
    refine ⟨⟨hp, fun e he => ?_⟩, ?_⟩
    · by_cases q : e ∈ T
      · exact .inl (h1 e q)
      · exact .inr (h2 e (mem_sdiff.2 ⟨he, q⟩))
    · ext e
      rw [mem_filter]
      constructor
      · rintro ⟨he, q⟩
        by_contra ne
        exact ap e.1 (q.trans (h2 e (mem_sdiff.2 ⟨he, ne⟩)).symm)
      · exact fun he => ⟨hTS he, h1 e he⟩

/-- Two edges with a common end have two different colours. -/
def Proper (S T : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → e.1 = f.1 ∨ e.2 = f.2 → (e ∈ T ↔ f ∉ T)

theorem proper_of_ne (h : NhT S T ≠ 0) : Proper S T := by
  obtain ⟨p, hp⟩ := card_ne_zero.1 h
  obtain ⟨-, c⟩ := mem_filter.1 hp
  obtain ⟨h1, h2⟩ := cont_iff.1 c
  have same : ∀ (σ : Perm (Fin n)) (e f : Fin n × Fin n), σ e.1 = e.2 → σ f.1 = f.2 → e.1 = f.1 ∨ e.2 = f.2 → e = f := by
    intro σ e f a b q
    rcases q with q | q
    · exact Prod.ext q (by rw [← a, ← b, q])
    · exact Prod.ext (σ.injective (by rw [a, b, q])) q
  intro e he f hf ne q
  constructor
  · exact fun a b => ne (same p.1 e f (h1 e a) (h1 f b) q)
  · intro b
    by_contra a
    exact ne (same p.2 e f (h2 e (mem_sdiff.2 ⟨he, a⟩)) (h2 f (mem_sdiff.2 ⟨hf, b⟩)) q)

theorem pinj (P : Proper S T) (hT : T ⊆ S) : PInj (arcE S T) := by
  have key : ∀ e f : Fin n × Fin n, e ∈ S → f ∈ S → (e ∈ T ↔ f ∈ T) → e.1 = f.1 ∨ e.2 = f.2 → e = f := by
    intro e f he hf c q
    by_contra ne
    have h := P e he f hf ne q
    tauto
  have split : ∀ q ∈ arcE S T, (∃ e ∈ T, q = (lft e.1, rgt e.2)) ∨ ∃ e ∈ S \ T, q = (rgt e.2, lft e.1) := by
    intro q hq
    rcases mem_union.1 hq with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.1 h
    exacts [.inl ⟨e, he, rfl⟩, .inr ⟨e, he, rfl⟩]
  refine ⟨fun q hq => ?_, fun q hq r hr e => ?_, fun q hq r hr e => ?_⟩
  · rcases split q hq with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
    · exact lft_ne_rgt _ _
    · exact (lft_ne_rgt _ _).symm
  all_goals
    rcases split q (mem_coe.1 hq) with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases split r (mem_coe.1 hr) with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · have : a = c := key a c (hT ha) (hT hc) (iff_of_true ha hc) (.inl (lft_inj e))
    rw [this]
  · exact absurd e (lft_ne_rgt _ _)
  · exact absurd e.symm (lft_ne_rgt _ _)
  · have : a = c := key a c (mem_sdiff.1 ha).1 (mem_sdiff.1 hc).1 (iff_of_false (mem_sdiff.1 ha).2 (mem_sdiff.1 hc).2)
      (.inr (rgt_inj e))
    rw [this]
  · have : a = c := key a c (hT ha) (hT hc) (iff_of_true ha hc) (.inr (rgt_inj e))
    rw [this]
  · exact absurd e.symm (lft_ne_rgt _ _)
  · exact absurd e (lft_ne_rgt _ _)
  · have : a = c := key a c (mem_sdiff.1 ha).1 (mem_sdiff.1 hc).1 (iff_of_false (mem_sdiff.1 ha).2 (mem_sdiff.1 hc).2)
      (.inl (lft_inj e))
    rw [this]

theorem card_o1' (P : Proper S T) (hT : T ⊆ S) : (o1 (arcE S T)).card + T.card = n := by
  have h := card_o1 (bi S T) (pinj P hT)
  have e : E1 (arcE S T) = T.image fun e => (lft e.1, rgt e.2) := by
    ext q
    rw [mem_E1 (bi S T), mem_image]
    constructor
    · rintro ⟨hq, c, s, rfl⟩
      exact ⟨(c, s), mem1.1 hq, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨mem1.2 he, _, _, rfl⟩
  rwa [e, card_image_of_injective] at h
  intro a b q
  exact Prod.ext (lft_inj (Prod.mk.inj q).1) (rgt_inj (Prod.mk.inj q).2)

theorem card_o2' (P : Proper S T) (hT : T ⊆ S) : (o2 (arcE S T)).card + (S \ T).card = n := by
  have h := card_o2 (bi S T) (pinj P hT)
  have e : E2 (arcE S T) = (S \ T).image fun e => (rgt e.2, lft e.1) := by
    ext q
    rw [mem_E2 (bi S T), mem_image]
    constructor
    · rintro ⟨hq, s, c, rfl⟩
      exact ⟨(c, s), mem2.1 hq, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨mem2.2 he, _, _, rfl⟩
  rwa [e, card_image_of_injective] at h
  intro a b q
  exact Prod.ext (lft_inj (Prod.mk.inj q).2) (rgt_inj (Prod.mk.inj q).1)

/-- The two matchings play the same role. -/
theorem NhT_swap (hT : T ⊆ S) : NhT S (S \ T) = NhT S T := by
  unfold NhT Nh
  have e : S \ (S \ T) = T := by
    rw [sdiff_sdiff_right_self]; exact inf_of_le_right hT
  have go : ∀ (A B : Finset (Fin n × Fin n)), S \ A = B → S \ B = A → ∀ p : Pr n,
      p ∈ (hp n).filter (fun q => Zero.Cont (arcE S A) q) → (p.2, p.1) ∈ (hp n).filter (fun q => Zero.Cont (arcE S B) q) := by
    intro A B a b p hp'
    obtain ⟨h, c⟩ := mem_filter.1 hp'
    obtain ⟨c1, c2⟩ := cont_iff.1 c
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.symm⟩, cont_iff.2 ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · exact c2 x (a.symm ▸ hx)
    · exact c1 x (b ▸ hx)
  exact card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) (go _ _ e rfl) (go _ _ rfl e) (fun _ _ => rfl)
    fun _ _ => rfl

/-- At most one pair contains a set of arcs which leaves every vertex. -/
theorem NhT_full (h1 : o1 (arcE S T) = ∅) (h2 : o2 (arcE S T) = ∅) : NhT S T ≤ 1 := by
  refine card_le_one.2 fun p hp' q hq' => ?_
  have cp := (mem_filter.1 hp').2
  have cq := (mem_filter.1 hq').2
  have out1 : ∀ c : Fin n, ∃ w, (lft c, w) ∈ arcE S T := by
    intro c
    by_contra no
    push Not at no
    have : c ∈ o1 (arcE S T) := mem_o1.2 no
    rw [h1] at this
    exact notMem_empty _ this
  have out2 : ∀ s : Fin n, ∃ w, (rgt s, w) ∈ arcE S T := by
    intro s
    by_contra no
    push Not at no
    have : s ∈ o2 (arcE S T) := mem_o2.2 no
    rw [h2] at this
    exact notMem_empty _ this
  have first : ∀ c, p.1 c = q.1 c := by
    intro c
    obtain ⟨w, hw⟩ := out1 c
    rcases bi S T _ hw with ⟨c', s, e⟩ | ⟨s, c', e⟩
    · obtain ⟨a, rfl⟩ := Prod.mk.inj e
      rw [cp.1 c s hw, cq.1 c s hw]
    · exact absurd (Prod.mk.inj e).1 (lft_ne_rgt _ _)
  have col : ∀ s, ∃ c, (rgt s, lft c) ∈ arcE S T := by
    intro s
    obtain ⟨w, hw⟩ := out2 s
    rcases bi S T _ hw with ⟨c, s', e⟩ | ⟨s', c, e⟩
    · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
    · obtain ⟨_, rfl⟩ := Prod.mk.inj e
      exact ⟨c, hw⟩
  choose g hg using col
  have inj : Function.Injective g := by
    intro s s' e
    have a := cp.2 s (g s) (hg s)
    have b := cp.2 s' (g s') (hg s')
    rw [← a, ← b, e]
  have second : ∀ c, p.2 c = q.2 c := by
    intro c
    obtain ⟨s, rfl⟩ := Finite.injective_iff_surjective.1 inj c
    rw [cp.2 s _ (hg s), cq.2 s _ (hg s)]
  exact Prod.ext (Equiv.ext first) (Equiv.ext second)

/-- If a set of arcs is in a pair and has a cycle, it leaves every vertex. -/
theorem acyc_or (h : NhT S T ≠ 0) (P : Proper S T) (hT : T ⊆ S)
    (ne : ¬(o1 (arcE S T) = ∅ ∧ o2 (arcE S T) = ∅)) : arcE S T ∈ acArcs := by
  refine mem_acArcs.2 ⟨pinj P hT, fun R hR => ?_⟩
  by_contra q
  obtain ⟨p, hp'⟩ := card_ne_zero.1 h
  obtain ⟨hp1, hc⟩ := mem_filter.1 hp'
  have all := all_mem (bi S T) hp1 hc hR (nonempty_iff_ne_empty.2 q)
  refine ne ⟨eq_empty_of_forall_notMem fun c hc' => ?_, eq_empty_of_forall_notMem fun s hs => ?_⟩
  · obtain ⟨w, -, hw⟩ := hR _ (all (lft c))
    exact mem_o1.1 hc' w hw
  · obtain ⟨w, -, hw⟩ := hR _ (all (rgt s))
    exact mem_o2.1 hs w hw

/-- An upper bound for every colouring. -/
theorem NhT_le (hT : T ⊆ S) : NhT S T ≤ (n - T.card).factorial * (n - (S \ T).card - 1).factorial := by
  rcases eq_or_ne (NhT S T) 0 with z | nz
  · rw [z]; exact Nat.zero_le _
  have P := proper_of_ne nz
  have c1 := card_o1' P hT
  have c2 := card_o2' P hT
  have pos : ∀ a b : ℕ, 1 ≤ a.factorial * b.factorial := fun a b =>
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  by_cases full : o1 (arcE S T) = ∅ ∧ o2 (arcE S T) = ∅
  · exact (NhT_full full.1 full.2).trans (pos _ _)
  have ac := acyc_or nz P hT full
  have e1 : n - T.card = (o1 (arcE S T)).card := by omega
  have e2 : n - (S \ T).card = (o2 (arcE S T)).card := by omega
  rw [e1, e2]
  by_cases h1 : o1 (arcE S T) = ∅
  · have h2 : o2 (arcE S T) ≠ ∅ := fun q => full ⟨h1, q⟩
    have h2' := card_pos.2 (nonempty_iff_ne_empty.2 h2)
    have v := count0 ((o2 (arcE S T)).card - 1) _ ac (bi S T) h1 (by omega)
    unfold NhT
    rw [v, h1, card_empty, Nat.factorial_zero, one_mul]
  have h1' := card_pos.2 (nonempty_iff_ne_empty.2 h1)
  by_cases h2 : o2 (arcE S T) = ∅
  · have P' : Proper S (S \ T) := proper_of_ne (by rw [NhT_swap hT]; exact nz)
    have d1 := card_o1' P' (sdiff_subset (s := S) (t := T))
    have d2 := card_o2' P' (sdiff_subset (s := S) (t := T))
    have e : S \ (S \ T) = T := by rw [sdiff_sdiff_right_self]; exact inf_of_le_right hT
    rw [e] at d2
    have q1 : o1 (arcE S (S \ T)) = ∅ := card_eq_zero.1 (by rw [h2, card_empty] at c2; omega)
    have q2 : (o2 (arcE S (S \ T))).card = (o1 (arcE S T)).card := by omega
    have ac' : arcE S (S \ T) ∈ acArcs := by
      refine acyc_or (by rw [NhT_swap hT]; exact nz) P' sdiff_subset fun q => ?_
      rw [q.2, card_empty] at q2
      omega
    have v := count0 ((o1 (arcE S T)).card - 1) _ ac' (bi _ _) q1 (by omega)
    rw [← NhT_swap hT]
    unfold NhT
    rw [v, h2, card_empty, Nat.zero_sub, Nat.factorial_zero, mul_one]
    exact Nat.factorial_le (by omega)
  have h2' := card_pos.2 (nonempty_iff_ne_empty.2 h2)
  have v := count ac (bi S T) h1' h2'
  unfold NhT
  rw [v]
  refine Nat.mul_le_mul_right _ ?_
  rw [← Nat.mul_factorial_pred (n := (o1 (arcE S T)).card) (by omega)]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end

end HamBip.Count
