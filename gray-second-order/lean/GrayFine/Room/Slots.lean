module

public import GrayFine.Cycles.Collections
public import GrayFine.Room.Weighted

/-!
# The random choice of the edges at `B`

Every vertex of `B` has one or two slots, and every slot chooses a direction that leads outside `B ∪ S`. Three kinds of
events are avoided by the local lemma: collisions, too many ends near a vertex, and too many edges at distance two from
an edge.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V FinProd)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Sat

variable {d : ℕ} {B H S : Finset (V d)}

/-! ### Common neighbors -/

/-- Number of common neighbors. -/
def comm (u v : V d) : ℕ := (univ.filter fun i => (Q d).Adj (bitFlip i u) v).card

lemma comm_le_two {u v : V d} (h : u ≠ v) : comm u v ≤ 2 := by
  have h1 := Gray3.WalkCost.count_flip h
  rw [sum_boole, Nat.cast_id] at h1
  have h2 : comm u v = (univ.filter fun i => (Q d).Adj (bitFlip i u) v).card := rfl
  have h3 : (univ.filter fun i => (Q d).Adj (bitFlip i u) v).card = if hammingDist u v = 2 then 2 else 0 := by
    convert h1
  rw [h2, h3]
  split <;> omega

lemma comm_symm (u v : V d) : comm u v = comm v u := by
  rcases eq_or_ne u v with rfl | h
  · rfl
  have key : ∀ {u v : V d}, u ≠ v → comm u v = if hammingDist u v = 2 then 2 else 0 := by
    intro u v h
    have h1 := Gray3.WalkCost.count_flip h
    rw [sum_boole, Nat.cast_id] at h1
    unfold comm
    convert h1
  rw [key h, key h.symm, hammingDist_comm]

lemma comm_le (u v : V d) : comm u v ≤ d := (card_filter_le _ _).trans_eq (by simp)

lemma flip_swap (i j : Fin d) (v : V d) : bitFlip i (bitFlip j v) = bitFlip j (bitFlip i v) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  funext k
  by_cases hi : k = i
  · subst hi
    rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_ne h, RuskeySavage.flip_apply_ne h,
      RuskeySavage.flip_apply_self]
  · by_cases hj : k = j
    · subst hj
      rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_ne hi, RuskeySavage.flip_apply_ne hi,
        RuskeySavage.flip_apply_self]
    · rw [RuskeySavage.flip_apply_ne hi, RuskeySavage.flip_apply_ne hj, RuskeySavage.flip_apply_ne hj,
        RuskeySavage.flip_apply_ne hi]

lemma adj_flip_iff (i : Fin d) (u v : V d) : (Q d).Adj (bitFlip i u) v ↔ (Q d).Adj u (bitFlip i v) := by
  have h : ∀ u v : V d, (Q d).Adj (bitFlip i u) v → (Q d).Adj u (bitFlip i v) := by
    intro u v h
    obtain ⟨j, rfl⟩ := RuskeySavage.adj_iff_flip.mp h
    rw [flip_swap i j, RuskeySavage.flip_flip]
    exact RuskeySavage.adj_flip j u
  refine ⟨h u v, fun h' => ?_⟩
  exact (h v u h'.symm).symm

lemma comm_flip (i : Fin d) (u v : V d) : comm (bitFlip i u) v = comm u (bitFlip i v) := by
  unfold comm
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  rw [flip_swap j i u, adj_flip_iff]

lemma sum_comm_le {b : ℝ} (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) (u : V d) : ((∑ v ∈ B, comm u v : ℕ) : ℝ) ≤ d * b := by
  have h : ∑ v ∈ B, comm u v = ∑ i, (nbrs B (bitFlip i u)).card := by
    simp only [comm, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Cycles.contacts_eq, Gray3.WalkCost.contacts, card_filter]
  rw [h]
  push_cast
  refine (sum_le_card_nsmul _ _ b fun i _ => hb _).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma sum_comm_univ (u : V d) : ∑ v, comm u v = d * d := by
  simp only [comm, card_filter]
  rw [sum_comm]
  have h (i : Fin d) : ∑ v, (if (Q d).Adj (bitFlip i u) v then 1 else 0) = d := by
    rw [← card_filter]
    exact Gray3.Q_degree d _
  simp_rw [h]
  simp

/-! ### Slots -/

/-- The slots: one for the vertices of `H`, two for the others. -/
def Sl (B H : Finset (V d)) : Type := {s : V d × Bool // s.1 ∈ B ∧ (s.1 ∈ H → s.2 = false)}

instance : Fintype (Sl B H) := by unfold Sl; infer_instance
instance : DecidableEq (Sl B H) := fun _ _ => Classical.propDecidable _

/-- The vertex of a slot. -/
def Sl.v (s : Sl B H) : V d := s.1.1

lemma Sl.mem (s : Sl B H) : s.v ∈ B := s.2.1

lemma slots_sum (f : V d → ℝ) (hf : ∀ v, 0 ≤ f v) : ∑ s : Sl B H, f s.v ≤ 2 * ∑ v ∈ B, f v := by
  have h1 : ∑ s : Sl B H, f s.v = ∑ s ∈ univ.filter (fun s : V d × Bool => s.1 ∈ B ∧ (s.1 ∈ H → s.2 = false)), f s.1 := by
    exact (Finset.sum_subtype (univ.filter fun s : V d × Bool => s.1 ∈ B ∧ (s.1 ∈ H → s.2 = false))
      (fun s : V d × Bool => by simp only [mem_filter, mem_univ, true_and]) (fun s : V d × Bool => f s.1)).symm
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg (t := B ×ˢ univ) (fun s hs => ?_) fun s _ _ => hf _).trans ?_
  · exact mem_product.mpr ⟨(mem_filter.mp hs).2.1, mem_univ _⟩
  · rw [sum_product]
    simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
    rw [mul_sum]
    norm_num

/-- The allowed directions. -/
def allow (B S : Finset (V d)) (v : V d) : Finset (Fin d) := univ.filter fun i => bitFlip i v ∉ B ∧ bitFlip i v ∉ S

/-- The random choice. -/
def slotsP (B H S : Finset (V d)) (hne : ∀ v, (allow B S v).Nonempty) : FinProd where
  ι := Sl B H
  Ω := fun s => {i // i ∈ allow B S s.v}
  p := fun s _ => ((allow B S s.v).card : ℝ)⁻¹
  p_nonneg := fun _ _ => by positivity
  p_sum := fun s => by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (hne s.v).card_pos.ne')

variable {hne : ∀ v, (allow B S v).Nonempty}

/-- The end of a slot. -/
def endp (ω : (slotsP B H S hne).Outcome) (s : Sl B H) : V d := bitFlip (ω s).1 s.v

lemma endp_notMem (ω : (slotsP B H S hne).Outcome) (s : Sl B H) : endp ω s ∉ B ∧ endp ω s ∉ S :=
  (mem_filter.mp (ω s).2).2

/-- The size of the sets of directions. -/
def Wide (B S : Finset (V d)) (K : ℝ) : Prop := ∀ v, (d : ℝ) ≤ K * (allow B S v).card

lemma pr_le {K : ℝ} (hK : Wide B S K) (hd : 0 < d) (s : Sl B H) (E : Finset {i // i ∈ allow B S s.v}) (n : ℕ)
    (hE : (E.image Subtype.val).card ≤ n) : pr (slotsP B H S hne) s E ≤ n * (K / d) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (0 : ℝ) < (allow B S s.v).card := by exact_mod_cast (hne s.v).card_pos
  have h1 : pr (slotsP B H S hne) s E = E.card * ((allow B S s.v).card : ℝ)⁻¹ := by
    unfold pr
    change ∑ _a ∈ E, ((allow B S s.v).card : ℝ)⁻¹ = _
    rw [sum_const, nsmul_eq_mul]
  have h2 : ((allow B S s.v).card : ℝ)⁻¹ ≤ K / d := by
    rw [inv_eq_one_div, div_le_div_iff₀ hc hdr, one_mul]
    exact hK s.v
  rw [card_image_of_injective _ Subtype.val_injective] at hE
  rw [h1]
  have h3 : (E.card : ℝ) ≤ n := by exact_mod_cast hE
  gcongr

/-- The exponential bound, for the slots. -/
lemma slot_tail (E : ∀ s : Sl B H, Finset {i // i ∈ allow B S s.v}) (lam : ℝ) (N : (slotsP B H S hne).Outcome → Finset (Sl B H))
    (hN : ∀ ω, ∀ s ∈ N ω, (ω s : {i // i ∈ allow B S s.v}) ∈ E s) :
    (slotsP B H S hne).prob (fun ω => lam ≤ ((N ω).card : ℝ)) ≤
      Real.exp (-lam + 2 * ∑ s : Sl B H, pr (slotsP B H S hne) s (E s)) :=
  count_tail' (slotsP B H S hne) E lam N hN

/-! ### Events -/

/-- A vertex whose edges in direction `i` are at distance two from the edge at `x`. -/
def nearBy (x : V d) (i : Fin d) (v : V d) : Prop := (v ≠ x ∧ 0 < comm x v) ∨ (bitFlip i v ≠ x ∧ 0 < comm x (bitFlip i v))

/-- The indices of the events. -/
abbrev Ev (B H : Finset (V d)) := (Sl B H × Sl B H) ⊕ (V d ⊕ V d × Fin d)

/-- The events. -/
def bad (lam₁ lam₂ : ℝ) : Ev B H → (slotsP B H S hne).Outcome → Prop
  | .inl q, ω => q.1 ≠ q.2 ∧ endp ω q.1 = endp ω q.2
  | .inr (.inl x), ω => lam₁ ≤ ((univ.filter fun s : Sl B H => (Q d).Adj (endp ω s) x).card : ℝ)
  | .inr (.inr y), ω => lam₂ ≤ ((univ.filter fun s : Sl B H => (ω s).1 = y.2 ∧ nearBy y.1 y.2 s.v).card : ℝ)

/-- The slots on which an event depends. -/
def dep : Ev B H → Finset (Sl B H)
  | .inl q => {q.1, q.2}
  | .inr (.inl x) => univ.filter fun s => 0 < comm s.v x
  | .inr (.inr y) => univ.filter fun s => nearBy y.1 y.2 s.v

lemma bad_dep (lam₁ lam₂ : ℝ) (e : Ev B H) :
    (slotsP B H S hne).DependsOn (bad lam₁ lam₂ e) ((dep e : Finset (Sl B H)) : Set (Sl B H)) := by
  intro ω ω' h
  match e with
  | .inl q =>
    have h1 : ω q.1 = ω' q.1 := h q.1 (mem_coe.mpr (mem_insert_self _ _))
    have h2 : ω q.2 = ω' q.2 := h q.2 (mem_coe.mpr (mem_insert_of_mem (mem_singleton_self _)))
    simp only [bad, endp, h1, h2]
  | .inr (.inl x) =>
    have h1 : (univ.filter fun s : Sl B H => (Q d).Adj (endp ω s) x) = univ.filter fun s : Sl B H => (Q d).Adj (endp ω' s) x := by
      refine filter_congr fun s _ => ?_
      by_cases hs : 0 < comm s.v x
      · have h1 : ω s = ω' s := h s (mem_filter.mpr ⟨mem_univ _, hs⟩)
        simp only [endp, h1]
      · have h2 : ∀ ω : (slotsP B H S hne).Outcome, ¬ (Q d).Adj (endp ω s) x := fun ω ha =>
          hs (card_pos.mpr ⟨(ω s).1, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)
        exact iff_of_false (h2 ω) (h2 ω')
    simp only [bad, h1]
  | .inr (.inr y) =>
    have h1 : (univ.filter fun s : Sl B H => (ω s).1 = y.2 ∧ nearBy y.1 y.2 s.v) =
        univ.filter fun s : Sl B H => (ω' s).1 = y.2 ∧ nearBy y.1 y.2 s.v := by
      refine filter_congr fun s _ => ?_
      by_cases hs : nearBy y.1 y.2 s.v
      · have h1 : ω s = ω' s := h s (mem_filter.mpr ⟨mem_univ _, hs⟩)
        rw [h1]
      · simp [hs]
    simp only [bad, h1]

/-- The parameters of the events. -/
def par (K y : ℝ) : Ev B H → ℝ
  | .inl q => 4 * comm q.1.v q.2.v * (K / d) ^ 2
  | .inr _ => y

section Bounds
variable {K b : ℝ}

/-- Sum of the numbers of common neighbors over the slots. -/
lemma slots_comm (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) (u : V d) : ∑ s : Sl B H, (comm u s.v : ℝ) ≤ 2 * (d * b) := by
  refine (slots_sum (fun v => (comm u v : ℝ)) fun v => Nat.cast_nonneg _).trans ?_
  have := sum_comm_le hb u
  push_cast at this
  linarith

lemma dep_card₁ (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) (x : V d) :
    ((univ.filter fun s : Sl B H => 0 < comm s.v x).card : ℝ) ≤ 2 * (d * b) := by
  refine le_trans ?_ (slots_comm (H := H) hb x)
  rw [card_filter]
  push_cast
  refine sum_le_sum fun s _ => ?_
  rw [comm_symm x s.v]
  split
  · next h => exact_mod_cast h
  · exact Nat.cast_nonneg _

lemma dep_card₂ (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) (x : V d) (i : Fin d) :
    ((univ.filter fun s : Sl B H => nearBy x i s.v).card : ℝ) ≤ 4 * (d * b) := by
  have h1 := slots_comm (H := H) hb x
  have h2 := slots_comm (H := H) hb (bitFlip i x)
  have h3 : ((univ.filter fun s : Sl B H => nearBy x i s.v).card : ℝ) ≤
      ∑ s : Sl B H, ((comm x s.v : ℝ) + comm (bitFlip i x) s.v) := by
    rw [card_filter]
    push_cast
    refine sum_le_sum fun s _ => ?_
    rw [comm_flip]
    split
    · next h =>
      rcases h with h | h
      · have : (1 : ℝ) ≤ comm x s.v := by exact_mod_cast h.2
        linarith [show (0 : ℝ) ≤ comm x (bitFlip i s.v) from Nat.cast_nonneg _]
      · have : (1 : ℝ) ≤ comm x (bitFlip i s.v) := by exact_mod_cast h.2
        linarith [show (0 : ℝ) ≤ comm x s.v from Nat.cast_nonneg _]
    · positivity
  rw [sum_add_distrib] at h3
  linarith

/-- The probability of a collision. -/
lemma collision (hK : Wide B S K) (hd : 0 < d) (hK0 : 0 ≤ K) (q : Sl B H × Sl B H) :
    (slotsP B H S hne).prob (bad (0 : ℝ) 0 (.inl q)) ≤ comm q.1.v q.2.v * (K / d) ^ 2 := by
  obtain ⟨s, t⟩ := q
  by_cases hst : s = t
  · have h0 : (slotsP B H S hne).prob (bad (0 : ℝ) 0 (.inl (s, t))) = 0 := by
      unfold FinProd.prob
      refine sum_eq_zero fun ω _ => ite_eq_right ?_
      exact fun h => h.1 hst
    rw [h0]
    positivity
  let I := univ.filter fun i => (Q d).Adj (bitFlip i s.v) t.v
  let E (i : Fin d) : Finset {a // a ∈ allow B S s.v} := univ.filter fun a => a.1 = i
  let F (i : Fin d) : Finset {a // a ∈ allow B S t.v} := univ.filter fun a => bitFlip a.1 t.v = bitFlip i s.v
  let A (i : Fin d) (ω : (slotsP B H S hne).Outcome) : Prop := ω s ∈ E i ∧ ω t ∈ F i
  have h1 : (slotsP B H S hne).prob (bad (0 : ℝ) 0 (.inl (s, t))) ≤ (slotsP B H S hne).prob (fun ω => ∃ i ∈ I, A i ω) := by
    refine FinProd.prob_mono _ fun ω h => ?_
    have he : bitFlip (ω s).1 s.v = bitFlip (ω t).1 t.v := h.2
    have m1' : ∀ a : {a // a ∈ allow B S s.v}, a ∈ E a.1 := fun a => mem_filter.mpr ⟨mem_univ _, rfl⟩
    have m2' : ∀ (a : {a // a ∈ allow B S t.v}) i, bitFlip i s.v = bitFlip a.1 t.v → a ∈ F i :=
      fun a i h => mem_filter.mpr ⟨mem_univ _, h.symm⟩
    have m1 := m1' (ω s)
    have m2 := m2' (ω t) (ω s).1 he
    refine ⟨(ω s).1, mem_filter.mpr ⟨mem_univ _, ?_⟩, m1, m2⟩
    rw [he]
    exact (RuskeySavage.adj_flip _ _).symm
  refine h1.trans ((prob_union _ I A).trans ?_)
  have h2 : ∀ i ∈ I, (slotsP B H S hne).prob (A i) ≤ (K / d) ^ 2 := by
    intro i _
    have h3 : (slotsP B H S hne).prob (A i) = pr (slotsP B H S hne) s (E i) * pr (slotsP B H S hne) t (F i) :=
      prob_two (slotsP B H S hne) (i := s) (j := t) hst (E i) (F i)
    rw [h3, pow_two]
    have p1 := pr_le (hne := hne) hK hd s (E i) 1 (by
      refine card_le_one.mpr fun a ha a' ha' => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨x', hx', rfl⟩ := mem_image.mp ha'
      rw [(mem_filter.mp hx).2, (mem_filter.mp hx').2])
    have p2 := pr_le (hne := hne) hK hd t (F i) 1 (by
      refine card_le_one.mpr fun a ha a' ha' => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨x', hx', rfl⟩ := mem_image.mp ha'
      exact RuskeySavage.flip_inj_left ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm))
    rw [Nat.cast_one, one_mul] at p1 p2
    exact mul_le_mul p1 p2 (pr_nonneg _ _ _) (by positivity)
  exact (sum_le_card_nsmul _ _ _ h2).trans_eq (nsmul_eq_mul _ _)

/-- The probability that many ends are close to a vertex. -/
lemma many_ends (hK : Wide B S K) (hd : 0 < d) (hK0 : 0 ≤ K) (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) (lam : ℝ) (x : V d) :
    (slotsP B H S hne).prob (bad lam 0 (.inr (.inl x))) ≤ Real.exp (-lam + 4 * (K * b)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  let E : ∀ s : Sl B H, Finset {i // i ∈ allow B S s.v} := fun s => univ.filter fun a => (Q d).Adj (bitFlip a.1 s.v) x
  have h1 : (slotsP B H S hne).prob (bad lam 0 (.inr (.inl x))) ≤
      Real.exp (-lam + 2 * ∑ s : Sl B H, pr (slotsP B H S hne) s (E s)) := by
    refine slot_tail E lam (fun ω => univ.filter fun s : Sl B H => (Q d).Adj (endp ω s) x) fun ω s hs => ?_
    have key : ∀ a : {i // i ∈ allow B S s.v}, (Q d).Adj (bitFlip a.1 s.v) x → a ∈ E s :=
      fun a h => mem_filter.mpr ⟨mem_univ _, h⟩
    exact key (ω s) (mem_filter.mp hs).2
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have h2 : ∑ s : Sl B H, pr (slotsP B H S hne) s (E s) ≤ ∑ s : Sl B H, (comm x s.v : ℝ) * (K / d) := by
    refine sum_le_sum fun s _ => pr_le hK hd s (E s) _ ?_
    rw [comm_symm]
    refine card_le_card fun i hi => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  rw [← sum_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right (slots_comm (H := H) hb x) (show 0 ≤ K / d by positivity)
  have h4 : 2 * (d * b) * (K / d) = 2 * (K * b) := by field_simp
  rw [h4] at h3
  have h5 := h2.trans h3
  linarith

/-- The probability that many edges are at distance two from an edge. -/
lemma many_edges (hK : Wide B S K) (hd : 0 < d) (hK0 : 0 ≤ K) (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) (lam : ℝ)
    (x : V d) (i : Fin d) :
    (slotsP B H S hne).prob (bad 0 lam (.inr (.inr (x, i)))) ≤ Real.exp (-lam + 8 * (K * b)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  let E : ∀ s : Sl B H, Finset {i // i ∈ allow B S s.v} := fun s => univ.filter fun a => a.1 = i ∧ nearBy x i s.v
  have h1 : (slotsP B H S hne).prob (bad 0 lam (.inr (.inr (x, i)))) ≤
      Real.exp (-lam + 2 * ∑ s : Sl B H, pr (slotsP B H S hne) s (E s)) := by
    refine slot_tail E lam (fun ω => univ.filter fun s : Sl B H => (ω s).1 = i ∧ nearBy x i s.v) fun ω s hs => ?_
    have key : ∀ a : {i // i ∈ allow B S s.v}, a.1 = i ∧ nearBy x i s.v → a ∈ E s :=
      fun a h => mem_filter.mpr ⟨mem_univ _, h⟩
    exact key (ω s) (mem_filter.mp hs).2
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have h2 : ∑ s : Sl B H, pr (slotsP B H S hne) s (E s) ≤ ∑ s : Sl B H, (if nearBy x i s.v then 1 else 0) * (K / d) := by
    refine sum_le_sum fun s _ => ?_
    by_cases hs : nearBy x i s.v
    · rw [ite_eq_left hs]
      have := pr_le (hne := hne) hK hd s (E s) 1 (by
        refine card_le_one.mpr fun a ha a' ha' => ?_
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
        obtain ⟨y', hy', rfl⟩ := mem_image.mp ha'
        rw [(mem_filter.mp hy).2.1, (mem_filter.mp hy').2.1])
      rwa [Nat.cast_one] at this
    · rw [ite_eq_right hs, zero_mul]
      have : E s = ∅ := filter_eq_empty_iff.mpr fun a _ h => hs h.2
      rw [this]
      exact (sum_empty).le
  rw [← sum_mul, sum_boole] at h2
  have h3 := mul_le_mul_of_nonneg_right (dep_card₂ (H := H) hb x i) (show 0 ≤ K / d by positivity)
  have h4 : 4 * (d * b) * (K / d) = 4 * (K * b) := by field_simp
  rw [h4] at h3
  have h5 := h2.trans h3
  linarith

end Bounds

end GrayFine.Sat
