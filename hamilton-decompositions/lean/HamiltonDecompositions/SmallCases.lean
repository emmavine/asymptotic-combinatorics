module

public import HamiltonDecompositions.Statement
public import TwoFactorizations.SmallCases

/-!
# Small cases, as tests of the definitions

`K_3` has 1 ordered Hamilton decomposition, `K_5` has 12, `K_7` has 5760. The counts are made by the kernel of Lean
(`decide +kernel`). On at most five vertices a 2-regular graph is connected; on seven vertices it is
connected if and only if it has no triangle, and the search over the colourings of the 21 edges tests this at the end.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset
open TwoFactorizations (Cset degAt dl card_Cset_cons card_Cset_nil degAt_cons degAt_update force force_eq try1 try1_eq
  digit_enc enc enc_sub enc_dl pairs mem_pairs pairs_nodup colourGraph colourGraph_adj ncard_colourGraph colouring
  colourGraph_colouring numTwoFactorizations IsTwoFactorization numTwoFactorizations_one numTwoFactorizations_two)
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-! ## Connected 2-regular graphs on few vertices -/

theorem exists_nbrs {G : SimpleGraph (Fin N)} {v : Fin N} (h : (G.neighborSet v).ncard = 2) :
    ∃ a b, a ≠ b ∧ ∀ w, G.Adj v w ↔ w = a ∨ w = b := by
  obtain ⟨a, b, hab, h⟩ := Set.ncard_eq_two.1 h
  exact ⟨a, b, hab, fun w => by rw [← SimpleGraph.mem_neighborSet, h]; simp⟩

/-- Two vertices in different components, with `c` vertices in each component. -/
theorem connected_of_reach {G : SimpleGraph (Fin N)} {c : ℕ} (hN : N < 2 * c) (h0 : 0 < N)
    (h : ∀ v, ∃ S : Finset (Fin N), S.card = c ∧ ∀ w ∈ S, G.Reachable v w) : G.Connected := by
  have : Nonempty (Fin N) := ⟨⟨0, h0⟩⟩
  refine ⟨fun u v => ?_⟩
  by_contra huv
  obtain ⟨S, hS, hS'⟩ := h u
  obtain ⟨T, hT, hT'⟩ := h v
  have hd : Disjoint S T := Finset.disjoint_left.2 fun w h1 h2 => huv ((hS' w h1).trans (hT' w h2).symm)
  have := card_le_univ (S ∪ T)
  rw [card_union_of_disjoint hd, hS, hT, Fintype.card_fin] at this
  omega

theorem connected_of_le_five {G : SimpleGraph (Fin N)} (h0 : 0 < N) (hN : N ≤ 5)
    (h : ∀ v, (G.neighborSet v).ncard = 2) : G.Connected := by
  refine connected_of_reach (c := 3) (by omega) h0 fun v => ?_
  obtain ⟨a, b, hab, hv⟩ := exists_nbrs (h v)
  have ha : G.Adj v a := (hv a).2 (Or.inl rfl)
  have hb : G.Adj v b := (hv b).2 (Or.inr rfl)
  refine ⟨{v, a, b}, card_eq_three.2 ⟨v, a, b, ha.ne, hb.ne, hab, rfl⟩, ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro w (rfl | rfl | rfl)
  · rfl
  · exact ha.reachable
  · exact hb.reachable

theorem connected_iff_seven {G : SimpleGraph (Fin 7)} (h : ∀ v, (G.neighborSet v).ncard = 2) :
    G.Connected ↔ ∀ a b d, a < b → b < d → ¬(G.Adj a b ∧ G.Adj a d ∧ G.Adj b d) := by
  constructor
  · rintro hc a b d hab hbd ⟨h1, h2, h3⟩
    have key : ∀ x y : Fin 7, x ∈ ({a, b, d} : Finset (Fin 7)) → G.Adj x y → y ∈ ({a, b, d} : Finset (Fin 7)) := by
      intro x y hx hxy
      obtain ⟨p, q, hpq, hx'⟩ := exists_nbrs (h x)
      have hy := (hx' y).1 hxy
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · have e1 := (hx' b).1 h1
        have e2 := (hx' d).1 h2
        have := hbd.ne
        grind
      · have e1 := (hx' a).1 h1.symm
        have e2 := (hx' d).1 h3
        have := (hab.trans hbd).ne
        grind
      · have e1 := (hx' a).1 h2.symm
        have e2 := (hx' b).1 h3.symm
        have := hab.ne
        grind
    have hall : ∀ y, y ∈ ({a, b, d} : Finset (Fin 7)) := by
      intro y
      obtain ⟨p⟩ := hc.preconnected a y
      have : ∀ (x y : Fin 7), G.Walk x y → x ∈ ({a, b, d} : Finset (Fin 7)) → y ∈ ({a, b, d} : Finset (Fin 7)) := by
        intro x y p
        induction p with
        | nil => exact id
        | cons hxy _ ih => exact fun hx => ih (key _ _ hx hxy)
      exact this a y p (by simp)
    have h7 : (univ : Finset (Fin 7)).card ≤ 3 :=
      (card_le_card fun y _ => hall y).trans card_le_three
    simp at h7
  · intro ht
    have ht' : ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → False := by
      intro a b d h1 h2 h3
      have n1 := h1.ne; have n2 := h2.ne; have n3 := h3.ne
      rcases lt_or_gt_of_ne n1 with l1 | l1 <;> rcases lt_or_gt_of_ne n2 with l2 | l2 <;>
        rcases lt_or_gt_of_ne n3 with l3 | l3
      · exact ht a b d l1 l3 ⟨h1, h2, h3⟩
      · exact ht a d b l2 l3 ⟨h2, h1, h3.symm⟩
      · exact absurd (l1.trans l3) (not_lt.2 l2.le)
      · exact ht d a b l2 l1 ⟨h2.symm, h3.symm, h1⟩
      · exact ht b a d l1 l2 ⟨h1.symm, h3, h2⟩
      · exact absurd (l3.trans l1) (not_lt.2 l2.le)
      · exact ht b d a l3 l2 ⟨h3, h1.symm, h2.symm⟩
      · exact ht d b a l3 l1 ⟨h3.symm, h2.symm, h1.symm⟩
    refine connected_of_reach (c := 4) (by omega) (by omega) fun v => ?_
    obtain ⟨a, b, hab, hv⟩ := exists_nbrs (h v)
    have ha : G.Adj v a := (hv a).2 (Or.inl rfl)
    have hb : G.Adj v b := (hv b).2 (Or.inr rfl)
    obtain ⟨p, q, hpq, ha'⟩ := exists_nbrs (h a)
    obtain ⟨c, hc, hcv⟩ : ∃ c, G.Adj a c ∧ c ≠ v := by
      by_cases e : p = v
      · exact ⟨q, (ha' q).2 (Or.inr rfl), fun e' => hpq (e.trans e'.symm)⟩
      · exact ⟨p, (ha' p).2 (Or.inl rfl), e⟩
    have hcb : c ≠ b := by rintro rfl; exact ht' v a c ha hb hc
    refine ⟨{v, a, b, c}, ?_, ?_⟩
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa using hcb.symm
      · simp [hab, hc.ne]
      · simp [ha.ne, hb.ne, hcv.symm]
    · simp only [mem_insert, mem_singleton]
      rintro w (rfl | rfl | rfl | rfl)
      · rfl
      · exact ha.reachable
      · exact hb.reachable
      · exact ha.reachable.trans hc.reachable

/-! ## Decompositions as colourings -/

theorem isHamiltonDecomposition_iff {n : ℕ} {F : Fin n → SimpleGraph (Fin (2 * n + 1))} :
    IsHamiltonDecomposition F ↔ IsTwoFactorization F ∧ ∀ i, (F i).Connected :=
  ⟨fun h => ⟨⟨fun i => (h.1 i).2, h.2⟩, fun i => (h.1 i).1⟩, fun h => ⟨fun i => ⟨h.2 i, h.1.1 i⟩, h.1.2⟩⟩

theorem num_eq_of_le_five {n : ℕ} (hn : 2 * n + 1 ≤ 5) : numHamiltonDecompositions n = numTwoFactorizations n := by
  unfold numHamiltonDecompositions numTwoFactorizations
  refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_)
  rw [isHamiltonDecomposition_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => connected_of_le_five (by omega) hn (h.1 i)⟩⟩

theorem num_eq_Cset (n : ℕ) [NeZero n] :
    numHamiltonDecompositions n = ((Cset (pairs (2 * n + 1)) fun _ (_ : Fin n) => 2).filter
      fun c => ∀ i, (colourGraph c i).Connected).card := by
  unfold numHamiltonDecompositions
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (card_nbij' (fun c i => colourGraph c i) (fun F => colouring F) ?_ ?_ ?_ ?_).symm
  · intro c hc
    obtain ⟨hc, hconn⟩ := mem_filter.1 hc
    obtain ⟨_, h2⟩ := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨mem_univ _, fun i => ⟨hconn i, fun v => ?_⟩, fun u v huv => ?_⟩
    · rw [ncard_colourGraph, h2]
    · rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨c (u, v), (colourGraph_adj h).2 rfl, fun j hj => ((colourGraph_adj h).1 hj).symm⟩
      · exact ⟨c (v, u), ((colourGraph_adj h).2 rfl).symm,
          fun j hj => ((colourGraph_adj h).1 (SimpleGraph.Adj.symm hj)).symm⟩
  · intro F hF
    obtain ⟨h1, h2⟩ := (mem_filter.1 hF).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun q hq => ?_, fun v i => ?_⟩, fun i => ?_⟩
    · rw [mem_pairs] at hq
      exact dif_neg fun h => hq h.1
    · rw [← ncard_colourGraph, colourGraph_colouring h2]
      exact (h1 i).2 v
    · rw [colourGraph_colouring h2]
      exact (h1 i).1
  · intro c hc
    obtain ⟨h1, _⟩ := (mem_filter.1 (mem_filter.1 hc).1).2
    funext q
    beta_reduce
    unfold colouring
    by_cases hq : q.1 < q.2
    · have h : q.1 < q.2 ∧ ∃ i, (colourGraph c i).Adj q.1 q.2 := ⟨hq, c q, (colourGraph_adj hq).2 rfl⟩
      rw [dif_pos h]
      exact ((colourGraph_adj hq).1 h.2.choose_spec).symm
    · rw [dif_neg fun h => hq h.1, h1 q fun h => hq (mem_pairs.1 h)]
  · intro F hF
    exact funext fun i => colourGraph_colouring (mem_filter.1 hF).2.2 i

theorem num_eq_Cset' (n N : ℕ) [NeZero n] (h : N = 2 * n + 1) :
    numHamiltonDecompositions n = ((Cset (pairs N) fun _ (_ : Fin n) => 2).filter
      fun c => ∀ i, (colourGraph c i).Connected).card := by
  subst h; exact num_eq_Cset n

/-! ## The computation, with a test at the leaves -/

variable (M : ℕ) (w : Fin N × Fin N → ℕ)

/-- `A + ∑ M ^ (c q) * w q`. -/
def code (c : Fin N × Fin N → Fin k) : List (Fin N × Fin N) → ℕ → ℕ
  | [], A => A
  | q :: es, A => code c es (A + M ^ (c q).val * w q)

/-- The computable count: `S` keeps the missing degrees, `A` the numbers of edges of each colour in each triangle. -/
def run2 (k : ℕ) (cols : List ℕ) (leaf : ℕ → Bool) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], S, A => bif Nat.beq S 0 then (bif leaf A then 1 else 0) else 0
  | (a, b, w) :: es, S, A =>
    (cols.map fun i => try1 (4 ^ (k * a + i)) (4 ^ (k * b + i)) S fun S' =>
      force (A + M ^ i * w) fun A' => run2 k cols leaf es S' A').sum

theorem code_congr {c c' : Fin N × Fin N → Fin k} : ∀ (es : List (Fin N × Fin N)) (A : ℕ),
    (∀ q ∈ es, c q = c' q) → code M w c es A = code M w c' es A
  | [], _, _ => rfl
  | q :: es, A, h => by
    simp only [code, h q (by simp)]
    exact code_congr es _ fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

theorem card_filter_cons [NeZero k] {q : Fin N × Fin N} {es : List (Fin N × Fin N)} (hq : q ∉ es)
    (s : Fin N → Fin k → ℕ) (leaf : ℕ → Bool) (A : ℕ) :
    ((Cset (q :: es) s).filter fun c => leaf (code M w c (q :: es) A)).card =
      ∑ i, if s q.1 i = 0 ∨ s q.2 i = 0 then 0 else
        ((Cset es fun v j => s v j - dl q i v j).filter fun c => leaf (code M w c es (A + M ^ i.val * w q))).card := by
  rw [card_eq_sum_card_fiberwise (f := fun c => c q) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hi
    have hd := (mem_filter.1 (mem_filter.1 hc).1).2.2
    rcases h with h | h
    · have := hd q.1 i
      rw [degAt_cons hq, h] at this
      simp [dl, hi] at this
    · have := hd q.2 i
      rw [degAt_cons hq, h] at this
      simp [dl, hi] at this
  · rename_i h
    push Not at h
    refine card_nbij' (fun c => Function.update c q 0) (fun c => Function.update c q i) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨hc, hi⟩ := mem_filter.1 hc
      obtain ⟨hc, hl⟩ := mem_filter.1 hc
      obtain ⟨h1, h2⟩ := (mem_filter.1 hc).2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun q' hq' => ?_, fun v j => ?_⟩, ?_⟩ <;> beta_reduce
      · by_cases e : q' = q
        · subst e; simp
        · rw [Function.update_of_ne e]; exact h1 q' (by simp [e, hq'])
      · have h3 := h2 v j
        rw [degAt_cons hq, hi] at h3
        rw [degAt_update hq]
        omega
      · rw [code_congr M w (c' := c) es _ fun q' hq' => Function.update_of_ne (fun e => hq (by rw [← e]; exact hq')) _ _]
        simpa only [code, hi] using hl
    · intro c hc
      obtain ⟨hc, hl⟩ := mem_filter.1 hc
      obtain ⟨h1, h2⟩ := (mem_filter.1 hc).2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun q' hq' => ?_, fun v j => ?_⟩, ?_⟩, by simp⟩ <;>
        beta_reduce
      · rw [List.mem_cons, not_or] at hq'
        rw [Function.update_of_ne hq'.1]; exact h1 q' hq'.2
      · rw [degAt_cons hq, degAt_update hq, h2 v j, Function.update_self]
        beta_reduce
        have : dl q i v j ≤ s v j := by
          unfold dl
          split
          · rename_i h'
            obtain ⟨rfl, h' | h'⟩ := h'
            · subst h'; have := h.1; omega
            · subst h'; have := h.2; omega
          · omega
        omega
      · simp only [code, Function.update_self]
        rw [code_congr M w (c' := c) es _ fun q' hq' => Function.update_of_ne (fun e => hq (by rw [← e]; exact hq')) _ _]
        exact hl
    · intro c hc
      have := (mem_filter.1 hc).2
      simp only [Function.update_idem]
      rw [← this]; exact Function.update_eq_self _ _
    · intro c hc
      have := (mem_filter.1 (mem_filter.1 hc).1).2.1 q hq
      simp only [Function.update_idem]
      rw [← this]; exact Function.update_eq_self _ _

theorem run2_eq [NeZero k] (leaf : ℕ → Bool) : ∀ (es : List (Fin N × Fin N)) (s : Fin N → Fin k → ℕ) (A : ℕ),
    es.Nodup → (∀ q ∈ es, q.1 ≠ q.2) → (∀ v i, s v i < 4) →
    run2 M k ((List.finRange k).map Fin.val) leaf (es.map fun q => (q.1.val, q.2.val, w q)) (enc s) A =
      ((Cset es s).filter fun c => leaf (code M w c es A)).card := by
  intro es
  induction es with
  | nil =>
    intro s A _ _ hs
    have h : enc s = 0 ↔ ∀ v i, s v i = 0 := by
      constructor
      · intro h v i
        rw [← digit_enc hs v i, h]; simp
      · intro h; simp [enc, h]
    simp only [List.map_nil, run2]
    by_cases h0 : enc s = 0
    · have hc := card_Cset_nil s
      rw [if_pos (h.1 h0)] at hc
      rw [h0]
      change (bif leaf A then 1 else 0) = _
      by_cases hA : leaf A = true
      · have e : ((Cset [] s).filter fun c => leaf (code M w c [] A)) = Cset [] s := filter_true_of_mem fun _ _ => hA
        rw [e, hc, hA]; rfl
      · have e : ((Cset [] s).filter fun c => leaf (code M w c [] A)) = ∅ := filter_false_of_mem fun _ _ => hA
        rw [e, Bool.eq_false_iff.2 hA]; rfl
    · have hc := card_Cset_nil s
      rw [if_neg fun h' => h0 (h.2 h'), card_eq_zero] at hc
      have : Nat.beq (enc s) 0 = false := by
        rw [Bool.eq_false_iff]; intro h'; exact h0 (Nat.eq_of_beq_eq_true h')
      rw [this, hc]; rfl
  | cons q es ih =>
    intro s A hnd hne hs
    rw [List.nodup_cons] at hnd
    rw [card_filter_cons M w hnd.1]
    simp only [List.map_cons, run2, List.map_map]
    rw [← List.sum_ofFn, List.ofFn_eq_map]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp]
    rw [try1_eq, digit_enc hs, digit_enc hs]
    have hq := hne q (by simp)
    by_cases h : s q.1 i = 0 ∨ s q.2 i = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      push Not at h
      have hle : ∀ v j, dl q i v j ≤ s v j := by
        intro v j
        unfold dl
        split
        · rename_i h'
          obtain ⟨rfl, h' | h'⟩ := h'
          · subst h'; have := h.1; omega
          · subst h'; have := h.2; omega
        · omega
      rw [← ih _ _ hnd.2 (fun q' hq' => hne q' (List.mem_cons_of_mem _ hq'))
        (fun v j => lt_of_le_of_lt (Nat.sub_le _ _) (hs v j)), enc_sub hle, enc_dl hq, Nat.sub_add_eq, force_eq]

/-! ## The test: three edges of the same colour in a triangle -/

/-- `q` is an edge of the triangle `a < b < d` with the number `T = 49 a + 7 b + d`. -/
def inT (T : Fin 343) (q : Fin 7 × Fin 7) : Prop :=
  T.val / 49 < T.val / 7 % 7 ∧ T.val / 7 % 7 < T.val % 7 ∧
    ((q.1.val = T.val / 49 ∧ q.2.val = T.val / 7 % 7) ∨ (q.1.val = T.val / 49 ∧ q.2.val = T.val % 7) ∨
      (q.1.val = T.val / 7 % 7 ∧ q.2.val = T.val % 7))

instance (T : Fin 343) (q : Fin 7 × Fin 7) : Decidable (inT T q) := by unfold inT; infer_instance

/-- One unit in the field of every triangle which contains `q`. -/
def Wt (q : Fin 7 × Fin 7) : ℕ := ∑ T : Fin 343, if inT T q then 4 ^ T.val else 0

/-- The number of edges of colour `i` in the triangle `T`. -/
def cnt (c : Fin 7 × Fin 7 → Fin 3) (i : Fin 3) (T : Fin 343) : ℕ :=
  ((pairs 7).toFinset.filter fun q => c q = i ∧ inT T q).card

theorem code_eq (c : Fin N × Fin N → Fin k) : ∀ (es : List (Fin N × Fin N)) (A : ℕ),
    code M w c es A = A + (es.map fun q => M ^ (c q).val * w q).sum
  | [], A => by simp [code]
  | q :: es, A => by simp only [code, code_eq c es, List.map_cons, List.sum_cons]; ring

theorem code_enc (c : Fin 7 × Fin 7 → Fin 3) : code (4 ^ 343) Wt c (pairs 7) 0 = enc (cnt c) := by
  rw [code_eq, zero_add, ← List.sum_toFinset _ (pairs_nodup 7)]
  unfold enc cnt Wt
  have h : ∀ (i : Fin 3) (T : Fin 343), ((pairs 7).toFinset.filter fun q => c q = i ∧ inT T q).card *
      4 ^ (343 * i.val + T.val) = ∑ q ∈ (pairs 7).toFinset, if c q = i then
        (if inT T q then 4 ^ (343 * i.val + T.val) else 0) else 0 := by
    intro i T
    rw [card_filter, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    by_cases h1 : c q = i <;> by_cases h2 : inT T q <;> simp [h1, h2]
  simp only [h]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single (c q)]
  · rw [mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [if_pos rfl, mul_ite, mul_zero, pow_add, pow_mul]
  · intro i _ hi
    exact sum_eq_zero fun T _ => if_neg fun e => hi e.symm
  · intro h; exact absurd (mem_univ _) h

theorem card_inT (T : Fin 343) : ((pairs 7).toFinset.filter fun q => inT T q).card ≤ 3 := by
  have : ∀ T : Fin 343, ((pairs 7).filter fun q => inT T q).length ≤ 3 := by decide +kernel
  refine le_trans ?_ (this T)
  have e : ((pairs 7).toFinset.filter fun q => inT T q) = ((pairs 7).filter fun q => inT T q).toFinset := by
    ext q; simp
  rw [e]
  exact List.toFinset_card_le _

theorem cnt_lt (c : Fin 7 × Fin 7 → Fin 3) (i : Fin 3) (T : Fin 343) : cnt c i T < 4 := by
  refine lt_of_le_of_lt (card_le_card fun q hq => ?_) (Nat.lt_succ_of_le (card_inT T))
  rw [mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.2⟩

/-- `∑ 4^t` for `t < 1029`. -/
def mask : ℕ :=
  11030871405674157158644011243066010269164920377929551882967157905928415620733573424877978081799821128939082397328007857320659476190034234400456756014574347305175339474705406665984067498799667919119721007235095063305145077296680876769907402867533199520625201784161725454638959237646017129338044552234301571591480092463673460879593804727147373054244241420058051262490557665051656940444487787229954933030972455842455416735901647311393570526652295135369795451983628708258858900381293298252853624056125891744316942534197486228495700400931156868510899256794261277198882862227875705052268707363823666583400398032575008846730581

theorem mask_lt : mask < 2 ^ 2058 := by decide +kernel

theorem mask_testBit (j : ℕ) : mask.testBit j = true ↔ j < 2058 ∧ j % 2 = 0 := by
  by_cases h : j < 2058
  · have : ∀ j : Fin 2058, mask.testBit j.val = decide (j.val % 2 = 0) := by decide +kernel
    rw [this ⟨j, h⟩]; simp [h]
  · have h1 : mask < 2 ^ j := lt_of_lt_of_le mask_lt
      (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h))
    rw [Nat.testBit_lt_two_pow h1]; simp [h]

/-- No field is equal to three. -/
def leafT (X : ℕ) : Bool := Nat.beq (Nat.land (Nat.land X (X / 2)) mask) 0

theorem leafT_iff (X : ℕ) : leafT X = true ↔ ∀ t < 1029, X / 4 ^ t % 4 ≠ 3 := by
  have h3 : ∀ t, X / 4 ^ t % 4 = 3 ↔ X.testBit (2 * t) = true ∧ X.testBit (2 * t + 1) = true := by
    intro t
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_true_eq,
      pow_succ, ← Nat.div_div_eq_div_mul, pow_mul]
    norm_num
    omega
  have h2 : ∀ j, (X / 2).testBit j = X.testBit (j + 1) := fun j => (Nat.testBit_succ X j).symm
  unfold leafT
  rw [Nat.beq_eq]
  change X &&& (X / 2) &&& mask = 0 ↔ _
  constructor
  · intro h t ht he
    have := congrArg (fun y => y.testBit (2 * t)) h
    simp only [Nat.testBit_and, h2, Nat.zero_testBit, (h3 t).1 he, (mask_testBit (2 * t)).2 ⟨by omega, by omega⟩] at this
    simp at this
  · intro h
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_and, h2, Bool.eq_false_iff]
    intro hj
    rw [Bool.and_eq_true, Bool.and_eq_true, mask_testBit] at hj
    obtain ⟨⟨h1, h4⟩, h5, h6⟩ := hj
    have e : j = 2 * (j / 2) := by omega
    exact h (j / 2) (by omega) ((h3 _).2 ⟨by rw [← e]; exact h1, by rw [← e]; exact h4⟩)

theorem leaf_iff (c : Fin 7 × Fin 7 → Fin 3) : leafT (code (4 ^ 343) Wt c (pairs 7) 0) = true ↔
    ∀ a b d, a < b → b < d → ¬(c (a, b) = c (a, d) ∧ c (a, b) = c (b, d)) := by
  have hd : ∀ (i : Fin 3) (T : Fin 343), code (4 ^ 343) Wt c (pairs 7) 0 / 4 ^ (343 * i.val + T.val) % 4 = cnt c i T := by
    intro i T
    rw [code_enc]
    exact digit_enc (cnt_lt c) i T
  have key : ∀ (a b d : Fin 7) (i : Fin 3) (hab : a < b) (hbd : b < d) (T : Fin 343),
      T.val = 49 * a.val + 7 * b.val + d.val → (cnt c i T = 3 ↔ c (a, b) = i ∧ c (a, d) = i ∧ c (b, d) = i) := by
    intro a b d i hab hbd T hT
    have ha := a.isLt; have hb := b.isLt; have hdd := d.isLt
    have hab' : a.val < b.val := hab
    have hbd' : b.val < d.val := hbd
    have e1 : T.val / 49 = a.val := by omega
    have e2 : T.val / 7 % 7 = b.val := by omega
    have e3 : T.val % 7 = d.val := by omega
    have hin : ∀ q : Fin 7 × Fin 7, inT T q ↔ q = (a, b) ∨ q = (a, d) ∨ q = (b, d) := by
      rintro ⟨x, y⟩
      unfold inT
      rw [e1, e2, e3]
      simp [hab', hbd', Prod.ext_iff, Fin.ext_iff]
    have h3 : (({(a, b), (a, d), (b, d)} : Finset (Fin 7 × Fin 7))).card = 3 :=
      card_eq_three.2 ⟨_, _, _, by simp [hbd.ne], by simp [hab.ne], by simp [hab.ne], rfl⟩
    have hset : ((pairs 7).toFinset.filter fun q => c q = i ∧ inT T q) =
        ({(a, b), (a, d), (b, d)} : Finset (Fin 7 × Fin 7)).filter fun q => c q = i := by
      ext q
      simp only [mem_filter, List.mem_toFinset, mem_pairs, hin, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩
        refine ⟨?_, h1, h2⟩
        rcases h2 with rfl | rfl | rfl
        exacts [hab, hab.trans hbd, hbd]
    unfold cnt
    rw [hset]
    constructor
    · intro h
      have := filter_card_eq (h.trans h3.symm)
      exact ⟨this _ (by simp), this _ (by simp), this _ (by simp)⟩
    · rintro ⟨h1, h2, h4⟩
      rw [filter_true_of_mem, h3]
      simp [h1, h2, h4]
  rw [leafT_iff]
  constructor
  · rintro h a b d hab hbd ⟨h1, h2⟩
    have ha := a.isLt; have hb := b.isLt; have hdd := d.isLt
    let T : Fin 343 := ⟨49 * a.val + 7 * b.val + d.val, by omega⟩
    have hi := (c (a, b)).isLt
    have hT := T.isLt
    refine h (343 * (c (a, b)).val + T.val) (by omega) ?_
    rw [hd]
    exact (key a b d _ hab hbd T rfl).2 ⟨rfl, h1.symm, h2.symm⟩
  · intro h t ht he
    let i : Fin 3 := ⟨t / 343, by omega⟩
    let T : Fin 343 := ⟨t % 343, Nat.mod_lt _ (by norm_num)⟩
    have e : t = 343 * i.val + T.val := (Nat.div_add_mod t 343).symm
    rw [e, hd] at he
    by_cases hT : T.val / 49 < T.val / 7 % 7 ∧ T.val / 7 % 7 < T.val % 7
    · have hTlt := T.isLt
      obtain ⟨h1, h2, h3⟩ := (key ⟨T.val / 49, by omega⟩ ⟨T.val / 7 % 7, by omega⟩ ⟨T.val % 7, by omega⟩ i hT.1 hT.2 T
        (by simp only; omega)).1 he
      exact h _ _ _ hT.1 hT.2 ⟨h1.trans h2.symm, h1.trans h3.symm⟩
    · have : cnt c i T = 0 := by
        unfold cnt
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro q _ ⟨_, h1, h2, _⟩
        exact hT ⟨h1, h2⟩
      omega

theorem colour_deg [NeZero k] {c : Fin N × Fin N → Fin k} (h : c ∈ Cset (pairs N) fun _ _ => 2) (i : Fin k)
    (v : Fin N) : ((colourGraph c i).neighborSet v).ncard = 2 := by
  rw [ncard_colourGraph]; exact (mem_filter.1 h).2.2 v i

theorem connected_iff_colours {c : Fin 7 × Fin 7 → Fin 3} (hdeg : ∀ i v, ((colourGraph c i).neighborSet v).ncard = 2) :
    (∀ i, (colourGraph c i).Connected) ↔ ∀ a b d, a < b → b < d → ¬(c (a, b) = c (a, d) ∧ c (a, b) = c (b, d)) := by
  constructor
  · rintro h a b d hab hbd ⟨h1, h2⟩
    exact (connected_iff_seven (hdeg (c (a, b)))).1 (h _) a b d hab hbd
      ⟨(colourGraph_adj hab).2 rfl, (colourGraph_adj (hab.trans hbd)).2 h1.symm, (colourGraph_adj hbd).2 h2.symm⟩
  · intro h i
    refine (connected_iff_seven (hdeg i)).2 ?_
    rintro a b d hab hbd ⟨h1, h2, h3⟩
    rw [colourGraph_adj hab] at h1
    rw [colourGraph_adj (hab.trans hbd)] at h2
    rw [colourGraph_adj hbd] at h3
    exact h a b d hab hbd ⟨h1.trans h2.symm, h1.trans h3.symm⟩

set_option maxRecDepth 20000 in
theorem num_three_eq_run : numHamiltonDecompositions 3 = run2 (4 ^ 343) 3 ((List.finRange 3).map Fin.val) leafT
      ((pairs 7).map fun q => (q.1.val, q.2.val, Wt q)) (enc fun (_ : Fin 7) (_ : Fin 3) => 2) 0 := by
  have hne : ∀ q ∈ pairs 7, q.1 ≠ q.2 := fun q hq => (mem_pairs.1 hq).ne
  have h7 : 7 = 2 * 3 + 1 := by norm_num
  have h4 : ∀ (v : Fin 7) (i : Fin 3), (fun (_ : Fin 7) (_ : Fin 3) => 2) v i < 4 := fun _ _ => by norm_num
  have hrun := run2_eq (N := 7) (k := 3) (4 ^ 343) Wt leafT (pairs 7) (fun _ _ => 2) 0 (pairs_nodup 7) hne h4
  refine (num_eq_Cset' 3 7 h7).trans (Eq.trans ?_ hrun.symm)
  have key : ∀ c ∈ Cset (N := 7) (k := 3) (pairs 7) (fun _ _ => 2), (∀ i, (colourGraph c i).Connected) ↔
      leafT (code (4 ^ 343) Wt c (pairs 7) 0) = true := fun c hc =>
    (connected_iff_colours (@colour_deg 7 3 _ c hc)).trans (leaf_iff c).symm
  exact congrArg card (filter_congr key)

/-- `K_3` has one Hamilton decomposition. -/
theorem num_one : numHamiltonDecompositions 1 = 1 := by
  rw [num_eq_of_le_five (by norm_num), numTwoFactorizations_one]

/-- `K_5` has 12 ordered Hamilton decompositions. -/
theorem num_two : numHamiltonDecompositions 2 = 12 := by
  rw [num_eq_of_le_five (by norm_num), numTwoFactorizations_two]

end

end HamiltonDecompositions
