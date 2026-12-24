module

public import TwoFactorizations.Statement

/-!
# Small cases, as tests of the definitions

`K_3` has 1 ordered two-factorization, `K_5` has 12, `K_7` has 13950. The count is made by the kernel of Lean
(`decide +kernel`): the edges are coloured one after the other, and `run` keeps in base 4 the number
of edges of each colour which are still missing at each vertex.
-/

@[expose] public section

namespace TwoFactorizations

open Finset
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-- The number of edges of the list `es` at the vertex `v` with the colour `i`. -/
def degAt (es : List (Fin N × Fin N)) (c : Fin N × Fin N → Fin k) (v : Fin N) (i : Fin k) : ℕ :=
  (es.toFinset.filter fun q => c q = i ∧ (q.1 = v ∨ q.2 = v)).card

/-- Colourings of the edges of `es` with prescribed degrees `s v i`. The other pairs get the colour `0`. -/
def Cset [NeZero k] (es : List (Fin N × Fin N)) (s : Fin N → Fin k → ℕ) : Finset (Fin N × Fin N → Fin k) :=
  univ.filter fun c => (∀ q, q ∉ es → c q = 0) ∧ ∀ v i, degAt es c v i = s v i

/-- One edge of colour `i` at `q.1` and at `q.2`. -/
def dl (q : Fin N × Fin N) (i : Fin k) (v : Fin N) (j : Fin k) : ℕ := if j = i ∧ (q.1 = v ∨ q.2 = v) then 1 else 0

theorem degAt_cons {q : Fin N × Fin N} {es : List (Fin N × Fin N)} (hq : q ∉ es)
    (c : Fin N × Fin N → Fin k) (v : Fin N) (j : Fin k) :
    degAt (q :: es) c v j = degAt es c v j + dl q (c q) v j := by
  unfold degAt dl
  rw [List.toFinset_cons, filter_insert]
  split
  · rename_i h
    rw [card_insert_of_notMem (fun h' => hq (List.mem_toFinset.1 (mem_filter.1 h').1)), if_pos ⟨h.1.symm, h.2⟩]
  · rename_i h
    rw [if_neg fun h' => h ⟨h'.1.symm, h'.2⟩, add_zero]

theorem degAt_congr {es : List (Fin N × Fin N)} {c c' : Fin N × Fin N → Fin k} (h : ∀ q ∈ es, c q = c' q)
    (v : Fin N) (j : Fin k) : degAt es c v j = degAt es c' v j := by
  unfold degAt
  congr 1
  refine filter_congr fun q hq => ?_
  rw [h q (List.mem_toFinset.1 hq)]

theorem degAt_update {q : Fin N × Fin N} {es : List (Fin N × Fin N)} (hq : q ∉ es)
    (c : Fin N × Fin N → Fin k) (i : Fin k) (v : Fin N) (j : Fin k) :
    degAt es (Function.update c q i) v j = degAt es c v j :=
  degAt_congr (c := Function.update c q i) (c' := c)
    (fun q' hq' => Function.update_of_ne (fun e => hq (by rw [← e]; exact hq')) _ _) v j

theorem card_Cset_nil [NeZero k] (s : Fin N → Fin k → ℕ) :
    (Cset (N := N) (k := k) [] s).card = if ∀ v i, s v i = 0 then 1 else 0 := by
  split
  · rename_i h
    rw [card_eq_one]
    refine ⟨fun _ => 0, ?_⟩
    ext c
    simp only [Cset, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun hc => funext fun q => hc.1 q (by simp)
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun v i => by simp [degAt, h]⟩
  · rename_i h
    rw [card_eq_zero, Cset, filter_eq_empty_iff]
    rintro c _ ⟨_, hc⟩
    exact h fun v i => by rw [← hc v i]; simp [degAt]

theorem card_Cset_cons [NeZero k] {q : Fin N × Fin N} {es : List (Fin N × Fin N)} (hq : q ∉ es)
    (s : Fin N → Fin k → ℕ) :
    (Cset (q :: es) s).card =
      ∑ i, if s q.1 i = 0 ∨ s q.2 i = 0 then 0 else (Cset es fun v j => s v j - dl q i v j).card := by
  rw [card_eq_sum_card_fiberwise (f := fun c => c q) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hi
    have hd := (mem_filter.1 hc).2.2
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
      obtain ⟨h1, h2⟩ := (mem_filter.1 hc).2
      refine mem_filter.2 ⟨mem_univ _, fun q' hq' => ?_, fun v j => ?_⟩ <;> beta_reduce
      · by_cases e : q' = q
        · subst e; simp
        · rw [Function.update_of_ne e]; exact h1 q' (by simp [e, hq'])
      · have h3 := h2 v j
        rw [degAt_cons hq, hi] at h3
        rw [degAt_update hq]
        omega
    · intro c hc
      obtain ⟨h1, h2⟩ := (mem_filter.1 hc).2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun q' hq' => ?_, fun v j => ?_⟩, by simp⟩ <;>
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
    · intro c hc
      have := (mem_filter.1 hc).2
      simp only [Function.update_idem]
      rw [← this]; exact Function.update_eq_self _ _
    · intro c hc
      have := (mem_filter.1 hc).2.1 q hq
      simp only [Function.update_idem]
      rw [← this]; exact Function.update_eq_self _ _

/-! ## The computation -/

/-- The missing degrees, in base 4. -/
def enc (s : Fin N → Fin k → ℕ) : ℕ := ∑ v : Fin N, ∑ i : Fin k, s v i * 4 ^ (k * v.val + i.val)

/-- `f n`, but the kernel computes `n` first: without this the unevaluated states fill the memory. -/
def force (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

theorem force_eq (n : ℕ) (f : ℕ → ℕ) : force n f = f n := by cases n <;> rfl

/-- One edge of a colour, if the two digits at `p1` and `p2` allow it. -/
def try1 (p1 p2 S : ℕ) (f : ℕ → ℕ) : ℕ :=
  bif Nat.beq (S / p1 % 4) 0 then 0 else bif Nat.beq (S / p2 % 4) 0 then 0 else force (S - p1 - p2) f

theorem try1_eq (p1 p2 S : ℕ) (f : ℕ → ℕ) :
    try1 p1 p2 S f = if S / p1 % 4 = 0 ∨ S / p2 % 4 = 0 then 0 else f (S - p1 - p2) := by
  have hb : ∀ x : ℕ, Nat.beq x 0 = decide (x = 0) := fun x => by cases x <;> rfl
  unfold try1
  rw [hb, hb, force_eq]
  by_cases h1 : S / p1 % 4 = 0
  · simp [h1]
  · by_cases h2 : S / p2 % 4 = 0 <;> simp [h1, h2]

/-- The computable count. `cols` is the list of the colours. -/
def run (k : ℕ) (cols : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], S => bif Nat.beq S 0 then 1 else 0
  | (a, b) :: es, S =>
    (cols.map fun i => try1 (4 ^ (k * a + i)) (4 ^ (k * b + i)) S (run k cols es)).sum

theorem digit_enc [NeZero k] {s : Fin N → Fin k → ℕ} (hs : ∀ v i, s v i < 4) (v : Fin N) (i : Fin k) :
    enc s / 4 ^ (k * v.val + i.val) % 4 = s v i := by
  let f : Fin (N * k) → Fin 4 := fun x => ⟨s (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2, hs _ _⟩
  have h1 := congrArg (fun g => (g (finProdFinEquiv (v, i))).val) (finFunctionFinEquiv.symm_apply_apply f)
  have h2 : (finFunctionFinEquiv f).val = enc s := by
    rw [finFunctionFinEquiv_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    unfold enc
    refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
    simp only [f, Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
    rw [add_comm]
  simp only [finFunctionFinEquiv_symm_apply_val, h2, finProdFinEquiv_apply_val] at h1
  rw [add_comm (k * v.val)]
  rw [h1]
  simp [f]

theorem enc_sub {s t : Fin N → Fin k → ℕ} (h : ∀ v i, t v i ≤ s v i) :
    enc (fun v i => s v i - t v i) = enc s - enc t := by
  have : enc (fun v i => s v i - t v i) + enc t = enc s := by
    unfold enc
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul, Nat.sub_add_cancel (h v i)]
  omega

theorem enc_dl {q : Fin N × Fin N} (hq : q.1 ≠ q.2) (i : Fin k) :
    enc (dl q i) = 4 ^ (k * q.1.val + i.val) + 4 ^ (k * q.2.val + i.val) := by
  have h : ∀ v j, dl q i v j = (if q.1 = v then if i = j then 1 else 0 else 0) +
      (if q.2 = v then if i = j then 1 else 0 else 0) := by
    intro v j
    unfold dl
    by_cases h1 : q.1 = v <;> by_cases h2 : q.2 = v <;> by_cases h3 : i = j <;>
      simp_all [eq_comm]
  unfold enc
  simp only [h, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
  simp

theorem run_eq [NeZero k] : ∀ (es : List (Fin N × Fin N)) (s : Fin N → Fin k → ℕ), es.Nodup →
    (∀ q ∈ es, q.1 ≠ q.2) → (∀ v i, s v i < 4) →
    run k ((List.finRange k).map Fin.val) (es.map fun q => (q.1.val, q.2.val)) (enc s) = (Cset es s).card := by
  intro es
  induction es with
  | nil =>
    intro s _ _ hs
    rw [card_Cset_nil]
    have h : enc s = 0 ↔ ∀ v i, s v i = 0 := by
      constructor
      · intro h v i
        rw [← digit_enc hs v i, h]; simp
      · intro h; simp [enc, h]
    simp only [List.map_nil, run]
    by_cases h0 : enc s = 0
    · rw [if_pos (h.1 h0), h0]; rfl
    · rw [if_neg fun h' => h0 (h.2 h')]
      have : Nat.beq (enc s) 0 = false := by
        rw [Bool.eq_false_iff]; intro h'; exact h0 (Nat.eq_of_beq_eq_true h')
      rw [this]; rfl
  | cons q es ih =>
    intro s hnd hne hs
    rw [List.nodup_cons] at hnd
    rw [card_Cset_cons hnd.1]
    simp only [List.map_cons, run, List.map_map]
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
      rw [← ih _ hnd.2 (fun q' hq' => hne q' (List.mem_cons_of_mem _ hq'))
        (fun v j => lt_of_le_of_lt (Nat.sub_le _ _) (hs v j)), enc_sub hle, enc_dl hq, Nat.sub_add_eq]

/-! ## Two-factorizations as colourings of the pairs -/

/-- The pairs `u < v`. -/
def pairs (N : ℕ) : List (Fin N × Fin N) := (List.finRange N ×ˢ List.finRange N).filter fun q => q.1 < q.2

theorem mem_pairs {q : Fin N × Fin N} : q ∈ pairs N ↔ q.1 < q.2 := by
  obtain ⟨a, b⟩ := q
  simp [pairs, List.mem_product]

theorem pairs_nodup (N : ℕ) : (pairs N).Nodup :=
  (List.Nodup.product (List.nodup_finRange N) (List.nodup_finRange N)).filter _

/-- The graph of the colour `i`. -/
def colourGraph (c : Fin N × Fin N → Fin k) (i : Fin k) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => u < v ∧ c (u, v) = i

theorem colourGraph_adj {c : Fin N × Fin N → Fin k} {i : Fin k} {u v : Fin N} (h : u < v) :
    (colourGraph c i).Adj u v ↔ c (u, v) = i := by
  simp [colourGraph, SimpleGraph.fromRel_adj, h, h.ne, not_lt.2 h.le]

theorem ncard_colourGraph (c : Fin N × Fin N → Fin k) (i : Fin k) (v : Fin N) :
    ((colourGraph c i).neighborSet v).ncard = degAt (pairs N) c v i := by
  unfold degAt
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun w _ => if v < w then (v, w) else (w, v)) ?_ ?_ ?_
  · intro w hw
    have hne : v ≠ w := (show (colourGraph c i).Adj v w from hw).ne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (colourGraph_adj h).1 hw
      simp [h, mem_pairs, this]
    · have := (colourGraph_adj h).1 (SimpleGraph.Adj.symm hw)
      simp [not_lt.2 h.le, h, mem_pairs, this]
  · intro a b ha hb hab
    have h1 : v ≠ a := (show (colourGraph c i).Adj v a from ha).ne
    have h2 : v ≠ b := (show (colourGraph c i).Adj v b from hb).ne
    beta_reduce at hab
    split at hab <;> split at hab <;> simp only [Prod.mk.injEq] at hab
    · exact hab.2
    · exact absurd hab.1 h2
    · exact absurd hab.1.symm h1
    · exact hab.1
  · rintro ⟨a, b⟩ hq
    simp only [coe_filter, List.mem_toFinset, mem_pairs, Set.mem_setOf_eq] at hq
    obtain ⟨hlt, hc, rfl | rfl⟩ := hq
    · exact ⟨b, (colourGraph_adj hlt).2 hc, by simp [hlt]⟩
    · exact ⟨a, ((colourGraph_adj hlt).2 hc).symm, by simp [not_lt.2 hlt.le]⟩

/-- The colouring of the pairs `u < v` by a two-factorization. -/
def colouring {n : ℕ} [NeZero n] (F : Fin n → SimpleGraph (Fin (2 * n + 1)))
    (q : Fin (2 * n + 1) × Fin (2 * n + 1)) : Fin n :=
  if h : q.1 < q.2 ∧ ∃ i, (F i).Adj q.1 q.2 then h.2.choose else 0

theorem colourGraph_colouring {n : ℕ} [NeZero n] {F : Fin n → SimpleGraph (Fin (2 * n + 1))}
    (h2 : ∀ u v, u ≠ v → ∃! i, (F i).Adj u v) (i : Fin n) : colourGraph (colouring F) i = F i := by
  have key : ∀ u v, u < v → ((colourGraph (colouring F) i).Adj u v ↔ (F i).Adj u v) := by
    intro u v h
    have he : (u, v).1 < (u, v).2 ∧ ∃ i, (F i).Adj (u, v).1 (u, v).2 := ⟨h, (h2 u v h.ne).exists⟩
    rw [colourGraph_adj h, colouring, dif_pos he]
    exact ⟨fun e => e ▸ he.2.choose_spec, fun e => (h2 u v h.ne).unique he.2.choose_spec e⟩
  ext u v
  rcases lt_trichotomy u v with h | h | h
  · exact key u v h
  · subst h; simp
  · rw [SimpleGraph.adj_comm, key v u h, SimpleGraph.adj_comm]

theorem numTwoFactorizations_eq_Cset (n : ℕ) [NeZero n] :
    numTwoFactorizations n = (Cset (pairs (2 * n + 1)) fun _ (_ : Fin n) => 2).card := by
  unfold numTwoFactorizations
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (card_nbij' (fun c i => colourGraph c i) (fun F => colouring F) ?_ ?_ ?_ ?_).symm
  · intro c hc
    obtain ⟨_, h2⟩ := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨mem_univ _, fun i v => ?_, fun u v huv => ?_⟩
    · rw [ncard_colourGraph, h2]
    · rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨c (u, v), (colourGraph_adj h).2 rfl, fun j hj => ((colourGraph_adj h).1 hj).symm⟩
      · exact ⟨c (v, u), ((colourGraph_adj h).2 rfl).symm,
          fun j hj => ((colourGraph_adj h).1 (SimpleGraph.Adj.symm hj)).symm⟩
  · intro F hF
    obtain ⟨h1, h2⟩ := (mem_filter.1 hF).2
    refine mem_filter.2 ⟨mem_univ _, fun q hq => ?_, fun v i => ?_⟩
    · rw [mem_pairs] at hq
      exact dif_neg fun h => hq h.1
    · rw [← ncard_colourGraph, colourGraph_colouring h2]
      exact h1 i v
  · intro c hc
    obtain ⟨h1, _⟩ := (mem_filter.1 hc).2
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

/-- The number of two-factorizations of `K_{2n+1}`, computed. -/
theorem numTwoFactorizations_eq_run (n : ℕ) [NeZero n] :
    numTwoFactorizations n = run n ((List.finRange n).map Fin.val)
      ((pairs (2 * n + 1)).map fun q => (q.1.val, q.2.val)) (enc fun (_ : Fin (2 * n + 1)) (_ : Fin n) => 2) := by
  rw [numTwoFactorizations_eq_Cset, run_eq _ _ (pairs_nodup _) (fun q hq => (mem_pairs.1 hq).ne)
    fun _ _ => by norm_num]

/-- `K_3` has one two-factorization. -/
theorem numTwoFactorizations_one : numTwoFactorizations 1 = 1 := by
  rw [numTwoFactorizations_eq_run]
  have h1 : (List.finRange 1).map Fin.val = [0] := by decide
  have h2 : (pairs (2 * 1 + 1)).map (fun q => (q.1.val, q.2.val)) = [(0, 1), (0, 2), (1, 2)] := by
    decide +kernel
  have h3 : (enc fun (_ : Fin (2 * 1 + 1)) (_ : Fin 1) => 2) = 42 := by decide +kernel
  rw [h1, h2, h3]
  decide +kernel

/-- `K_5` has 12 ordered two-factorizations. -/
theorem numTwoFactorizations_two : numTwoFactorizations 2 = 12 := by
  rw [numTwoFactorizations_eq_run]
  decide +kernel

/-- `K_7` has 13950 ordered two-factorizations. -/
theorem numTwoFactorizations_three : numTwoFactorizations 3 = 13950 := by
  rw [numTwoFactorizations_eq_run]
  decide +kernel

end

end TwoFactorizations
