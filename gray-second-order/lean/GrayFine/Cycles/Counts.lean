module

public import GrayFine.Cycles.Pieces

/-!
# The number of possible cycles

`pieces J P l j` is the set of the possible cycles with `l` horizontal edges and `j` jumps. We bound its size by the
trace inequality, and in two other ways when the cycle has a jump or a marked edge.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

/-! ### Patterns -/

/-- The lists of length `n` with `j` entries `false`. -/
def pats : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (pats n 0).image (List.cons true)
  | n + 1, j + 1 => (pats n (j + 1)).image (List.cons true) ∪ (pats n j).image (List.cons false)

lemma pats_card : ∀ n j, (pats n j).card ≤ n.choose j
  | 0, 0 => by simp [pats]
  | 0, _ + 1 => by simp [pats]
  | n + 1, 0 => by
    rw [pats]
    exact card_image_le.trans (by simpa using pats_card n 0)
  | n + 1, j + 1 => by
    rw [pats, Nat.choose_succ_succ, Nat.add_comm (n.choose j)]
    refine (card_union_le _ _).trans (add_le_add ?_ ?_)
    · exact card_image_le.trans (pats_card n (j + 1))
    · exact card_image_le.trans (pats_card n j)

lemma mem_pats : ∀ s : List Bool, s ∈ pats s.length (s.count false)
  | [] => by simp [pats]
  | true :: s => by
    have h := mem_pats s
    rw [List.length_cons, List.count_cons_of_ne (by decide)]
    cases hc : s.count false with
    | zero => rw [hc] at h; exact mem_image_of_mem _ h
    | succ j => rw [hc] at h; exact mem_union_left _ (mem_image_of_mem _ h)
  | false :: s => by
    rw [List.length_cons, List.count_cons_self]
    exact mem_union_right _ (mem_image_of_mem _ (mem_pats s))

lemma pats_spec : ∀ n j, ∀ s ∈ pats n j, s.length = n ∧ s.count false = j
  | 0, 0, s, hs => by simp only [pats, mem_singleton] at hs; simp [hs]
  | 0, _ + 1, s, hs => by simp [pats] at hs
  | n + 1, 0, s, hs => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    have := pats_spec n 0 t ht
    simp [this.1, List.count_cons, this.2]
  | n + 1, j + 1, s, hs => by
    rcases mem_union.mp hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      have := pats_spec n (j + 1) t ht
      simp [this.1, List.count_cons, this.2]
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      have := pats_spec n j t ht
      simp [this.1, this.2]

lemma count_true_add (s : List Bool) : s.count true + s.count false = s.length := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp <;> omega

lemma pats_true {l j : ℕ} {s : List Bool} (hs : s ∈ pats (l + j) j) : s.count true = l := by
  have h1 := pats_spec _ _ s hs
  have h2 := count_true_add s
  omega

/-! ### Possible cycles -/

variable {d : ℕ} {J : Finset (V d)} {P X : SimpleGraph (V d)}

/-- The possible cycles with `l` horizontal edges and `j` jumps. -/
def pieces (J : Finset (V d)) (P : SimpleGraph (V d)) (l j : ℕ) : Finset (SimpleGraph (V d)) :=
  univ.filter fun κ => (∃ X, Legal J P X ∧ κ ∈ cyc P X) ∧ len κ = l ∧ (J ∩ ends κ).card = 2 * j

/-- Number of jumps. -/
def jumps (J : Finset (V d)) (κ : SimpleGraph (V d)) : ℕ := (J ∩ ends κ).card / 2

lemma Legal.mem_pieces (h : Legal J P X) {κ : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) :
    κ ∈ pieces J P (len κ) (jumps J κ) := by
  refine mem_filter.mpr ⟨mem_univ _, ⟨X, h, hκ⟩, rfl, ?_⟩
  have := h.shake hκ
  unfold jumps
  omega

lemma jumps_le (h : Legal J P X) {κ : SimpleGraph (V d)} (hκ : κ ∈ cyc P X) : jumps J κ ≤ len κ := by
  have h1 := h.shake hκ
  have h2 : (J ∩ ends κ).card ≤ (ends κ).card := card_le_card inter_subset_right
  unfold jumps
  omega

/-- A word for a possible cycle, starting with a given edge. -/
lemma piece_word {l j : ℕ} {κ : SimpleGraph (V d)} (hκ : κ ∈ pieces J P l j) :
    ∃ X, Legal J P X ∧ X ≤ Q d ∧ ∃ c : (X ⊔ P).ConnectedComponent, Closed (X ⊔ P) c ∧ κ = inside X c.supp ∧
      ∀ u w, u ∈ ends κ → (X ⊔ P).Adj u w → ∃ L : List (Bool × V d),
        (decide (X.Adj u w) :: pat L) ∈ pats (l + j) j ∧ L ∈ wordsOf (Q d) P (pat L) w u ∧
        κ = decode u ((decide (X.Adj u w), w) :: L) := by
  obtain ⟨⟨X, h, hκ'⟩, hl, hj⟩ := (mem_filter.mp hκ).2
  have hs := h.shake hκ'
  obtain ⟨c, hc, rfl⟩ := (mem_filter.mp hκ').2
  refine ⟨X, h, h.le, c, hc, rfl, fun u w hu hw => ?_⟩
  rw [h.ends_inside] at hu
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_word h.disj hc hu hw
  refine ⟨L, ?_, mem_wordsOf (h1.2.mono h.le), h2.symm⟩
  rw [← ends_card_supp h] at h4
  have h5 := mem_pats (pat ((decide (X.Adj u w), w) :: L))
  have h6 := count_true_add (pat ((decide (X.Adj u w), w) :: L))
  have h7 : len (inside X c.supp) = (inside X c.supp).edgeSet.ncard := rfl
  have h8 : (pat ((decide (X.Adj u w), w) :: L)).length = l + j := by omega
  have h9 : (pat ((decide (X.Adj u w), w) :: L)).count false = j := by omega
  rw [h8, h9] at h5
  exact h5

/-- First bound: the trace inequality. -/
theorem pieces_card (hd : 0 < d) (hP : Jumps J P) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (l j : ℕ) :
    ((pieces J P l j).card : ℝ) ≤ (l + j).choose j * (d ^ l * 2 ^ d * (θ ^ l + 2 * l * Real.exp (-(d * θ ^ 2 / 2)))) := by
  let W : Finset (V d × List (Bool × V d)) := (pats (l + j) j).biUnion fun s => univ.biUnion fun u =>
    (wordsOf (Q d) P s u u).image (Prod.mk u)
  have h1 : (pieces J P l j).card ≤ W.card := by
    have hex (κ : SimpleGraph (V d)) : κ ∈ pieces J P l j → ∃ a ∈ W, κ = decode a.1 a.2 := by
      intro hκ
      obtain ⟨X, h, _, c, hc, hκc, hw⟩ := piece_word hκ
      obtain ⟨u, hu⟩ := c.nonempty_supp
      obtain ⟨w, hw'⟩ := h.pos u
      have hu' : u ∈ ends κ := hκc ▸ (h.ends_inside c u).mpr hu
      obtain ⟨L, h1, h2, h3⟩ := hw u w hu' (Or.inl hw')
      refine ⟨(u, (decide (X.Adj u w), w) :: L), ?_, h3⟩
      refine mem_biUnion.mpr ⟨_, h1, mem_biUnion.mpr ⟨u, mem_univ _, mem_image.mpr ⟨_, ?_, rfl⟩⟩⟩
      exact cons_mem_wordsOf (by simpa [stepG, hw'] using h.le hw') h2
    choose! f hf hf' using hex
    refine card_le_card_of_injOn f (fun κ hκ => hf κ hκ) fun κ hκ κ' hκ' he => ?_
    rw [hf' κ hκ, hf' κ' hκ', he]
  refine (Nat.cast_le.mpr (h1.trans card_biUnion_le)).trans ?_
  push_cast
  refine (sum_le_card_nsmul _ _ (d ^ l * 2 ^ d * (θ ^ l + 2 * l * Real.exp (-(d * θ ^ 2 / 2)))) fun s hs => ?_).trans ?_
  · have h2 := trace_bound hd hP.matching hθ hθ' s
    rw [pats_true hs] at h2
    refine le_trans ?_ h2
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    exact sum_le_sum fun u _ => (Nat.cast_le.mpr card_image_le).trans (wordsOf_card P s u u)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pats_card _ _) (by positivity)

/-- Second bound: a cycle with a jump, read from the jump. -/
theorem pieces_card_jump (hd : 0 < d) (hP : Jumps J P) (l j : ℕ) (hj : 0 < j) :
    ((pieces J P l j).card : ℝ) ≤ (l + j).choose j * (J.card * d ^ (l - 1)) := by
  let W : Finset (V d × List (Bool × V d)) := (pats (l + j) j).biUnion fun s => J.biUnion fun u =>
    (univ.filter fun w => P.Adj u w).biUnion fun w =>
      if s.head? = some false then (wordsOf (Q d) P s.tail w u).image fun L => (u, (false, w) :: L) else ∅
  have h1 : (pieces J P l j).card ≤ W.card := by
    have hex (κ : SimpleGraph (V d)) : κ ∈ pieces J P l j → ∃ a ∈ W, κ = decode a.1 a.2 := by
      intro hκ
      obtain ⟨X, h, _, c, hc, hκc, hw⟩ := piece_word hκ
      have hjc := (mem_filter.mp hκ).2.2.2
      obtain ⟨u, hu⟩ : (J ∩ ends κ).Nonempty := card_pos.mp (by omega)
      obtain ⟨huJ, hu'⟩ := mem_inter.mp hu
      obtain ⟨w, hw'⟩ := h.jump hc ((h.ends_inside c u).mp (hκc ▸ hu')) huJ
      obtain ⟨L, h1, h2, h3⟩ := hw u w hu' (Or.inr hw')
      have hx : decide (X.Adj u w) = false := decide_eq_false fun hx => h.disj _ _ hx hw'
      rw [hx] at h1 h3
      refine ⟨(u, (false, w) :: L), ?_, h3⟩
      refine mem_biUnion.mpr ⟨_, h1, mem_biUnion.mpr ⟨u, huJ, mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw'⟩, ?_⟩⟩⟩
      rw [ite_eq_left (by rfl)]
      exact mem_image.mpr ⟨L, h2, rfl⟩
    choose! f hf hf' using hex
    refine card_le_card_of_injOn f (fun κ hκ => hf κ hκ) fun κ hκ κ' hκ' he => ?_
    rw [hf' κ hκ, hf' κ' hκ', he]
  refine (Nat.cast_le.mpr (h1.trans card_biUnion_le)).trans ?_
  push_cast
  refine (sum_le_card_nsmul _ _ (J.card * (d : ℝ) ^ (l - 1)) fun s hs => ?_).trans ?_
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ ((d : ℝ) ^ (l - 1)) fun u _ => ?_).trans_eq (nsmul_eq_mul _ _)
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ ((d : ℝ) ^ (l - 1)) fun w _ => ?_).trans ?_
    · split
      · next hh =>
        refine (Nat.cast_le.mpr card_image_le).trans ((wordsOf_card P s.tail w u).trans ?_)
        have h2 := patt_entry hd hP.matching s.tail w u
        have h3 : s.tail.count true = l := by
          rw [← pats_true hs]
          cases s with
          | nil => rfl
          | cons b s =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            simp [hh]
        rwa [h3] at h2
      · rw [card_empty, Nat.cast_zero]
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_of_le_one_left (by positivity) ?_
      have h4 := hP.matching u
      rw [deg, Set.ncard_eq_toFinset_card'] at h4
      refine le_trans (Nat.cast_le.mpr (card_le_card fun w hw => ?_)) (by exact_mod_cast h4)
      simpa using hw
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pats_card _ _) (by positivity)

/-- The edge of a flag. -/
def edgeOf (f : V d × Fin d) : Sym2 (V d) := s(f.1, bitFlip f.2 f.1)

/-- The possible cycles with a marked edge in a given set of flags. -/
def marked (J : Finset (V d)) (P : SimpleGraph (V d)) (F : Finset (V d × Fin d)) (l j : ℕ) :
    Finset (SimpleGraph (V d) × Sym2 (V d)) :=
  univ.filter fun a => a.1 ∈ pieces J P l j ∧ a.2 ∈ a.1.edgeSet ∧ a.2 ∈ F.image edgeOf

/-- Third bound: a cycle with a marked edge, read from this edge. -/
theorem marked_card (hd : 0 < d) (hP : Jumps J P) (F : Finset (V d × Fin d)) (l j : ℕ) :
    ((marked J P F l j).card : ℝ) ≤ (l + j).choose j * (F.card * d ^ (l - 2)) := by
  let W : Finset (V d × List (Bool × V d)) := (pats (l + j) j).biUnion fun s => F.biUnion fun f =>
      if s.head? = some true then (wordsOf (Q d) P s.tail (bitFlip f.2 f.1) f.1).image
        fun L => (f.1, (true, bitFlip f.2 f.1) :: L) else ∅
  have h1 : (marked J P F l j).card ≤ W.card := by
    have hex (a : SimpleGraph (V d) × Sym2 (V d)) : a ∈ marked J P F l j →
        ∃ b ∈ W, a = (decode b.1 b.2, s(b.1, (b.2.headD (true, b.1)).2)) := by
      intro ha
      obtain ⟨hκ, he, hF⟩ := (mem_filter.mp ha).2
      obtain ⟨⟨u, i⟩, hf, he'⟩ := mem_image.mp hF
      obtain ⟨X, h, _, c, hc, hκc, hw⟩ := piece_word hκ
      rw [← he'] at he
      have ha' : a.1.Adj u (bitFlip i u) := he
      have hu' : u ∈ ends a.1 := mem_ends.mpr ⟨_, ha'⟩
      have hX : X.Adj u (bitFlip i u) := by rw [hκc] at ha'; exact ha'.1
      obtain ⟨L, h1, h2, h3⟩ := hw u _ hu' (Or.inl hX)
      have hx : decide (X.Adj u (bitFlip i u)) = true := decide_eq_true hX
      rw [hx] at h1 h3
      refine ⟨(u, (true, bitFlip i u) :: L), ?_, Prod.ext h3 he'.symm⟩
      refine mem_biUnion.mpr ⟨_, h1, mem_biUnion.mpr ⟨(u, i), hf, ?_⟩⟩
      rw [ite_eq_left (by rfl)]
      exact mem_image.mpr ⟨L, h2, rfl⟩
    choose! f hf hf' using hex
    refine card_le_card_of_injOn f (fun κ hκ => hf κ hκ) fun κ hκ κ' hκ' he => ?_
    rw [hf' κ hκ, hf' κ' hκ', he]
  refine (Nat.cast_le.mpr (h1.trans card_biUnion_le)).trans ?_
  push_cast
  refine (sum_le_card_nsmul _ _ (F.card * (d : ℝ) ^ (l - 2)) fun s hs => ?_).trans ?_
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ ((d : ℝ) ^ (l - 2)) fun f _ => ?_).trans_eq (nsmul_eq_mul _ _)
    split
    · next hh =>
      refine (Nat.cast_le.mpr card_image_le).trans ((wordsOf_card P s.tail _ _).trans ?_)
      have h2 := patt_entry hd hP.matching s.tail (bitFlip f.2 f.1) f.1
      have h3 : s.tail.count true + 1 = l := by
        rw [← pats_true hs]
        cases s with
        | nil => simp at hh
        | cons b s =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          simp [hh]
      rwa [show s.tail.count true - 1 = l - 2 by omega] at h2
    · rw [card_empty, Nat.cast_zero]
      positivity
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pats_card _ _) (by positivity)

end GrayFine.Cycles
