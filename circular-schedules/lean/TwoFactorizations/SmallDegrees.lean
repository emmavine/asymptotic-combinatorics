module

public import TwoFactorizations.Product

/-!
# Small degrees: 2-factors which avoid a sparse graph

`X L S` is the set of the 2-factors of `K_N` which avoid the edge set `L` and contain the edge set `S`. The 2-switch
`xy, ab ↔ xa, yb` shows that an allowed edge has probability `2/N ± 48(l+1)/N²` in a uniform 2-factor avoiding `L`
(`l` = maximal degree of `L`). Excluding the edges of `L` one at a time gives the number of 2-factors avoiding `L`.
-/

@[expose] public section

namespace TwoFactorizations.SmallDeg

open Finset
open OneFactorizations (regs Emu)
open OneFactorizations.Inclusion (square toggle_mem)
open scoped Classical

noncomputable section

variable {N l : ℕ}

/-- The 2-factors avoiding `L` and containing `S`. -/
def X (L S : Finset (Sym2 (Fin N))) : Finset (SimpleGraph (Fin N)) :=
  (regs N 2).filter fun F => (∀ e ∈ L, e ∉ F.edgeSet) ∧ ∀ e ∈ S, e ∈ F.edgeSet

lemma mem_X {L S : Finset (Sym2 (Fin N))} {F : SimpleGraph (Fin N)} :
    F ∈ X L S ↔ F ∈ regs N 2 ∧ (∀ e ∈ L, e ∉ F.edgeSet) ∧ ∀ e ∈ S, e ∈ F.edgeSet := by
  simp [X]

lemma X_insert (L S : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) :
    X L (insert e S) = (X L S).filter fun F => e ∈ F.edgeSet := by
  ext F
  simp only [mem_filter, mem_X, forall_mem_insert]
  tauto

/-- The switch for fixed `a, b`, in the class `X L S`. -/
lemma switch_card {L S : Finset (Sym2 (Fin N))} {x y a b : Fin N} (hxy : x ≠ y) (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (h1 : s(x, y) ∉ L ∪ S) (h2 : s(a, b) ∉ L ∪ S) (h3 : s(x, a) ∉ L ∪ S) (h4 : s(y, b) ∉ L ∪ S) :
    ((X L S).filter fun F => F.Adj x y ∧ F.Adj a b ∧ ¬F.Adj x a ∧ ¬F.Adj y b).card =
      ((X L S).filter fun F => F.Adj x a ∧ F.Adj y b ∧ ¬F.Adj x y ∧ ¬F.Adj a b).card := by
  set T := square x y a b with hT
  have tog : ∀ (G : SimpleGraph (Fin N)) (u v : Fin N), T.Adj u v →
      ((symmDiff G T).Adj u v ↔ ¬G.Adj u v) := by
    intro G u v h
    simp [symmDiff_def, h]
  have keep : ∀ G : SimpleGraph (Fin N), ∀ e ∈ L ∪ S, e ∈ (symmDiff G T).edgeSet ↔ e ∈ G.edgeSet := by
    intro G e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      have : ¬T.Adj u v := by
        simp only [hT, square, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rintro ⟨h | h | h | h, -⟩ <;> rw [h] at he <;> contradiction
      simp [symmDiff_def, this]
  have A1 : T.Adj x y := by simp [hT, square, hxy]
  have A2 : T.Adj a b := by simp [hT, square, hab]
  have A3 : T.Adj x a := by simp [hT, square, hxa]
  have A4 : T.Adj y b := by simp [hT, square, hyb]
  have stay : ∀ G ∈ X L S, symmDiff G T ∈ regs N 2 → symmDiff G T ∈ X L S := by
    intro G hG hr
    rw [mem_X] at hG ⊢
    exact ⟨hr, fun e he h => hG.2.1 e he ((keep G e (mem_union_left _ he)).1 h),
      fun e he => (keep G e (mem_union_right _ he)).2 (hG.2.2 e he)⟩
  refine card_bij' (fun G _ => symmDiff G T) (fun G _ => symmDiff G T) (fun G hG => ?_)
    (fun G hG => ?_) (fun G _ => symmDiff_symmDiff_cancel_right T G)
    (fun G _ => symmDiff_symmDiff_cancel_right T G)
  · rw [mem_filter] at hG ⊢
    refine ⟨stay G hG.1 (toggle_mem hxy hab hxa hxb hya hyb (mem_X.1 hG.1).1 (Or.inl hG.2)), ?_⟩
    rw [tog G _ _ A1, tog G _ _ A2, tog G _ _ A3, tog G _ _ A4, not_not, not_not]
    tauto
  · rw [mem_filter] at hG ⊢
    refine ⟨stay G hG.1 (toggle_mem hxy hab hxa hxb hya hyb (mem_X.1 hG.1).1 (Or.inr hG.2)), ?_⟩
    rw [tog G _ _ A1, tog G _ _ A2, tog G _ _ A3, tog G _ _ A4, not_not, not_not]
    tauto

/-! ## Counting ordered edges -/

lemma card_nbr {F : SimpleGraph (Fin N)} (hF : F ∈ regs N 2) (v : Fin N) :
    (univ.filter fun w => F.Adj v w).card = 2 := by
  rw [← mem_regs.1 hF v]

lemma card_darts {F : SimpleGraph (Fin N)} (hF : F ∈ regs N 2) (B : Finset (Fin N)) :
    (univ.filter fun p : Fin N × Fin N => F.Adj p.1 p.2 ∧ p.1 ∈ B).card = 2 * B.card := by
  have e : (univ.filter fun p : Fin N × Fin N => F.Adj p.1 p.2 ∧ p.1 ∈ B)
      = (B.sigma fun a => univ.filter fun w => F.Adj a w).map (Equiv.sigmaEquivProd _ _).toEmbedding := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.sigmaEquivProd_symm_apply, mem_sigma]
    tauto
  rw [e, card_map, card_sigma, sum_congr rfl fun a _ => card_nbr hF a, sum_const, smul_eq_mul, mul_comm]

lemma card_darts' {F : SimpleGraph (Fin N)} (hF : F ∈ regs N 2) (B : Finset (Fin N)) :
    (univ.filter fun p : Fin N × Fin N => F.Adj p.1 p.2 ∧ p.2 ∈ B).card = 2 * B.card := by
  rw [← card_darts hF B]
  refine card_equiv (Equiv.prodComm _ _) fun p => ?_
  simp [F.adj_comm]

lemma card_sym_pairs (S : Finset (Sym2 (Fin N))) :
    (univ.filter fun p : Fin N × Fin N => s(p.1, p.2) ∈ S).card ≤ 2 * S.card := by
  have h1 : (univ.filter fun p : Fin N × Fin N => s(p.1, p.2) ∈ S).card =
      ∑ e ∈ S, ((univ.filter fun p : Fin N × Fin N => s(p.1, p.2) ∈ S).filter fun p => s(p.1, p.2) = e).card :=
    card_eq_sum_card_fiberwise fun p hp => (mem_filter.1 hp).2
  rw [h1, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    refine (card_le_card (t := {(a, b), (b, a)}) fun p hp => ?_).trans card_le_two
    have := (mem_filter.1 hp).2
    rw [Sym2.eq_iff] at this
    rw [mem_insert, mem_singleton]
    rcases this with h | h
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr (Prod.ext h.1 h.2)

/-- The degree of `L` at `v`. -/
def LN (L : Finset (Sym2 (Fin N))) (v : Fin N) : Finset (Fin N) := univ.filter fun w => s(v, w) ∈ L

/-- The admissible pairs `(a, b)` of the switch. -/
def Gd (L S : Finset (Sym2 (Fin N))) (x y : Fin N) : Finset (Fin N × Fin N) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ x ≠ p.1 ∧ x ≠ p.2 ∧ y ≠ p.1 ∧ y ≠ p.2 ∧
    s(p.1, p.2) ∉ L ∪ S ∧ s(x, p.1) ∉ L ∪ S ∧ s(y, p.2) ∉ L ∪ S

lemma double_count {L S : Finset (Sym2 (Fin N))} {x y : Fin N} (hxy : x ≠ y) (h1 : s(x, y) ∉ L ∪ S) :
    ∑ F ∈ X L S, ((Gd L S x y).filter fun p => F.Adj x y ∧ F.Adj p.1 p.2 ∧ ¬F.Adj x p.1 ∧ ¬F.Adj y p.2).card =
      ∑ F ∈ X L S, ((Gd L S x y).filter fun p => F.Adj x p.1 ∧ F.Adj y p.2 ∧ ¬F.Adj x y ∧ ¬F.Adj p.1 p.2).card := by
  simp only [card_filter]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← card_filter, ← card_filter]
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := (mem_filter.1 hp).2
  exact switch_card hxy h2 h3 h4 h5 h6 h1 h7 h8 h9

/-- Four ordered pairs of neighbours. -/
lemma card_nbr_pairs {F : SimpleGraph (Fin N)} (hF : F ∈ regs N 2) (x y : Fin N) :
    (univ.filter fun p : Fin N × Fin N => F.Adj x p.1 ∧ F.Adj y p.2).card = 4 := by
  have : (univ.filter fun p : Fin N × Fin N => F.Adj x p.1 ∧ F.Adj y p.2)
      = (univ.filter fun w => F.Adj x w) ×ˢ (univ.filter fun w => F.Adj y w) := by
    ext p; simp
  rw [this, card_product, card_nbr hF, card_nbr hF]

/-- An edge added to `S` costs a factor `4 / (2N - O(l))`. -/
lemma edge_upper {L S : Finset (Sym2 (Fin N))} {x y : Fin N} (hl : ∀ v, (LN L v).card ≤ l) (hxy : x ≠ y)
    (hS : s(x, y) ∉ S) :
    (X L (insert s(x, y) S)).card * (2 * N - (4 * l + 16 + 2 * S.card)) ≤ 4 * (X L S).card := by
  by_cases hL : s(x, y) ∈ L
  · have : X L (insert s(x, y) S) = ∅ := by
      refine eq_empty_of_forall_notMem fun F hF => ?_
      rw [mem_X] at hF
      exact hF.2.1 _ hL (hF.2.2 _ (mem_insert_self _ _))
    simp [this]
  have h1 : s(x, y) ∉ L ∪ S := by simp [hL, hS]
  have key := double_count hxy h1
  have up : ∑ F ∈ X L S, ((Gd L S x y).filter fun p => F.Adj x p.1 ∧ F.Adj y p.2 ∧ ¬F.Adj x y ∧ ¬F.Adj p.1 p.2).card
      ≤ 4 * (X L S).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun F hF => ?_
    rw [← card_nbr_pairs (mem_X.1 hF).1 x y]
    refine card_le_card fun p hp => ?_
    have := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, this.1, this.2.1⟩
  refine le_trans ?_ (key.le.trans up)
  rw [X_insert, ← smul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun F hF => ?_) (sum_le_sum_of_subset (filter_subset _ _))
  obtain ⟨hF, hxyF⟩ := mem_filter.1 hF
  obtain ⟨hr, hav, hco⟩ := mem_X.1 hF
  have hxyF : F.Adj x y := hxyF
  set Bx : Finset (Fin N) := ({x, y} ∪ univ.filter fun w => F.Adj x w) ∪ LN L x with hBx
  set By : Finset (Fin N) := ({x, y} ∪ univ.filter fun w => F.Adj y w) ∪ LN L y with hBy
  have cx : Bx.card ≤ l + 4 := by
    have a1 : Bx.card ≤ _ := card_union_le ({x, y} ∪ univ.filter fun w => F.Adj x w) (LN L x)
    have a2 := card_union_le {x, y} (univ.filter fun w => F.Adj x w)
    have a3 := card_le_two (a := x) (b := y)
    have a4 := card_nbr hr x
    have a5 := hl x
    omega
  have cy : By.card ≤ l + 4 := by
    have a1 : By.card ≤ _ := card_union_le ({x, y} ∪ univ.filter fun w => F.Adj y w) (LN L y)
    have a2 := card_union_le {x, y} (univ.filter fun w => F.Adj y w)
    have a3 := card_le_two (a := x) (b := y)
    have a4 := card_nbr hr y
    have a5 := hl y
    omega
  have tot : (univ.filter fun p : Fin N × Fin N => F.Adj p.1 p.2 ∧ p.1 ∈ (univ : Finset (Fin N))).card = 2 * N := by
    rw [card_darts hr univ, card_univ, Fintype.card_fin]
  have cov : (univ.filter fun p : Fin N × Fin N => F.Adj p.1 p.2 ∧ p.1 ∈ (univ : Finset (Fin N))) ⊆
      (((Gd L S x y).filter fun p => F.Adj x y ∧ F.Adj p.1 p.2 ∧ ¬F.Adj x p.1 ∧ ¬F.Adj y p.2) ∪
        univ.filter fun p : Fin N × Fin N => F.Adj p.1 p.2 ∧ p.1 ∈ Bx) ∪
        (univ.filter fun p : Fin N × Fin N => F.Adj p.1 p.2 ∧ p.2 ∈ By) ∪
        univ.filter fun p : Fin N × Fin N => s(p.1, p.2) ∈ S := by
    rintro ⟨a, b⟩ hp
    have hab : F.Adj a b := (mem_filter.1 hp).2.1
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases ha : a ∈ Bx
    · exact Or.inl (Or.inl (Or.inr ⟨hab, ha⟩))
    by_cases hb : b ∈ By
    · exact Or.inl (Or.inr ⟨hab, hb⟩)
    by_cases hs : s(a, b) ∈ S
    · exact Or.inr hs
    refine Or.inl (Or.inl (Or.inl ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, hxyF, hab, ?_, ?_⟩))
    · simp only [hBx, hBy, LN, mem_union, mem_insert, mem_singleton, mem_filter, mem_univ, true_and, not_or] at ha hb
      refine ⟨hab.ne, Ne.symm ha.1.1.1, Ne.symm hb.1.1.1, Ne.symm ha.1.1.2, Ne.symm hb.1.1.2, ?_, ?_, ?_⟩
      · exact fun h => (mem_union.1 h).elim (fun h => hav _ h hab) hs
      · exact fun h => (mem_union.1 h).elim ha.2 (fun h => ha.1.2 (hco _ h))
      · exact fun h => (mem_union.1 h).elim hb.2 (fun h => hb.1.2 (hco _ h))
    · intro h
      exact ha (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)))
    · intro h
      exact hb (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)))
  have c1 := card_le_card cov
  have c2 := c1.trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)) _))
  rw [tot, card_darts hr Bx, card_darts' hr By] at c2
  have c3 := card_sym_pairs S
  omega

/-! ## The lower bound -/

/-- Real form of `edge_upper`, for `|S| ≤ 2` and `100 (l+1) ≤ N`. -/
lemma edge_upper' {L S : Finset (Sym2 (Fin N))} {x y : Fin N} (hl : ∀ v, (LN L v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) (hxy : x ≠ y) (hS : s(x, y) ∉ S) (hS2 : S.card ≤ 2) :
    ((X L (insert s(x, y) S)).card : ℝ) ≤ 4 / N * (X L S).card := by
  have h := edge_upper hl hxy hS
  have h2 : (X L (insert s(x, y) S)).card * N ≤ 4 * (X L S).card :=
    (Nat.mul_le_mul_left _ (by omega)).trans h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
  exact_mod_cast h2

lemma two_edges {L : Finset (Sym2 (Fin N))} {x y a b : Fin N} (hl : ∀ v, (LN L v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) (h1 : x ≠ y) (h2 : a ≠ b) (h3 : s(x, y) ≠ s(a, b)) :
    ((X L {s(x, y), s(a, b)}).card : ℝ) ≤ (4 / N) ^ 2 * (X L ∅).card := by
  have u1 := edge_upper' (S := {s(a, b)}) hl hN h1 (by simpa using h3) (by simp)
  have u2 := edge_upper' (S := ∅) hl hN h2 (by simp) (by simp)
  have h0 : (0 : ℝ) ≤ 4 / N := by positivity
  rw [insert_empty_eq] at u2
  calc _ ≤ _ := u1
    _ ≤ 4 / N * (4 / N * (X L ∅).card) := mul_le_mul_of_nonneg_left u2 h0
    _ = _ := by ring

lemma three_edges {L : Finset (Sym2 (Fin N))} {x y a b c d : Fin N} (hl : ∀ v, (LN L v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) (h1 : x ≠ y) (h2 : a ≠ b) (h3 : c ≠ d) (h4 : s(x, y) ≠ s(a, b))
    (h5 : s(x, y) ≠ s(c, d)) (h6 : s(a, b) ≠ s(c, d)) :
    ((X L {s(x, y), s(a, b), s(c, d)}).card : ℝ) ≤ (4 / N) ^ 3 * (X L ∅).card := by
  have u1 := edge_upper' (S := {s(a, b), s(c, d)}) hl hN h1 (by simp [h4, h5]) card_le_two
  have u2 := two_edges hl hN h2 h3 h6
  have h0 : (0 : ℝ) ≤ 4 / N := by positivity
  calc _ ≤ _ := u1
    _ ≤ 4 / N * ((4 / N) ^ 2 * (X L ∅).card) := mul_le_mul_of_nonneg_left u2 h0
    _ = _ := by ring

/-- The pairs `(a, b)` of neighbours of `x` and `y` which cannot be switched. -/
def badP (L : Finset (Sym2 (Fin N))) (x y : Fin N) (F : SimpleGraph (Fin N)) : Finset (Fin N × Fin N) :=
  univ.filter fun p => (F.Adj x p.1 ∧ F.Adj y p.2 ∧ ¬F.Adj x y) ∧ (p.1 = p.2 ∨ s(p.1, p.2) ∈ L ∨ F.Adj p.1 p.2)

lemma sum_badP {L : Finset (Sym2 (Fin N))} {x y : Fin N} (hl : ∀ v, (LN L v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) (hxy : x ≠ y) :
    ∑ F ∈ X L ∅, ((badP L x y F).card : ℝ) ≤ (16 * l + 80) / N * (X L ∅).card := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set A : ℝ := ((X L ∅).card : ℝ) with hA
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  set h : ℝ := 4 / N with hh
  have h0 : 0 ≤ h := by positivity
  -- one pair
  have one : ∀ p : Fin N × Fin N, (((X L ∅).filter fun F => p ∈ badP L x y F).card : ℝ) ≤
      (if p.1 = p.2 then h ^ 2 * A else 0) + (if p.2 ∈ LN L p.1 then h ^ 2 * A else 0) + h ^ 3 * A := by
    rintro ⟨a, b⟩
    have i1 : 0 ≤ (if a = b then h ^ 2 * A else 0) := by split_ifs <;> positivity
    have i2 : 0 ≤ (if b ∈ LN L a then h ^ 2 * A else 0) := by split_ifs <;> positivity
    have i3 : 0 ≤ h ^ 3 * A := by positivity
    dsimp only
    by_cases hax : a = x ∨ a = y ∨ b = x ∨ b = y
    · have : (X L ∅).filter (fun F => (a, b) ∈ badP L x y F) = ∅ := by
        refine filter_eq_empty_iff.2 fun F _ hF => ?_
        obtain ⟨⟨f1, f2, f3⟩, -⟩ := (mem_filter.1 hF).2
        dsimp only at f1 f2
        rcases hax with rfl | rfl | rfl | rfl
        · exact f1.ne rfl
        · exact f3 f1
        · exact f3 f2.symm
        · exact f2.ne rfl
      rw [this, card_empty, Nat.cast_zero]
      linarith
    simp only [not_or] at hax
    obtain ⟨n1, n2, n3, n4⟩ := hax
    have e12 : s(x, a) ≠ s(y, b) := by
      rw [Ne, Sym2.eq_iff]; tauto
    have sub2 : (X L ∅).filter (fun F => (a, b) ∈ badP L x y F) ⊆ X L {s(x, a), s(y, b)} := by
      intro F hF
      obtain ⟨h1, h2⟩ := mem_filter.1 hF
      obtain ⟨⟨f1, f2, f3⟩, -⟩ := (mem_filter.1 h2).2
      rw [mem_X] at h1 ⊢
      exact ⟨h1.1, h1.2.1, by simpa using ⟨f1, f2⟩⟩
    have b2 : (((X L ∅).filter fun F => (a, b) ∈ badP L x y F).card : ℝ) ≤ h ^ 2 * A :=
      le_trans (by exact_mod_cast card_le_card sub2) (two_edges hl hN (Ne.symm n1) (Ne.symm n4) e12)
    by_cases hab : a = b
    · rw [if_pos hab]; linarith
    by_cases hL : b ∈ LN L a
    · rw [if_pos hL]; linarith
    have hL' : s(a, b) ∉ L := fun h => hL (mem_filter.2 ⟨mem_univ _, h⟩)
    have sub3 : (X L ∅).filter (fun F => (a, b) ∈ badP L x y F) ⊆ X L {s(x, a), s(y, b), s(a, b)} := by
      intro F hF
      obtain ⟨h1, h2⟩ := mem_filter.1 hF
      obtain ⟨⟨f1, f2, f3⟩, f4⟩ := (mem_filter.1 h2).2
      have f5 : F.Adj a b := by
        rcases f4 with f4 | f4 | f4
        · exact absurd f4 hab
        · exact absurd f4 hL'
        · exact f4
      rw [mem_X] at h1 ⊢
      exact ⟨h1.1, h1.2.1, by simpa using ⟨f1, f2, f5⟩⟩
    have b3 : (((X L ∅).filter fun F => (a, b) ∈ badP L x y F).card : ℝ) ≤ h ^ 3 * A := by
      refine le_trans (by exact_mod_cast card_le_card sub3)
        (three_edges hl hN (Ne.symm n1) (Ne.symm n4) hab e12 ?_ ?_)
      · rw [Ne, Sym2.eq_iff]; tauto
      · rw [Ne, Sym2.eq_iff]; tauto
    linarith
  have swp : ∑ F ∈ X L ∅, ((badP L x y F).card : ℝ) =
      ∑ p : Fin N × Fin N, (((X L ∅).filter fun F => p ∈ badP L x y F).card : ℝ) := by
    have e : ∀ F, (badP L x y F).card = ∑ p : Fin N × Fin N, if p ∈ badP L x y F then 1 else 0 := by
      intro F; rw [← card_filter]; congr 1; ext p; simp
    simp only [e, card_filter]
    push_cast
    rw [sum_comm]
  rw [swp]
  refine (sum_le_sum fun p _ => one p).trans ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  have row : ∀ a : Fin N, ∑ b : Fin N, ((if a = b then h ^ 2 * A else 0) + (if b ∈ LN L a then h ^ 2 * A else 0) +
      h ^ 3 * A) ≤ h ^ 2 * A + l * (h ^ 2 * A) + N * (h ^ 3 * A) := by
    intro a
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, if_pos (mem_univ _), ← sum_filter, sum_const, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have : ((univ.filter fun b => b ∈ LN L a).card : ℝ) ≤ l := by
      have e : (univ.filter fun b => b ∈ LN L a) = LN L a := by ext; simp
      rw [e]; exact_mod_cast hl a
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ h ^ 2 * A by positivity)
    linarith
  refine (sum_le_sum fun a _ => row a).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hh]
  field_simp
  ring

/-- **One edge.** An allowed edge has probability `2/N ± 48(l+1)/N²` in a uniform 2-factor avoiding `L`. -/
theorem edge_prob {L : Finset (Sym2 (Fin N))} {x y : Fin N} (hl : ∀ v, (LN L v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) (hxy : x ≠ y) (hL : s(x, y) ∉ L) :
    (2 / (N : ℝ) - 48 * (l + 1) / (N : ℝ) ^ 2) * (X L ∅).card ≤ (X L {s(x, y)}).card ∧
      ((X L {s(x, y)}).card : ℝ) ≤ (2 / (N : ℝ) + 48 * (l + 1) / (N : ℝ) ^ 2) * (X L ∅).card := by
  have hNr : 100 * ((l : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) < N := by linarith
  set A : ℝ := ((X L ∅).card : ℝ) with hA
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  set c : ℝ := ((X L {s(x, y)}).card : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  constructor
  · -- lower bound
    have key := double_count (L := L) (S := ∅) hxy (by simpa using hL)
    have up : ∑ F ∈ X L ∅, ((Gd L ∅ x y).filter fun p => F.Adj x y ∧ F.Adj p.1 p.2 ∧ ¬F.Adj x p.1 ∧ ¬F.Adj y p.2).card
        ≤ (X L {s(x, y)}).card * (2 * N) := by
      rw [← insert_empty_eq, X_insert, card_filter, sum_mul]
      refine sum_le_sum fun F hF => ?_
      by_cases h : F.Adj x y
      · have h' : s(x, y) ∈ F.edgeSet := h
        rw [if_pos h', one_mul]
        have := card_darts (mem_X.1 hF).1 (univ : Finset (Fin N))
        rw [card_univ, Fintype.card_fin] at this
        rw [← this]
        refine card_le_card fun p hp => ?_
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2.1, mem_univ _⟩
      · have h' : s(x, y) ∉ F.edgeSet := h
        rw [if_neg h', zero_mul, Nat.le_zero, card_eq_zero]
        exact filter_eq_empty_iff.2 fun p _ hp => h hp.1
    have low : 4 * (X L ∅).card ≤ 4 * (X L {s(x, y)}).card + ∑ F ∈ X L ∅, (badP L x y F).card +
        ∑ F ∈ X L ∅, ((Gd L ∅ x y).filter fun p => F.Adj x p.1 ∧ F.Adj y p.2 ∧ ¬F.Adj x y ∧ ¬F.Adj p.1 p.2).card := by
      rw [← insert_empty_eq, X_insert, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_comm,
        ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun F hF => ?_
      obtain ⟨hr, hav, -⟩ := mem_X.1 hF
      by_cases h : F.Adj x y
      · have h' : s(x, y) ∈ F.edgeSet := h
        rw [if_pos h']; omega
      · have h' : s(x, y) ∉ F.edgeSet := h
        rw [if_neg h', mul_zero, zero_add, ← card_nbr_pairs hr x y]
        refine le_trans (card_le_card fun p hp => ?_) (card_union_le _ _)
        obtain ⟨a, b⟩ := p
        obtain ⟨f1, f2⟩ := (mem_filter.1 hp).2
        dsimp only at f1 f2
        rw [mem_union]
        by_cases hb : a = b ∨ s(a, b) ∈ L ∨ F.Adj a b
        · exact Or.inl (mem_filter.2 ⟨mem_univ _, ⟨f1, f2, h⟩, hb⟩)
        · simp only [not_or] at hb
          refine Or.inr (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, f1, f2, h, hb.2.2⟩)
          simp only [union_empty]
          refine ⟨hb.1, f1.ne, ?_, ?_, f2.ne, hb.2.1, fun h => hav _ h f1, fun h => hav _ h f2⟩
          · rintro rfl; exact h f2.symm
          · rintro rfl; exact h f1
    rw [← key] at low
    have low' : (4 : ℝ) * A ≤ 4 * c + ∑ F ∈ X L ∅, ((badP L x y F).card : ℝ) + c * (2 * N) := by
      have := low.trans (Nat.add_le_add_left up _)
      rw [hA, hc]; exact_mod_cast this
    have hb := sum_badP hl hN hxy
    have hu := edge_upper' (S := ∅) hl hN hxy (by simp) (by simp)
    rw [insert_empty_eq] at hu
    change c ≤ 4 / N * A at hu
    change _ ≤ (16 * l + 80) / N * A at hb
    have h1 : (4 - (16 * l + 80) / N - 16 / N) * A ≤ c * (2 * N) := by
      have : (16 : ℝ) / N * A = 4 * (4 / N * A) := by ring
      nlinarith
    have h2 : (2 / (N : ℝ) - 48 * (l + 1) / (N : ℝ) ^ 2) * A * (2 * N) ≤ (4 - (16 * l + 80) / N - 16 / N) * A := by
      have e : (2 / (N : ℝ) - 48 * (l + 1) / (N : ℝ) ^ 2) * A * (2 * N) = (4 - 96 * (l + 1) / N) * A := by
        field_simp; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hA0
      have : (16 * (l : ℝ) + 80) / N + 16 / N ≤ 96 * (l + 1) / N := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hN0.le
      linarith
    exact le_of_mul_le_mul_right (h2.trans h1) (by positivity)
  · have h := edge_upper (S := ∅) hl hxy (by simp)
    rw [insert_empty_eq, card_empty, mul_zero, add_zero] at h
    have h' : c * (2 * N - (4 * l + 16)) ≤ 4 * A := by
      have e : ((2 * N - (4 * l + 16) : ℕ) : ℝ) = 2 * N - (4 * l + 16) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← e, hc, hA]; exact_mod_cast h
    have hpos : (0 : ℝ) < 2 * N - (4 * l + 16) := by linarith
    refine le_of_mul_le_mul_right (h'.trans ?_) hpos
    have e : (2 / (N : ℝ) + 48 * (l + 1) / (N : ℝ) ^ 2) * A * (2 * N - (4 * l + 16)) =
        ((2 * N + 48 * (l + 1)) * (2 * N - (4 * l + 16)) / (N : ℝ) ^ 2) * A := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hA0
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hNr (show (0 : ℝ) ≤ l + 1 by positivity)]

/-! ## Avoiding a set of edges -/

/-- `P(F ∩ E = ∅) = exp (-2|E|/N ± 61 |E| (l+1)/N²)`. -/
theorem avoid_edges (E : Finset (Sym2 (Fin N))) (hd : ∀ e ∈ E, ¬e.IsDiag) (hl : ∀ v, (LN E v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) :
    Real.exp (E.card * (-(2 / (N : ℝ)) - 61 * (l + 1) / (N : ℝ) ^ 2)) * (regs N 2).card ≤ (X E ∅).card ∧
      ((X E ∅).card : ℝ) ≤ Real.exp (E.card * (-(2 / (N : ℝ)) + 61 * (l + 1) / (N : ℝ) ^ 2)) * (regs N 2).card := by
  have hNr : 100 * ((l : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) < N := by linarith
  set δ : ℝ := 61 * (l + 1) / (N : ℝ) ^ 2 with hδ
  set q : ℝ := 48 * (l + 1) / (N : ℝ) ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hqN : q ≤ 1 / 2 / N := by
    rw [hq, div_le_div_iff₀ (by positivity) hN0]; nlinarith
  have hNi : 1 / (N : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e2 : 2 / (N : ℝ) = 2 * (1 / N) := by ring
  have e3 : 1 / 2 / (N : ℝ) = 1 / 2 * (1 / N) := by ring
  have hi0 : 0 ≤ 1 / (N : ℝ) := by positivity
  suffices main : ∀ F ⊆ E, Real.exp (F.card * (-(2 / (N : ℝ)) - δ)) * (regs N 2).card ≤ (X F ∅).card ∧
      ((X F ∅).card : ℝ) ≤ Real.exp (F.card * (-(2 / (N : ℝ)) + δ)) * (regs N 2).card from main E Subset.rfl
  intro F
  induction F using Finset.induction with
  | empty =>
    intro _
    have : X (∅ : Finset (Sym2 (Fin N))) ∅ = regs N 2 := by ext; simp [mem_X]
    simp [this]
  | insert e F heF ih =>
    intro hsub
    obtain ⟨heE, hFE⟩ := insert_subset_iff.1 hsub
    obtain ⟨il, iu⟩ := ih hFE
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hd _ heE h
      have hlF : ∀ v, (LN F v).card ≤ l := fun v =>
        (card_le_card (monotone_filter_right univ fun w _ h => hFE h)).trans (hl v)
      obtain ⟨el, eu⟩ := edge_prob hlF hN hab heF
      have hsplit : (X (insert s(a, b) F) ∅).card + (X F {s(a, b)}).card = (X F ∅).card := by
        have h1 : X (insert s(a, b) F) ∅ = (X F ∅).filter fun G => ¬s(a, b) ∈ G.edgeSet := by
          ext G
          simp only [mem_filter, mem_X, forall_mem_insert]
          tauto
        rw [← insert_empty_eq s(a, b), X_insert, h1, add_comm]
        exact card_filter_add_card_filter_not (s := X F ∅) (fun G => s(a, b) ∈ G.edgeSet)
      have hR : ((X (insert s(a, b) F) ∅).card : ℝ) = (X F ∅).card - (X F {s(a, b)}).card := by
        rw [← hsplit]; push_cast; ring
      set p := 2 / (N : ℝ) + q with hp
      have hp0 : 0 ≤ p := by positivity
      have hp3 : p ≤ 5 / 2 * (1 / N) := by rw [hp]; linarith
      have hp1 : p ≤ 1 / 4 := by linarith
      have hqδ : q + 2 * (5 / 2 * (1 / (N : ℝ))) ^ 2 ≤ δ := by
        have e : q + 2 * (5 / 2 * (1 / (N : ℝ))) ^ 2 = (48 * (l + 1) + 25 / 2) / (N : ℝ) ^ 2 := by
          rw [hq]; field_simp; ring
        rw [e, hδ]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have lower : Real.exp (-(2 / (N : ℝ)) - δ) ≤ 1 - p := by
        have h1 : Real.exp (-(p / (1 - p))) ≤ 1 - p := by
          have hp' : 0 < 1 - p := by linarith
          have := Real.add_one_le_exp (p / (1 - p))
          have e : p / (1 - p) + 1 = (1 - p)⁻¹ := by field_simp; ring
          rw [e] at this
          rw [Real.exp_neg]
          exact inv_le_of_inv_le₀ hp' this
        refine le_trans (Real.exp_le_exp.2 ?_) h1
        have h2 : p / (1 - p) ≤ p + 2 * p ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hp0 hp0) (show 0 ≤ 1 - 2 * p by linarith)]
        have h4 : p ^ 2 ≤ (5 / 2 * (1 / (N : ℝ))) ^ 2 := pow_le_pow_left₀ hp0 hp3 2
        have h5 : p = 2 / (N : ℝ) + q := hp
        linarith
      have upper : 1 - (2 / (N : ℝ) - q) ≤ Real.exp (-(2 / (N : ℝ)) + δ) := by
        have h1 := Real.add_one_le_exp (-(2 / (N : ℝ) - q))
        have h2 : -(2 / (N : ℝ) - q) ≤ -(2 / (N : ℝ)) + δ := by
          have : 0 ≤ 2 * (5 / 2 * (1 / (N : ℝ))) ^ 2 := by positivity
          linarith
        have := h1.trans (Real.exp_le_exp.2 h2)
        linarith
      have hA : (0 : ℝ) ≤ (X F ∅).card := Nat.cast_nonneg _
      have hA' : (0 : ℝ) ≤ (regs N 2).card := Nat.cast_nonneg _
      rw [card_insert_of_notMem heF, hR]
      push_cast
      constructor
      · rw [add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _) (Real.exp _), mul_assoc]
        refine le_trans (mul_le_mul lower il (mul_nonneg (Real.exp_pos _).le hA') (by linarith)) ?_
        nlinarith [eu]
      · rw [add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _) (Real.exp _), mul_assoc]
        refine le_trans ?_ (mul_le_mul upper iu hA (Real.exp_pos _).le)
        nlinarith [el]

/-- The error in the exponent of one avoidance factor. -/
def er (N K : ℕ) : ℝ := 61 * (2 * K + 1) ^ 2 / N

/-- The number of 2-factors of the complement of a `2i`-regular graph is `m₂ exp (-2i ± er)`, for `i ≤ K`. -/
theorem reg_avoid {i K : ℕ} (hi : i ≤ K) (hN : 100 * (2 * K + 1) ≤ N) {H : SimpleGraph (Fin N)}
    (hH : H ∈ regs N (2 * i)) :
    Real.exp (-(2 * (i : ℝ)) - er N K) * (regs N 2).card ≤ (Z Hᶜ : ℝ) ∧
      (Z Hᶜ : ℝ) ≤ Real.exp (-(2 * (i : ℝ)) + er N K) * (regs N 2).card := by
  set E : Finset (Sym2 (Fin N)) := univ.filter fun e => e ∈ H.edgeSet with hE
  have mE : ∀ v w, s(v, w) ∈ E ↔ H.Adj v w := fun v w => by simp [hE]
  have hdeg : ∀ v, (LN E v).card = 2 * i := by
    intro v
    rw [← mem_regs.1 hH v]
    unfold LN
    congr 1
    ext w
    simp [mE]
  have hd : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
    H.not_isDiag_of_mem_edgeSet (mem_filter.1 he).2
  have hZ : Z Hᶜ = (X E ∅).card := by
    unfold Z
    congr 1
    ext F
    simp only [mem_filter, mem_X, notMem_empty, false_imp_iff, implies_true, and_true]
    refine and_congr_right fun _ => ?_
    rw [le_compl_iff_disjoint_right, SimpleGraph.disjoint_left]
    constructor
    · intro h e
      induction e using Sym2.ind with
      | _ a b => exact fun he hF => h a b hF ((mE a b).1 he)
    · intro h a b hF hG
      exact h s(a, b) ((mE a b).2 hG) hF
  have h2 : 2 * E.card = N * (2 * i) := by
    have h1 := H.sum_degrees_eq_twice_card_edges
    have e1 : ∀ v, H.degree v = 2 * i := by
      intro v
      rw [← hdeg v, ← H.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [mE, LN]
    have e2 : H.edgeFinset = E := by
      ext e
      simp [hE]
    rw [sum_congr rfl fun v _ => e1 v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      e2] at h1
    exact h1.symm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hEc : (E.card : ℝ) = N * i := by
    have : E.card = N * i := by nlinarith
    exact_mod_cast this
  have a := avoid_edges (l := 2 * K) E hd (fun v => (hdeg v).le.trans (by omega)) hN
  rw [← hZ, hEc] at a
  have hik : (i : ℝ) ≤ K := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have herr : (N : ℝ) * i * (61 * (((2 * K : ℕ) : ℝ) + 1) / (N : ℝ) ^ 2) ≤ er N K := by
    have e : (N : ℝ) * i * (61 * (((2 * K : ℕ) : ℝ) + 1) / (N : ℝ) ^ 2) = 61 * (i * (2 * K + 1)) / N := by
      push_cast; field_simp
    rw [e]
    unfold er
    refine div_le_div_of_nonneg_right ?_ hN0.le
    nlinarith
  have hmain : (N : ℝ) * i * (2 / N) = 2 * i := by field_simp
  have hA' : (0 : ℝ) ≤ (regs N 2).card := Nat.cast_nonneg _
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hA') a.1
    linarith
  · refine a.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hA')
    linarith

/-! ## Products -/

lemma sum_two (k : ℕ) : ∑ i ∈ range k, (2 * (i : ℝ)) = (k : ℝ) * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Sequential counting of the tuples of disjoint 2-factors. -/
lemma card_facts_succ (N k : ℕ) : (facts N (k + 1)).card = ∑ σ ∈ facts N k, Z (rem σ) := by
  have e : (facts N (k + 1)).card = ∑ σ : Fin k → SimpleGraph (Fin N), ∑ x : SimpleGraph (Fin N),
        if IsPartial (Fin.snoc (α := fun _ => SimpleGraph (Fin N)) σ x) then 1 else 0 := by
    unfold facts
    rw [card_filter, ← (Fin.snocEquiv fun _ => SimpleGraph (Fin N)).sum_comp,
      Fintype.sum_prod_type, sum_comm]
    rfl
  rw [e]
  unfold facts
  rw [sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with hσ
  · unfold Z
    rw [← card_filter]
    congr 1
    ext x
    rw [mem_filter, isPartial_snoc_iff_mem]
    simp only [mem_univ, true_and, hσ]
  · refine sum_eq_zero fun x _ => if_neg fun h => hσ (isPartial_snoc.1 h).1

lemma facts_zero (N : ℕ) : (facts N 0).card = 1 := by
  have : facts N 0 = {fun i => i.elim0} := by
    ext F
    simp only [mem_facts, mem_singleton]
    exact ⟨fun _ => funext fun i => i.elim0, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  rw [this, card_singleton]

/-- `C_k = m₂^k exp (-k(k-1) ± k er)`. -/
theorem facts_bounds {K : ℕ} (hN : 100 * (2 * K + 1) ≤ N) : ∀ k ≤ K,
    ((regs N 2).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) - k * er N K) ≤ (facts N k).card ∧
      ((facts N k).card : ℝ) ≤ ((regs N 2).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) + k * er N K) := by
  intro k
  induction k with
  | zero => intro _; simp [facts_zero]
  | succ k ih =>
    intro hk
    have hk' : k ≤ K := by omega
    obtain ⟨il, iu⟩ := ih hk'
    have hA : (0 : ℝ) ≤ (regs N 2).card := Nat.cast_nonneg _
    have hs : ∀ σ ∈ facts N k, _ := fun σ hσ => reg_avoid hk' hN (union_mem_regs (mem_facts.1 hσ))
    have h1 : ((facts N k).card : ℝ) * (Real.exp (-(2 * (k : ℝ)) - er N K) * (regs N 2).card)
        ≤ ((facts N (k + 1)).card : ℝ) := by
      rw [card_facts_succ, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun σ hσ => (hs σ hσ).1
    have h2 : ((facts N (k + 1)).card : ℝ) ≤
        ((facts N k).card : ℝ) * (Real.exp (-(2 * (k : ℝ)) + er N K) * (regs N 2).card) := by
      rw [card_facts_succ, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun σ hσ => (hs σ hσ).2
    constructor
    · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right il
        (mul_nonneg (Real.exp_pos _).le hA)).trans h1)
      have e : -(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) - ((k + 1 : ℕ) : ℝ) * er N K
          = (-((k : ℝ) * (k - 1)) - k * er N K) + (-(2 * (k : ℝ)) - er N K) := by push_cast; ring
      rw [e, Real.exp_add, pow_succ]; ring
    · refine (h2.trans (mul_le_mul_of_nonneg_right iu
        (mul_nonneg (Real.exp_pos _).le hA))).trans_eq ?_
      have e : -(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) + ((k + 1 : ℕ) : ℝ) * er N K
          = (-((k : ℝ) * (k - 1)) + k * er N K) + (-(2 * (k : ℝ)) + er N K) := by push_cast; ring
      rw [e, Real.exp_add _ (-(2 * (k : ℝ)) + er N K), pow_succ]; ring

variable {n : ℕ}

/-- `z_{2(n-i)} = m₂ exp (-2i ± er)`, for `i ≤ K`. -/
theorem zbar_bounds {K i : ℕ} (hN : 100 * (2 * K + 1) ≤ 2 * n + 1) (hi : i ≤ K) :
    Real.exp (-(2 * (i : ℝ)) - er (2 * n + 1) K) * (regs (2 * n + 1) 2).card ≤ zbar (2 * n + 1) (n - i) ∧
      zbar (2 * n + 1) (n - i) ≤ Real.exp (-(2 * (i : ℝ)) + er (2 * n + 1) K) * (regs (2 * n + 1) 2).card := by
  have hin : i ≤ n := by omega
  have hcomp : ∀ {a b : ℕ}, a + b = n → ∀ G ∈ regs (2 * n + 1) (2 * a), Gᶜ ∈ regs (2 * n + 1) (2 * b) := by
    intro a b hab G hG
    have h := OneFactorizations.Entropy.compl_mem_regs hG
    rwa [show 2 * n + 1 - 1 - 2 * a = 2 * b by omega] at h
  have hc : (0 : ℝ) < (regs (2 * n + 1) (2 * (n - i))).card := card_regs_pos (by omega)
  have key : ∀ G ∈ regs (2 * n + 1) (2 * (n - i)), _ := fun G hG =>
    reg_avoid hi hN (hcomp (a := n - i) (b := i) (by omega) G hG)
  simp only [compl_compl] at key
  unfold zbar Emu
  rw [le_div_iff₀ hc, div_le_iff₀ hc, mul_comm _ ((regs (2 * n + 1) (2 * (n - i))).card : ℝ),
    mul_comm _ ((regs (2 * n + 1) (2 * (n - i))).card : ℝ), ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const,
    ← sum_const]
  exact ⟨sum_le_sum fun H hH => (key H hH).1, sum_le_sum fun H hH => (key H hH).2⟩

/-- `N_{2k} P_{2k} = m₂^k exp (-k(k-1) ± k er)`. -/
theorem mean_bounds {K k : ℕ} (hN : 100 * (2 * K + 1) ≤ 2 * n + 1) (hk : k ≤ K) :
    ((regs (2 * n + 1) 2).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) - k * er (2 * n + 1) K) ≤
        ((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k ∧
      ((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k ≤
        ((regs (2 * n + 1) 2).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) + k * er (2 * n + 1) K) := by
  have h : ((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k = ∏ i ∈ range k, zbar (2 * n + 1) (n - i) := by
    rw [mul_comm, Pz_mul_card k (by omega)]
    refine prod_nbij' (fun i => i - 1) (fun i => i + 1) (fun a ha => ?_) (fun a ha => ?_)
      (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
    · simp only [mem_Icc, mem_range] at ha ⊢; omega
    · simp only [mem_Icc, mem_range] at ha ⊢; omega
    · simp at ha; omega
    · omega
    · simp only [mem_Icc] at ha
      congr 1; omega
  have e1 : ((regs (2 * n + 1) 2).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) - k * er (2 * n + 1) K)
      = ∏ i ∈ range k, (Real.exp (-(2 * (i : ℝ)) - er (2 * n + 1) K) * (regs (2 * n + 1) 2).card) := by
    rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum, sum_sub_distrib,
      sum_neg_distrib, sum_two, sum_const, card_range, nsmul_eq_mul, mul_comm]
  have e2 : ((regs (2 * n + 1) 2).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) + k * er (2 * n + 1) K)
      = ∏ i ∈ range k, (Real.exp (-(2 * (i : ℝ)) + er (2 * n + 1) K) * (regs (2 * n + 1) 2).card) := by
    rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum, sum_add_distrib,
      sum_neg_distrib, sum_two, sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hb : ∀ i ∈ range k, _ := fun i hi =>
    zbar_bounds hN (i := i) (by rw [mem_range] at hi; omega)
  have hA : (0 : ℝ) ≤ (regs (2 * n + 1) 2).card := Nat.cast_nonneg _
  rw [h, e1, e2]
  exact ⟨prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le hA) fun i hi => (hb i hi).1,
    prod_le_prod₀ (fun i hi => (mul_nonneg (Real.exp_pos _).le hA).trans (hb i hi).1) fun i hi => (hb i hi).2⟩

end

end TwoFactorizations.SmallDeg

namespace TwoFactorizations

open Finset Filter SmallDeg
open OneFactorizations (regs)

/-- **The step `SmallDegrees`**, with the absolute constant `1098`. -/
theorem smallDegrees : SmallDegrees := by
  refine ⟨2 * 549, ?_⟩
  filter_upwards [mul_bsize_le 500, eventually_ge_atTop 1000] with n hb hn k hk1 hk2
  have hN : 100 * (2 * k + 1) ≤ 2 * n + 1 := by omega
  have hA : (0 : ℝ) < (regs (2 * n + 1) 2).card := card_twoFactors_pos (by omega)
  have hN0 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have herr : (k : ℝ) * er (2 * n + 1) k ≤ 549 * k ^ 3 / ((2 * n + 1 : ℕ) : ℝ) := by
    unfold er
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hN0.le
    have : (2 * (k : ℝ) + 1) ^ 2 ≤ (3 * k) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 61 * k by positivity)]
  have e549 : 2 * 549 * (k : ℝ) ^ 3 / ((2 * n + 1 : ℕ) : ℝ) = 2 * (549 * k ^ 3 / ((2 * n + 1 : ℕ) : ℝ)) := by ring
  have h0 : 0 ≤ 549 * (k : ℝ) ^ 3 / ((2 * n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨f1, f2⟩ := facts_bounds hN k le_rfl
  obtain ⟨g1, g2⟩ := mean_bounds hN (le_refl k)
  set A : ℝ := ((regs (2 * n + 1) 2).card : ℝ) with hAdef
  set e := er (2 * n + 1) k
  set c : ℝ := ((facts (2 * n + 1) k).card : ℝ) with hc
  set M : ℝ := ((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k with hM
  have hAk : 0 < A ^ k := pow_pos hA k
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) f1
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) g1
  have lg : ∀ z : ℝ, 0 < z → A ^ k * Real.exp (-((k : ℝ) * (k - 1)) - k * e) ≤ z →
      z ≤ A ^ k * Real.exp (-((k : ℝ) * (k - 1)) + k * e) →
      |Real.log z - k * Real.log A + k * (k - 1)| ≤ k * e := by
    intro z hz h1 h2
    have l1 := Real.log_le_log (by positivity) h1
    have l2 := Real.log_le_log hz h2
    rw [Real.log_mul hAk.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_pow] at l1 l2
    rw [abs_le]; constructor <;> linarith
  have L1 := lg c hc0 f1 f2
  have L2 := lg M hM0 g1 g2
  rw [e549]
  constructor
  · rw [Real.log_div hc0.ne' hAk.ne', Real.log_pow]
    exact L1.trans (by linarith)
  · rw [Real.log_div hM0.ne' hc0.ne']
    rw [abs_le] at L1 L2 ⊢
    constructor <;> linarith [L1.1, L1.2, L2.1, L2.2]

end TwoFactorizations
