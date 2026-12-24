module

public import HamiltonDecompositions.HamSwitch
public import HamiltonDecompositions.Consistency
public import TwoFactorizations.SmallDegrees

/-!
# Small degrees: Hamilton cycles which avoid a sparse graph

`X L S` is the set of the Hamilton cycles of `K_N` which avoid the edge set `L` and contain the edge set `S`. The
oriented 2-switch `xy, ab ↔ xa, yb` shows that an allowed edge has probability `2/N ± 48(l+1)/N²` in a uniform Hamilton
cycle avoiding `L` (`l` = maximal degree of `L`). Compared with the 2-factors, both degrees of the switch are divided by
two. Excluding the edges of `L` one at a time gives the number of Hamilton cycles avoiding `L`.
-/

@[expose] public section

namespace HamiltonDecompositions.SmallDeg

open Finset
open OneFactorizations (regs Emu)
open OneFactorizations.Inclusion (square toggle_mem)
open TwoFactorizations (rem mem_regs union_mem_regs)
open TwoFactorizations.SmallDeg (Gd LN badP card_nbr card_darts card_darts' card_sym_pairs card_nbr_pairs sum_two er)
open scoped Classical

noncomputable section

variable {N l : ℕ}

/-- The Hamilton cycles avoiding `L` and containing `S`. -/
def X (L S : Finset (Sym2 (Fin N))) : Finset (SimpleGraph (Fin N)) :=
  (hams N).filter fun F => (∀ e ∈ L, e ∉ F.edgeSet) ∧ ∀ e ∈ S, e ∈ F.edgeSet

lemma mem_X {L S : Finset (Sym2 (Fin N))} {F : SimpleGraph (Fin N)} :
    F ∈ X L S ↔ F ∈ hams N ∧ (∀ e ∈ L, e ∉ F.edgeSet) ∧ ∀ e ∈ S, e ∈ F.edgeSet := by
  simp [X]

lemma X_insert (L S : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) :
    X L (insert e S) = (X L S).filter fun F => e ∈ F.edgeSet := by
  ext F
  simp only [mem_filter, mem_X, forall_mem_insert]
  tauto

/-- The switch gives a Hamilton cycle. -/
def Ok (F : SimpleGraph (Fin N)) (x y a b : Fin N) : Prop := (symmDiff F (square x y a b)).Connected

/-- The switch for fixed `a, b`, in the class `X L S`. -/
lemma switch_card {L S : Finset (Sym2 (Fin N))} {x y a b : Fin N} (hxy : x ≠ y) (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (h1 : s(x, y) ∉ L ∪ S) (h2 : s(a, b) ∉ L ∪ S) (h3 : s(x, a) ∉ L ∪ S) (h4 : s(y, b) ∉ L ∪ S) :
    ((X L S).filter fun F => (F.Adj x y ∧ F.Adj a b ∧ ¬F.Adj x a ∧ ¬F.Adj y b) ∧ Ok F x y a b).card =
      ((X L S).filter fun F => (F.Adj x a ∧ F.Adj y b ∧ ¬F.Adj x y ∧ ¬F.Adj a b) ∧ Ok F x y a b).card := by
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
  have stay : ∀ G ∈ X L S, symmDiff G T ∈ hams N → symmDiff G T ∈ X L S := by
    intro G hG hr
    rw [mem_X] at hG ⊢
    exact ⟨hr, fun e he h => hG.2.1 e he ((keep G e (mem_union_left _ he)).1 h),
      fun e he => (keep G e (mem_union_right _ he)).2 (hG.2.2 e he)⟩
  refine card_bij' (fun G _ => symmDiff G T) (fun G _ => symmDiff G T) (fun G hG => ?_)
    (fun G hG => ?_) (fun G _ => symmDiff_symmDiff_cancel_right T G)
    (fun G _ => symmDiff_symmDiff_cancel_right T G)
  · rw [mem_filter] at hG ⊢
    refine ⟨stay G hG.1 (mem_hams.2 ⟨toggle_mem hxy hab hxa hxb hya hyb (hams_sub (mem_X.1 hG.1).1) (Or.inl hG.2.1), hG.2.2⟩), ?_⟩
    have hok : Ok (symmDiff G T) x y a b := by
      unfold Ok; rw [← hT, symmDiff_symmDiff_cancel_right]; exact (mem_hams.1 (mem_X.1 hG.1).1).2
    rw [tog G _ _ A1, tog G _ _ A2, tog G _ _ A3, tog G _ _ A4, not_not, not_not]
    exact ⟨by tauto, hok⟩
  · rw [mem_filter] at hG ⊢
    refine ⟨stay G hG.1 (mem_hams.2 ⟨toggle_mem hxy hab hxa hxb hya hyb (hams_sub (mem_X.1 hG.1).1) (Or.inr hG.2.1), hG.2.2⟩), ?_⟩
    have hok : Ok (symmDiff G T) x y a b := by
      unfold Ok; rw [← hT, symmDiff_symmDiff_cancel_right]; exact (mem_hams.1 (mem_X.1 hG.1).1).2
    rw [tog G _ _ A1, tog G _ _ A2, tog G _ _ A3, tog G _ _ A4, not_not, not_not]
    exact ⟨by tauto, hok⟩

lemma double_count {L S : Finset (Sym2 (Fin N))} {x y : Fin N} (hxy : x ≠ y) (h1 : s(x, y) ∉ L ∪ S) :
    ∑ F ∈ X L S, ((Gd L S x y).filter fun p => (F.Adj x y ∧ F.Adj p.1 p.2 ∧ ¬F.Adj x p.1 ∧ ¬F.Adj y p.2) ∧ Ok F x y p.1 p.2).card =
      ∑ F ∈ X L S, ((Gd L S x y).filter fun p => (F.Adj x p.1 ∧ F.Adj y p.2 ∧ ¬F.Adj x y ∧ ¬F.Adj p.1 p.2) ∧ Ok F x y p.1 p.2).card := by
  simp only [card_filter]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← card_filter, ← card_filter]
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := (mem_filter.1 hp).2
  exact switch_card hxy h2 h3 h4 h5 h6 h1 h7 h8 h9

/-- The pairs of the first kind: `x y` is an edge. -/
def P1 (L S : Finset (Sym2 (Fin N))) (x y : Fin N) (F : SimpleGraph (Fin N)) : Finset (Fin N × Fin N) :=
  (Gd L S x y).filter fun p => (F.Adj x y ∧ F.Adj p.1 p.2 ∧ ¬F.Adj x p.1 ∧ ¬F.Adj y p.2) ∧ Ok F x y p.1 p.2

/-- The pairs of the second kind: `x a` and `y b` are edges. -/
def P2 (L S : Finset (Sym2 (Fin N))) (x y : Fin N) (F : SimpleGraph (Fin N)) : Finset (Fin N × Fin N) :=
  (Gd L S x y).filter fun p => (F.Adj x p.1 ∧ F.Adj y p.2 ∧ ¬F.Adj x y ∧ ¬F.Adj p.1 p.2) ∧ Ok F x y p.1 p.2

lemma gd_ne {L S : Finset (Sym2 (Fin N))} {x y : Fin N} {p : Fin N × Fin N} (hp : p ∈ Gd L S x y) :
    p.1 ≠ p.2 ∧ x ≠ p.1 ∧ x ≠ p.2 ∧ y ≠ p.1 ∧ y ≠ p.2 := by
  obtain ⟨h2, h3, h4, h5, h6, _⟩ := (mem_filter.1 hp).2
  exact ⟨h2, h3, h4, h5, h6⟩

/-- In a pair of the first kind, `b` is the successor of `a`. -/
lemma P1_iff {L S : Finset (Sym2 (Fin N))} {x y : Fin N} {F : SimpleGraph (Fin N)} {f : Fin N → ℕ} (I : Idx F x y f)
    {p : Fin N × Fin N} (hp : p ∈ Gd L S x y) (h : F.Adj x y ∧ F.Adj p.1 p.2 ∧ ¬F.Adj x p.1 ∧ ¬F.Adj y p.2) :
    Ok F x y p.1 p.2 ↔ f p.2 = f p.1 + 1 := by
  obtain ⟨_, n1, n2, n3, n4⟩ := gd_ne hp
  exact toggle_connected I h.2.1 h.2.2.1 h.2.2.2 n1 n2 n3 n4

lemma P2_iff {L S : Finset (Sym2 (Fin N))} {x y : Fin N} {F : SimpleGraph (Fin N)} (hxy : x ≠ y)
    {p : Fin N × Fin N} (hp : p ∈ Gd L S x y) (h : F.Adj x p.1 ∧ F.Adj y p.2 ∧ ¬F.Adj x y ∧ ¬F.Adj p.1 p.2)
    {f : Fin N → ℕ} (I : Idx F x p.1 f) : Ok F x y p.1 p.2 ↔ f p.2 = f y + 1 := by
  obtain ⟨n0, n1, n2, n3, n4⟩ := gd_ne hp
  unfold Ok
  rw [square_comm]
  exact toggle_connected I h.2.1 h.2.2.1 h.2.2.2 hxy n2 n3.symm n0

/-- At most two pairs of the second kind. -/
lemma card_P2 {L S : Finset (Sym2 (Fin N))} {x y : Fin N} (hxy : x ≠ y) {F : SimpleGraph (Fin N)} (hF : F ∈ hams N) :
    (P2 L S x y F).card ≤ 2 := by
  rw [← card_nbr (hams_sub hF) x]
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) ?_
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1.1⟩
  · intro p hp p' hp' e
    obtain ⟨g, h, o⟩ := mem_filter.1 (mem_coe.1 hp)
    obtain ⟨g', h', o'⟩ := mem_filter.1 (mem_coe.1 hp')
    obtain ⟨f, I⟩ := exists_idx hF h.1
    have e1 := (P2_iff hxy g h I).1 o
    have I' : Idx F x p'.1 f := by rw [← e]; exact I
    have e2 := (P2_iff hxy g' h' I').1 o'
    exact Prod.ext e (I.inj _ _ (by rw [e1, e2]))

/-- The number of darts in the direction of the numbering. -/
lemma card_succ {F : SimpleGraph (Fin N)} {x y : Fin N} {f : Fin N → ℕ} (I : Idx F x y f) (B : Finset (Fin N)) :
    (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ B).card ≤ B.card ∧
      (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.2 ∈ B).card ≤ B.card := by
  constructor
  · refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_filter.1 hp).2.2) ?_
    intro p hp p' hp' e
    have h := (mem_filter.1 (mem_coe.1 hp)).2.1
    have h' := (mem_filter.1 (mem_coe.1 hp')).2.1
    exact Prod.ext e (I.inj _ _ (by rw [h, h', e]))
  · refine card_le_card_of_injOn Prod.snd (fun p hp => (mem_filter.1 hp).2.2) ?_
    intro p hp p' hp' e
    have h := (mem_filter.1 (mem_coe.1 hp)).2.1
    have h' := (mem_filter.1 (mem_coe.1 hp')).2.1
    refine Prod.ext (I.inj _ _ ?_) e
    rw [e] at h
    omega

lemma card_succ_univ {F : SimpleGraph (Fin N)} {x y : Fin N} {f : Fin N → ℕ} (I : Idx F x y f) :
    N ≤ (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1).card + 1 := by
  have h : (univ.erase x).card ≤ (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1).card := by
    have hs : ∀ a ∈ univ.erase x, ∃ b, f b = f a + 1 := by
      intro a ha
      refine I.surj ?_
      have h1 := I.lt a
      have h2 := I.fp
      by_contra h3
      exact (mem_erase.1 ha).1 (I.inj _ _ (by omega))
    choose! g hg using hs
    refine card_le_card_of_injOn (fun a => (a, g a)) (fun a ha => mem_filter.2 ⟨mem_univ _, hg a ha⟩) ?_
    intro a _ a' _ e
    exact congrArg Prod.fst e
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  omega

/-- Half of the darts minus the excluded ones. -/
lemma card_P1 {L S : Finset (Sym2 (Fin N))} {x y : Fin N} (hl : ∀ v, (LN L v).card ≤ l) {F : SimpleGraph (Fin N)}
    (hF : F ∈ X L S) (hxyF : F.Adj x y) : N ≤ (P1 L S x y F).card + (2 * l + 8 + S.card) := by
  obtain ⟨hH, hav, hco⟩ := mem_X.1 hF
  have hr := hams_sub hH
  obtain ⟨f, I⟩ := exists_idx hH hxyF
  set Bx : Finset (Fin N) := univ.filter (fun w => F.Adj x w) ∪ LN L x with hBx
  set By : Finset (Fin N) := univ.filter (fun w => F.Adj y w) ∪ LN L y with hBy
  have cx : Bx.card ≤ l + 2 := by
    have a1 : Bx.card ≤ _ := card_union_le (univ.filter fun w => F.Adj x w) (LN L x)
    have a4 := card_nbr hr x
    have a5 := hl x
    omega
  have cy : By.card ≤ l + 2 := by
    have a1 : By.card ≤ _ := card_union_le (univ.filter fun w => F.Adj y w) (LN L y)
    have a4 := card_nbr hr y
    have a5 := hl y
    omega
  have hq := I.fq
  have hp0 := I.fp
  have cov : (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1) ⊆
      ((((P1 L S x y F ∪ univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ Bx) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.2 ∈ By) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ s(p.1, p.2) ∈ S) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ ({y} : Finset (Fin N))) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.2 ∈ ({x} : Finset (Fin N)) := by
    rintro ⟨a, b⟩ hp
    have hab : f b = f a + 1 := (mem_filter.1 hp).2
    have hadj : F.Adj a b := (I.adj a b).2 (Or.inl hab)
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases ha : a ∈ Bx
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hab, ha⟩))))
    by_cases hb : b ∈ By
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hab, hb⟩)))
    by_cases hs : s(a, b) ∈ S
    · exact Or.inl (Or.inl (Or.inr ⟨hab, hs⟩))
    by_cases hay : a = y
    · exact Or.inl (Or.inr ⟨hab, by simp [hay]⟩)
    by_cases hbx : b = x
    · exact Or.inr ⟨hab, by simp [hbx]⟩
    have hxa : x ≠ a := by rintro rfl; have := I.lt b; omega
    have hyb : y ≠ b := by rintro rfl; omega
    simp only [hBx, hBy, LN, mem_union, mem_filter, mem_univ, true_and, not_or] at ha hb
    have hg : (a, b) ∈ Gd L S x y := by
      refine mem_filter.2 ⟨mem_univ _, hadj.ne, hxa, Ne.symm hbx, Ne.symm hay, hyb, ?_, ?_, ?_⟩
      · exact fun h => (mem_union.1 h).elim (fun h => hav _ h hadj) hs
      · exact fun h => (mem_union.1 h).elim ha.2 (fun h => ha.1 (hco _ h))
      · exact fun h => (mem_union.1 h).elim hb.2 (fun h => hb.1 (hco _ h))
    have hc : F.Adj x y ∧ F.Adj a b ∧ ¬F.Adj x a ∧ ¬F.Adj y b := ⟨hxyF, hadj, ha.1, hb.1⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.2 ⟨hg, hc, (P1_iff I hg hc).2 hab⟩)))))
  have cS : (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ s(p.1, p.2) ∈ S).card ≤ S.card := by
    refine card_le_card_of_injOn (fun p => s(p.1, p.2)) (fun p hp => (mem_filter.1 hp).2.2) ?_
    intro p hp p' hp' e
    have h := (mem_filter.1 (mem_coe.1 hp)).2.1
    have h' := (mem_filter.1 (mem_coe.1 hp')).2.1
    beta_reduce at e
    rw [Sym2.eq_iff] at e
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext e1 e2
    · rw [e1, e2] at h; omega
  have c0 := card_succ_univ I
  have c1 := card_le_card cov
  have u1 := card_union_le ((((P1 L S x y F ∪ univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ Bx) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.2 ∈ By) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ s(p.1, p.2) ∈ S) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ ({y} : Finset (Fin N)))
        (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.2 ∈ ({x} : Finset (Fin N)))
  have u2 := card_union_le (((P1 L S x y F ∪ univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ Bx) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.2 ∈ By) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ s(p.1, p.2) ∈ S)
        (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ ({y} : Finset (Fin N)))
  have u3 := card_union_le ((P1 L S x y F ∪ univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ Bx) ∪
        univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.2 ∈ By)
        (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ s(p.1, p.2) ∈ S)
  have u4 := card_union_le (P1 L S x y F ∪ univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ Bx)
        (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.2 ∈ By)
  have u5 := card_union_le (P1 L S x y F) (univ.filter fun p : Fin N × Fin N => f p.2 = f p.1 + 1 ∧ p.1 ∈ Bx)
  have w1 := (card_succ I Bx).1
  have w2 := (card_succ I By).2
  have w3 := (card_succ I {y}).1
  have w4 := (card_succ I {x}).2
  rw [card_singleton] at w3 w4
  omega

/-- An edge added to `S` costs a factor `2 / (N - O(l))`. The form is the one of the 2-factors. -/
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
  have key : ∑ F ∈ X L S, (P1 L S x y F).card = ∑ F ∈ X L S, (P2 L S x y F).card := double_count hxy h1
  have up : ∑ F ∈ X L S, (P2 L S x y F).card ≤ 2 * (X L S).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun F hF => card_P2 hxy (mem_X.1 hF).1
  have low : (X L (insert s(x, y) S)).card * (N - (2 * l + 8 + S.card)) ≤ ∑ F ∈ X L S, (P1 L S x y F).card := by
    rw [X_insert, ← smul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun F hF => ?_) (sum_le_sum_of_subset (filter_subset _ _))
    obtain ⟨hF, hxyF⟩ := mem_filter.1 hF
    have h : N ≤ (P1 L S x y F).card + (2 * l + 8 + S.card) := card_P1 hl hF hxyF
    change N - (2 * l + 8 + S.card) ≤ (P1 L S x y F).card
    omega
  have := low.trans (key.le.trans up)
  have e : 2 * N - (4 * l + 16 + 2 * S.card) = 2 * (N - (2 * l + 8 + S.card)) := by omega
  rw [e, ← mul_assoc, mul_right_comm]
  omega

/-! ## The lower bound -/

/-- Real form of `edge_upper`, for `|S| ≤ 2` and `100 (l+1) ≤ N`. -/
lemma edge_upper' {L S : Finset (Sym2 (Fin N))} {x y : Fin N} (hl : ∀ v, (LN L v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) (hxy : x ≠ y) (hS : s(x, y) ∉ S) (hS2 : S.card ≤ 2) :
    ((X L (insert s(x, y) S)).card : ℝ) ≤ 9 / 4 / N * (X L S).card := by
  have h := edge_upper hl hxy hS
  have h2 : (X L (insert s(x, y) S)).card * (16 * N) ≤ 9 * (4 * (X L S).card) := by
    refine le_trans ?_ (Nat.mul_le_mul_left 9 h)
    rw [Nat.mul_left_comm 9]
    exact Nat.mul_le_mul_left _ (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2' : ((X L (insert s(x, y) S)).card : ℝ) * (16 * N) ≤ 9 * (4 * (X L S).card) := by exact_mod_cast h2
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

lemma two_edges {L : Finset (Sym2 (Fin N))} {x y a b : Fin N} (hl : ∀ v, (LN L v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) (h1 : x ≠ y) (h2 : a ≠ b) (h3 : s(x, y) ≠ s(a, b)) :
    ((X L {s(x, y), s(a, b)}).card : ℝ) ≤ (9 / 4 / N) ^ 2 * (X L ∅).card := by
  have u1 := edge_upper' (S := {s(a, b)}) hl hN h1 (by simpa using h3) (by simp)
  have u2 := edge_upper' (S := ∅) hl hN h2 (by simp) (by simp)
  have h0 : (0 : ℝ) ≤ 9 / 4 / N := by positivity
  rw [insert_empty_eq] at u2
  calc _ ≤ _ := u1
    _ ≤ 9 / 4 / N * (9 / 4 / N * (X L ∅).card) := mul_le_mul_of_nonneg_left u2 h0
    _ = _ := by ring

lemma three_edges {L : Finset (Sym2 (Fin N))} {x y a b c d : Fin N} (hl : ∀ v, (LN L v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) (h1 : x ≠ y) (h2 : a ≠ b) (h3 : c ≠ d) (h4 : s(x, y) ≠ s(a, b))
    (h5 : s(x, y) ≠ s(c, d)) (h6 : s(a, b) ≠ s(c, d)) :
    ((X L {s(x, y), s(a, b), s(c, d)}).card : ℝ) ≤ (9 / 4 / N) ^ 3 * (X L ∅).card := by
  have u1 := edge_upper' (S := {s(a, b), s(c, d)}) hl hN h1 (by simp [h4, h5]) card_le_two
  have u2 := two_edges hl hN h2 h3 h6
  have h0 : (0 : ℝ) ≤ 9 / 4 / N := by positivity
  calc _ ≤ _ := u1
    _ ≤ 9 / 4 / N * ((9 / 4 / N) ^ 2 * (X L ∅).card) := mul_le_mul_of_nonneg_left u2 h0
    _ = _ := by ring

lemma sum_badP {L : Finset (Sym2 (Fin N))} {x y : Fin N} (hl : ∀ v, (LN L v).card ≤ l)
    (hN : 100 * (l + 1) ≤ N) (hxy : x ≠ y) :
    ∑ F ∈ X L ∅, ((badP L x y F).card : ℝ) ≤ (6 * l + 17) / N * (X L ∅).card := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set A : ℝ := ((X L ∅).card : ℝ) with hA
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  set h : ℝ := 9 / 4 / N with hh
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
  refine (sum_le_sum fun a _ => row a).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hh]
  have e : (N : ℝ) * ((9 / 4 / N) ^ 2 * A + l * ((9 / 4 / N) ^ 2 * A) + N * ((9 / 4 / N) ^ 3 * A)) =
      (81 / 16 * (l + 1) + 729 / 64) / N * A := by field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hN0.le) hA0
  have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  linarith

/-- **One edge.** An allowed edge has probability `2/N ± 48(l+1)/N²` in a uniform Hamilton cycle avoiding `L`. -/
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
    have key : ∑ F ∈ X L ∅, (P1 L ∅ x y F).card = ∑ F ∈ X L ∅, (P2 L ∅ x y F).card :=
      double_count (L := L) (S := ∅) hxy (by simpa using hL)
    have up : ∑ F ∈ X L ∅, (P1 L ∅ x y F).card ≤ (X L {s(x, y)}).card * N := by
      rw [← insert_empty_eq, X_insert, card_filter, sum_mul]
      refine sum_le_sum fun F hF => ?_
      by_cases h : F.Adj x y
      · have h' : s(x, y) ∈ F.edgeSet := h
        rw [if_pos h', one_mul]
        obtain ⟨f, I⟩ := exists_idx (mem_X.1 hF).1 h
        have := (card_succ I univ).1
        rw [card_univ, Fintype.card_fin] at this
        refine le_trans (card_le_card fun p hp => ?_) this
        obtain ⟨g, c, o⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨mem_univ _, (P1_iff I g c).1 o, mem_univ _⟩
      · have h' : s(x, y) ∉ F.edgeSet := h
        rw [if_neg h', zero_mul, Nat.le_zero, card_eq_zero]
        exact filter_eq_empty_iff.2 fun p _ hp => h hp.1.1
    have low : 2 * (X L ∅).card ≤ 2 * (X L {s(x, y)}).card + ∑ F ∈ X L ∅, (badP L x y F).card +
        ∑ F ∈ X L ∅, (P2 L ∅ x y F).card := by
      rw [← insert_empty_eq, X_insert, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_comm,
        ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun F hF => ?_
      obtain ⟨hH, hav, -⟩ := mem_X.1 hF
      have hr := hams_sub hH
      by_cases h : F.Adj x y
      · have h' : s(x, y) ∈ F.edgeSet := h
        rw [if_pos h']; omega
      · have h' : s(x, y) ∉ F.edgeSet := h
        rw [if_neg h', mul_zero, zero_add, ← card_nbr hr x]
        -- for every neighbour `a` of `x`, the successor `b` of `y`
        have hs : ∀ a, F.Adj x a → ∃ b, F.Adj y b ∧ ∃ f, Idx F x a f ∧ f b = f y + 1 := by
          intro a ha
          obtain ⟨f, I⟩ := exists_idx hH ha
          have h1 := I.lt y
          have h2 := I.fp
          obtain ⟨b, hb⟩ := I.surj (i := f y + 1) (by
            by_contra h3; exact hxy (I.inj _ _ (by omega)))
          exact ⟨b, (I.adj y b).2 (Or.inl hb), f, I, hb⟩
        choose! g hg using hs
        refine le_trans (card_le_card_of_injOn (t := badP L x y F ∪ P2 L ∅ x y F) (fun a => (a, g a)) (fun a ha => ?_)
          (fun a _ a' _ e => congrArg Prod.fst e)) (card_union_le _ _)
        have f1 : F.Adj x a := (mem_filter.1 ha).2
        obtain ⟨f2, f, I, hb⟩ := hg a f1
        rw [mem_coe, mem_union]
        by_cases hb' : a = g a ∨ s(a, g a) ∈ L ∨ F.Adj a (g a)
        · exact Or.inl (mem_filter.2 ⟨mem_univ _, ⟨f1, f2, h⟩, hb'⟩)
        · simp only [not_or] at hb'
          have hgd : (a, g a) ∈ Gd L ∅ x y := by
            refine mem_filter.2 ⟨mem_univ _, ?_⟩
            simp only [union_empty]
            refine ⟨hb'.1, f1.ne, ?_, ?_, f2.ne, hb'.2.1, fun h => hav _ h f1, fun h => hav _ h f2⟩
            · intro e; rw [← e] at f2; exact h f2.symm
            · intro e; rw [← e] at f1; exact h f1
          have hc : F.Adj x a ∧ F.Adj y (g a) ∧ ¬F.Adj x y ∧ ¬F.Adj a (g a) := ⟨f1, f2, h, hb'.2.2⟩
          exact Or.inr (mem_filter.2 ⟨hgd, hc, (P2_iff hxy hgd hc I).2 hb⟩)
    rw [← key] at low
    have low' : (2 : ℝ) * A ≤ 2 * c + ∑ F ∈ X L ∅, ((badP L x y F).card : ℝ) + c * N := by
      have := low.trans (Nat.add_le_add_left up _)
      rw [hA, hc]; exact_mod_cast this
    have hb := sum_badP hl hN hxy
    have hu := edge_upper' (S := ∅) hl hN hxy (by simp) (by simp)
    rw [insert_empty_eq] at hu
    change c ≤ 9 / 4 / N * A at hu
    change _ ≤ (6 * l + 17) / N * A at hb
    have h1 : (2 - (6 * l + 17) / N - 5 / N) * A ≤ c * N := by
      have : (5 : ℝ) / N * A = 2 * (9 / 4 / N * A) + 1 / 2 / N * A := by ring
      have h3 : 0 ≤ 1 / 2 / (N : ℝ) * A := by positivity
      nlinarith
    have h2 : (2 / (N : ℝ) - 48 * (l + 1) / (N : ℝ) ^ 2) * A * N ≤ (2 - (6 * l + 17) / N - 5 / N) * A := by
      have e : (2 / (N : ℝ) - 48 * (l + 1) / (N : ℝ) ^ 2) * A * N = (2 - 48 * (l + 1) / N) * A := by
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hA0
      have : (6 * (l : ℝ) + 17) / N + 5 / N ≤ 48 * (l + 1) / N := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hN0.le
      linarith
    exact le_of_mul_le_mul_right (h2.trans h1) hN0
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
    Real.exp (E.card * (-(2 / (N : ℝ)) - 61 * (l + 1) / (N : ℝ) ^ 2)) * (hams N).card ≤ (X E ∅).card ∧
      ((X E ∅).card : ℝ) ≤ Real.exp (E.card * (-(2 / (N : ℝ)) + 61 * (l + 1) / (N : ℝ) ^ 2)) * (hams N).card := by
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
  suffices main : ∀ F ⊆ E, Real.exp (F.card * (-(2 / (N : ℝ)) - δ)) * (hams N).card ≤ (X F ∅).card ∧
      ((X F ∅).card : ℝ) ≤ Real.exp (F.card * (-(2 / (N : ℝ)) + δ)) * (hams N).card from main E Subset.rfl
  intro F
  induction F using Finset.induction with
  | empty =>
    intro _
    have : X (∅ : Finset (Sym2 (Fin N))) ∅ = hams N := by ext; simp [mem_X]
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
      have hA' : (0 : ℝ) ≤ (hams N).card := Nat.cast_nonneg _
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

/-- The number of Hamilton cycles of the complement of a `2i`-regular graph is `m₂ exp (-2i ± er)`, for `i ≤ K`. -/
theorem reg_avoid {i K : ℕ} (hi : i ≤ K) (hN : 100 * (2 * K + 1) ≤ N) {H : SimpleGraph (Fin N)}
    (hH : H ∈ regs N (2 * i)) :
    Real.exp (-(2 * (i : ℝ)) - er N K) * (hams N).card ≤ (Z Hᶜ : ℝ) ∧
      (Z Hᶜ : ℝ) ≤ Real.exp (-(2 * (i : ℝ)) + er N K) * (hams N).card := by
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
  have hA' : (0 : ℝ) ≤ (hams N).card := Nat.cast_nonneg _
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

/-- Sequential counting of the tuples of disjoint Hamilton cycles. -/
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
    ((hams N).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) - k * er N K) ≤ (facts N k).card ∧
      ((facts N k).card : ℝ) ≤ ((hams N).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) + k * er N K) := by
  intro k
  induction k with
  | zero => intro _; simp [facts_zero]
  | succ k ih =>
    intro hk
    have hk' : k ≤ K := by omega
    obtain ⟨il, iu⟩ := ih hk'
    have hA : (0 : ℝ) ≤ (hams N).card := Nat.cast_nonneg _
    have hs : ∀ σ ∈ facts N k, _ := fun σ hσ => reg_avoid hk' hN (union_mem_regs (mem_facts.1 hσ).two)
    have h1 : ((facts N k).card : ℝ) * (Real.exp (-(2 * (k : ℝ)) - er N K) * (hams N).card)
        ≤ ((facts N (k + 1)).card : ℝ) := by
      rw [card_facts_succ, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun σ hσ => (hs σ hσ).1
    have h2 : ((facts N (k + 1)).card : ℝ) ≤
        ((facts N k).card : ℝ) * (Real.exp (-(2 * (k : ℝ)) + er N K) * (hams N).card) := by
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
    Real.exp (-(2 * (i : ℝ)) - er (2 * n + 1) K) * (hams (2 * n + 1)).card ≤ zbar (2 * n + 1) (n - i) ∧
      zbar (2 * n + 1) (n - i) ≤ Real.exp (-(2 * (i : ℝ)) + er (2 * n + 1) K) * (hams (2 * n + 1)).card := by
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
    ((hams (2 * n + 1)).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) - k * er (2 * n + 1) K) ≤
        ((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k ∧
      ((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k ≤
        ((hams (2 * n + 1)).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) + k * er (2 * n + 1) K) := by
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
  have e1 : ((hams (2 * n + 1)).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) - k * er (2 * n + 1) K)
      = ∏ i ∈ range k, (Real.exp (-(2 * (i : ℝ)) - er (2 * n + 1) K) * (hams (2 * n + 1)).card) := by
    rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum, sum_sub_distrib,
      sum_neg_distrib, sum_two, sum_const, card_range, nsmul_eq_mul, mul_comm]
  have e2 : ((hams (2 * n + 1)).card : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1)) + k * er (2 * n + 1) K)
      = ∏ i ∈ range k, (Real.exp (-(2 * (i : ℝ)) + er (2 * n + 1) K) * (hams (2 * n + 1)).card) := by
    rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum, sum_add_distrib,
      sum_neg_distrib, sum_two, sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hb : ∀ i ∈ range k, _ := fun i hi =>
    zbar_bounds hN (i := i) (by rw [mem_range] at hi; omega)
  have hA : (0 : ℝ) ≤ (hams (2 * n + 1)).card := Nat.cast_nonneg _
  rw [h, e1, e2]
  exact ⟨prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le hA) fun i hi => (hb i hi).1,
    prod_le_prod₀ (fun i hi => (mul_nonneg (Real.exp_pos _).le hA).trans (hb i hi).1) fun i hi => (hb i hi).2⟩

end

end HamiltonDecompositions.SmallDeg

namespace HamiltonDecompositions

open Finset Filter SmallDeg
open OneFactorizations (regs)
open TwoFactorizations (mul_bsize_le)

/-- **(3.3)**, with the absolute constant `1098`. -/
theorem smallDegrees : SmallDegrees := by
  refine ⟨2 * 549, ?_⟩
  filter_upwards [mul_bsize_le 500, eventually_ge_atTop 1000] with n hb hn k hk1 hk2
  have hN : 100 * (2 * k + 1) ≤ 2 * n + 1 := by omega
  have hA : (0 : ℝ) < (hams (2 * n + 1)).card := card_twoFactors_pos (by omega)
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
  set A : ℝ := ((hams (2 * n + 1)).card : ℝ) with hAdef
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

end HamiltonDecompositions
