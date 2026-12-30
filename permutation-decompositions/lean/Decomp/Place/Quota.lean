module

public import Decomp.Place.MaskData

@[expose] public section

/-!
# The expected numbers of copies and of vertices in each cell are exactly the quotas
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask

noncomputable section

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Nonempty B]
  {a β D F C₁ c₀ c₁ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {pt : V → σ} {i₀ j₀ : σ} {I J : Finset V}
  {Arc : B → B → Prop} {sB : B → σ} {ν : (B → V) → ℝ} {R : Plan σ B}

/-- The indicator that a candidate of type `t` is kept. -/
def kt (h : SG R ν pt a c₀ n d) (t : R.Ty) (e : Cnd R ν) (ω : ((sys R ν pt).space h).Outcome) : ℝ := if e.1 = t then Sys.kp ω e else 0

lemma kt01 {h : SG R ν pt a c₀ n d} (t : R.Ty) (e : Cnd R ν) (ω : ((sys R ν pt).space h).Outcome) : 0 ≤ kt h t e ω ∧ kt h t e ω ≤ 1 := by
  unfold kt
  split_ifs
  · rcases Sys.kp01 ω e with c | c <;> rw [c] <;> norm_num
  · norm_num

lemma sum_kt {h : SG R ν pt a c₀ n d} (t : R.Ty) (ω : ((sys R ν pt).space h).Outcome) :
    ∑ e, kt h t e ω = #(univ.filter fun e : Cnd R ν => Sys.Kept ω e ∧ e.1 = t) := by
  rw [card_filter]; push_cast
  refine sum_congr rfl fun e _ => ?_
  unfold kt Sys.kp
  by_cases c : e.1 = t <;> by_cases c' : Sys.Kept ω e <;> simp [c, c']

/-- The expected number of copies of a type. -/
theorem expect_types (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (h : SG R ν pt a c₀ n d) (t : R.Ty) :
    ((sys R ν pt).space h).expect (fun ω => ∑ e, kt h t e ω) = R.qT t := by
  classical
  rw [Prob.expect_sum]
  have e1 : ∀ e : Cnd R ν, ((sys R ν pt).space h).expect (kt h t e) = if e.1 = t then ν e.2.1 * R.qT e.1 else 0 := by
    intro e
    by_cases c : e.1 = t
    · have : kt h t e = fun ω => Sys.kp ω e := funext fun ω => if_pos c
      rw [this, Sys.expect_kp h e, if_pos c]
      change (R.qT e.1 : ℝ) * ν e.2.1 = _; ring
    · have : kt h t e = fun _ => 0 := funext fun ω => if_neg c
      rw [this, FinProd.expect_const, if_neg c]
  rw [sum_congr rfl fun e _ => e1 e, Fintype.sum_prod_type]
  rw [sum_eq_single t (fun t' _ ht' => sum_eq_zero fun φ _ => if_neg ht') (by simp)]
  simp only [if_true]
  rw [sum_emb ν fun _ => (R.qT t : ℝ), ← sum_mul, L.sum_one, one_mul]

lemma sum_mark {h : SG R ν pt a c₀ n d} (c : R.Cell) (ω : ((sys R ν pt).space h).Outcome) (hside : ∀ v, R.side (Sys.lab ω v) = pt v) :
    ∑ v ∈ univ.filter (fun v => pt v = R.side c), Sys.mark {c} v ω = #(univ.filter fun v => Sys.lab ω v = c) := by
  rw [card_filter]; push_cast
  rw [sum_filter]
  refine sum_congr rfl fun v _ => ?_
  unfold Sys.mark
  simp only [mem_singleton]
  by_cases q : Sys.lab ω v = c
  · rw [if_pos (by rw [← hside v, q])]
  · simp [q]

/-- The expected number of vertices of a cell. -/
theorem expect_cells (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (L : CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν) (P : R.Good c₀ c₁ n M sB)
    (h : SG R ν pt a c₀ n d) (hs : ∀ s, 0 < R.freeSum s) (c : R.Cell) :
    ((sys R ν pt).space h).expect (fun ω => ∑ v ∈ univ.filter (fun v => pt v = R.side c), Sys.mark {c} v ω) = R.q c := by
  classical
  have M0 := H.M0
  rw [Prob.expect_sum]
  have e1 : ∀ v ∈ univ.filter (fun v => pt v = R.side c), ((sys R ν pt).space h).expect (Sys.mark {c} v) =
      (R.q c : ℝ) / M + ∑ t, ∑ p, coef R sB M {c} (R.side c) t p * (M * prob ν (fun φ => φ p = v) - 1) := by
    intro v hv
    have pv := (mem_filter.1 hv).2
    have := mean_mark H L P h hs {c} v fun c' hc' => by rw [mem_singleton.1 hc', pv]
    rw [this, sum_singleton, pv]
  rw [sum_congr rfl e1, sum_add_distrib, sum_const, H.part, nsmul_eq_mul, mul_div_cancel₀ _ M0.ne']
  have e2 : ∑ v ∈ univ.filter (fun v => pt v = R.side c), ∑ t, ∑ p, coef R sB M {c} (R.side c) t p * (M * prob ν (fun φ => φ p = v) - 1) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun p _ => ?_
    rw [← mul_sum]
    by_cases q : coef R sB M {c} (R.side c) t p = 0
    · rw [q, zero_mul]
    have hp := coef_ne q
    have one : ∑ v ∈ univ.filter (fun v => pt v = R.side c), prob ν (fun φ => φ p = v) = 1 := by
      rw [← L.sum_one]
      unfold prob
      rw [sum_comm]
      refine sum_congr rfl fun φ _ => ?_
      by_cases z : ν φ = 0
      · rw [z]; exact sum_eq_zero fun v _ => by split_ifs <;> rfl
      · refine (sum_eq_single_of_mem (φ p) (mem_filter.2 ⟨mem_univ _, by rw [L.side φ z p, hp]⟩) fun v _ hv => ?_).trans (if_pos rfl)
        exact if_neg fun e : φ p = v => hv e.symm
    rw [sum_sub_distrib, ← mul_sum, one, sum_const, H.part, nsmul_eq_mul, mul_one, sub_self, mul_zero]
  rw [e2, add_zero]

/-- The labels as functions on the vertices have polynomial dependencies. -/
lemma polyReads_vertices (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (P : R.Good c₀ c₁ n M sB) (N : Num (Fintype.card B) a F c₀ c₁ n) (hF : 0 ≤ F)
    (hc₁ : 0 ≤ c₁) (h : SG R ν pt a c₀ n d) : PolyReads (readE (Fintype.card B) F c₁) n (Sys.rd h) := by
  have n1 : 1 ≤ n := by have := N.n4; omega
  obtain ⟨q1, q2, -⟩ := poly_le H P N hF hc₁
  refine ⟨fun z => ?_, fun i => ?_⟩
  · refine (Nat.cast_le.2 (Sys.rd_card h z)).trans (q1.trans (rpow_mono n1 ?_))
    unfold readE; linarith
  · refine (Nat.cast_le.2 ((Sys.rd_deg h i).trans (Nat.le_mul_of_pos_left _ two_pos))).trans (q2.trans (rpow_mono n1 ?_))
    unfold readE; linarith

/-- The number of candidates. -/
lemma cnd_card (H : Frame a β D F nn n G d M pt i₀ j₀ I J) (P : R.Good c₀ c₁ n M sB) (N : Num (Fintype.card B) a F c₀ c₁ n) (hF : 0 ≤ F)
    (hc₁ : 0 ≤ c₁) (h : SG R ν pt a c₀ n d) : (Fintype.card (Cnd R ν) : ℝ) ≤ Fintype.card V * (n : ℝ) ^ readE (Fintype.card B) F c₁ := by
  classical
  have n1 : 1 ≤ n := by have := N.n4; omega
  have sub : (univ : Finset (Cnd R ν)) ⊆ (univ : Finset V).biUnion (sys R ν pt).cand := fun e _ => by
    obtain ⟨v, hv⟩ := h.ne e
    exact mem_biUnion.2 ⟨v, mem_univ _, Sys.mem_cand.2 hv⟩
  have h1 := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun v _ => h.deg v)
  rw [card_univ, card_univ] at h1
  have h2 : (Fintype.card (Cnd R ν) : ℝ) ≤ Fintype.card V * dg R d := by exact_mod_cast h1
  refine h2.trans (mul_le_mul_of_nonneg_left ((dg_le H P N hF).trans (rpow_mono n1 ?_)) (Nat.cast_nonneg _))
  have := candE_nonneg (Fintype.card B) hF hc₁
  unfold readE; linarith

/-- The number of vertices is at most `2 M`. -/
lemma card_V (H : Frame a β D F nn n G d M pt i₀ j₀ I J) : (M : ℝ) ≤ Fintype.card V ∧ (Fintype.card V : ℝ) ≤ 2 * M := by
  have h1 : univ.filter (fun x => pt x = i₀) = I := by ext x; simp [H.mem_I]
  have h2 : univ.filter (fun x => pt x = j₀) = J := by ext x; simp [H.mem_J]
  have c1 := H.part i₀
  have c2 := H.part j₀
  rw [h1] at c1; rw [h2] at c2
  have sub : (univ : Finset V) ⊆ I ∪ J := fun x _ => mem_union.2 (H.cover x)
  have c3 := (card_le_card sub).trans (card_union_le _ _)
  have c4 := card_le_univ I
  rw [card_univ] at c3
  constructor
  · exact_mod_cast (by omega : M ≤ Fintype.card V)
  · exact_mod_cast (by omega : Fintype.card V ≤ 2 * M)

end

end Decomp.Place
