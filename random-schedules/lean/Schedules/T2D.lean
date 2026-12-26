module

public import Schedules.T2C

/-!
# Theorem 2: high moments and the moment generating function
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N a : ℕ} {h : List (Perm (Fin N))}

/-- A motif: a colour and an ordered edge. -/
abbrev Mot (N : ℕ) := ℕ × Fin N × Fin N

/-- The motifs of the history `h`. -/
def motifs (h : List (Perm (Fin N))) : Finset (Mot N) :=
  (range h.length ×ˢ univ).filter fun m => (hostGraph h).Adj m.2.1 m.2.2

/-- The first edge of a motif. -/
def e1 (m : Mot N) : Fin N × Fin N := nrm m.2.1 m.2.2

/-- Its image by the colour. -/
def e2 (h : List (Perm (Fin N))) (m : Mot N) : Fin N × Fin N := nrm (rnd h m.1 m.2.1) (rnd h m.1 m.2.2)

def Sm (h : List (Perm (Fin N))) (m : Mot N) : Finset (Fin N × Fin N) := {e1 m, e2 h m}

theorem mem_motifs {m : Mot N} : m ∈ motifs h ↔ m.1 < h.length ∧ (hostGraph h).Adj m.2.1 m.2.2 := by
  unfold motifs
  simp

theorem YA_motifs (w : Short N a h) (σ : Perm (Fin N)) (hσ : σ ∈ pm (hostGraph h) univ) :
    YA (range a) h σ = ∑ m ∈ motifs h, (if ∀ e ∈ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0) := by
  obtain ⟨inv, -, adj⟩ := mem_pm.1 hσ
  have pt : ∀ m ∈ motifs h, (if ∀ e ∈ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0) =
      if σ m.2.1 = m.2.2 ∧ σ (rnd h m.1 m.2.1) = rnd h m.1 m.2.2 then 1 else 0 := by
    intro m _
    have c : (∀ e ∈ Sm h m, σ e.1 = e.2) ↔ (σ m.2.1 = m.2.2 ∧ σ (rnd h m.1 m.2.1) = rnd h m.1 m.2.2) := by
      unfold Sm e1 e2
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      rw [cnt_single (h := h) hσ, cnt_single (h := h) hσ]
    simp only [c]
  rw [sum_congr rfl pt, YA_eq w]
  unfold motifs
  rw [sum_filter, sum_product_right, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (σ x)]
  · unfold Dxy
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [if_pos (adj x (mem_univ _))]
    push_cast
    simp
  · intro y _ ne
    refine sum_eq_zero fun i _ => ?_
    have : ¬(σ x = y ∧ σ (rnd h i x) = rnd h i y) := fun q => ne q.1.symm
    simp [this]
  · simp

/-- One more motif costs at most a factor `N`. -/
theorem motif_step (w : Short N a h) (W : Finset (Fin N × Fin N)) (can : ∀ e ∈ W, e.1 < e.2)
    (Ws : 400 * W.card ^ 2 ≤ 16 * N) :
    ∑ m ∈ motifs h, (cntW (hostGraph h) (W ∪ Sm h m) : ℝ) ≤ N * cntW (hostGraph h) W := by
  classical
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast w.large
  have hN0 : (0 : ℝ) < N := by linarith
  have NN := w.large
  have host := isHost_of_sched w.sched
  set G := hostGraph h with hG
  set t := h.length with ht
  have tN : 1000 * t ≤ N := by have := w.len; have := w.small; omega
  have c2 : 100 * W.card ^ 2 ≤ 4 * N := by
    have e : 400 * W.card ^ 2 = 4 * (100 * W.card ^ 2) := by ring
    omega
  have c1 : 1000 * W.card ≤ N := by
    have q : (1000 * W.card) ^ 2 ≤ N ^ 2 := by
      have e : (1000 * W.card) ^ 2 = 10000 * (100 * W.card ^ 2) := by ring
      have b : 40000 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
      rw [e, sq N]
      omega
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 q
  rcases Nat.eq_zero_or_pos (cntW G W) with z | pos
  · rw [z, Nat.cast_zero, mul_zero]
    refine le_of_eq (sum_eq_zero fun m _ => ?_)
    have := cntW_mono (G := G) (subset_union_left (s₁ := W) (s₂ := Sm h m))
    rw [z] at this
    exact_mod_cast Nat.le_zero.1 this
  obtain ⟨σ₀, h0⟩ := card_pos.1 pos
  obtain ⟨p0, s0⟩ := mem_filter.1 h0
  obtain ⟨inv0, -, -⟩ := mem_pm.1 p0
  set V : Finset (Fin N) := W.biUnion verts with hV
  have Vc : V.card ≤ 2 * W.card := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul W _ 2 fun e _ => ?_).trans (le_of_eq (by rw [smul_eq_mul, mul_comm]))
    exact card_le_two
  have nrm_mem : ∀ x y : Fin N, nrm x y ∈ W → σ₀ x = y := fun x y m =>
    (nrm_holds inv0 x y).1 (s0 _ m)
  have vin : ∀ x y : Fin N, nrm x y ∈ W → x ∈ V := by
    intro x y m
    refine mem_biUnion.2 ⟨_, m, ?_⟩
    unfold nrm verts
    split_ifs <;> simp
  have ner : ∀ m ∈ motifs h, e1 m ∉ ({e2 h m} : Finset _) ∧ (e1 m).1 < (e1 m).2 ∧ (e2 h m).1 < (e2 h m).2 := by
    intro m hm
    obtain ⟨il, ad⟩ := mem_motifs.1 hm
    have u := used_of_sched w.sched (ht ▸ il)
    have ne2 : rnd h m.1 m.2.1 ≠ rnd h m.1 m.2.2 := fun e => ad.ne ((rnd h m.1).injective e)
    refine ⟨?_, nrm_lt ad.ne, nrm_lt ne2⟩
    rw [mem_singleton]
    intro e
    rcases nrm_eq e with ⟨p, -⟩ | ⟨-, p⟩
    · exact u.ne _ p.symm
    · have := (mem_fN_host w.sched (x := m.2.1) (w := m.2.2)).2 ⟨_, rnd_mem (ht ▸ il), p.symm⟩
      exact (mem_fN.1 this).2 ad
  -- the weight of a motif
  set wt : Mot N → ℝ := fun m =>
    (if e1 m ∈ W ∧ e2 h m ∈ W then 1 else 0) + (if m.2.1 ∈ V ∧ e1 m ∈ W then 5 / (N : ℝ) else 0)
      + (if e2 h m ∈ W then 5 / (N : ℝ) else 0) + 25 / (N : ℝ) ^ 2 with hwt
  have each : ∀ m ∈ motifs h, (cntW G (W ∪ Sm h m) : ℝ) ≤ wt m * cntW G W := by
    intro m hm
    obtain ⟨d12, l1, l2⟩ := ner m hm
    have C0 : (0 : ℝ) ≤ cntW G W := Nat.cast_nonneg _
    have wt0 : 0 ≤ wt m := by
      rw [hwt]; dsimp only
      split_ifs <;> positivity
    rcases Nat.eq_zero_or_pos (cntW G (W ∪ Sm h m)) with z | pm'
    · rw [z, Nat.cast_zero]; exact mul_nonneg wt0 C0
    have canS : ∀ e ∈ W ∪ Sm h m, e.1 < e.2 := by
      intro e he
      rcases mem_union.1 he with he | he
      · exact can e he
      rw [Sm, mem_insert, mem_singleton] at he
      rcases he with he | he <;> rw [he]
      exacts [l1, l2]
    have size : 10 * (W ∪ Sm h m).card ≤ N := by
      have := (card_union_le W (Sm h m)).trans (add_le_add le_rfl (card_le_two (a := e1 m) (b := e2 h m)))
      omega
    have r := cntW_union_le host (by omega) tN W (Sm h m) canS size
    refine r.trans (mul_le_mul_of_nonneg_right ?_ C0)
    have compat : m.2.1 ∈ V → e1 m ∈ W := by
      intro xv
      obtain ⟨σ, hσ⟩ := card_pos.1 pm'
      obtain ⟨p, s⟩ := mem_filter.1 hσ
      obtain ⟨inv, -, -⟩ := mem_pm.1 p
      obtain ⟨f, fW, xf⟩ := mem_biUnion.1 xv
      have hf : σ f.1 = f.2 := s f (mem_union_left _ fW)
      have he : σ m.2.1 = m.2.2 :=
        (nrm_holds inv _ _).1 (s (e1 m) (mem_union_right _ (by simp [Sm])))
      rw [verts, mem_insert, mem_singleton] at xf
      have : e1 m = f := by
        have lf := can f fW
        unfold e1 nrm
        rcases xf with xf | xf
        · have y : m.2.2 = f.2 := by rw [← he, xf, hf]
          rw [xf, y, if_pos lf]
        · have y : m.2.2 = f.1 := by rw [← he, xf, ← hf, inv]
          rw [xf, y, if_neg (not_lt.2 lf.le)]
      rw [this]; exact fW
    have z5 : (0 : ℝ) ≤ 5 / N := by positivity
    have z25 : (0 : ℝ) ≤ 25 / (N : ℝ) ^ 2 := by positivity
    have sq5 : (5 / (N : ℝ)) ^ 2 = 25 / (N : ℝ) ^ 2 := by rw [div_pow]; norm_num
    by_cases q1 : e1 m ∈ W <;> by_cases q2 : e2 h m ∈ W
    · have s : Sm h m \ W = ∅ := by
        rw [sdiff_eq_empty_iff_subset, Sm]
        exact insert_subset q1 (singleton_subset_iff.2 q2)
      rw [s, card_empty, pow_zero, hwt]
      dsimp only
      rw [if_pos (show e1 m ∈ W ∧ e2 h m ∈ W from ⟨q1, q2⟩), if_pos q2]
      split_ifs <;> linarith
    · have s : Sm h m \ W = {e2 h m} := by
        rw [Sm, insert_sdiff_of_mem _ q1, sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 q2)]
      have xv : m.2.1 ∈ V := vin _ _ q1
      rw [s, card_singleton, pow_one, hwt]
      dsimp only
      rw [if_neg (show ¬(e1 m ∈ W ∧ e2 h m ∈ W) from fun c => q2 c.2),
        if_pos (show m.2.1 ∈ V ∧ e1 m ∈ W from ⟨xv, q1⟩), if_neg q2]
      linarith
    · have s : Sm h m \ W = {e1 m} := by
        rw [Sm, insert_sdiff_of_notMem _ q1, sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 q2)]
        rfl
      rw [s, card_singleton, pow_one, hwt]
      dsimp only
      rw [if_neg (show ¬(e1 m ∈ W ∧ e2 h m ∈ W) from fun c => q1 c.1),
        if_neg (show ¬(m.2.1 ∈ V ∧ e1 m ∈ W) from fun c => q1 c.2), if_pos q2]
      linarith
    · have s : Sm h m \ W = {e1 m, e2 h m} := by
        rw [Sm, sdiff_eq_self_of_disjoint]
        rw [disjoint_insert_left, disjoint_singleton_left]
        exact ⟨q1, q2⟩
      rw [s, card_pair (fun e => d12 (mem_singleton.2 e)), sq5, hwt]
      dsimp only
      rw [if_neg (show ¬(e1 m ∈ W ∧ e2 h m ∈ W) from fun c => q1 c.1),
        if_neg (show ¬(m.2.1 ∈ V ∧ e1 m ∈ W) from fun c => q1 c.2), if_neg q2]
      linarith
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- counting
  set O : Finset (Fin N × Fin N) := W ∪ W.image Prod.swap with hO
  have Oc : O.card ≤ 2 * W.card := by
    refine (card_union_le _ _).trans ?_
    have := card_image_le (s := W) (f := Prod.swap)
    omega
  have memO : ∀ x y : Fin N, nrm x y ∈ W → (x, y) ∈ O := by
    intro x y m
    unfold nrm at m
    split_ifs at m
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_image.2 ⟨(y, x), m, rfl⟩)
  have rinj : ∀ x : Fin N, ∀ i < t, ∀ k < t, rnd h i x = rnd h k x → i = k := by
    intro x i il k kl q
    by_contra ne
    exact rnd_ne w.sched (ht ▸ il) (ht ▸ kl) ne x q
  have both : ((motifs h).filter fun m => e1 m ∈ W ∧ e2 h m ∈ W).card ≤ 4 * W.card ^ 2 := by
    have : ((motifs h).filter fun m => e1 m ∈ W ∧ e2 h m ∈ W).card ≤ (O ×ˢ O).card := by
      refine card_le_card_of_injOn (fun m => ((m.2.1, m.2.2), (rnd h m.1 m.2.1, rnd h m.1 m.2.2)))
        (fun m hm => ?_) (fun m hm m' hm' q => ?_)
      · obtain ⟨-, q1, q2⟩ := mem_filter.1 (mem_coe.1 hm)
        exact mem_coe.2 (mem_product.2 ⟨memO _ _ q1, memO _ _ q2⟩)
      · have il := (mem_motifs.1 (mem_filter.1 (mem_coe.1 hm)).1).1
        have kl := (mem_motifs.1 (mem_filter.1 (mem_coe.1 hm')).1).1
        obtain ⟨i, x, y⟩ := m
        obtain ⟨k, x', y'⟩ := m'
        simp only [Prod.mk.injEq] at q
        obtain ⟨⟨q1, q2⟩, q3, -⟩ := q
        subst q1 q2
        rw [rinj x i il k kl q3]
    refine this.trans ?_
    rw [card_product, show 4 * W.card ^ 2 = (2 * W.card) * (2 * W.card) by ring]
    exact Nat.mul_le_mul Oc Oc
  have cov : ((motifs h).filter fun m => m.2.1 ∈ V ∧ e1 m ∈ W).card ≤ 2 * W.card * t := by
    have : ((motifs h).filter fun m => m.2.1 ∈ V ∧ e1 m ∈ W).card ≤ (O ×ˢ range t).card := by
      refine card_le_card_of_injOn (fun m => ((m.2.1, m.2.2), m.1)) (fun m hm => ?_) (fun m _ m' _ q => ?_)
      · obtain ⟨mm', -, q1⟩ := mem_filter.1 (mem_coe.1 hm)
        exact mem_coe.2 (mem_product.2 ⟨memO _ _ q1, mem_range.2 (ht ▸ (mem_motifs.1 mm').1)⟩)
      · obtain ⟨i, x, y⟩ := m
        obtain ⟨k, x', y'⟩ := m'
        simp only [Prod.mk.injEq] at q
        obtain ⟨⟨q1, q2⟩, q3⟩ := q
        subst q1 q2 q3
        rfl
    refine this.trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ Oc
  have sec : ((motifs h).filter fun m => e2 h m ∈ W).card ≤ 2 * W.card * t := by
    have : ((motifs h).filter fun m => e2 h m ∈ W).card ≤ (O ×ˢ range t).card := by
      refine card_le_card_of_injOn (fun m => ((rnd h m.1 m.2.1, rnd h m.1 m.2.2), m.1))
        (fun m hm => ?_) (fun m _ m' _ q => ?_)
      · obtain ⟨mm', q2⟩ := mem_filter.1 (mem_coe.1 hm)
        exact mem_coe.2 (mem_product.2 ⟨memO _ _ q2, mem_range.2 (ht ▸ (mem_motifs.1 mm').1)⟩)
      · obtain ⟨i, x, y⟩ := m
        obtain ⟨k, x', y'⟩ := m'
        simp only [Prod.mk.injEq] at q
        obtain ⟨⟨q1, q2⟩, q3⟩ := q
        subst q3
        rw [(rnd h i).injective q1, (rnd h i).injective q2]
    refine this.trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ Oc
  have all : (motifs h).card ≤ t * (N * N) := by
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    rw [card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_fin]
  have bsum : ∀ (P : Mot N → Prop) [DecidablePred P] (c : ℝ),
      ∑ m ∈ motifs h, (if P m then c else 0) = c * ((motifs h).filter P).card := by
    intro P _ c
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hwt]
  simp only [sum_add_distrib, bsum, sum_const, nsmul_eq_mul, one_mul]
  have tr : (1000 : ℝ) * t ≤ N := by exact_mod_cast tN
  have wr : (1000 : ℝ) * W.card ≤ N := by exact_mod_cast c1
  have w2 : (100 : ℝ) * (W.card : ℝ) ^ 2 ≤ 4 * N := by exact_mod_cast c2
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have w0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have b1 : (((motifs h).filter fun m => e1 m ∈ W ∧ e2 h m ∈ W).card : ℝ) ≤ 4 * (W.card : ℝ) ^ 2 := by
    exact_mod_cast both
  have b2 : (((motifs h).filter fun m => m.2.1 ∈ V ∧ e1 m ∈ W).card : ℝ) ≤ 2 * W.card * t := by
    exact_mod_cast cov
  have b3 : (((motifs h).filter fun m => e2 h m ∈ W).card : ℝ) ≤ 2 * W.card * t := by exact_mod_cast sec
  have b4 : ((motifs h).card : ℝ) ≤ t * (N * N) := by exact_mod_cast all
  have mid : 5 / (N : ℝ) * (2 * W.card * t) ≤ W.card / 50 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_left tr w0
    nlinarith
  have last : ((motifs h).card : ℝ) * (25 / (N : ℝ) ^ 2) ≤ N / 40 := by
    refine (mul_le_mul_of_nonneg_right b4 (by positivity)).trans ?_
    have e : (t : ℝ) * (N * N) * (25 / (N : ℝ) ^ 2) = 25 * t := by field_simp
    rw [e]; linarith
  have z5 : (0 : ℝ) ≤ 5 / N := by positivity
  have m2 := (mul_le_mul_of_nonneg_left b2 z5).trans mid
  have m3 := (mul_le_mul_of_nonneg_left b3 z5).trans mid
  linarith

/-- The number of moments used. -/
def kk (N : ℕ) : ℕ := Nat.sqrt N / 10

theorem moment_le (w : Short N a h) : ex (hostGraph h) (fun σ => YA (range a) h σ ^ kk N) ≤ (N : ℝ) ^ kk N := by
  classical
  set G := hostGraph h with hG
  have cp : (0 : ℝ) < (pm G univ).card := by exact_mod_cast w.ne.card_pos
  have sq10 : 100 * kk N ^ 2 ≤ N := by
    have a1 : 10 * kk N ≤ Nat.sqrt N := by unfold kk; omega
    have a2 := Nat.pow_le_pow_left a1 2
    have a3 := Nat.sqrt_le' N
    have e : (10 * kk N) ^ 2 = 100 * kk N ^ 2 := by ring
    omega
  have key : ∀ (k : ℕ) (W : Finset (Fin N × Fin N)), (∀ e ∈ W, e.1 < e.2) → W.card + 2 * k ≤ 2 * kk N →
      ∑ σ ∈ pm G univ, (if ∀ e ∈ W, σ e.1 = e.2 then (1 : ℝ) else 0) *
        (∑ m ∈ motifs h, (if ∀ e ∈ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0)) ^ k ≤ (N : ℝ) ^ k * cntW G W := by
    intro k
    induction k with
    | zero =>
      intro W _ _
      simp only [pow_zero, mul_one, one_mul]
      rw [sum_boole]
      exact le_of_eq rfl
    | succ k ih =>
      intro W can size
      have e : ∀ σ : Perm (Fin N), (if ∀ e ∈ W, σ e.1 = e.2 then (1 : ℝ) else 0) *
          (∑ m ∈ motifs h, (if ∀ e ∈ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0)) ^ (k + 1) =
          ∑ m ∈ motifs h, (if ∀ e ∈ W ∪ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0) *
            (∑ m ∈ motifs h, (if ∀ e ∈ Sm h m, σ e.1 = e.2 then (1 : ℝ) else 0)) ^ k := by
        intro σ
        rw [pow_succ', ← mul_assoc, mul_sum, sum_mul]
        refine sum_congr rfl fun m _ => ?_
        have c : (∀ e ∈ W ∪ Sm h m, σ e.1 = e.2) ↔ (∀ e ∈ W, σ e.1 = e.2) ∧ (∀ e ∈ Sm h m, σ e.1 = e.2) := by
          simp only [mem_union, or_imp, forall_and]
        simp only [c, ite_and]
        split_ifs <;> ring
      rw [sum_congr rfl fun σ _ => e σ, sum_comm]
      have canS : ∀ m ∈ motifs h, ∀ e ∈ W ∪ Sm h m, e.1 < e.2 := by
        intro m hm e he
        rcases mem_union.1 he with he | he
        · exact can e he
        obtain ⟨il, ad⟩ := mem_motifs.1 hm
        rw [Sm, mem_insert, mem_singleton] at he
        rcases he with he | he <;> rw [he]
        · exact nrm_lt ad.ne
        · exact nrm_lt fun q => ad.ne ((rnd h m.1).injective q)
      have sz : ∀ m : Mot N, (W ∪ Sm h m).card + 2 * k ≤ 2 * kk N := by
        intro m
        have := (card_union_le W (Sm h m)).trans (add_le_add le_rfl (card_le_two (a := e1 m) (b := e2 h m)))
        omega
      refine (sum_le_sum fun m hm => ih (W ∪ Sm h m) (canS m hm) (sz m)).trans ?_
      rw [← mul_sum, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left (motif_step w W can ?_) (pow_nonneg (Nat.cast_nonneg _) _)
      have a1 : W.card ≤ 2 * kk N := by omega
      have a2 := Nat.pow_le_pow_left a1 2
      have e2' : (2 * kk N) ^ 2 = 4 * kk N ^ 2 := by ring
      omega
  have r := key (kk N) ∅ (by simp) (by simp)
  have c : cntW G ∅ = (pm G univ).card := by
    unfold cntW
    rw [filter_true_of_mem fun _ _ => by simp]
  rw [c] at r
  unfold ex
  rw [div_le_iff₀ cp]
  refine le_of_eq_of_le (sum_congr rfl fun σ hσ => ?_) r
  beta_reduce
  rw [if_pos (by simp), one_mul, YA_motifs w σ hσ]

end Schedules
