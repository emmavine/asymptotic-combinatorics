module

public import DenseHost.Blocks.SimpleCount

@[expose] public section

/-!
# The step `StepSimple`: a uniform perfect matching of the places has no double link with probability `e^(-Lam)`

`F(t) = ∑ t^T` over the matchings, `F(1)` counts all of them and `F(0)` the simple ones; the two switchings give
`F'(t) = (1 ± 4r)² · 4 Lam · t³ F(t)`.
-/

namespace DenseHost.Blocks

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {N k : ℕ} {κ : Type} {G : SimpleGraph (Fin N)} {lab : Pl N k → κ}

lemma sum_le_cover {α β : Type*} [DecidableEq α] (S : Finset α) (I : Finset β) (T : β → Finset α) (f : α → ℝ)
    (f0 : ∀ a, 0 ≤ f a) (h : ∀ a ∈ S, ∃ i ∈ I, a ∈ T i) : ∑ a ∈ S, f a ≤ ∑ i ∈ I, ∑ a ∈ T i, f a := by
  have h1 : ∑ i ∈ I, ∑ a ∈ T i, f a ≥ ∑ i ∈ I, ∑ a ∈ S, if a ∈ T i then f a else 0 := by
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.1 ha).2) fun a _ _ => f0 a
  refine le_trans ?_ h1
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨i, hi, hm⟩ := h a ha
  have := single_le_sum (f := fun i => if a ∈ T i then f a else 0)
    (fun j _ => by split; exacts [f0 a, le_rfl]) hi
  rwa [if_pos hm] at this

/-- The hypotheses on the labelling, with `r` the relative error. -/
structure Reg (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (p Δ β r : ℝ) : Prop where
  k1 : 1 ≤ k
  N0 : 0 < N
  p0 : 0 < p
  p1 : p ≤ 1
  r0 : 0 ≤ r
  r1 : r ≤ 1 / 10
  b0 : 0 ≤ β
  br : β ≤ r / 20
  D0 : 0 ≤ Δ
  Dr : Δ ≤ r * p ^ 2 * N / (8 * k)
  big : 160 * (k : ℝ) ^ 3 ≤ r * p ^ 4 * N
  bil : Bil G lab p Δ
  cells : ∀ a, (N : ℝ) / (2 * k) ≤ Ms lab a
  degs : ∀ a, |(dg' G lab a : ℝ) - p * Ms lab a| ≤ β * (p * Ms lab a)

namespace Reg

variable {p Δ β r : ℝ} (h : Reg G lab p Δ β r)

include h

lemma Mpos (x : Pl N k) : (0 : ℝ) < Ms lab x := by
  have : (0 : ℝ) < N := by exact_mod_cast h.N0
  have : (0 : ℝ) < k := by exact_mod_cast h.k1
  exact lt_of_lt_of_le (by positivity) (h.cells x)

lemma Mbig (x : Pl N k) : (N : ℝ) ≤ 2 * k * Ms lab x := by
  have : (0 : ℝ) < k := by exact_mod_cast h.k1
  have := h.cells x
  rw [div_le_iff₀ (by positivity)] at this
  linarith

lemma excl (x : Pl N k) : 80 * (k : ℝ) ^ 2 ≤ r * p ^ 4 * Ms lab x := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k1
  have h1 := h.big.trans (mul_le_mul_of_nonneg_left (h.Mbig x)
    (mul_nonneg h.r0 (pow_nonneg h.p0.le 4)))
  have h2 : (2 * (k : ℝ)) * (80 * (k : ℝ) ^ 2) ≤ (2 * (k : ℝ)) * (r * p ^ 4 * Ms lab x) := by
    calc (2 * (k : ℝ)) * (80 * (k : ℝ) ^ 2) = 160 * (k : ℝ) ^ 3 := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 (by positivity)

lemma Dsmall (x : Pl N k) : Δ ≤ r * p * (p * Ms lab x) / 4 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k1
  refine h.Dr.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left (h.Mbig x) (mul_nonneg h.r0 (sq_nonneg p))
  nlinarith

lemma path_bounds {ω : Perm (Pl N k)} (hω : Om G lab ω) {a b x : Pl N k} (ha : lab a = lab x)
    (hb : lab b = lab x) :
    (p ^ 3 * (Ms lab x : ℝ) ^ 2 * (1 - r) ≤ P3 G lab ω a b ∧
      P3 G lab ω a b ≤ p ^ 3 * (Ms lab x : ℝ) ^ 2 * (1 + r)) ∧
    (p ^ 4 * (Ms lab x : ℝ) ^ 3 * (1 - r) ≤ P4 G lab ω a b ∧
      P4 G lab ω a b ≤ p ^ 4 * (Ms lab x : ℝ) ^ 3 * (1 + r)) := by
  have hp := h.p0
  have hM := h.Mpos x
  set M : ℝ := (Ms lab x : ℝ) with hMdef
  have hdeg : ∀ z, lab z = lab x → (1 - β) * (p * M) ≤ dl G lab z ∧ dl G lab z ≤ (1 + β) * (p * M) := by
    intro z hz
    have e : Ms lab z = Ms lab x := by unfold Ms; rw [hz]
    have := abs_le.1 (h.degs z)
    rw [e, ← dl_eq, ← hMdef] at this
    constructor <;> linarith [this.1, this.2]
  have r0 := h.r0
  have r1 := h.r1
  have b0 := h.b0
  have br := h.br
  have b1 : β ≤ 1 / 200 := by linarith
  have D'0 : 0 ≤ (1 - β) * (p * M) := mul_nonneg (by linarith) (mul_nonneg hp.le hM.le)
  have h3 := P3_bounds h.bil hω.1 (fun a => ((hω.2 a).1).symm) ha hb hp.le h.D0 hdeg D'0
  have h4 := P4_bounds h.bil hω.1 (fun a => ((hω.2 a).1).symm) ha hb hp.le h.D0 hdeg D'0
  have hD := h.Dsmall x
  rw [← hMdef] at hD
  have ββ : β * β ≤ β * (1 / 200) := mul_le_mul_of_nonneg_left b1 b0
  have rβ : r * β ≤ r * (1 / 200) := mul_le_mul_of_nonneg_left b1 r0
  have rββ : r * (β * β) ≤ r * (1 / 200) := mul_le_mul_of_nonneg_left (ββ.trans (by linarith)) r0
  have βββ : β * β * β ≤ β * (1 / 200) := by
    have := mul_le_mul_of_nonneg_left (ββ.trans (show β * (1 / 200) ≤ 1 / 200 by linarith)) b0
    linarith
  have c3 : 0 ≤ p ^ 3 * M ^ 2 := by positivity
  have c4 : 0 ≤ p ^ 4 * M ^ 3 := by positivity
  have e3 : Δ * ((1 + β) * (p * M)) ≤ p ^ 3 * M ^ 2 * (r * (1 + β) / 4) := by
    refine (mul_le_mul_of_nonneg_right hD (mul_nonneg (by linarith) (mul_nonneg hp.le hM.le))).trans_eq ?_
    ring
  have e4 : Δ * ((1 + β) * (p * M)) ^ 2 ≤ p ^ 4 * M ^ 3 * (r * (1 + β) ^ 2 / 4) := by
    refine (mul_le_mul_of_nonneg_right hD (sq_nonneg _)).trans_eq ?_
    ring
  have l3 : p * ((1 - β) * (p * M)) ^ 2 = p ^ 3 * M ^ 2 * (1 - β) ^ 2 := by ring
  have u3 : p * ((1 + β) * (p * M)) ^ 2 = p ^ 3 * M ^ 2 * (1 + β) ^ 2 := by ring
  have l4 : p * ((1 - β) * (p * M)) ^ 3 = p ^ 4 * M ^ 3 * (1 - β) ^ 3 := by ring
  have u4 : p * ((1 + β) * (p * M)) ^ 3 = p ^ 4 * M ^ 3 * (1 + β) ^ 3 := by ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : 1 - r ≤ (1 - β) ^ 2 - r * (1 + β) / 4 := by nlinarith
    have := mul_le_mul_of_nonneg_left this c3
    linarith [h3.1]
  · have : (1 + β) ^ 2 + r * (1 + β) / 4 ≤ 1 + r := by nlinarith
    have := mul_le_mul_of_nonneg_left this c3
    linarith [h3.2]
  · have : 1 - r ≤ (1 - β) ^ 3 - r * (1 + β) ^ 2 / 4 := by nlinarith
    have := mul_le_mul_of_nonneg_left this c4
    linarith [h4.1]
  · have : (1 + β) ^ 3 + r * (1 + β) ^ 2 / 4 ≤ 1 + r := by nlinarith
    have := mul_le_mul_of_nonneg_left this c4
    linarith [h4.2]

lemma up {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hR : R.card ≤ 2) (hx : x ∉ Rp R) (hy : y ∉ Rp R) (hxy : LK G lab x y)
    (hd : d = 0 ∨ d = 4 ∧ ∃ r ∈ R, Dbl G lab x y r.1 r.2) :
    Zw G lab (insert (x, y) R) t d ≤ (1 + r) / ((1 - 2 * r) * (p * Ms lab x)) * Zw G lab R t 0 := by
  have hp := h.p0
  have hM := h.Mpos x
  have r1 := h.r1
  have r0 := h.r0
  set M : ℝ := (Ms lab x : ℝ) with hMdef
  have hL : ∀ ω ∈ OmR G lab (insert (x, y) R), p ^ 4 * M ^ 3 * (1 - 2 * r) ≤
      ((univ.filter fun e => Fw G lab R x y ω e).card : ℝ) := by
    intro ω hω
    have hω' : ω ∈ OmR G lab R := by
      rw [mem_OmR] at hω ⊢
      exact ⟨hω.1, fun r hr => hω.2 r (mem_insert_of_mem hr)⟩
    have hx' : ω x = y := (mem_OmR.1 hω).2 _ (mem_insert_self _ _)
    refine le_trans ?_ (fw_lower hω' hR h.k1 hx')
    have h1 := (h.path_bounds (mem_OmR.1 hω').1 (rfl : lab x = lab x) hxy.1.symm).2.1
    have h2 := mul_le_mul_of_nonneg_right (h.excl x) (sq_nonneg M)
    rw [← hMdef] at h1 h2 ⊢
    have e : r * p ^ 4 * M * M ^ 2 = p ^ 4 * M ^ 3 * r := by ring
    linarith
  have hU : ∀ ω ∈ OmR G lab R, ((univ.filter fun e => Bw' G lab x y ω e).card : ℝ) ≤
      p ^ 3 * M ^ 2 * (1 + r) := by
    intro ω hω
    have hO := (mem_OmR.1 hω).1
    refine (bw'_le hO).trans ?_
    exact (h.path_bounds hO (x := x) (hO.2 x).1.symm (((hO.2 y).1.symm).trans hxy.1.symm)).1.2
  have key := upper_count (d := d) ht ht1 (mul_nonneg (by positivity) (by linarith)) hx hy hd hL hU
  have c : 0 < p ^ 4 * M ^ 3 * (1 - 2 * r) := mul_pos (by positivity) (by linarith)
  refine le_of_mul_le_mul_left (key.trans_eq ?_) c
  have s0 : (1 - 2 * r) ≠ 0 := by linarith
  have e : p ^ 4 * M ^ 3 * (1 - 2 * r) * ((1 + r) / ((1 - 2 * r) * (p * M))) = p ^ 3 * M ^ 2 * (1 + r) := by
    have := hM.ne'
    have := hp.ne'
    field_simp
  rw [← mul_assoc, e]

lemma lo {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hR : R.card ≤ 1) (hx : x ∉ Rp R) (hy : y ∉ Rp R) (hxy : LK G lab x y)
    (hd : d = 0 ∧ R = ∅ ∨ d = 4 ∧ ∃ b b', R = {(b, b')} ∧ Dbl G lab x y b b') :
    (1 - 2 * r) / ((1 + r) * (p * Ms lab x)) *
        (∑ ω ∈ (OmR G lab R).filter (fun ω => Base R x y ω), t ^ (Tn4 G lab ω)) ≤
      Zw G lab (insert (x, y) R) t d := by
  have hp := h.p0
  have hM := h.Mpos x
  have r1 := h.r1
  have r0 := h.r0
  set M : ℝ := (Ms lab x : ℝ) with hMdef
  set Good := (OmR G lab R).filter (fun ω => Base R x y ω) with hGood
  have hL : ∀ ω ∈ Good, p ^ 3 * M ^ 2 * (1 - 2 * r) ≤
      ((univ.filter fun e => Bw G lab R x y ω e).card : ℝ) := by
    intro ω hω
    obtain ⟨hω', hb⟩ := mem_filter.1 hω
    have hO := (mem_OmR.1 hω').1
    refine le_trans ?_ (bw_lower hω' (hR.trans (by norm_num)) h.k1 hx hy hxy hb)
    have h1 := (h.path_bounds hO (x := x) (a := ω x) (b := ω y) (hO.2 x).1.symm
      (((hO.2 y).1.symm).trans hxy.1.symm)).1.1
    have h2 : 80 * (k : ℝ) ^ 2 * M ≤ p ^ 3 * M ^ 2 * r := by
      have h3 := mul_le_mul_of_nonneg_right (h.excl x) hM.le
      rw [← hMdef] at h3
      refine h3.trans ?_
      have : p ^ 4 ≤ p ^ 3 := pow_le_pow_of_le_one hp.le h.p1 (by norm_num)
      have := mul_le_mul_of_nonneg_right this (mul_nonneg r0 (sq_nonneg M))
      nlinarith
    rw [← hMdef] at h1 ⊢
    linarith
  have hU : ∀ ω ∈ OmR G lab (insert (x, y) R), ((univ.filter fun e => Fw' G lab x y ω e).card : ℝ) ≤
      p ^ 4 * M ^ 3 * (1 + r) := by
    intro ω hω
    have hO := (mem_OmR.1 hω).1
    refine fw'_le.trans ?_
    exact (h.path_bounds hO (x := x) rfl hxy.1.symm).2.2
  have key := lower_count (d := d) ht ht1 (mul_nonneg (by positivity) (by linarith)) hx hy hd Good
    (filter_subset _ _) hL hU
  have c : 0 < p ^ 4 * M ^ 3 * (1 + r) := mul_pos (by positivity) (by linarith)
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) key) c
  have s0 : (1 + r) ≠ 0 := by linarith
  have e : p ^ 4 * M ^ 3 * (1 + r) * ((1 - 2 * r) / ((1 + r) * (p * M))) = p ^ 3 * M ^ 2 * (1 - 2 * r) := by
    have := hM.ne'
    have := hp.ne'
    field_simp
  rw [← mul_assoc, e]

set_option maxHeartbeats 1000000 in
/-- The matchings from which no reverse switching starts are few. -/
lemma bad_le {R : Finset (Pl N k × Pl N k)} {x y : Pl N k} {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hR : R.card ≤ 1) (hx : x ∉ Rp R) (hy : y ∉ Rp R) (hxy : LK G lab x y) :
    (1 - r) * Zw G lab R t 0 ≤ ∑ ω ∈ (OmR G lab R).filter (fun ω => Base R x y ω), t ^ (Tn4 G lab ω) := by
  have hp := h.p0
  have r1 := h.r1
  have r0 := h.r0
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k1
  have hN : (0 : ℝ) < N := by exact_mod_cast h.N0
  set Q : ℝ := 4 * k / (p * N) with hQ
  have Q0 : 0 ≤ Q := by positivity
  have upQ : ∀ (R' : Finset (Pl N k × Pl N k)) (a b : Pl N k), R'.card ≤ 2 → a ∉ Rp R' → b ∉ Rp R' →
      LK G lab a b → Zw G lab (insert (a, b) R') t 0 ≤ Q * Zw G lab R' t 0 := by
    intro R' a b h1 h2 h3 h4
    refine (h.up ht ht1 h1 h2 h3 h4 (Or.inl rfl)).trans (mul_le_mul_of_nonneg_right ?_ (Zw_nonneg _ ht _))
    have hM := h.Mpos a
    have hMb := h.Mbig a
    have c : 0 < (1 - 2 * r) * (p * Ms lab a) := mul_pos (by linarith) (mul_pos hp hM)
    rw [hQ, div_le_div_iff₀ c (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left hMb (mul_nonneg hp.le (show 0 ≤ 1 + r by linarith))
    have h6 : 2 * (1 + r) ≤ 4 * (1 - 2 * r) := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (mul_nonneg hk.le hp.le) hM.le)
    nlinarith
  set F := Zw G lab R t 0 with hF
  have F0 : 0 ≤ F := Zw_nonneg _ ht _
  have eF : F = ∑ ω ∈ OmR G lab R, t ^ (Tn4 G lab ω) := by simp [hF, Zw]
  set w : Perm (Pl N k) → ℝ := fun ω => t ^ (Tn4 G lab ω) with hw
  have w0 : ∀ ω, 0 ≤ w ω := fun ω => pow_nonneg ht _
  have zw : ∀ R' : Finset (Pl N k × Pl N k), ∑ ω ∈ OmR G lab R', w ω = Zw G lab R' t 0 := fun R' => by
    simp [hw, Zw]
  -- the two kinds of bad matchings
  set A3 : Finset (Pl N k) := onV N k x.1 \ Rp R with hA3
  set B3 : Finset (Pl N k) := onV N k y.1 \ Rp R with hB3
  set I3 := (A3 ×ˢ B3).filter fun q => LK G lab q.1 q.2 with hI3
  set A2 : Finset (Pl N k) := univ.filter fun a => LK G lab x a ∧ a ∉ Rp R ∧ a.1 ≠ y.1 with hA2
  set B2 : Pl N k → Finset (Pl N k) := fun a =>
    (onV N k a.1).filter fun b => b ≠ a ∧ LK G lab y b ∧ b ∉ Rp R with hB2
  have cover : ∑ ω ∈ (OmR G lab R).filter (fun ω => ¬ Base R x y ω), w ω ≤
      (∑ q ∈ I3, Zw G lab (insert (q.1, q.2) R) t 0) +
        ∑ a ∈ A2, ∑ b ∈ B2 a, Zw G lab (insert (y, b) (insert (x, a) R)) t 0 := by
    set C3 : Perm (Pl N k) → Prop := fun ω => ∃ z, z.1 = x.1 ∧ (ω z).1 = y.1 ∧ z ∉ Rp R with hC3
    rw [← sum_filter_add_sum_filter_not ((OmR G lab R).filter fun ω => ¬ Base R x y ω) C3]
    refine add_le_add ?_ ?_
    · simp only [← zw]
      refine sum_le_cover _ I3 (fun q => OmR G lab (insert (q.1, q.2) R)) w w0 fun ω hω => ?_
      obtain ⟨h1, z, z1, z2, z3⟩ := mem_filter.1 hω
      have hω' := (mem_filter.1 h1).1
      have hO := (mem_OmR.1 hω').1
      refine ⟨(z, ω z), mem_filter.2 ⟨mem_product.2 ⟨mem_sdiff.2 ⟨mem_onV.2 z1, z3⟩,
        mem_sdiff.2 ⟨mem_onV.2 z2, Rp_notin hω' z3⟩⟩, hO.2 z⟩, ?_⟩
      refine mem_OmR.2 ⟨hO, fun s hs => ?_⟩
      rcases mem_insert.1 hs with rfl | hs
      · rfl
      · exact (mem_OmR.1 hω').2 s hs
    · rw [sum_sigma' A2 B2 (fun a b => Zw G lab (insert (y, b) (insert (x, a) R)) t 0)]
      simp only [← zw]
      refine sum_le_cover _ (A2.sigma B2) (fun q => OmR G lab (insert (y, q.2) (insert (x, q.1) R))) w w0
        fun ω hω => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hω
      obtain ⟨hω', hb⟩ := mem_filter.1 h1
      have hO := (mem_OmR.1 hω').1
      have v1 : (ω x).1 ≠ y.1 := fun e => h2 ⟨x, rfl, e, hx⟩
      have v2 : (ω y).1 ≠ x.1 := fun e => h2 ⟨ω y, e, by rw [hO.1], Rp_notin hω' hy⟩
      have v3 : (ω x).1 = (ω y).1 := by
        by_contra v3
        refine hb ⟨v1, v2, v3, fun z z1 z2 => ?_⟩
        by_contra z3
        exact h2 ⟨z, z1, z2, z3⟩
      have hne : x ≠ y := fun e => hxy.2.ne (by rw [e])
      refine ⟨⟨ω x, ω y⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hO.2 x, Rp_notin hω' hx, v1⟩,
        mem_filter.2 ⟨mem_onV.2 v3.symm, fun e => hne (ω.injective e).symm, hO.2 y, Rp_notin hω' hy⟩⟩, ?_⟩
      refine mem_OmR.2 ⟨hO, fun s hs => ?_⟩
      rcases mem_insert.1 hs with rfl | hs
      · rfl
      rcases mem_insert.1 hs with rfl | hs
      · rfl
      · exact (mem_OmR.1 hω').2 s hs
  have S3 : ∑ q ∈ I3, Zw G lab (insert (q.1, q.2) R) t 0 ≤ (k : ℝ) ^ 2 * (Q * F) := by
    have c : I3.card ≤ k * k := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product]
      exact Nat.mul_le_mul ((card_le_card sdiff_subset).trans (card_onV _))
        ((card_le_card sdiff_subset).trans (card_onV _))
    have : ∀ q ∈ I3, Zw G lab (insert (q.1, q.2) R) t 0 ≤ Q * F := by
      intro q hq
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      obtain ⟨a, b⟩ := mem_product.1 h1
      exact upQ R q.1 q.2 (hR.trans (by norm_num)) (mem_sdiff.1 a).2 (mem_sdiff.1 b).2 h2
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg Q0 F0)
    rw [sq]; exact_mod_cast c
  have S2 : ∑ a ∈ A2, ∑ b ∈ B2 a, Zw G lab (insert (y, b) (insert (x, a) R)) t 0 ≤ (k : ℝ) * (Q * F) := by
    have inner : ∀ a ∈ A2, ∑ b ∈ B2 a, Zw G lab (insert (y, b) (insert (x, a) R)) t 0 ≤
        (k : ℝ) * Q * Zw G lab (insert (x, a) R) t 0 := by
      intro a ha
      obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
      have hne : x ≠ y := fun e => hxy.2.ne (by rw [e])
      have : ∀ b ∈ B2 a, Zw G lab (insert (y, b) (insert (x, a) R)) t 0 ≤ Q * Zw G lab (insert (x, a) R) t 0 := by
        intro b hb
        obtain ⟨b0, b1, b2, b3⟩ := mem_filter.1 hb
        rw [mem_onV] at b0
        have card2 : (insert (x, a) R).card ≤ 2 := (card_insert_le _ _).trans (by omega)
        have mem : ∀ z : Pl N k, z ∉ Rp R → z ≠ x → z ≠ a → z ∉ Rp (insert (x, a) R) := by
          intro z z1 z2 z3 hz
          simp only [Rp, mem_union, mem_image, mem_insert] at hz z1
          rcases hz with ⟨s, rfl | hs, e⟩ | ⟨s, rfl | hs, e⟩
          · exact z2 e.symm
          · exact z1 (Or.inl ⟨s, hs, e⟩)
          · exact z3 e.symm
          · exact z1 (Or.inr ⟨s, hs, e⟩)
        refine upQ _ y b card2 (mem y hy hne.symm fun e => a3 (by rw [e])) (mem b b3 (fun e => ?_) b1) b2
        exact a1.2.ne (by rw [← e, b0])
      refine (sum_le_sum this).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg Q0 (Zw_nonneg _ ht _))
      exact_mod_cast (card_filter_le _ _).trans (card_onV _)
    have tot : ∑ a ∈ A2, Zw G lab (insert (x, a) R) t 0 ≤ F := by
      have dis : (A2 : Set (Pl N k)).PairwiseDisjoint fun a => OmR G lab (insert (x, a) R) := by
        intro a _ b _ hab
        refine disjoint_left.2 fun ω h1 h2 => hab ?_
        exact ((mem_OmR.1 h1).2 _ (mem_insert_self _ _)).symm.trans ((mem_OmR.1 h2).2 _ (mem_insert_self _ _))
      simp only [← zw]
      rw [← sum_biUnion dis, hF, ← zw]
      refine sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 fun a _ ω hω => ?_) fun ω _ _ => w0 ω
      rw [mem_OmR] at hω ⊢
      exact ⟨hω.1, fun s hs => hω.2 s (mem_insert_of_mem hs)⟩
    refine (sum_le_sum inner).trans ?_
    rw [← mul_sum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left tot (mul_nonneg hk.le Q0)
  have small : ((k : ℝ) ^ 2 + k) * Q ≤ r := by
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h.k1
    have h1 : ((k : ℝ) ^ 2 + k) * Q ≤ 8 * (k : ℝ) ^ 3 / (p * N) := by
      rw [hQ, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (k : ℝ) ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ k1 (by norm_num)
      nlinarith
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : p ^ 4 ≤ p := by
      have := pow_le_pow_of_le_one hp.le h.p1 (show 1 ≤ 4 by norm_num)
      simpa using this
    have := mul_le_mul_of_nonneg_left this (mul_nonneg r0 hN.le)
    have := h.big
    have : 0 ≤ (k : ℝ) ^ 3 := by positivity
    nlinarith
  have tot := sum_filter_add_sum_filter_not (OmR G lab R) (fun ω => Base R x y ω) w
  rw [zw] at tot
  have bad : ∑ ω ∈ (OmR G lab R).filter (fun ω => ¬ Base R x y ω), w ω ≤ r * F := by
    refine cover.trans ((add_le_add S3 S2).trans ?_)
    have := mul_le_mul_of_nonneg_right small F0
    linarith
  change (1 - r) * F ≤ ∑ ω ∈ (OmR G lab R).filter (fun ω => Base R x y ω), w ω
  rw [← hF] at tot
  linarith

/-! ## The double links one by one -/

lemma quad_bounds {q : (Pl N k × Pl N k) × (Pl N k × Pl N k)} (hq : q ∈ quads G lab) {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ 1) :
    let π : ℝ := 1 / (p ^ 2 * (Ms lab q.1.1 * Ms lab q.1.2))
    let A := Zw G lab (insert (q.1.1, q.2.1) {(q.1.2, q.2.2)}) t 4
    π * (1 - 4 * r) ^ 2 * Zw G lab ∅ t 0 ≤ A ∧ A ≤ π * (1 + 4 * r) ^ 2 * Zw G lab ∅ t 0 := by
  obtain ⟨⟨x, b⟩, ⟨y, b'⟩⟩ := q
  dsimp only
  have hQ : IsQ G lab ((x, b), (y, b')) := (mem_filter.1 hq).2
  have D : Dbl G lab x y b b' := ⟨hQ.2.2.2.2.1, hQ.2.2.2.2.2, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩
  obtain ⟨d1, d2, d3, d4⟩ := D.distinct
  have hx : x ∉ Rp {(b, b')} := by simp [Rp, D.ne, d2]
  have hy : y ∉ Rp {(b, b')} := by simp [Rp, d3.symm, D.ne']
  have hb : b ∉ Rp (∅ : Finset (Pl N k × Pl N k)) := by simp [Rp]
  have hb' : b' ∉ Rp (∅ : Finset (Pl N k × Pl N k)) := by simp [Rp]
  have one : ({(b, b')} : Finset (Pl N k × Pl N k)) = insert (b, b') ∅ := by simp
  have r0 := h.r0
  have r1 := h.r1
  have hp := h.p0
  have Mx := h.Mpos x
  have Mb := h.Mpos b
  set F := Zw G lab ∅ t 0 with hF
  have F0 : 0 ≤ F := Zw_nonneg _ ht _
  set Zb := Zw G lab {(b, b')} t 0 with hZb
  have Zb0 : 0 ≤ Zb := Zw_nonneg _ ht _
  set A := Zw G lab (insert (x, y) {(b, b')}) t 4 with hA
  -- upper bounds
  have U1 : A ≤ (1 + r) / ((1 - 2 * r) * (p * Ms lab x)) * Zb :=
    h.up ht ht1 (by simp) hx hy D.xy (Or.inr ⟨rfl, (b, b'), mem_singleton_self _, D⟩)
  have U2 : Zb ≤ (1 + r) / ((1 - 2 * r) * (p * Ms lab b)) * F := by
    rw [hZb, one]
    exact h.up ht ht1 (by simp) hb hb' D.bb (Or.inl rfl)
  -- lower bounds
  have L1 : (1 - 2 * r) / ((1 + r) * (p * Ms lab x)) * ((1 - r) * Zb) ≤ A := by
    refine le_trans (mul_le_mul_of_nonneg_left (h.bad_le ht ht1 (by simp) hx hy D.xy)
      (div_nonneg (by linarith) (mul_nonneg (by linarith) (mul_nonneg hp.le Mx.le)))) ?_
    exact h.lo ht ht1 (by simp) hx hy D.xy (Or.inr ⟨rfl, b, b', rfl, D⟩)
  have L2 : (1 - 2 * r) / ((1 + r) * (p * Ms lab b)) * ((1 - r) * F) ≤ Zb := by
    refine le_trans (mul_le_mul_of_nonneg_left (h.bad_le ht ht1 (by simp) hb hb' D.bb)
      (div_nonneg (by linarith) (mul_nonneg (by linarith) (mul_nonneg hp.le Mb.le)))) ?_
    rw [hZb, one]
    exact h.lo ht ht1 (by simp) hb hb' D.bb (Or.inl ⟨rfl, rfl⟩)
  -- simplification of the constants
  have up : ∀ M : ℝ, 0 < M → (1 + r) / ((1 - 2 * r) * (p * M)) ≤ (1 + 4 * r) / (p * M) := by
    intro M hM
    have c : 0 < (1 - 2 * r) * (p * M) := mul_pos (by linarith) (mul_pos hp hM)
    rw [div_le_div_iff₀ c (mul_pos hp hM)]
    have : 1 + r ≤ (1 + 4 * r) * (1 - 2 * r) := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_pos hp hM).le
    linarith
  have lo : ∀ M : ℝ, 0 < M → ∀ Z : ℝ, 0 ≤ Z →
      (1 - 4 * r) / (p * M) * Z ≤ (1 - 2 * r) / ((1 + r) * (p * M)) * ((1 - r) * Z) := by
    intro M hM Z hZ
    have c : 0 < (1 + r) * (p * M) := mul_pos (by linarith) (mul_pos hp hM)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hZ
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hp hM) c]
    have : (1 - 4 * r) * (1 + r) ≤ (1 - 2 * r) * (1 - r) := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_pos hp hM).le
    linarith
  have c1 : 0 ≤ 1 - 4 * r := by linarith
  have e : ∀ c : ℝ, 1 / (p ^ 2 * (Ms lab x * Ms lab b : ℝ)) * c ^ 2 * F =
      c / (p * Ms lab x) * (c / (p * Ms lab b) * F) := by
    intro c; field_simp
  rw [e, e]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ((lo _ Mb F F0).trans L2) (div_nonneg c1 (mul_pos hp Mx).le)) ?_
    exact (lo _ Mx Zb Zb0).trans L1
  · refine U1.trans (mul_le_mul (up _ Mx) (U2.trans (mul_le_mul_of_nonneg_right (up _ Mb) F0)) Zb0
      (div_nonneg (by linarith) (mul_pos hp Mx).le))

end Reg

/-! ## The differential inequality -/

lemma OmR_empty : OmR G lab ∅ = pms G lab := by simp [OmR]

lemma Lam_eq (p : ℝ) :
    ∑ q ∈ quads G lab, 1 / (p ^ 2 * (Ms lab q.1.1 * Ms lab q.1.2 : ℝ)) = 4 * Lam G p lab := by
  unfold Lam quads
  rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
  exact if_congr Iff.rfl rfl rfl

lemma sum_T (t : ℝ) :
    ∑ ω ∈ pms G lab, (Tn4 G lab ω : ℝ) * t ^ (Tn4 G lab ω - 1) =
      t ^ 3 * ∑ q ∈ quads G lab, Zw G lab (insert (q.1.1, q.2.1) {(q.1.2, q.2.2)}) t 4 := by
  have h1 : ∀ ω ∈ pms G lab, (Tn4 G lab ω : ℝ) * t ^ (Tn4 G lab ω - 1) =
      ∑ q ∈ quads G lab, if ω q.1.1 = q.2.1 ∧ ω q.1.2 = q.2.2 then t ^ 3 * t ^ (Tn4 G lab ω - 4) else 0 := by
    intro ω hω
    rw [← sum_filter]
    change _ = ∑ q ∈ pres G lab ω, t ^ 3 * t ^ (Tn4 G lab ω - 4)
    rw [sum_const, nsmul_eq_mul]
    change (Tn4 G lab ω : ℝ) * _ = (Tn4 G lab ω : ℝ) * _
    rcases Nat.eq_zero_or_pos (Tn4 G lab ω) with h0 | h0
    · rw [h0]; simp
    congr 1
    have h4 : 4 ≤ Tn4 G lab ω := by
      obtain ⟨⟨⟨x, b⟩, ⟨y, b'⟩⟩, hq⟩ := card_pos.1 h0
      obtain ⟨hQ, q1, q2⟩ := mem_pres.1 hq
      have D : Dbl G lab x y b b' := ⟨hQ.2.2.2.2.1, hQ.2.2.2.2.2, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩
      have inv : ∀ a, ω (ω a) = a := (mem_filter.1 hω).2.1
      have := card_le_card (four_sub D inv q1 q2)
      rwa [four_card D] at this
    rw [← pow_add]
    congr 1; omega
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Zw, mul_sum, ← sum_filter]
  refine sum_congr (Finset.ext fun ω => ?_) fun _ _ => rfl
  simp only [OmR, mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]

theorem main_bound {p Δ β r ε : ℝ} (h : Reg G lab p Δ β r) (hε : 10 * r * Lam G p lab ≤ min ε 1 / 2) :
    |(((pms G lab).filter Simple).card : ℝ) - Real.exp (-Lam G p lab) * (pms G lab).card| ≤
      ε * (Real.exp (-Lam G p lab) * (pms G lab).card) := by
  set L := Lam G p lab with hL
  have L0 : 0 ≤ L := by
    have := Lam_eq (G := G) (lab := lab) p
    have h0 : 0 ≤ ∑ q ∈ quads G lab, 1 / (p ^ 2 * (Ms lab q.1.1 * Ms lab q.1.2 : ℝ)) :=
      sum_nonneg fun q _ => by positivity
    linarith
  have r0 := h.r0
  have r1 := h.r1
  set F : ℝ → ℝ := fun t => ∑ ω ∈ pms G lab, t ^ (Tn4 G lab ω) with hF
  set F' : ℝ → ℝ := fun t => ∑ ω ∈ pms G lab, (Tn4 G lab ω : ℝ) * t ^ (Tn4 G lab ω - 1) with hF'
  have dF : ∀ t, HasDerivAt F (F' t) t := fun t => by
    have := HasDerivAt.fun_sum (u := pms G lab) (A := fun ω t => t ^ (Tn4 G lab ω))
      (A' := fun ω => (Tn4 G lab ω : ℝ) * t ^ (Tn4 G lab ω - 1)) (x := t) fun ω _ => hasDerivAt_pow _ _
    exact this
  have F0 : ∀ t, 0 ≤ t → 0 ≤ F t := fun t ht => sum_nonneg fun ω _ => pow_nonneg ht _
  have zF : ∀ t, Zw G lab ∅ t 0 = F t := fun t => by simp [Zw, OmR_empty, hF]
  have bounds : ∀ t, 0 ≤ t → t ≤ 1 →
      4 * (L * (1 - 4 * r) ^ 2) * t ^ 3 * F t ≤ F' t ∧ F' t ≤ 4 * (L * (1 + 4 * r) ^ 2) * t ^ 3 * F t := by
    intro t ht ht1
    have e : F' t = t ^ 3 * ∑ q ∈ quads G lab, Zw G lab (insert (q.1.1, q.2.1) {(q.1.2, q.2.2)}) t 4 := sum_T t
    have s : ∀ c : ℝ, ∑ q ∈ quads G lab, 1 / (p ^ 2 * (Ms lab q.1.1 * Ms lab q.1.2 : ℝ)) * c ^ 2 * F t =
        4 * (L * c ^ 2) * F t := fun c => by
      rw [← sum_mul, ← sum_mul, Lam_eq, ← hL]; ring
    rw [e]
    have t3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
    constructor
    · have := sum_le_sum fun q (hq : q ∈ quads G lab) => (h.quad_bounds hq ht ht1).1
      rw [zF, s] at this
      have := mul_le_mul_of_nonneg_left this t3
      linarith
    · have := sum_le_sum fun q (hq : q ∈ quads G lab) => (h.quad_bounds hq ht ht1).2
      rw [zF, s] at this
      have := mul_le_mul_of_nonneg_left this t3
      linarith
  have dG : ∀ l t : ℝ, HasDerivAt (fun t => F t * Real.exp (-(l * t ^ 4)))
      ((F' t - 4 * l * t ^ 3 * F t) * Real.exp (-(l * t ^ 4))) t := fun l t => by
    have h1 : HasDerivAt (fun t : ℝ => -(l * t ^ 4)) (-(l * (4 * t ^ 3))) t := by
      have := ((hasDerivAt_pow 4 t).const_mul l).fun_neg
      simpa using this
    have := (dF t).mul h1.exp
    refine this.congr_deriv ?_
    ring
  have cont : ∀ l : ℝ, ContinuousOn (fun t => F t * Real.exp (-(l * t ^ 4))) (Set.Icc 0 1) := fun l =>
    fun t _ => (dG l t).continuousAt.continuousWithinAt
  have anti : AntitoneOn (fun t => F t * Real.exp (-(L * (1 + 4 * r) ^ 2 * t ^ 4))) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (cont _)
      (fun t _ => (dG _ t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(bounds t ht.1.le ht.2.le).2]) (Real.exp_pos _).le
  have mono : MonotoneOn (fun t => F t * Real.exp (-(L * (1 - 4 * r) ^ 2 * t ^ 4))) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (cont _)
      (fun t _ => (dG _ t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    exact mul_nonneg (by linarith [(bounds t ht.1.le ht.2.le).1]) (Real.exp_pos _).le
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have A := anti i0 i1 zero_le_one
  have B := mono i0 i1 zero_le_one
  simp only [one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
    Real.exp_zero] at A B
  have e1 : F 1 = (pms G lab).card := by simp [hF]
  have e0 : F 0 = (((pms G lab).filter Simple).card : ℝ) := by
    rw [hF]
    dsimp only
    rw [← sum_boole]
    refine sum_congr rfl fun ω hω => ?_
    have inv : ∀ a, ω (ω a) = a := (mem_filter.1 hω).2.1
    have lk := (mem_filter.1 hω).2.2
    have iff : Tn4 G lab ω = 0 ↔ Simple ω := by
      unfold Tn4
      rw [card_eq_zero]
      constructor
      · intro he a b hab hv hw
        have : ((a, b), (ω a, ω b)) ∈ pres G lab ω := mem_pres.2
          ⟨⟨hab, hv, fun e => hab (ω.injective e), hw, lk a, lk b⟩, rfl, rfl⟩
        rw [he] at this
        simp at this
      · intro hs
        refine eq_empty_of_forall_notMem fun q hq => ?_
        obtain ⟨hQ, q1, q2⟩ := mem_pres.1 hq
        exact hs q.1.1 q.1.2 hQ.1 hQ.2.1 (by rw [q1, q2]; exact hQ.2.2.2.1)
    rw [zero_pow_eq]
    exact if_congr iff rfl rfl
  rw [e0, e1] at A B
  set S : ℝ := (((pms G lab).filter Simple).card : ℝ) with hS
  set T : ℝ := ((pms G lab).card : ℝ) with hT
  have T0 : 0 ≤ T := Nat.cast_nonneg _
  have E0 := Real.exp_pos (-L)
  set s := min ε 1 / 2 with hs
  have rL : 0 ≤ r * L := mul_nonneg r0 L0
  have s0 : 0 ≤ s := le_trans (by linarith) hε
  have sε : 2 * s ≤ ε := by rw [hs]; linarith [min_le_left ε 1]
  have s1 : s ≤ 1 / 2 := by rw [hs]; linarith [min_le_right ε 1]
  have rrL : r * (r * L) ≤ (1 / 10) * (r * L) := mul_le_mul_of_nonneg_right r1 rL
  have rrL0 : 0 ≤ r * (r * L) := mul_nonneg r0 rL
  -- upper bound
  have up : S ≤ Real.exp (-L) * T * Real.exp s := by
    refine B.trans ?_
    have : Real.exp (-(L * (1 - 4 * r) ^ 2)) ≤ Real.exp (-L) * Real.exp s := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have : L * (1 - 4 * r) ^ 2 = L - 8 * (r * L) + 16 * (r * (r * L)) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left this T0
    linarith
  have lo : Real.exp (-L) * T * Real.exp (-s) ≤ S := by
    refine le_trans ?_ A
    have : Real.exp (-L) * Real.exp (-s) ≤ Real.exp (-(L * (1 + 4 * r) ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have : L * (1 + 4 * r) ^ 2 = L + 8 * (r * L) + 16 * (r * (r * L)) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left this T0
    linarith
  have x1 : Real.exp s ≤ 1 + 2 * s := by
    have := Real.abs_exp_sub_one_le (x := s) (by rw [abs_of_nonneg s0]; linarith)
    rw [abs_of_nonneg s0] at this
    linarith [(abs_le.1 this).2]
  have x2 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have ET : 0 ≤ Real.exp (-L) * T := mul_nonneg E0.le T0
  have u := up.trans (mul_le_mul_of_nonneg_left (x1.trans (show 1 + 2 * s ≤ 1 + ε by linarith)) ET)
  have l := (mul_le_mul_of_nonneg_left (show 1 - ε ≤ Real.exp (-s) by linarith) ET).trans lo
  rw [abs_le]
  constructor <;> linarith

/-! ## In a dense host -/

theorem stepSimple : StepSimple := by
  intro c₀ hc δ hδ hδ' ε hε
  set c := min c₀ 1 with hcdef
  have c0 : 0 < c := lt_min hc one_pos
  have c1 : c ≤ 1 := min_le_right _ _
  set e := min ε 1 with he
  have e0 : 0 < e := lt_min hε one_pos
  have e1 : e ≤ 1 := min_le_right _ _
  set τ0 : ℝ := 2560 / (c ^ 4 * e) + 20 with hτ0
  have lim : Tendsto (fun n : ℕ => Tn δ n) atTop atTop := by
    unfold Tn
    refine (tendsto_rpow_atTop (show 0 < δ / 10 ^ 6 by positivity)).comp ?_
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => ?_) tendsto_id)
    simp only [id]; omega
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (lim.eventually_ge_atTop τ0)
  refine ⟨n0 + 1, fun n hn g G hG k hk hkT κ lab htyp => ?_⟩
  have hn1 : 0 < n := by omega
  set τ := Tn δ n with hτ
  have ττ : τ0 ≤ τ := hn0 n (by omega)
  have c4 : c ^ 4 ≤ c := by
    have := pow_le_pow_of_le_one c0.le c1 (show 1 ≤ 4 by norm_num)
    simpa using this
  have c4e : 0 < c ^ 4 * e := by positivity
  have big : 2560 ≤ τ * (c ^ 4 * e) := by
    have h1 : 2560 / (c ^ 4 * e) ≤ τ := by linarith
    rwa [div_le_iff₀ c4e] at h1
  have τ20 : 20 ≤ τ := by
    have : 0 ≤ 2560 / (c ^ 4 * e) := by positivity
    linarith
  have τ1 : (1 : ℝ) ≤ τ := by linarith
  have τ0' : (0 : ℝ) < τ := by linarith
  have big4 : 2560 ≤ τ * c ^ 4 :=
    big.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) e1) τ0'.le)
  have bigc : 2560 ≤ τ * c := big4.trans (mul_le_mul_of_nonneg_left c4 τ0'.le)
  have bige : 2560 ≤ τ * (c * e) :=
    big.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c4 e0.le) τ0'.le)
  have hN : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have N1 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  set p := pp n g with hpdef
  have pg : p * ((2 * n : ℕ) : ℝ) = g := by rw [hpdef]; unfold pp; field_simp
  have cp : c ≤ p := by
    have h1 := hG.dense
    have h2 : c * ((2 * n : ℕ) : ℝ) ≤ p * ((2 * n : ℕ) : ℝ) := by
      rw [pg]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hN.le).trans h1
    exact le_of_mul_le_mul_right h2 hN
  have p0 : 0 < p := c0.trans_le cp
  have p1 : p ≤ 1 := by
    have h1 := (host_degree hc hn1 hG).2
    have h2 : (g : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * n)
    rw [← pg] at h2
    exact le_of_mul_le_mul_right (by linarith) hN
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have k2 : (k : ℝ) ≤ 2 * τ := hkT
  -- the powers of `τ`
  have τbig : τ ^ (10 ^ 6 : ℕ) = ((2 * n : ℕ) : ℝ) ^ δ := by
    rw [hτ]
    unfold Tn
    rw [← Real.rpow_natCast (((2 * n : ℕ) : ℝ) ^ (δ / 10 ^ 6)), ← Real.rpow_mul hN.le]
    norm_num
  have τ100 : τ ^ 100 ≤ ((2 * n : ℕ) : ℝ) := by
    refine (pow_le_pow_right₀ τ1 (show 100 ≤ 10 ^ 6 by norm_num)).trans ?_
    rw [τbig]
    have := Real.rpow_le_rpow_of_exponent_le N1 (show δ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have Nδ : ((2 * n : ℕ) : ℝ) ^ (-δ) ≤ (τ ^ 100)⁻¹ := by
    rw [Real.rpow_neg hN.le, ← τbig]
    exact inv_anti₀ (pow_pos τ0' _) (pow_le_pow_right₀ τ1 (show 100 ≤ 10 ^ 6 by norm_num))
  clear τbig
  set η : ℝ := p * ((2 * n : ℕ) : ℝ) * (τ ^ 100)⁻¹ with hη
  have η0 : 0 ≤ η := by positivity
  have bil : Bil G lab p (k * η) := by
    refine bil_of_norm η0 fun x y => ?_
    have hg : (0 : ℝ) < g := by rw [← pg]; exact mul_pos p0 hN
    have h1 := bilinear_of_opNorm (Real.rpow_nonneg hN.le _) hG.norm_le x y
    have e : ∑ u, x u * ∑ v, ((if G.Adj u v then 1 else 0) - p) * y v =
        g * ∑ u, x u * ∑ v, centred G g u v * y v := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_left_comm]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have : (g : ℝ) * centred G g u v = (if G.Adj u v then 1 else 0) - p := by
        simp only [centred, adj, Matrix.of_apply]
        rw [hpdef]; unfold pp
        field_simp
      rw [← this]; ring
    rw [e, abs_mul, abs_of_pos hg]
    refine (mul_le_mul_of_nonneg_left h1 hg.le).trans ?_
    have h2 := mul_le_mul_of_nonneg_left Nδ hg.le
    have e2 : (g : ℝ) * (τ ^ 100)⁻¹ = η := by rw [hη, pg]
    rw [e2] at h2
    have := mul_le_mul_of_nonneg_right h2
      (mul_nonneg (Real.sqrt_nonneg (∑ u, x u ^ 2)) (Real.sqrt_nonneg (∑ v, y v ^ 2)))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> ring
  set r : ℝ := (τ ^ 60)⁻¹ with hr
  set β : ℝ := (τ ^ 90)⁻¹ with hβ
  have r0 : 0 ≤ r := by positivity
  have powge : ∀ m : ℕ, 1 ≤ m → τ ≤ τ ^ m := fun m hm => by
    have := pow_le_pow_right₀ τ1 hm
    rwa [pow_one] at this
  have r1 : r ≤ 1 / 10 := by
    rw [hr, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by linarith) (powge 60 (by norm_num)))
  have br : β ≤ r / 20 := by
    rw [hβ, hr, div_eq_mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [show (90 : ℕ) = 60 + 30 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (τ20.trans (powge 30 (by norm_num))) (by positivity)
  have Dr : (k : ℝ) * η ≤ r * p ^ 2 * ((2 * n : ℕ) : ℝ) / (8 * k) := by
    rw [le_div_iff₀ (by positivity)]
    have key : 8 * (k : ℝ) ^ 2 ≤ p * τ ^ 40 := by
      have h1 : 8 * (k : ℝ) ^ 2 ≤ 32 * τ ^ 2 := by
        have := pow_le_pow_left₀ k0.le k2 2
        linarith
      have h2 : (32 : ℝ) ≤ c * τ ^ 38 := by
        have := mul_le_mul_of_nonneg_left (powge 38 (by norm_num)) c0.le
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg τ)
      have h4 := mul_le_mul_of_nonneg_right cp (pow_nonneg τ0'.le 40)
      have : c * τ ^ 38 * τ ^ 2 = c * τ ^ 40 := by ring
      linarith
    have e : r * p ^ 2 * ((2 * n : ℕ) : ℝ) = (p * ((2 * n : ℕ) : ℝ) * (τ ^ 100)⁻¹) * (p * τ ^ 40) := by
      rw [hr, show (100 : ℕ) = 60 + 40 from rfl, pow_add]
      have : τ ≠ 0 := τ0'.ne'
      field_simp
    rw [e, ← hη]
    have := mul_le_mul_of_nonneg_left key η0
    linarith
  have hbig : 160 * (k : ℝ) ^ 3 ≤ r * p ^ 4 * ((2 * n : ℕ) : ℝ) := by
    have h1 : 160 * (k : ℝ) ^ 3 ≤ 1280 * τ ^ 3 := by
      have := pow_le_pow_left₀ k0.le k2 3
      linarith
    have h2 : (1280 : ℝ) ≤ c ^ 4 * τ ^ 37 := by
      have := mul_le_mul_of_nonneg_left (powge 37 (by norm_num)) (pow_nonneg c0.le 4)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg τ0'.le 3)
    have h4 : c ^ 4 * τ ^ 40 ≤ r * p ^ 4 * ((2 * n : ℕ) : ℝ) := by
      have a := pow_le_pow_left₀ c0.le cp 4
      have b := mul_le_mul_of_nonneg_left τ100 r0
      have e : r * τ ^ 100 = τ ^ 40 := by
        rw [hr, show (100 : ℕ) = 60 + 40 from rfl, pow_add]
        have : τ ≠ 0 := τ0'.ne'
        field_simp
      rw [e] at b
      have := mul_le_mul a b (pow_nonneg τ0'.le _) (pow_nonneg p0.le 4)
      linarith
    have : c ^ 4 * τ ^ 37 * τ ^ 3 = c ^ 4 * τ ^ 40 := by ring
    linarith
  have reg : Reg G lab p (k * η) β r :=
    { k1 := hk, N0 := by omega, p0 := p0, p1 := p1, r0 := r0, r1 := r1, b0 := by positivity, br := br,
      D0 := mul_nonneg k0.le η0, Dr := Dr, big := hbig, bil := bil,
      cells := fun a => (htyp a).1, degs := fun a => (htyp a).2 }
  refine main_bound reg ?_
  -- `Lam` is polynomial in `k`
  have Lb : Lam G p lab ≤ 2 * (k : ℝ) ^ 6 / p := by
    set NN : ℝ := ((2 * n : ℕ) : ℝ) with hNN
    have term : ∀ q ∈ quads G lab, 1 / (p ^ 2 * (Ms lab q.1.1 * Ms lab q.1.2 : ℝ)) ≤ 4 * k ^ 2 / (p ^ 2 * NN ^ 2) := by
      intro q _
      have a := reg.Mbig q.1.1
      have b := reg.Mbig q.1.2
      rw [← hNN] at a b
      have Ma := reg.Mpos q.1.1
      have Mb := reg.Mpos q.1.2
      rw [div_le_div_iff₀ (mul_pos (pow_pos p0 2) (mul_pos Ma Mb)) (mul_pos (pow_pos p0 2) (pow_pos hN 2))]
      have := mul_le_mul a b hN.le (by positivity)
      have := mul_le_mul_of_nonneg_left this (sq_nonneg p)
      nlinarith
    have cardq : ((quads G lab).card : ℝ) ≤ 2 * p * NN ^ 2 * (k : ℝ) ^ 4 := by
      have sub : quads G lab ⊆ (univ.sigma fun a : Pl (2 * n) k => (onV (2 * n) k a.1) ×ˢ
          ((univ.filter fun a' => LK G lab a a').sigma fun a' => onV (2 * n) k a'.1)).image
            fun s => ((s.1, s.2.1), (s.2.2.1, s.2.2.2)) := by
        rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hq
        have hQ : IsQ G lab ((a, b), (a', b')) := (mem_filter.1 hq).2
        refine mem_image.2 ⟨⟨a, b, a', b'⟩, ?_, rfl⟩
        exact mem_sigma.2 ⟨mem_univ _, mem_product.2 ⟨mem_onV.2 hQ.2.1.symm,
          mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hQ.2.2.2.2.1⟩, mem_onV.2 hQ.2.2.2.1.symm⟩⟩⟩
      have h1 := (Nat.cast_le (α := ℝ)).2 ((card_le_card sub).trans card_image_le)
      refine h1.trans ?_
      rw [card_sigma, Nat.cast_sum]
      have each : ∀ a : Pl (2 * n) k, (((onV (2 * n) k a.1) ×ˢ ((univ.filter fun a' => LK G lab a a').sigma
          fun a' => onV (2 * n) k a'.1)).card : ℝ) ≤ k * ((2 * p * (NN * k)) * k) := by
        intro a
        rw [card_product, Nat.cast_mul]
        refine mul_le_mul (by exact_mod_cast card_onV _) ?_ (Nat.cast_nonneg _) k0.le
        have h2 : (((univ.filter fun a' => LK G lab a a').sigma fun a' => onV (2 * n) k a'.1).card : ℝ) ≤
            (dg' G lab a : ℝ) * k := by
          rw [card_sigma]
          refine (Nat.cast_le.2 (sum_le_sum fun a' _ => card_onV (k := k) a'.1)).trans_eq ?_
          rw [sum_const, smul_eq_mul, Nat.cast_mul]
          rfl
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ k0.le)
        have h3 := (abs_le.1 (reg.degs a)).2
        have M : (Ms lab a : ℝ) ≤ NN * k := by
          have : Ms lab a ≤ 2 * n * k := by
            refine (card_filter_le _ _).trans_eq ?_
            rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          rw [hNN, ← Nat.cast_mul]; exact_mod_cast this
        have pM : 0 ≤ p * Ms lab a := mul_nonneg p0.le (Nat.cast_nonneg _)
        have := mul_le_mul_of_nonneg_right (show β ≤ 1 by linarith) pM
        have := mul_le_mul_of_nonneg_left M p0.le
        linarith
      refine (sum_le_sum fun a _ => each a).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, ← hNN]
      ring
    have s := sum_le_sum term
    rw [Lam_eq, sum_const, nsmul_eq_mul] at s
    have := s.trans (mul_le_mul_of_nonneg_right cardq (by positivity))
    have e : 2 * p * NN ^ 2 * (k : ℝ) ^ 4 * (4 * k ^ 2 / (p ^ 2 * NN ^ 2)) = 4 * (2 * (k : ℝ) ^ 6 / p) := by
      have : p ≠ 0 := p0.ne'
      have : NN ≠ 0 := hN.ne'
      field_simp
    rw [e] at this
    linarith
  have Lc : Lam G p lab ≤ 128 * τ ^ 6 / c := by
    refine Lb.trans ?_
    have := pow_le_pow_left₀ k0.le k2 6
    exact div_le_div₀ (by positivity) (by linarith) c0 cp
  have h1 := mul_le_mul_of_nonneg_left Lc (show 0 ≤ 10 * r by positivity)
  refine h1.trans ?_
  have e2 : 10 * r * (128 * τ ^ 6 / c) = 1280 / (c * τ ^ 54) := by
    rw [hr, show (60 : ℕ) = 54 + 6 from rfl, pow_add]
    have : τ ≠ 0 := τ0'.ne'
    have : c ≠ 0 := c0.ne'
    field_simp
    ring
  rw [e2, ← he, div_le_iff₀ (mul_pos c0 (pow_pos τ0' _))]
  have h2 := mul_le_mul_of_nonneg_left (powge 54 (by norm_num)) (mul_pos c0 e0).le
  linarith

end

end DenseHost.Blocks
