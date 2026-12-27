module

public import CircularSchedules.Seq.Edge
public import Sequential.Statement

/-!
# Removing a perfect matching from the host

The edges of a perfect matching `σ₀` of `G` are removed one at a time. The number of perfect matchings is multiplied by
`gg N t (1 + O((t+1)/N²))`, where `gg N t` does not depend on `G` nor on `σ₀`.
-/

@[expose] public section

namespace CircularSchedules.Seq
open Finset Equiv Schedules Sequential

noncomputable section

variable {N t j n : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {P : Finset (Fin N)} {σ₀ : Perm (Fin N)}

/-- `G` without the edges of `σ₀` at the vertices of `P`. -/
def cut (G : SimpleGraph (Fin N)) (σ₀ : Perm (Fin N)) (P : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj a b := G.Adj a b ∧ ¬ (a ∈ P ∧ σ₀ a = b) ∧ ¬ (b ∈ P ∧ σ₀ b = a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance : DecidableRel (cut G σ₀ P).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a b ∧ ¬ (a ∈ P ∧ σ₀ a = b) ∧ ¬ (b ∈ P ∧ σ₀ b = a)))

lemma cut_adj (h0 : IsMatching σ₀) (hP : ∀ x ∈ P, σ₀ x ∈ P) {a b : Fin N} :
    (cut G σ₀ P).Adj a b ↔ G.Adj a b ∧ ¬ (a ∈ P ∧ σ₀ a = b) := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun q => h.2 ?_⟩⟩
  have := hP b q.1
  rw [q.2] at this
  exact ⟨this, by rw [← q.2, h0.2]⟩

lemma near_cut (hc : N = j + 1 + t) (hd : ∀ x, (nbr G univ x).card = j) (he : Even N) (hl : 1000000 ≤ N)
    (hs : 1000 * (t + 1) ≤ N) (h0 : IsMatching σ₀) (hG : ∀ v, G.Adj v (σ₀ v)) (hP : ∀ x ∈ P, σ₀ x ∈ P) :
    Near (cut G σ₀ P) P t j := by
  refine ⟨hc, fun x => ?_, he, hl, hs⟩
  split_ifs with hx
  · have : nbr (cut G σ₀ P) univ x = (nbr G univ x).erase (σ₀ x) := by
      ext y
      simp only [nbr, mem_filter, mem_univ, true_and, mem_erase, cut_adj h0 hP, hx]
      exact ⟨fun h => ⟨fun q => h.2 q.symm, h.1⟩, fun h => ⟨h.2, fun q => h.1 q.symm⟩⟩
    have m : σ₀ x ∈ nbr G univ x := mem_filter.2 ⟨mem_univ _, hG x⟩
    rw [this, card_erase_add_one m, hd]
  · have : nbr (cut G σ₀ P) univ x = nbr G univ x := by
      ext y
      simp only [nbr, mem_filter, mem_univ, true_and, cut_adj h0 hP, hx, false_and, not_false_eq_true, and_true]
    rw [this, hd, add_zero]

/-- One more edge is removed. -/
lemma card_cut_step (h0 : IsMatching σ₀) (hP : ∀ x ∈ P, σ₀ x ∈ P) {u : Fin N} (hu : u ∉ P) :
    (pm (cut G σ₀ (insert u (insert (σ₀ u) P))) univ).card + (pmE (cut G σ₀ P) univ u (σ₀ u)).card =
      (pm (cut G σ₀ P) univ).card := by
  have hP' : ∀ x ∈ insert u (insert (σ₀ u) P), σ₀ x ∈ insert u (insert (σ₀ u) P) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp
    rcases mem_insert.1 hx with rfl | hx
    · rw [h0.2]; simp
    · simp [hP x hx]
  rw [← card_filter_add_card_filter_not (s := pm (cut G σ₀ P) univ) (fun σ => σ u = σ₀ u), add_comm]
  congr 1
  refine congrArg card (ext fun σ => ?_)
  rw [mem_filter, mem_pm, mem_pm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, fun v hv => ?_⟩, fun q => ?_⟩
    · have := (cut_adj h0 hP').1 (h3 v hv)
      exact (cut_adj h0 hP).2 ⟨this.1, fun q => this.2 ⟨by simp [q.1], q.2⟩⟩
    · exact ((cut_adj h0 hP').1 (h3 u (mem_univ _))).2 ⟨by simp, q.symm⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, fun v hv => ?_⟩
    have := (cut_adj h0 hP).1 (h3 v hv)
    refine (cut_adj h0 hP').2 ⟨this.1, fun q => ?_⟩
    rcases mem_insert.1 q.1 with rfl | q1
    · exact h4 q.2.symm
    rcases mem_insert.1 q1 with rfl | q1
    · have e := q.2
      rw [h0.2] at e
      exact h4 (by have := congrArg σ e; rw [h1] at this; exact this)
    · exact this.2 ⟨q1, q.2⟩

/-- The factor for the edge number `i`. -/
def ww (j i : ℕ) : ℝ := 1 - ((j : ℝ) + ((2 * i : ℕ) : ℝ) / j)⁻¹

/-- The factor for a whole matching. -/
def gg (N t : ℕ) : ℝ := ∏ i ∈ range (N / 2), ww (N - 1 - t) i

lemma ww_ge {i : ℕ} (hj : 2 ≤ j) : 1 / 2 ≤ ww j i := by
  unfold ww
  have j0 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have : ((j : ℝ) + ((2 * i : ℕ) : ℝ) / j)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ (by norm_num) (by have : 0 ≤ ((2 * i : ℕ) : ℝ) / j := by positivity
                                linarith)
  linarith

lemma gg_pos (h : t + 3 ≤ N) : 0 < gg N t := prod_pos fun i _ => by linarith [ww_ge (j := N - 1 - t) (i := i) (by omega)]

lemma inv_close {π B η N : ℝ} (hN : 1000000 ≤ N) (hπ : 0 < π) (hB : N / 2 ≤ B) (hη : |π⁻¹ - B| ≤ η) (h2 : η ≤ 2) :
    |π - B⁻¹| ≤ 6 * η / N ^ 2 := by
  have N0 : 0 < N := by linarith
  have B0 : 0 < B := by linarith
  have h3 : N / 3 ≤ π⁻¹ := by linarith [(abs_le.1 hη).1]
  have h4 : π ≤ 3 / N := by
    rw [le_div_iff₀ N0]
    have : π * (N / 3) ≤ π * π⁻¹ := mul_le_mul_of_nonneg_left h3 hπ.le
    rw [mul_inv_cancel₀ hπ.ne'] at this; linarith
  have h5 : B⁻¹ ≤ 2 / N := by
    rw [inv_le_comm₀ B0 (by positivity), inv_div]; exact hB
  have e : π - B⁻¹ = -(π⁻¹ - B) * (π * B⁻¹) := by field_simp; ring
  have η0 : 0 ≤ η := (abs_nonneg _).trans hη
  rw [e, abs_mul, abs_neg, abs_of_pos (mul_pos hπ (inv_pos.2 B0))]
  calc _ ≤ η * (3 / N * (2 / N)) := mul_le_mul hη (mul_le_mul h4 h5 (inv_pos.2 B0).le (by positivity)) (by positivity) η0
    _ = _ := by field_simp; ring

/-- The error for one edge. -/
def kap (N t : ℕ) : ℝ := 20000 * (t + 1 : ℝ) / (N : ℝ) ^ 3

/-- All sizes of the removed part. -/
lemma cut_chain (hn : N = 2 * n) (hc : N = j + 1 + t) (hd : ∀ x, (nbr G univ x).card = j) (hl : 1000000 ≤ N)
    (hs : 1000 * (t + 1) ≤ N) (h0 : IsMatching σ₀) (hG : ∀ v, G.Adj v (σ₀ v)) : ∀ k ≤ n, ∃ P : Finset (Fin N),
    (∀ x ∈ P, σ₀ x ∈ P) ∧ P.card = 2 * k ∧
    ((pm G univ).card : ℝ) * (∏ i ∈ range k, ww j i) * (1 - kap N t) ^ k ≤ (pm (cut G σ₀ P) univ).card ∧
    ((pm (cut G σ₀ P) univ).card : ℝ) ≤ (pm G univ).card * (∏ i ∈ range k, ww j i) * (1 + kap N t) ^ k := by
  have he : Even N := ⟨n, by omega⟩
  have hN : (1000000 : ℝ) ≤ N := by exact_mod_cast hl
  have N0 : (0 : ℝ) < N := by linarith
  have hT : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hTN : 1000 * ((t : ℝ) + 1) ≤ N := by exact_mod_cast hs
  have k0 : 0 ≤ kap N t := by unfold kap; positivity
  have k1 : kap N t ≤ 1 := by
    unfold kap
    rw [div_le_one (by positivity)]
    nlinarith [mul_pos N0 N0]
  intro k
  induction k with
  | zero =>
    intro _
    have : (pm (cut G σ₀ ∅) univ) = pm G univ := by
      ext σ; rw [mem_pm, mem_pm]; simp [cut]
    exact ⟨∅, by simp, rfl, by rw [this]; simp, by rw [this]; simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨P, hP, cP, lo, hi⟩ := ih (by omega)
    have nr := near_cut hc hd he hl hs h0 hG hP
    obtain ⟨u, hu⟩ : ∃ u, u ∉ P := by
      by_contra hcon
      push Not at hcon
      have := eq_univ_of_forall hcon
      rw [this, card_univ, Fintype.card_fin] at cP; omega
    have hv : σ₀ u ∉ P := fun h => hu (by have := hP _ h; rwa [h0.2] at this)
    have uv : (cut G σ₀ P).Adj u (σ₀ u) := (cut_adj h0 hP).2 ⟨hG u, fun q => hu q.1⟩
    obtain ⟨p0, pe⟩ := nr.edge uv hu hv
    set π := prE (cut G σ₀ P) univ u (σ₀ u) with hπ
    have st := card_cut_step (G := G) h0 hP hu
    have jj := nr.j_ge
    have cl := inv_close hN p0 (B := j + P.card / j) (by have : (0 : ℝ) ≤ (P.card : ℝ) / j := by positivity
                                                         linarith) pe
      (by rw [div_le_iff₀ N0]; linarith)
    have w2 : 1 / 2 ≤ ww j k := ww_ge (by have := hc; omega)
    have wc : |(1 - π) - ww j k| ≤ kap N t * ww j k := by
      have : (1 - π) - ww j k = -(π - ((j : ℝ) + P.card / j)⁻¹) := by unfold ww; rw [cP]; ring
      rw [this, abs_neg]
      refine cl.trans ?_
      calc _ = 8412 * (t + 1 : ℝ) / (N : ℝ) ^ 3 := by field_simp; ring
        _ ≤ kap N t * (1 / 2) := by
          unfold kap
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left w2 k0
    have Zpos : (0 : ℝ) < (pm (cut G σ₀ P) univ).card := by
      by_contra hcon
      have : ((pm (cut G σ₀ P) univ).card : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
      rw [hπ] at p0; unfold prE at p0; rw [this, div_zero] at p0; exact lt_irrefl _ p0
    have rat : ((pm (cut G σ₀ (insert u (insert (σ₀ u) P))) univ).card : ℝ) = (pm (cut G σ₀ P) univ).card * (1 - π) := by
      have h1 : ((pmE (cut G σ₀ P) univ u (σ₀ u)).card : ℝ) = (pm (cut G σ₀ P) univ).card * π := by
        rw [hπ]; unfold prE; field_simp
      have h2 : ((pm (cut G σ₀ (insert u (insert (σ₀ u) P))) univ).card : ℝ) + (pmE (cut G σ₀ P) univ u (σ₀ u)).card =
        (pm (cut G σ₀ P) univ).card := by exact_mod_cast st
      rw [h1] at h2; linarith
    obtain ⟨c1, c2⟩ := abs_le.1 wc
    have lw : ww j k * (1 - kap N t) ≤ 1 - π := by linarith
    have uw : 1 - π ≤ ww j k * (1 + kap N t) := by linarith
    have w0 : 0 ≤ ww j k := by linarith
    have W0 : 0 ≤ ∏ i ∈ range k, ww j i := prod_nonneg fun i _ => by
      have := ww_ge (j := j) (i := i) (by have := hc; omega); linarith
    refine ⟨insert u (insert (σ₀ u) P), ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp
      rcases mem_insert.1 hx with rfl | hx
      · rw [h0.2]; simp
      · simp [hP x hx]
    · rw [card_insert_of_notMem (by simp [hu, (h0.1 u).symm]), card_insert_of_notMem hv, cP]; ring
    · rw [rat, prod_range_succ, pow_succ]
      calc _ = ((pm G univ).card * (∏ i ∈ range k, ww j i) * (1 - kap N t) ^ k) * (ww j k * (1 - kap N t)) := by ring
        _ ≤ _ := mul_le_mul lo lw (mul_nonneg w0 (by linarith)) (Nat.cast_nonneg _)
    · rw [rat, prod_range_succ, pow_succ]
      calc _ ≤ ((pm G univ).card * (∏ i ∈ range k, ww j i) * (1 + kap N t) ^ k) * (ww j k * (1 + kap N t)) :=
            mul_le_mul hi uw ((mul_nonneg w0 (by linarith)).trans lw) (by positivity)
        _ = _ := by ring

/-- **Lemma 1.** -/
theorem ratio (hn : N = 2 * n) (hc : N = j + 1 + t) (hd : ∀ x, (nbr G univ x).card = j) (hl : 1000000 ≤ N)
    (hs : 1000 * (t + 1) ≤ N) (h0 : IsMatching σ₀) (hG : ∀ v, G.Adj v (σ₀ v)) :
    |((pm (cut G σ₀ univ) univ).card : ℝ) - gg N t * (pm G univ).card| ≤
      40000 * (t + 1 : ℝ) / (N : ℝ) ^ 2 * (gg N t * (pm G univ).card) := by
  obtain ⟨P, -, cP, lo, hi⟩ := cut_chain hn hc hd hl hs h0 hG n le_rfl
  have full : P = univ := eq_univ_of_card _ (by rw [cP, Fintype.card_fin]; omega)
  subst full
  have hN : (1000000 : ℝ) ≤ N := by exact_mod_cast hl
  have N0 : (0 : ℝ) < N := by linarith
  have hTN : 1000 * ((t : ℝ) + 1) ≤ N := by exact_mod_cast hs
  have k0 : 0 ≤ kap N t := by unfold kap; positivity
  have k1 : kap N t ≤ 1 := by
    unfold kap
    rw [div_le_one (by positivity)]
    nlinarith [mul_pos N0 N0]
  have e : ∏ i ∈ range n, ww j i = gg N t := by
    unfold gg; rw [show N / 2 = n by omega, show N - 1 - t = j by omega]
  rw [e] at lo hi
  have g0 : 0 < gg N t := gg_pos (by omega)
  have M0 : 0 ≤ gg N t * (pm G univ).card := mul_nonneg g0.le (Nat.cast_nonneg _)
  have nn : (n : ℝ) = N / 2 := by rw [hn]; push_cast; ring
  have small : (n : ℝ) * kap N t = 10000 * (t + 1 : ℝ) / (N : ℝ) ^ 2 := by
    rw [nn]; unfold kap; field_simp; ring
  have s1 : 10000 * (t + 1 : ℝ) / (N : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have lo' : 1 - 10000 * (t + 1 : ℝ) / (N : ℝ) ^ 2 ≤ (1 - kap N t) ^ n := by
    have := one_add_mul_le_pow (a := -kap N t) (by linarith) n
    rw [← sub_eq_add_neg] at this
    linarith
  have hi' : (1 + kap N t) ^ n ≤ 1 + 2 * (10000 * (t + 1 : ℝ) / (N : ℝ) ^ 2) := by
    have h1 : (1 + kap N t) ^ n ≤ Real.exp (n * kap N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (kap N t)]) n
    rw [small] at h1
    have h3 := Real.abs_exp_sub_one_le (x := 10000 * (t + 1 : ℝ) / (N : ℝ) ^ 2) (by rw [abs_of_nonneg (by positivity)]; exact s1)
    rw [abs_of_nonneg (a := 10000 * (t + 1 : ℝ) / (N : ℝ) ^ 2) (by positivity)] at h3
    linarith [(abs_le.1 h3).2]
  have q : 40000 * (t + 1 : ℝ) / (N : ℝ) ^ 2 = 4 * (10000 * (t + 1 : ℝ) / (N : ℝ) ^ 2) := by ring
  rw [q]
  set x := 10000 * (t + 1 : ℝ) / (N : ℝ) ^ 2
  have x0 : 0 ≤ x := by positivity
  have a1 := mul_le_mul_of_nonneg_left lo' M0
  have a2 := mul_le_mul_of_nonneg_left hi' M0
  have b1 := mul_nonneg M0 x0
  rw [abs_le]
  constructor <;> nlinarith

end
end CircularSchedules.Seq
