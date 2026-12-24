module

public import GrayFine.Matchings.OneStep
public import GrayFine.Matchings.Potential
public import Gray.DimerTail

/-!
# Proposition 3.1: comparison of the cube with the tree

`msg s t v` is the probability `G_P` of the paper: `v` is the end of the path and `t` the list of its earlier vertices. We prove
that `msg s t v / φ` is within `1 + B` of one, where `B` is a linear combination of two potentials.
-/

@[expose] public section

open Finset SimpleGraph
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open Gray3.DegreeModel.Dimer
open Gray3.DegreeModel (insideNeighbors mem_insideNeighbors)
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}

/-- Vertices that are still available. -/
def avail (t : List (V d)) : Finset (V d) := univ \ t.toFinset

lemma mem_avail {t : List (V d)} {v : V d} : v ∈ avail t ↔ v ∉ t := by simp [avail]

lemma avail_erase (t : List (V d)) (v : V d) : (avail t).erase v = avail (v :: t) := by
  ext w
  simp [avail]

def msg (s : ℝ) (t : List (V d)) (v : V d) : ℝ := message (Gray3.Q d) (fun _ => s / d) (avail t) v

/-- Available directions at `v`. -/
def free (t : List (V d)) (v : V d) : Finset (Fin d) := univ.filter fun i => bitFlip i v ∉ t

lemma sum_inside (t : List (V d)) (v : V d) (f : V d → ℝ) :
    ∑ y ∈ insideNeighbors (Gray3.Q d) (avail t) v, f y = ∑ i ∈ free t v, f (bitFlip i v) := by
  symm
  refine sum_bij (fun i _ => bitFlip i v) (fun i hi => ?_) (fun i _ j _ h => RuskeySavage.flip_inj_left h)
    (fun y hy => ?_) (fun _ _ => rfl)
  · exact mem_insideNeighbors.mpr ⟨mem_avail.mpr (mem_filter.mp hi).2, RuskeySavage.adj_flip i v⟩
  · obtain ⟨h1, h2⟩ := mem_insideNeighbors.mp hy
    obtain ⟨i, rfl⟩ := RuskeySavage.adj_iff_flip.mp h2
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, mem_avail.mp h1⟩, rfl⟩

lemma free_cons {t : List (V d)} {v : V d} : free (v :: t) v = free t v := by
  refine filter_congr fun i _ => ?_
  rw [List.mem_cons, not_or]
  exact ⟨fun h => h.2, fun h => ⟨RuskeySavage.flip_ne i v, h⟩⟩

theorem msg_step {s : ℝ} (hs : 0 ≤ s) {t : List (V d)} {v : V d} (hv : v ∉ t) :
    (msg s t v)⁻¹ = 1 + s / d * ∑ i ∈ free t v, msg s (v :: t) (bitFlip i v) := by
  rw [msg, message_step _ (fun _ => by positivity) (mem_avail.mpr hv), inv_inv, avail_erase]
  have : insideNeighbors (Gray3.Q d) (avail t) v = insideNeighbors (Gray3.Q d) (avail (v :: t)) v := by
    ext y
    simp only [mem_insideNeighbors, mem_avail, List.mem_cons, not_or]
    exact ⟨fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [← mul_sum, this, sum_inside, free_cons]
  rfl

lemma msg_pos {s : ℝ} (hs : 0 ≤ s) (t : List (V d)) (v : V d) : 0 < msg s t v :=
  div_pos (Z_pos _ (fun _ => by positivity) _) (Z_pos _ (fun _ => by positivity) _)

lemma msg_le_one {s : ℝ} (hs : 0 ≤ s) (t : List (V d)) (v : V d) : msg s t v ≤ 1 :=
  div_le_one_of_le₀ (Z_mono _ (fun _ => by positivity) (erase_subset _ _)) (Z_pos _ (fun _ => by positivity) _).le

lemma msg_ge {s : ℝ} (hs : 0 ≤ s) {t : List (V d)} {v : V d} (hv : v ∉ t) : (msg s t v)⁻¹ ≤ 1 + s := by
  rw [msg_step hs hv]
  have h1 : ∑ i ∈ free t v, msg s (v :: t) (bitFlip i v) ≤ d := by
    refine (sum_le_card_nsmul _ _ 1 fun i _ => msg_le_one hs _ _).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin d)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hs]
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ s / d)
  rw [div_mul_cancel₀ _ hp.ne'] at this
  linarith

/-- `r` is within a factor `1 + B` of one. -/
def Near (r B : ℝ) : Prop := r ≤ 1 + B ∧ r⁻¹ ≤ 1 + B

lemma Near.mono {r B C : ℝ} (h : Near r B) (hBC : B ≤ C) : Near r C := ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The parameters of the comparison. -/
structure Params (d : ℕ) (s φ x η : ℝ) (K K' h₀ L : ℕ) (ψ : ℕ → ℝ) : Prop where
  three : 3 ≤ d
  s_pos : 0 < s
  φ_pos : 0 < φ
  φ_lt : φ < 1
  fixed : ((d : ℝ) - 1) / d * (s * φ ^ 2) = 1 - φ
  low : φ⁻¹ ≤ 1 + s
  x_pos : 0 < x
  x_le : x ≤ 1 / 40
  Nx : ((d : ℝ) - 1) * x = 100
  K_one : 1 ≤ K
  K_le : K + 1 ≤ 20
  KK : K ≤ K'
  K'_two : 2 ≤ K'
  K'_le : K' ≤ 20
  ψ_nonneg : ∀ h, 0 ≤ ψ h
  ψ_le : ∀ h, ψ h ≤ 1
  ψ_step : ∀ h, ψ (h + 1) ≤ 4 * (1 / 2) * ψ h
  ψ_one : ∀ h, h₀ ≤ h → ψ h = 1
  h₀_le : h₀ * x ≤ 1 / 2
  L_le : L * x ^ (K + 1) ≤ 1 / 2
  η_le : η ≤ φ / 8
  η_ge : 24 / 100 * (x ^ 2 + 3 * x ^ (K + 1) * L) + 2 * s * ((ψ 2 * x ^ 2 + 3 * x ^ K' * L) / x ^ K) ≤ η

variable {s φ x η : ℝ} {K K' h₀ L : ℕ} {ψ : ℕ → ℝ}

/-- The constant term. -/
def bb (s φ η : ℝ) (r : ℕ) : ℝ := 8 * η / φ + (1 - φ / 4) ^ r * (2 * s)

/-- The bound. The list `t` does not contain the last vertex before `v`. -/
def bound (s φ x η : ℝ) (K K' : ℕ) (ψ : ℕ → ℝ) (r : ℕ) (v : V d) (t : List (V d)) : ℝ :=
  bb s φ η r + (1 + bb s φ η r) * (24 / 100 * pot x (K + 1) (fun _ => 1) 2 v t) + 2 * s * (pot x K' ψ 2 v t / x ^ K)

/-- The final inequality between real numbers. -/
lemma real_step {b' b Φ Υ e η₁ η₂ : ℝ} (hφ : 0 < φ) (hφ1 : φ < 1) (hs : 0 < s) (hη0 : 0 ≤ η) (hη : η ≤ φ / 8)
    (h₁ : 0 ≤ η₁) (h₂ : 0 ≤ η₂) (h₁₂ : η₁ + η₂ ≤ η) (hb : 0 ≤ b) (hb' : (1 - φ / 4) * b + 2 * η ≤ b')
    (hΦ : 0 ≤ Φ) (hΦ1 : Φ ≤ 1) (hΥ : 0 ≤ Υ) (he : 0 ≤ e) (heΦ : e ≤ Φ / 24) :
    2 * e + (1 + 6 * e) * ((1 - φ) * (b + (1 + b) * (1 / 4 * Φ + η₁) + (s * Υ + η₂))) ≤
      b' + (1 + b') * Φ + 2 * s * Υ := by
  have h34 : 3 / 4 * b ≤ b' := by nlinarith
  have hsΥ : 0 ≤ s * Υ := mul_nonneg hs.le hΥ
  have hA : (1 - φ) * (b + (1 + b) * (1 / 4 * Φ + η₁) + (s * Υ + η₂)) ≤
      (1 - φ) * b + ((1 + b) * (1 / 4 * Φ) + (1 + b) * η + s * Υ) := by
    have h3 : (1 + b) * η₁ + η₂ ≤ (1 + b) * η := by nlinarith
    have h4 : 0 ≤ (1 + b) * (1 / 4 * Φ + η₁) + (s * Υ + η₂) := by positivity
    nlinarith
  have hb1 : (1 - φ) * b ≤ b := by nlinarith
  have hB : (1 + 6 * e) * ((1 - φ) * b + ((1 + b) * (1 / 4 * Φ) + (1 + b) * η + s * Υ)) ≤
      (1 - φ) * b + 1 / 4 * Φ * b + 5 / 4 * ((1 + b) * (1 / 4 * Φ) + (1 + b) * η + s * Υ) := by
    have h5 : 6 * e ≤ 1 / 4 * Φ := by linarith
    have h6 : 6 * e ≤ 1 / 4 := by linarith
    have h7 : 6 * e * ((1 - φ) * b) ≤ 1 / 4 * Φ * b :=
      mul_le_mul h5 hb1 (mul_nonneg (by linarith) hb) (by positivity)
    have h8 : 0 ≤ (1 + b) * (1 / 4 * Φ) + (1 + b) * η + s * Υ := by positivity
    nlinarith
  have hC := mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ 1 + 6 * e)
  have h9 : 5 / 4 * (b * η) ≤ 3 / 4 * φ * b := by nlinarith
  have h10 : 3 / 4 * b * Φ ≤ b' * Φ := mul_le_mul_of_nonneg_right h34 hΦ
  have h11 : 0 ≤ b * Φ := mul_nonneg hb hΦ
  nlinarith

namespace Params

variable (H : Params d s φ x η K K' h₀ L ψ)
include H

lemma N_pos : (0 : ℝ) < d - 1 := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast H.three
  linarith

lemma d_le : (d : ℝ) ≤ 3 / 2 * (d - 1) := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast H.three
  linarith

lemma η_nonneg : 0 ≤ η := by
  refine le_trans ?_ H.η_ge
  have := H.x_pos
  have := H.s_pos
  have := H.ψ_nonneg 2
  positivity

lemma bb_nonneg (r : ℕ) : 0 ≤ bb s φ η r := by
  have := H.φ_pos
  have := H.φ_lt
  have := H.s_pos
  have := H.η_nonneg
  have h : 0 ≤ (1 - φ / 4) ^ r := pow_nonneg (by linarith) r
  unfold bb
  positivity

lemma bb_succ (r : ℕ) : (1 - φ / 4) * bb s φ η r + 2 * η ≤ bb s φ η (r + 1) := by
  have := H.φ_pos
  apply le_of_eq
  unfold bb
  rw [pow_succ]
  field_simp
  ring

lemma near_trivial {t : List (V d)} {v : V d} (hv : v ∉ t) : Near (msg s t v / φ) s := by
  have hs := H.s_pos
  have hφ := H.φ_pos
  have h1 := msg_le_one hs.le t v
  have h2 := msg_ge hs.le hv
  have h3 := msg_pos hs.le t v
  constructor
  · rw [div_eq_mul_inv]
    calc msg s t v * φ⁻¹ ≤ 1 * (1 + s) := mul_le_mul h1 H.low (by positivity) (by norm_num)
      _ = 1 + s := one_mul _
  · rw [inv_div, div_eq_mul_inv]
    calc φ * (msg s t v)⁻¹ ≤ 1 * (1 + s) := mul_le_mul H.φ_lt.le h2 (by positivity) (by norm_num)
      _ = 1 + s := one_mul _

omit H in
lemma card_free {u v : V d} {t : List (V d)} (hu : hammingDist u v = 1) :
    ((free (u :: t) v).card : ℝ) ≤ d - 1 ∧ (d : ℝ) - 1 - touch v t ≤ (free (u :: t) v).card := by
  have hc : (free (u :: t) v).card + (univ.filter fun i => bitFlip i v ∈ u :: t).card = d := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (p := fun i => bitFlip i v ∉ u :: t)
    simp only [not_not, card_univ, Fintype.card_fin] at this
    exact this
  obtain ⟨j, hj⟩ := RuskeySavage.adj_iff_flip.mp (show (RuskeySavage.Q d).Adj v u by
    change hammingDist v u = 1; rw [hammingDist_comm, hu])
  have h1 : 1 ≤ (univ.filter fun i => bitFlip i v ∈ u :: t).card := by
    apply card_pos.mpr
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, by rw [← hj]; exact List.mem_cons_self⟩⟩
  have h2 : (univ.filter fun i => bitFlip i v ∈ u :: t).card ≤ 1 + touch v t := by
    have hsub : (univ.filter fun i => bitFlip i v ∈ u :: t) ⊆ {j} ∪ (univ.filter fun i => bitFlip i v ∈ t) := by
      intro i hi
      rcases List.mem_cons.mp (mem_filter.mp hi).2 with h | h
      · rw [hj] at h
        simp [RuskeySavage.flip_inj_left h]
      · simp [h]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_singleton]
    gcongr
    unfold touch
    calc (univ.filter fun i => bitFlip i v ∈ t).card
        ≤ (t.filter fun u => hammingDist u v = 1).toFinset.card := by
          refine card_le_card_of_injOn (fun i => bitFlip i v) (fun i hi => ?_) (fun i _ k _ h =>
            RuskeySavage.flip_inj_left h)
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
          simp only [List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_setOf_eq]
          refine ⟨hi, ?_⟩
          rw [hammingDist_comm]
          exact RuskeySavage.adj_flip i v
      _ ≤ _ := List.toFinset_card_le _
  have h1' : (1 : ℝ) ≤ (univ.filter fun i => bitFlip i v ∈ u :: t).card := by exact_mod_cast h1
  have h2' : ((univ.filter fun i => bitFlip i v ∈ u :: t).card : ℝ) ≤ 1 + touch v t := by exact_mod_cast h2
  have hc' : ((free (u :: t) v).card : ℝ) + (univ.filter fun i => bitFlip i v ∈ u :: t).card = d := by exact_mod_cast hc
  constructor <;> linarith

/-- The averages of the two potentials after one step. -/
lemma sum_bound {b : ℝ} (hb : 0 ≤ b) {u v : V d} {t : List (V d)} (hv : v ∉ u :: t) (hu : hammingDist u v = 1)
    (hL : t.length ≤ L) :
    ∑ i ∈ free (u :: t) v, (b + (1 + b) * (24 / 100 * pot x (K + 1) (fun _ => 1) 2 (bitFlip i v) (u :: t)) +
        2 * s * (pot x K' ψ 2 (bitFlip i v) (u :: t) / x ^ K)) ≤
      (d - 1) * (b + (1 + b) * (1 / 4 * (24 / 100 * pot x (K + 1) (fun _ => 1) 2 v t) +
        24 / 100 * (x ^ 2 + 3 * x ^ (K + 1) * L)) +
        (s * (pot x K' ψ 2 v t / x ^ K) + 2 * s * ((ψ 2 * x ^ 2 + 3 * x ^ K' * L) / x ^ K))) := by
  have hN := H.N_pos
  have hx := H.x_pos
  have hs := H.s_pos
  have hvt : v ∉ t := fun h => hv (List.mem_cons_of_mem _ h)
  set I := free (u :: t) v with hI
  have hIt : ∀ i ∈ I, bitFlip i v ∉ t := fun i hi h => (mem_filter.mp hi).2 (List.mem_cons_of_mem _ h)
  have hcard : (I.card : ℝ) ≤ d - 1 := (card_free hu).1
  have hdist : ∀ i ∈ I, hammingDist u (bitFlip i v) = 2 := by
    intro i hi
    have h1 := dist_flip u v i
    rw [hu] at h1
    by_cases h : u i = v i
    · rwa [if_pos h] at h1
    · rw [if_neg h] at h1
      have := hammingDist_eq_zero.mp h1
      exact absurd (by rw [← this]; exact List.mem_cons_self) (mem_filter.mp hi).2
  have hL' : (t.length : ℝ) ≤ L := by exact_mod_cast hL
  have p1 : ∑ i ∈ I, pot x (K + 1) (fun _ => 1) 2 (bitFlip i v) (u :: t) ≤
      (d - 1) * (x ^ 2 + (1 / 4 * pot x (K + 1) (fun _ => 1) 2 v t + 3 * x ^ (K + 1) * L)) := by
    have h := pot_step H.d_le hx H.x_le H.Nx H.K_le (by omega) (ψ := fun _ => 1) (θ := 1 / 4) (fun _ => zero_le_one)
      (fun _ => le_rfl) (fun _ => by norm_num) I t 2 hvt hIt
    simp only [pot, one_mul]
    rw [sum_add_distrib, sum_congr rfl fun i hi => by
      rw [hdist i hi, min_eq_left (by have := H.K_one; omega : 2 ≤ K + 1)], sum_const, nsmul_eq_mul, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity)) (h.trans ?_)
    gcongr
  have p2 : ∑ i ∈ I, pot x K' ψ 2 (bitFlip i v) (u :: t) ≤
      (d - 1) * (ψ 2 * x ^ 2 + (1 / 2 * pot x K' ψ 2 v t + 3 * x ^ K' * L)) := by
    have h := pot_step H.d_le hx H.x_le H.Nx H.K'_le (H.K_one.trans H.KK) (θ := 1 / 2) H.ψ_nonneg H.ψ_le H.ψ_step
      I t 2 hvt hIt
    simp only [pot]
    rw [sum_add_distrib, sum_congr rfl fun i hi => by rw [hdist i hi, min_eq_left H.K'_two],
      sum_const, nsmul_eq_mul, mul_add]
    have := H.ψ_nonneg 2
    refine add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity)) (h.trans ?_)
    gcongr
  have hxK : 0 < x ^ K := pow_pos hx K
  have p2' : ∑ i ∈ I, pot x K' ψ 2 (bitFlip i v) (u :: t) / x ^ K ≤
      (d - 1) * (ψ 2 * x ^ 2 + (1 / 2 * pot x K' ψ 2 v t + 3 * x ^ K' * L)) / x ^ K := by
    rw [← sum_div]
    gcongr
  have q1 := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ (1 + b) * (24 / 100))
  have q2 := mul_le_mul_of_nonneg_left p2' (by positivity : 0 ≤ 2 * s)
  have q3 := mul_le_mul_of_nonneg_right hcard hb
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_assoc (1 + b)]
  refine (add_le_add (add_le_add q3 q1) q2).trans (le_of_eq ?_)
  field_simp
  ring

/-- **The comparison along the paths.** -/
theorem iterate (r : ℕ) : ∀ (v u : V d) (t : List (V d)), v ∉ u :: t → hammingDist u v = 1 → t.length + r ≤ L →
    Near (msg s (u :: t) v / φ) (bound s φ x η K K' ψ r v t) := by
  have hs := H.s_pos
  have hφ := H.φ_pos
  have hx := H.x_pos
  have hN := H.N_pos
  have hxK : 0 < x ^ K := pow_pos hx K
  have hd0 : (0 : ℝ) < d := by linarith
  have hx1 : x ≤ 1 := by linarith [H.x_le]
  have hΦ0 : ∀ v (t : List (V d)), 0 ≤ 24 / 100 * pot x (K + 1) (fun _ => 1) 2 v t := fun v t =>
    mul_nonneg (by norm_num) (pot_nonneg hx.le (fun _ => zero_le_one) _ _ _ _)
  have hΥ0 : ∀ v (t : List (V d)), 0 ≤ pot x K' ψ 2 v t / x ^ K := fun v t =>
    div_nonneg (pot_nonneg hx.le H.ψ_nonneg _ _ _ _) hxK.le
  induction r with
  | zero =>
    intro v u t hv hu ht
    refine (H.near_trivial hv).mono ?_
    have h1 : 2 * s ≤ bb s φ η 0 := by
      have := H.η_nonneg
      simp only [bb, pow_zero, one_mul, le_add_iff_nonneg_left]
      positivity
    have := mul_nonneg (by linarith [H.bb_nonneg 0] : 0 ≤ 1 + bb s φ η 0) (hΦ0 v t)
    have := mul_nonneg (by linarith : 0 ≤ 2 * s) (hΥ0 v t)
    unfold bound
    linarith
  | succ r ih =>
    intro v u t hv hu ht
    have hvt : v ∉ t := fun h => hv (List.mem_cons_of_mem _ h)
    rcases le_or_gt (x ^ K) (pot x K' ψ 2 v t) with hbad | hgood
    · -- an old vertex is close: the trivial bound suffices
      refine (H.near_trivial hv).mono ?_
      have h1 : 1 ≤ pot x K' ψ 2 v t / x ^ K := (one_le_div hxK).mpr hbad
      have := mul_nonneg (by linarith [H.bb_nonneg (r+1)] : 0 ≤ 1 + bb s φ η (r+1)) (hΦ0 v t)
      have := H.bb_nonneg (r+1)
      unfold bound
      nlinarith
    -- the main case
    have hdist : ∀ w ∈ t, 1 ≤ hammingDist w v := fun w hw =>
      hammingDist_pos.mpr fun e => hvt (e ▸ hw)
    have hΦ1 : 24 / 100 * pot x (K + 1) (fun _ => 1) 2 v t ≤ 1 := by
      have h := pot_large hx hx1 H.KK H.ψ_nonneg H.ψ_one v t 2 hgood hdist
      have h1 : ((h₀ - 2 : ℕ) : ℝ) * x ≤ h₀ * x := by gcongr; exact_mod_cast Nat.sub_le _ _
      have h2 : (t.length : ℝ) * x ^ (K + 1) ≤ L * x ^ (K + 1) := by gcongr; exact_mod_cast (by omega : t.length ≤ L)
      linarith [H.h₀_le, H.L_le]
    set I := free (u :: t) v with hI
    set ω := (1 - φ) / (d - 1) with hω
    have hω0 : 0 ≤ ω := div_nonneg (by linarith [H.φ_lt]) hN.le
    have hωN : ω * (d - 1) = 1 - φ := div_mul_cancel₀ _ hN.ne'
    have hωs : φ * (s / d) = ω / φ := by
      have := H.fixed
      rw [hω, eq_div_iff hφ.ne', eq_div_iff hN.ne']
      rw [← this]
      ring
    obtain ⟨hc1, hc2⟩ := card_free (t := t) hu
    rw [← hI] at hc1 hc2
    set m := (d : ℝ) - 1 - I.card with hm
    have hm0 : 0 ≤ m := by linarith
    have hmt : m ≤ touch v t := by linarith
    have htouch := touch_le_pot hx (by omega : 1 ≤ K + 1) 2 v t
    have hωm : ω * m ≤ 24 / 100 * pot x (K + 1) (fun _ => 1) 2 v t / 24 := by
      have h1 : ω ≤ 1 / (d - 1) := by rw [hω]; gcongr; linarith
      have h2 : x / 100 = 1 / ((d : ℝ) - 1) := by rw [eq_div_iff hN.ne']; linarith [H.Nx]
      calc ω * m ≤ x / 100 * touch v t := by rw [h2]; exact mul_le_mul h1 hmt hm0 (by positivity)
        _ ≤ _ := by linarith
    have hωm0 : 0 ≤ ω * m := mul_nonneg hω0 hm0
    -- the recursion
    have hstep : (msg s (u :: t) v / φ)⁻¹ = φ + ω * ∑ i ∈ I, msg s (v :: u :: t) (bitFlip i v) / φ := by
      rw [inv_div, div_eq_mul_inv, msg_step hs.le hv, ← sum_div]
      linear_combination (∑ i ∈ I, msg s (v :: u :: t) (bitFlip i v)) * hωs
    have hnear : ∀ i ∈ I, Near (msg s (v :: u :: t) (bitFlip i v) / φ) (bound s φ x η K K' ψ r (bitFlip i v) (u :: t)) := by
      intro i hi
      refine ih (bitFlip i v) v (u :: t) ?_ (RuskeySavage.adj_flip i v) (by rw [List.length_cons]; omega)
      rw [List.mem_cons, not_or]
      exact ⟨RuskeySavage.flip_ne i v, (mem_filter.mp hi).2⟩
    have hone := one_step (Y := I) (ρ := fun i => msg s (v :: u :: t) (bitFlip i v) / φ)
      (D := fun i => bound s φ x η K K' ψ r (bitFlip i v) (u :: t)) (m := m) hφ hω0 hm0
      (fun i _ => div_pos (msg_pos hs.le _ _) hφ) (fun i hi => (hnear i hi).1) (fun i hi => (hnear i hi).2)
      (by rw [hm, show (I.card : ℝ) + ((d : ℝ) - 1 - I.card) = d - 1 by ring, hωN]; ring) (by linarith)
    rw [← hstep, inv_inv] at hone
    -- the bound
    have hsum := H.sum_bound (H.bb_nonneg r) hv hu (by omega : t.length ≤ L)
    rw [← hI] at hsum
    have hS : ω * ∑ i ∈ I, bound s φ x η K K' ψ r (bitFlip i v) (u :: t) ≤
        (1 - φ) * (bb s φ η r + (1 + bb s φ η r) * (1 / 4 * (24 / 100 * pot x (K + 1) (fun _ => 1) 2 v t) +
        24 / 100 * (x ^ 2 + 3 * x ^ (K + 1) * L)) +
        (s * (pot x K' ψ 2 v t / x ^ K) + 2 * s * ((ψ 2 * x ^ 2 + 3 * x ^ K' * L) / x ^ K))) := by
      refine (mul_le_mul_of_nonneg_left hsum hω0).trans (le_of_eq ?_)
      rw [← mul_assoc, hωN]
    have hη := H.η_nonneg
    have hψ2 := H.ψ_nonneg 2
    have hreal := real_step (b' := bb s φ η (r+1)) hφ H.φ_lt hs hη H.η_le
      (by positivity : 0 ≤ 24 / 100 * (x ^ 2 + 3 * x ^ (K + 1) * L))
      (by positivity : 0 ≤ 2 * s * ((ψ 2 * x ^ 2 + 3 * x ^ K' * L) / x ^ K)) H.η_ge (H.bb_nonneg r) (H.bb_succ r)
      (hΦ0 v t) hΦ1 (hΥ0 v t) hωm0 hωm
    have htot : 2 * (ω * m) + (1 + 6 * (ω * m)) * (ω * ∑ i ∈ I, bound s φ x η K K' ψ r (bitFlip i v) (u :: t)) ≤
        bound s φ x η K K' ψ (r + 1) v t := by
      refine le_trans ?_ hreal
      gcongr
    exact ⟨hone.2.trans (by linarith), hone.1.trans (by linarith)⟩

/-- The value at the root of the tree. -/
def root (s φ : ℝ) : ℝ := (1 + s * φ)⁻¹

/-- **(3.6).** The probability that a vertex is not covered, compared with the tree. -/
theorem root_near (v : V d) : |msg s [] v - root s φ| ≤ 8 * η + (1 - φ / 4) ^ L * (2 * s) := by
  have hs := H.s_pos
  have hφ := H.φ_pos
  have hN := H.N_pos
  have hd0 : (0 : ℝ) < d := by linarith
  have hsφ : 0 < s * φ := mul_pos hs hφ
  have hr : 0 < root s φ := by unfold root; positivity
  have hr1 : root s φ < 1 := by unfold root; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hb := H.bb_nonneg L
  have hfree : free ([] : List (V d)) v = univ := by simp [free]
  have hnear : ∀ i, Near (msg s [v] (bitFlip i v) / φ) (bb s φ η L) := by
    intro i
    have h := H.iterate L (bitFlip i v) v [] (by simpa using RuskeySavage.flip_ne i v) (RuskeySavage.adj_flip i v) (by simp)
    simpa [bound, pot] using h
  set ω := (1 - root s φ) / d with hω
  have hω0 : 0 ≤ ω := div_nonneg (by linarith) hd0.le
  have hωs : root s φ * (s / d) = ω / φ := by
    rw [hω, root]
    field_simp
    ring
  have hstep : (msg s [] v / root s φ)⁻¹ = root s φ + ω * ∑ i : Fin d, msg s [v] (bitFlip i v) / φ := by
    rw [inv_div, div_eq_mul_inv, msg_step hs.le (by simp), ← sum_div, hfree]
    linear_combination (∑ i : Fin d, msg s [v] (bitFlip i v)) * hωs
  have hone := one_step (Y := (univ : Finset (Fin d))) (ρ := fun i => msg s [v] (bitFlip i v) / φ)
    (D := fun _ => bb s φ η L) (m := 0) hr hω0 le_rfl
    (fun i _ => div_pos (msg_pos hs.le _ _) hφ) (fun i _ => (hnear i).1) (fun i _ => (hnear i).2)
    (by rw [card_univ, Fintype.card_fin, add_zero, hω, div_mul_cancel₀ _ hd0.ne']; ring) (by norm_num)
  have hωd : ω * d = 1 - root s φ := div_mul_cancel₀ _ hd0.ne'
  rw [← hstep, inv_inv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc ω, hωd] at hone
  simp only [mul_zero, add_zero, zero_add, one_mul] at hone
  have hle : (1 - root s φ) * bb s φ η L ≤ bb s φ η L := by nlinarith
  have h1 : msg s [] v / root s φ ≤ 1 + bb s φ η L := hone.2.trans (by linarith)
  have h2 : (msg s [] v / root s φ)⁻¹ ≤ 1 + bb s φ η L := hone.1.trans (by linarith)
  have hm := msg_pos hs.le [] v
  rw [div_le_iff₀ hr] at h1
  rw [inv_div, div_le_iff₀ hm] at h2
  have hrφ : root s φ ≤ φ := by
    have := H.fixed
    have h3 : 1 - φ ≤ s * φ ^ 2 := by
      rw [← this]
      have : ((d : ℝ) - 1) / d ≤ 1 := (div_le_one hd0).mpr (by linarith)
      have h4 : 0 ≤ s * φ ^ 2 := by positivity
      nlinarith
    rw [root, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have hfin : root s φ * bb s φ η L ≤ 8 * η + (1 - φ / 4) ^ L * (2 * s) := by
    have hη := H.η_nonneg
    have h5 : 0 ≤ (1 - φ / 4) ^ L * (2 * s) := by
      have : 0 ≤ (1 - φ / 4) ^ L := pow_nonneg (by linarith [H.φ_lt]) L
      positivity
    unfold bb
    rw [mul_add]
    refine add_le_add ?_ (by nlinarith)
    calc root s φ * (8 * η / φ) ≤ φ * (8 * η / φ) := by gcongr
      _ = 8 * η := by field_simp
  refine le_trans ?_ hfin
  rw [abs_le]
  constructor <;> nlinarith

end Params

end GrayFine
