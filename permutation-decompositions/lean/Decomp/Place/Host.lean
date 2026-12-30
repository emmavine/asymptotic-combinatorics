module

public import Decomp.Place.Levels
public import Decomp.Host

@[expose] public section

/-!
# From the hypotheses of the criterion to the scale `n = d`

`IsHost` and `PatternLaw` are written at the scale `w = ⌈log (2 N)⌉`. The degree satisfies `w ^ a ≤ d ≤ w ^ A`, so all the hypotheses hold at the
scale `n = d`, with exponents and thresholds which depend only on `a, B, A, ρ, nn`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Filter Topology ArcMarginals Realization Realization.Slicing Decomp.Sector Decomp.Mask Decomp.Commutator

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} {I J : Finset V} {a B A ρ : ℝ} {nn : ℕ → ℕ}

/-- The sum of a row of the walk over a set containing all neighbours. -/
lemma walk_sum (hG : IsRegular G d) (d0 : 0 < d) (x : V) (J : Finset V) (hJ : ∀ y, G.Adj x y → y ∈ J) : ∑ y ∈ J, walkMatrix G d x y = 1 := by
  classical
  have e1 : ∑ y ∈ J, walkMatrix G d x y = ∑ y, walkMatrix G d x y := sum_subset (subset_univ J) fun y _ hy => by
    unfold walkMatrix; exact if_neg fun c => hy (hJ y c)
  have e2 : ∑ y, walkMatrix G d x y = #(univ.filter fun y => G.Adj x y) * (d : ℝ)⁻¹ := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_congr rfl fun y _ => by unfold walkMatrix; congr
  have e3 : #(univ.filter fun y => G.Adj x y) = d := by
    rw [← hG x, Set.ncard_eq_toFinset_card' (G.neighborSet x)]
    congr 1; ext y; simp
  rw [e1, e2, e3]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast d0.ne'
  field_simp

/-- The host has positive degree. -/
lemma host_deg_pos {w : ℕ} (H : IsHost a B A nn w G d I J) (w0 : 0 < w) (hV : 2 ≤ Fintype.card V) : 0 < d := by
  classical
  by_contra c
  have hd : d = 0 := by omega
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  obtain ⟨m, hm⟩ := H.gap (fun v => if v = x then 1 else 0) fun v => if v = x then 1 else 0
  have z : ∀ u v, walkMatrix G d u v = 0 := fun u v => by unfold walkMatrix; rw [hd]; simp
  simp only [z, zero_mul, sum_const_zero] at hm
  have p : 0 < (w : ℝ) ^ (-B) := Real.rpow_pos_of_pos (by exact_mod_cast w0) _
  have hs : ∑ v ∈ I, ((if v = x then (1 : ℝ) else 0) - m) ^ 2 + ∑ v ∈ J, ((if v = x then (1 : ℝ) else 0) - m) ^ 2 ≤ 0 := by
    by_contra q; exact absurd hm (not_le.2 (mul_pos p (not_le.1 q)))
  have s1 : 0 ≤ ∑ v ∈ I, ((if v = x then (1 : ℝ) else 0) - m) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have s2 : 0 ≤ ∑ v ∈ J, ((if v = x then (1 : ℝ) else 0) - m) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have cov : ∀ v, v ∈ I ∨ v ∈ J := fun v => by
    rcases H.shape with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl (h ▸ mem_univ v)
    · rw [h, mem_compl]; exact em _
  have e1 : ∑ v ∈ I, ((if v = x then (1 : ℝ) else 0) - m) ^ 2 = 0 := by linarith
  have e2 : ∑ v ∈ J, ((if v = x then (1 : ℝ) else 0) - m) ^ 2 = 0 := by linarith
  have eq : ∀ v, (if v = x then (1 : ℝ) else 0) = m := fun v => by
    have : ((if v = x then (1 : ℝ) else 0) - m) ^ 2 = 0 := by
      rcases cov v with h | h
      · exact (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 e1 v h
      · exact (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 e2 v h
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h1 := eq x
  have h2 := eq y
  rw [if_pos rfl] at h1
  rw [if_neg hxy.symm] at h2
  linarith

/-- The degree is at least `w ^ a`. -/
lemma host_deg_low {w : ℕ} (H : IsHost a B A nn w G d I J) (w0 : 0 < w) (hV : 2 ≤ Fintype.card V) (h0 : nn 0 ≤ w) : (w : ℝ) ^ a ≤ d := by
  classical
  have d0 := host_deg_pos H w0 hV
  have wr : (0 : ℝ) < w := by exact_mod_cast w0
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  -- an edge from `I` to `J`
  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v, u ∈ I ∧ v ∈ J ∧ G.Adj u v := by
    have hn : (G.neighborSet x).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro e
      have := H.regular x; rw [e] at this; simp at this; omega
    obtain ⟨y, hy⟩ := hn
    rcases H.shape with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, y, by simp [h1], by simp [h2], hy⟩
    · by_cases hx : x ∈ I
      · exact ⟨x, y, hx, (h2 x y hy).1 hx, hy⟩
      · exact ⟨y, x, (h2 y x hy.symm).2 (by rw [h1, mem_compl]; exact hx), by rw [h1, mem_compl]; exact hx, hy.symm⟩
  have h1 := H.dispersion 0 h0 {u} (singleton_subset_iff.2 hu) {v} (singleton_subset_iff.2 hv) (by simp) (by simp) (fun _ => 1) fun _ => 1
  have e : walkMatrix G d u v = (d : ℝ)⁻¹ := by unfold walkMatrix; exact if_pos huv
  simp only [sum_singleton, mul_one, one_pow, e] at h1
  have dr : (0 : ℝ) < d := by exact_mod_cast d0
  have h2 := (sq_le_sq₀ (inv_nonneg.2 dr.le) (Real.rpow_nonneg wr.le _)).1 h1
  rw [Real.rpow_neg wr.le] at h2
  exact (inv_le_inv₀ dr (Real.rpow_pos_of_pos wr _)).1 h2

/-- The new thresholds. -/
def nnd (A : ℝ) (nn : ℕ → ℕ) (C : ℕ) : ℕ := ⌈(nn ⌈A * C⌉₊ : ℝ) ^ A⌉₊

/-- The new dispersion exponent. -/
def ad (a A ρ : ℝ) : ℝ := min (min a ρ / A) (1 / 4)

lemma ad_pos (ha : 0 < a) (hA : 1 ≤ A) (hρ : 0 < ρ) : 0 < ad a A ρ := lt_min (div_pos (lt_min ha hρ) (by linarith)) (by norm_num)

/-- Powers of `w` are bounded by powers of `d`. -/
lemma pow_change {w : ℕ} (w0 : 0 < w) (hA : 1 ≤ A) (d0 : 0 < d) (hd : (d : ℝ) ≤ (w : ℝ) ^ A) {x y : ℝ} (hx : 0 ≤ x) (hxy : y ≤ x / A) : (w : ℝ) ^ (-x) ≤ (d : ℝ) ^ (-y) := by
  have wr : (0 : ℝ) < w := by exact_mod_cast w0
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast d0
  have A0 : 0 < A := by linarith
  have h1 : (d : ℝ) ^ (x / A) ≤ (w : ℝ) ^ x := by
    refine (Real.rpow_le_rpow (by linarith) hd (div_nonneg hx A0.le)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul wr.le]; congr 1; field_simp
  have h2 : (d : ℝ) ^ y ≤ (w : ℝ) ^ x := (Real.rpow_le_rpow_of_exponent_le d1 hxy).trans h1
  rw [Real.rpow_neg wr.le, Real.rpow_neg (by linarith)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h2

/-- **The basic sector at the scale `d`.** -/
theorem host_sector {w : ℕ} (H : IsHost a B A nn w G d I J) (ha : 0 < a) (hB : 0 ≤ B) (hA : 1 ≤ A) (hρ : 0 < ρ) (w1 : 1 ≤ w) (hV : 2 ≤ Fintype.card V)
    (hw : Real.log (2 * Fintype.card V) ≤ w) (h0 : nn 0 ≤ w) : IsSector (ad a A ρ) (B / a) (1 / a) 1 (nnd A nn) d (blk G d I J) := by
  classical
  have w0 : 0 < w := w1
  have wr : (1 : ℝ) ≤ w := by exact_mod_cast w1
  have d0 := host_deg_pos H w0 hV
  have dr : (0 : ℝ) < d := by exact_mod_cast d0
  have low := host_deg_low H w0 hV h0
  have A0 : 0 < A := by linarith
  have wd : (w : ℝ) ≤ (d : ℝ) ^ (1 / a) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) a) low (by positivity))
    rw [← Real.rpow_mul (by linarith), mul_one_div_cancel ha.ne', Real.rpow_one]
  have nI : ∀ x ∈ I, ∀ y, G.Adj x y → y ∈ J := fun x hx y h => by
    rcases H.shape with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2]; exact mem_univ _
    · exact (h2 x y h).1 hx
  have nJ : ∀ y ∈ J, ∀ x, G.Adj y x → x ∈ I := fun y hy x h => by
    rcases H.shape with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [h1]; exact mem_univ _
    · exact (h2 x y h.symm).2 hy
  refine ⟨⟨⟨fun x y => walk_nonneg G d x y, fun x => ?_, fun y => ?_⟩, fun f => ?_, ?_, fun C hC S T hS hT f g => ?_⟩, fun x y h => ?_⟩
  · unfold blk; rw [sum_coe_sort J fun y => walkMatrix G d x y]; exact walk_sum H.regular d0 x J (nI x x.2)
  · unfold blk; rw [sum_coe_sort I fun x => walkMatrix G d x y]
    rw [sum_congr rfl fun x _ => walk_symm G d x y]; exact walk_sum H.regular d0 y I (nJ y y.2)
  · obtain ⟨m, hm⟩ := H.gap (fun v => if h : v ∈ I then f (.inl ⟨v, h⟩) else 0) fun v => if h : v ∈ J then f (.inr ⟨v, h⟩) else 0
    refine ⟨m, le_trans ?_ (hm.trans (le_of_eq ?_))⟩
    · rw [Fintype.sum_sum_type]
      have e1 : ∑ x ∈ I, ((if h : x ∈ I then f (.inl ⟨x, h⟩) else 0) - m) ^ 2 = ∑ x : I, (f (.inl x) - m) ^ 2 := by
        rw [← sum_coe_sort I]; exact sum_congr rfl fun x _ => by rw [dif_pos x.2]
      have e2 : ∑ x ∈ J, ((if h : x ∈ J then f (.inr ⟨x, h⟩) else 0) - m) ^ 2 = ∑ x : J, (f (.inr x) - m) ^ 2 := by
        rw [← sum_coe_sort J]; exact sum_congr rfl fun x _ => by rw [dif_pos x.2]
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
      rw [Real.rpow_neg dr.le, Real.rpow_neg (by linarith)]
      refine inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) ((Real.rpow_le_rpow (by linarith) wd hB).trans (le_of_eq ?_))
      rw [← Real.rpow_mul dr.le]; congr 1; ring
    · unfold En blk
      rw [← sum_coe_sort I]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_coe_sort J]
      exact sum_congr rfl fun y _ => by rw [dif_pos x.2, dif_pos y.2]
  · have N0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have h1 : (2 * Fintype.card V : ℝ) ≤ Real.exp w := by rw [← Real.exp_log (by linarith : (0 : ℝ) < 2 * Fintype.card V)]; exact Real.exp_le_exp.2 hw
    have h2 : Fintype.card (I ⊕ J) ≤ 2 * Fintype.card V := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have := card_le_univ I; have := card_le_univ J; omega
    calc (Fintype.card (I ⊕ J) : ℝ) ≤ 2 * Fintype.card V := by exact_mod_cast h2
      _ ≤ Real.exp w := h1
      _ ≤ _ := Real.exp_le_exp.2 wd
  · -- dispersion
    have wE : nn ⌈A * C⌉₊ ≤ w := by
      by_contra q
      have q1 : (w : ℝ) < nn ⌈A * C⌉₊ := by exact_mod_cast not_le.1 q
      have q2 : (nn ⌈A * C⌉₊ : ℝ) ^ A ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hC)
      have q3 := Real.rpow_lt_rpow (by linarith) q1 A0
      linarith [H.degree]
    have big : (d : ℝ) ^ C ≤ (w : ℝ) ^ ⌈A * C⌉₊ := by
      calc (d : ℝ) ^ C ≤ ((w : ℝ) ^ A) ^ C := pow_le_pow_left₀ dr.le H.degree C
        _ = (w : ℝ) ^ (A * C) := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
        _ ≤ (w : ℝ) ^ ((⌈A * C⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le wr (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    have h1 := H.dispersion _ wE (S.map ⟨Subtype.val, Subtype.val_injective⟩) (fun v hv => by obtain ⟨x, -, rfl⟩ := mem_map.1 hv; exact x.2)
      (T.map ⟨Subtype.val, Subtype.val_injective⟩) (fun v hv => by obtain ⟨x, -, rfl⟩ := mem_map.1 hv; exact x.2) (by rw [card_map]; exact hS.trans big) (by rw [card_map]; exact hT.trans big)
      (fun v => if h : v ∈ I then f ⟨v, h⟩ else 0) fun v => if h : v ∈ J then g ⟨v, h⟩ else 0
    simp only [sum_map, Function.Embedding.coeFn_mk, coe_mem, dite_true, Subtype.coe_eta] at h1
    refine h1.trans ?_
    have h2 : (w : ℝ) ^ (-a) ≤ (d : ℝ) ^ (-ad a A ρ) := pow_change w0 hA d0 H.degree ha.le ((min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) A0.le))
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ w) (-a)
    gcongr
  · have : G.Adj x y := by by_contra c; exact h (if_neg c)
    unfold blk walkMatrix
    rw [if_pos this, Real.rpow_neg_one]

variable {ν : (Vertex → V) → ℝ}

/-- A smaller power is allowed in the transport. -/
lemma transport_mono {W : V → V → ℝ} {I J : Finset V} {s s' : ℝ} {b : V → ℝ} (hW : ∀ x y, 0 ≤ W x y) (h : s ≤ s') (H : TransportRows W I J s b) : TransportRows W I J s' b := by
  obtain ⟨F, h1, h2, h3⟩ := H
  exact ⟨F, fun x hx y hy => (h1 x hx y hy).trans (mul_le_mul_of_nonneg_right h (hW x y)), h2, h3⟩

lemma arc_connected (p q : Vertex) : Relation.EqvGen commutator.Arc p q := commutator_connected p q

/-- The two exponent comparisons used below. -/
lemma law_pows {w : ℕ} (H : IsHost a B A nn w G d I J) (ha : 0 < a) (hA : 1 ≤ A) (hρ : 0 < ρ) (w1 : 1 ≤ w) (hV : 2 ≤ Fintype.card V) :
    (w : ℝ) ^ (-a) ≤ (d : ℝ) ^ (-ad a A ρ) ∧ (w : ℝ) ^ (-ρ) ≤ (d : ℝ) ^ (-ad a A ρ) := by
  have d0 := host_deg_pos H w1 hV
  have A0 : 0 < A := by linarith
  exact ⟨pow_change w1 hA d0 H.degree ha.le ((min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) A0.le)),
    pow_change w1 hA d0 H.degree hρ.le ((min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) A0.le))⟩

/-- **One part**: `I = J = V`, one side. -/
theorem host_one {w : ℕ} (H : IsHost a B A nn w G d univ univ) (P : PatternLaw a A ρ w G d univ univ ν) (ha : 0 < a) (hB : 0 ≤ B) (hA : 1 ≤ A) (hρ : 0 < ρ) (w1 : 1 ≤ w)
    (hV : 2 ≤ Fintype.card V) (hw : Real.log (2 * Fintype.card V) ≤ w) (h0 : nn 0 ≤ w) :
    Frame (ad a A ρ) (B / a) (1 / a) 1 (nnd A nn) d G d (Fintype.card V) (fun _ : V => ()) () () univ univ ∧
      CopyLaw (ad a A ρ) A d G d (Fintype.card V) (fun _ : V => ()) () () univ univ commutator.Arc (fun _ => ()) ν := by
  have d0 := host_deg_pos H w1 hV
  obtain ⟨p1, p2⟩ := law_pows H ha hA hρ w1 hV
  have sym : (fun y x => walkMatrix G d x y) = walkMatrix G d := funext fun y => funext fun x => walk_symm G d x y
  have tr : ∀ p, TransportRows (walkMatrix G d) univ univ ((d : ℝ) ^ (-ad a A ρ)) fun x => Fintype.card V * prob ν (fun φ => φ p = x) - 1 := fun p => by
    refine transport_mono (walk_nonneg G d) p2 ?_
    rcases Nat.even_or_odd (commutator.stage p) with h | h
    · have := P.uniform_even p h; rwa [card_univ] at this
    · have := P.uniform_odd p h; rwa [card_univ, sym] at this
  refine ⟨⟨H.regular, d0, by rw [Real.rpow_one], by omega, fun s => by simp, by simp, by simp, by simp, by simp, by simp, host_sector H ha hB hA hρ w1 hV hw h0⟩,
    ⟨P.nonneg, P.sum_one, P.injective, P.edge, by simp, arc_connected, fun p q hpq x y => (P.partner p q hpq x y).trans (mul_le_mul_of_nonneg_right p1 ?_),
      fun p q h x y => by have := P.arcs p q h x y; rwa [card_univ] at this, fun p _ => tr p, fun p _ => by rw [sym]; exact tr p⟩⟩
  unfold prob; exact sum_nonneg fun φ _ => by split_ifs; exacts [P.nonneg φ, le_rfl]

/-- **Two parts**: the even stages on the side `true`, which is `I`. -/
theorem host_two {w : ℕ} (H : IsHost a B A nn w G d I J) (hsh : J = Iᶜ ∧ ∀ x y, G.Adj x y → (x ∈ I ↔ y ∈ J)) (P : PatternLaw a A ρ w G d I J ν) (ha : 0 < a) (hB : 0 ≤ B)
    (hA : 1 ≤ A) (hρ : 0 < ρ) (w1 : 1 ≤ w) (hV : 2 ≤ Fintype.card V) (hw : Real.log (2 * Fintype.card V) ≤ w) (h0 : nn 0 ≤ w) :
    #J = #I ∧ Frame (ad a A ρ) (B / a) (1 / a) 1 (nnd A nn) d G d #I (fun v => decide (v ∈ I)) true false I J ∧
      CopyLaw (ad a A ρ) A d G d #I (fun v => decide (v ∈ I)) true false I J commutator.Arc (fun ζ => decide (Even (commutator.stage ζ))) ν := by
  classical
  obtain ⟨hJ, hadj⟩ := hsh
  have d0 := host_deg_pos H w1 hV
  obtain ⟨p1, p2⟩ := law_pows H ha hA hρ w1 hV
  have sec := host_sector H ha hB hA hρ w1 hV hw h0
  have cIJ : #J = #I := by
    have := card_eq_of_bistochastic sec.bisto
    rw [Fintype.card_coe, Fintype.card_coe] at this; omega
  have mJ : ∀ v, v ∈ J ↔ v ∉ I := fun v => by rw [hJ, mem_compl]
  have I0 : 0 < #I := by
    have h1 : #I + #J = Fintype.card V := by rw [hJ]; exact card_add_card_compl I
    omega
  refine ⟨cIJ, ⟨H.regular, d0, by rw [Real.rpow_one], I0, fun s => ?_, by simp, fun v => by simp [mJ], fun v => by rw [mJ]; exact em _,
      fun x y h hx => (hadj x y h).1 hx, fun x y h hx => (hadj y x h.symm).2 hx, sec⟩,
    ⟨P.nonneg, P.sum_one, P.injective, P.edge, fun φ hφ p => ?_, arc_connected, fun p q hpq x y => (P.partner p q hpq x y).trans (mul_le_mul_of_nonneg_right p1 ?_),
      P.arcs, fun p hp => transport_mono (walk_nonneg G d) p2 (P.uniform_even p (by simpa using hp)), fun p hp => ?_⟩⟩
  · cases s
    · rw [← cIJ]; congr 1; ext v; simp [mJ]
    · congr 1; ext v; simp
  · rcases Nat.even_or_odd (commutator.stage p) with h | h
    · simp [h, P.even φ hφ p h]
    · have h1 := (mJ _).1 (P.odd φ hφ p h)
      have h2 : ¬ Even (commutator.stage p) := Nat.not_even_iff_odd.2 h
      simp [h1, h2]
  · unfold prob; exact sum_nonneg fun φ _ => by split_ifs; exacts [P.nonneg φ, le_rfl]
  · have h : Odd (commutator.stage p) := Nat.not_even_iff_odd.1 (by simpa using hp)
    have := P.uniform_odd p h
    rw [cIJ] at this
    exact transport_mono (fun y x => walk_nonneg G d x y) p2 this

/-- For many vertices, the scale is large and so is the degree. -/
theorem scale_large (ha : 0 < a) (n₀ : ℕ) : ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N₀ ≤ Fintype.card V →
    IsHost a B A nn (scale V) G d I J → 2 ≤ Fintype.card V ∧ 1 ≤ scale V ∧ Real.log (2 * Fintype.card V) ≤ scale V ∧ nn 0 ≤ scale V ∧ n₀ ≤ d := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((ev_ge (n₀ : ℝ) ha).and (eventually_ge_atTop (max 1 (nn 0))))
  refine ⟨max 2 ⌈Real.exp k⌉₊, fun V _ _ G d I J hN H => ?_⟩
  have h2 : 2 ≤ Fintype.card V := (le_max_left _ _).trans hN
  have h3 : Real.exp k ≤ Fintype.card V := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hs : Real.log (2 * Fintype.card V) ≤ scale V := Nat.le_ceil _
  have hks : k ≤ scale V := by
    have h4 : (k : ℝ) ≤ Real.log (2 * Fintype.card V) := by
      rw [Real.le_log_iff_exp_le (by have := Real.exp_pos (k : ℝ); linarith)]
      have := Real.exp_pos (k : ℝ); linarith
    exact_mod_cast h4.trans hs
  obtain ⟨a1, a2⟩ := hk _ hks
  have w1 : 1 ≤ scale V := (le_max_left _ _).trans a2
  have w2 : nn 0 ≤ scale V := (le_max_right _ _).trans a2
  exact ⟨h2, w1, hs, w2, by exact_mod_cast a1.trans (host_deg_low H w1 h2 w2)⟩

end

end Decomp.Place
