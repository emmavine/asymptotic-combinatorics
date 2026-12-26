module

public import Resolutions.Statement
public import Resolutions.Final.Main
public import Resolutions.Core.Resources

/-!
# Prescribed lines (remark after Theorem B of the article)

The prescribed blocks are removed, and the points on the blocks `F i` become gaps of the class `i`.
-/

@[expose] public section

namespace Resolutions.PrescribedP

open Finset
open scoped Classical

variable {W ι : Type} [AddCommGroup W] [Fintype W] [Fintype ι]

/-! ## The reduction -/

section Reduction

variable {K K₀ : ℕ} {V : Finset W} {E : Finset (Finset W)} {F : ι → Finset (Finset W)}

/-- The blocks which are not prescribed. -/
noncomputable def EE (E : Finset (Finset W)) (F : ι → Finset (Finset W)) : Finset (Finset W) := E \ univ.biUnion F

/-- The points on the blocks of `F i`. -/
noncomputable def UU (F : ι → Finset (Finset W)) (i : ι) : Finset W := (F i).biUnion id

theorem mem_UU {i : ι} {v : W} : v ∈ UU F i ↔ ∃ t ∈ F i, v ∈ t := by simp [UU]

theorem mem_EE {t : Finset W} : t ∈ EE E F ↔ t ∈ E ∧ ∀ i, t ∉ F i := by simp [EE]

variable (P : Prescribed K E F)
include P

theorem one {i : ι} {v : W} {t t' : Finset W} (h : t ∈ F i) (h' : t' ∈ F i) (hv : v ∈ t) (hv' : v ∈ t') : t = t' := by
  by_contra ne
  exact disjoint_left.1 (P.matching i t h t' h' ne) hv hv'

theorem idx {i j : ι} {t : Finset W} (h : t ∈ F i) (h' : t ∈ F j) : i = j := by
  by_contra ne
  exact disjoint_left.1 (P.disj i j ne) h h'

theorem deg_F (i : ι) (v : W) : deg (F i) v = if v ∈ UU F i then 1 else 0 := by
  split_ifs with h
  · refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 (Inst.deg_ne.2 (mem_UU.1 h)))
    refine card_le_one.2 fun t ht t' ht' => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨h3, h4⟩ := mem_filter.1 ht'
    exact one P h1 h3 h2 h4
  · by_contra q
    exact h (mem_UU.2 (Inst.deg_ne.1 q))

theorem deg_union (v : W) : deg (univ.biUnion F) v = (univ.filter fun i => v ∈ UU F i).card := by
  rw [Cor.deg_biUnion P.disj, card_filter]
  exact sum_congr rfl fun i _ => deg_F P i v

theorem union_le (v : W) : deg (univ.biUnion F) v ≤ K := by
  refine le_trans (le_of_eq ?_) (P.point_le v)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold deg
  congr 1
  ext t
  simp only [mem_filter, mem_biUnion, mem_univ, true_and]
  exact and_comm

theorem deg_EE (v : W) : deg (EE E F) v + deg (univ.biUnion F) v = deg E v :=
  Cor.deg_sdiff (biUnion_subset.2 fun i _ => P.sub i) v

theorem system (S : ZeroSumSystem K₀ V E) : ZeroSumSystem (K₀ + 3 * K) V (EE E F) := by
  refine ⟨fun t ht => S.triple t (mem_EE.1 ht).1, S.points.trans (Nat.le_add_right _ _), fun v hv => ?_, S.two.imp (fun h => ?_) id⟩
  · have h1 := S.degree v hv
    have h2 := deg_EE P v
    have h3 := union_le P v
    omega
  · refine le_trans (le_of_eq ?_) (h.trans (Nat.le_add_right _ _))
    congr!

theorem gaps (S : ZeroSumSystem K₀ V E) (hd : ∀ v ∈ V, deg E v = Fintype.card ι) : Gaps (K₀ + 3 * K) V (EE E F) (UU F) := by
  refine ⟨fun i v hv => ?_, fun i => ?_, fun v hv => ?_, fun v _ => ?_⟩
  · obtain ⟨t, ht, h⟩ := mem_UU.1 hv
    exact (S.triple t (P.sub i ht)).1 h
  · refine (card_biUnion_le_card_mul _ _ 3 fun t ht => ((S.triple t (P.sub i ht)).2.1).le).trans ?_
    have := P.size i
    omega
  · rw [← hd v hv, ← deg_EE P v, deg_union P v, add_comm]
  · rw [← deg_union P v]
    exact (union_le P v).trans (by omega)

theorem balanced (S : ZeroSumSystem K₀ V E) (b : Balanced V) (i : ι) : Balanced (V \ UU F i) := by
  have sub : UU F i ⊆ V := fun v hv => by
    obtain ⟨t, ht, h⟩ := mem_UU.1 hv
    exact (S.triple t (P.sub i ht)).1 h
  have dis : ∀ t ∈ F i, ∀ t' ∈ F i, t ≠ t' → Disjoint (id t) (id t') := P.matching i
  constructor
  · rw [card_sdiff_of_subset sub]
    refine Nat.dvd_sub b.1 ?_
    unfold UU
    rw [card_biUnion dis]
    exact dvd_sum fun t ht => by rw [id, (S.triple t (P.sub i ht)).2.1]
  · have h1 := sum_sdiff (f := fun v : W => v) sub
    have h2 : ∑ v ∈ UU F i, v = 0 := by
      unfold UU
      rw [sum_biUnion dis]
      exact sum_eq_zero fun t ht => (S.triple t (P.sub i ht)).2.2
    rw [h2, add_zero] at h1
    exact h1.trans b.2

theorem count_eq (S : ZeroSumSystem K₀ V E) : numPrescribed V E F = numFamilies (EE E F) fun i => V \ UU F i := by
  have sub : ∀ {t}, t ∈ EE E F → t ∈ E := fun h => (mem_EE.1 h).1
  have out : ∀ {t}, t ∈ E → t ∉ EE E F → ∃ i, t ∈ F i := fun {t} h h' => by
    by_contra q
    push Not at q
    exact h' (mem_EE.2 ⟨h, q⟩)
  unfold numPrescribed numFamilies
  refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨fun t => f.1 ⟨t.1, sub t.2⟩, fun i v => ⟨fun hv => ?_, fun hv t hi h => ?_⟩⟩)
    ⟨fun f g e => ?_, ?_⟩)
  · obtain ⟨hV, hU⟩ := mem_sdiff.1 hv
    obtain ⟨t, ⟨h1, h2⟩, u⟩ := (f.2.1 i v).1 hV
    have ht : t.1 ∈ EE E F := by
      by_contra q
      obtain ⟨j, hj⟩ := out t.2 q
      have : j = i := (f.2.2 j t hj).symm.trans h1
      exact hU (mem_UU.2 ⟨t.1, this ▸ hj, h2⟩)
    exact ⟨⟨t.1, ht⟩, ⟨h1, h2⟩, fun s hs => Subtype.ext (by
      have := congrArg Subtype.val (u ⟨s.1, sub s.2⟩ hs)
      exact this)⟩
  · have hV : v ∈ V := (S.triple t.1 (sub t.2)).1 h
    have hU : v ∈ UU F i := by
      by_contra q
      exact hv (mem_sdiff.2 ⟨hV, q⟩)
    obtain ⟨s, hs, hs'⟩ := mem_UU.1 hU
    have := ((f.2.1 i v).1 hV).unique (y₁ := ⟨t.1, sub t.2⟩) (y₂ := ⟨s, P.sub i hs⟩) ⟨hi, h⟩ ⟨f.2.2 i _ hs, hs'⟩
    have e : t.1 = s := congrArg Subtype.val this
    exact (mem_EE.1 t.2).2 i (e ▸ hs)
  · refine Subtype.ext (funext fun t => ?_)
    by_cases h : t.1 ∈ EE E F
    · exact congrFun (congrArg Subtype.val e) ⟨t.1, h⟩
    · obtain ⟨i, hi⟩ := out t.2 h
      rw [f.2.2 i t hi, g.2.2 i t hi]
  · rintro ⟨g, hg⟩
    choose own hown using fun t : {t : {t // t ∈ E} // t.1 ∉ EE E F} => out t.1.2 t.2
    set f : {t // t ∈ E} → ι := fun t => if h : t.1 ∈ EE E F then g ⟨t.1, h⟩ else own ⟨t, h⟩ with hf
    have fin : ∀ t (h : t.1 ∈ EE E F), f t = g ⟨t.1, h⟩ := fun t h => dif_pos h
    have fout : ∀ i, ∀ t : {t // t ∈ E}, t.1 ∈ F i → f t = i := fun i t ht => by
      have h : t.1 ∉ EE E F := fun q => (mem_EE.1 q).2 i ht
      exact (dif_neg h).trans (idx P (hown ⟨t, h⟩) ht)
    have back : ∀ t : {t // t ∈ E}, t.1 ∉ EE E F → t.1 ∈ F (f t) := fun t h => by
      have e : f t = own ⟨t, h⟩ := dif_neg h
      rw [e]; exact hown ⟨t, h⟩
    refine ⟨⟨f, fun i v => ⟨fun hV => ?_, fun hV t _ h => hV ((S.triple t.1 t.2).1 h)⟩, fout⟩, Subtype.ext (funext fun t => fin ⟨t.1, sub t.2⟩ t.2)⟩
    by_cases hv : v ∈ UU F i
    · obtain ⟨t, ht, h⟩ := mem_UU.1 hv
      refine ⟨⟨t, P.sub i ht⟩, ⟨fout i _ ht, h⟩, fun s hs => Subtype.ext ?_⟩
      by_cases q : s.1 ∈ EE E F
      · exact absurd hs.2 ((hg i v).2 (fun z => (mem_sdiff.1 z).2 hv) ⟨s.1, q⟩ ((fin s q).symm.trans hs.1))
      · have := back s q
        rw [show f s = i from hs.1] at this
        exact one P this ht hs.2 h
    · obtain ⟨t, ⟨h1, h2⟩, u⟩ := (hg i v).1 (mem_sdiff.2 ⟨hV, hv⟩)
      refine ⟨⟨t.1, sub t.2⟩, ⟨(fin ⟨t.1, sub t.2⟩ t.2).trans h1, h2⟩, fun s hs => Subtype.ext ?_⟩
      by_cases q : s.1 ∈ EE E F
      · have := congrArg Subtype.val (u ⟨s.1, q⟩ ⟨(fin s q).symm.trans hs.1, hs.2⟩)
        exact this
      · have := back s q
        rw [show f s = i from hs.1] at this
        exact absurd (mem_UU.2 ⟨s.1, this, hs.2⟩) hv

/-- Few blocks are prescribed. -/
theorem card_EE : E.card ≤ (EE E F).card + K * Fintype.card ι := by
  have h1 := card_sdiff_add_card_eq_card (biUnion_subset.2 fun i (_ : i ∈ univ) => P.sub i)
  have h2 := card_biUnion_le_card_mul (univ : Finset ι) F K fun i _ => P.size i
  rw [card_univ, mul_comm] at h2
  unfold EE
  omega

end Reduction

/-! ## The estimate -/

/-- From `|E'|` blocks and `log (n / 2)` to `N (N - 1) / 6` blocks and `log (N / 2)`. -/
theorem convert_estimate {c C₀ : ℝ} (c0 : 0 < c) {K n N e e' R : ℕ} (N3 : 3 ≤ N) (nN : N ≤ n) (nN' : n ≤ N + 1)
    (he : 6 * e = N * (N - 1)) (le : e' ≤ e) (ge : e ≤ e' + K * N)
    (h : |Real.log R - e' * (Real.log (n / 2) - 3)| ≤ C₀ * (n : ℝ) ^ (2 - c)) :
    Estimate (min c (1 / 2)) (4 * max C₀ 0 + 5 * K + 1) N R := by
  have N3' : (3 : ℝ) ≤ N := by exact_mod_cast N3
  have Np : (0 : ℝ) < N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  have n1 : (N : ℝ) ≤ n := by exact_mod_cast nN
  have n2 : (n : ℝ) ≤ N + 1 := by exact_mod_cast nN'
  have np : (0 : ℝ) < n := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have he' : (e : ℝ) = N * (N - 1) / 6 := by
    have h1 : (6 * e : ℝ) = N * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast he
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
    linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min c (1 / 2) := ⟨_, rfl⟩
  have γ1 : γ ≤ c := by rw [hγ]; exact min_le_left _ _
  have γ2 : γ ≤ 1 / 2 := by rw [hγ]; exact min_le_right _ _
  have γ0 : 0 < γ := by rw [hγ]; exact lt_min c0 (by norm_num)
  rw [← hγ]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt N := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 Np
  have rr : r * r = N := by rw [hr]; exact Real.mul_self_sqrt Np.le
  have r1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 N1
  have pow : (N : ℝ) * r ≤ (N : ℝ) ^ (2 - γ) := by
    have e1 : (N : ℝ) * r = (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_one_add' Np.le (by norm_num)]; norm_num
    rw [e1]; exact Real.rpow_le_rpow_of_exponent_le N1 (by linarith)
  have main : C₀ * (n : ℝ) ^ (2 - c) ≤ 4 * max C₀ 0 * (N : ℝ) ^ (2 - γ) := by
    have a1 : (n : ℝ) ^ (2 - c) ≤ (n : ℝ) ^ (2 - γ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have a2 : (n : ℝ) ^ (2 - γ) ≤ (2 * N) ^ (2 - γ) := Real.rpow_le_rpow np.le (by linarith) (by linarith)
    have a3 : ((2 : ℝ) * N) ^ (2 - γ) ≤ 4 * (N : ℝ) ^ (2 - γ) := by
      rw [Real.mul_rpow (by norm_num) Np.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg Np.le _)
      calc (2 : ℝ) ^ (2 - γ) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    calc C₀ * (n : ℝ) ^ (2 - c) ≤ max C₀ 0 * (n : ℝ) ^ (2 - c) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg np.le _)
      _ ≤ max C₀ 0 * (4 * (N : ℝ) ^ (2 - γ)) := mul_le_mul_of_nonneg_left ((a1.trans a2).trans a3) (le_max_right _ _)
      _ = _ := by ring
  -- the logarithms
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (n / 2) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log (N / 2) := ⟨_, rfl⟩
  rw [← hx] at h
  have x0 : 0 ≤ x := by rw [hx]; exact Real.log_nonneg (by linarith)
  have x1 : x ≤ 2 * r := by
    have a1 : x ≤ Real.log (r * r) := by rw [hx, rr]; exact Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul r0.ne' r0.ne'] at a1
    linarith [Real.log_le_sub_one_of_pos r0]
  have yx : y ≤ x := by rw [hx, hy]; exact Real.log_le_log (by linarith) (by linarith)
  have xy : x - y ≤ 1 / N := by
    rw [hx, hy, ← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : (n : ℝ) / 2 / (N / 2) - 1 = (n - N) / N := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) Np.le
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ e - e' := by have : (e' : ℝ) ≤ e := by exact_mod_cast le
                                   linarith
  have d1 : (e : ℝ) - e' ≤ K * N := by have : (e : ℝ) ≤ e' + K * N := by exact_mod_cast ge
                                       linarith
  have b1 : |((e : ℝ) - e') * (x - 3)| ≤ 5 * K * (N * r) := by
    rw [abs_mul, abs_of_nonneg d0]
    have q : |x - 3| ≤ 5 * r := abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ (K * N) * (5 * r) := mul_le_mul d1 q (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have b2 : |(e : ℝ) * (x - y)| ≤ N * r := by
    rw [abs_of_nonneg (mul_nonneg e0 (by linarith))]
    have q : (e : ℝ) ≤ N * N := by rw [he']; nlinarith
    calc (e : ℝ) * (x - y) ≤ (N * N) * (1 / N) := mul_le_mul q xy (by linarith) (by positivity)
      _ = N * 1 := by field_simp
      _ ≤ N * r := mul_le_mul_of_nonneg_left r1 Np.le
  have split : Real.log R - e * (y - 3) = (Real.log R - e' * (x - 3)) + (-(((e : ℝ) - e') * (x - 3)) + e * (x - y)) := by ring
  unfold Estimate
  rw [← he', ← hy, split]
  refine (abs_add_le _ _).trans ?_
  have t := abs_add_le (-(((e : ℝ) - e') * (x - 3))) (e * (x - y))
  rw [abs_neg] at t
  have k : (5 * (K : ℝ) + 1) * (N * r) ≤ (5 * K + 1) * (N : ℝ) ^ (2 - γ) := mul_le_mul_of_nonneg_left pow (by positivity)
  have g : (4 * max C₀ 0 + 5 * K + 1) * (N : ℝ) ^ (2 - γ) = 4 * max C₀ 0 * (N : ℝ) ^ (2 - γ) + (5 * K + 1) * (N : ℝ) ^ (2 - γ) := by ring
  rw [g]
  linarith

/-! ## The two geometries -/

/-- What is used about a geometry with `N` points in a group of order `N` or `N + 1`. -/
structure Geom {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] (V : Finset W) (N : ℕ) : Prop where
  card : V.card = N
  le : N ≤ Fintype.card W
  ge : Fintype.card W ≤ N + 1
  sys : ZeroSumSystem 2 V (zeroTriples V)
  deg : ∀ v ∈ V, 2 * deg (zeroTriples V) v + 1 = N
  bal : Balanced V

omit [Fintype ι] in
theorem of_geom {c C₀ : ℝ} (c0 : 0 < c) {K : ℕ} [DecidableEq W] {V : Finset W} {N : ℕ} (N3 : 3 ≤ N) (g : Geom V N) [Fintype ι]
    (hι : 2 * Fintype.card ι + 1 = N) {F : ι → Finset (Finset W)} (P : Prescribed K (zeroTriples V) F)
    (h : ∀ (E : Finset (Finset W)) (U : ι → Finset W), ZeroSumSystem (2 + 3 * K) V E → Gaps (2 + 3 * K) V E U →
      (∀ i, Balanced (V \ U i)) → 0 < numFamilies E (fun i => V \ U i) ∧
        |Real.log (numFamilies E fun i => V \ U i) - E.card * (Real.log (Fintype.card W / 2) - 3)| ≤
          C₀ * (Fintype.card W : ℝ) ^ (2 - c)) :
    0 < numPrescribed V (zeroTriples V) F ∧ Estimate (min c (1 / 2)) (4 * max C₀ 0 + 5 * K + 1) N (numPrescribed V (zeroTriples V) F) := by
  have inst : ‹DecidableEq W› = fun a b : W => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst inst
  have hd : ∀ v ∈ V, Resolutions.deg (zeroTriples V) v = Fintype.card ι := fun v hv => by have := g.deg v hv; omega
  obtain ⟨p1, p2⟩ := h (EE (zeroTriples V) F) (UU F) (system P g.sys) (gaps P g.sys hd) (balanced P g.sys g.bal)
  rw [count_eq P g.sys]
  refine ⟨p1, ?_⟩
  have G : Inst.Geo (zeroTriples V) := Inst.geo_of fun t ht => (g.sys.triple t ht).2
  have six : 6 * (zeroTriples V).card = N * (N - 1) := by
    have h5 := Inst.sum_deg G (Subset.refl _)
    have h6 : ∑ v, 2 * Resolutions.deg (zeroTriples V) v = ∑ v ∈ V, (N - 1) := by
      rw [← sum_subset (subset_univ V) fun v _ hv => ?_]
      · exact sum_congr rfl fun v hv => by have := g.deg v hv; omega
      · have : Resolutions.deg (zeroTriples V) v = 0 := by
          by_contra q
          obtain ⟨t, ht, h⟩ := Inst.deg_ne.1 q
          exact hv ((g.sys.triple t ht).1 h)
        rw [this, mul_zero]
    rw [← mul_sum, h5, sum_const, g.card, smul_eq_mul] at h6
    omega
  refine convert_estimate c0 N3 g.le g.ge six (card_le_card sdiff_subset) ((card_EE P).trans ?_) p2
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

end Resolutions.PrescribedP
