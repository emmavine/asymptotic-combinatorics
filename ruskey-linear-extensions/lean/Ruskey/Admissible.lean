module

public import Ruskey.LocalNorm
public import ArcMarginals.Applications.Products.LocalNorm
public import Ruskey.Weights

/-!
# Admissible matrices from good systems

* `admissible_two`: a symmetric stochastic matrix with two alternating classes, a Poincaré inequality and a small local
  norm satisfies the hypotheses of the realization theorem;
* `edgeMatrix_exists`: the matrix of the weights of `Weights.lean`;
* `balanced_admissible`: the case of two classes of the same size;
* `gapOne_admissible`: the case of a difference of one; a new vertex is joined to `n ^ 7` vertices of the larger class.
-/

@[expose] public section

namespace Ruskey

open Finset Filter Topology Realization

/-! ## Generic criterion -/

lemma zmod_cases : ∀ i c : ZMod 2, c = i ∨ c = i + 1 := by decide
lemma zmod_add_ne : ∀ i : ZMod 2, i + 1 ≠ i := by decide
lemma zmod_add_two : ∀ i : ZMod 2, i + 1 + 1 = i := by decide

section Two

variable {V : Type} [Fintype V] [DecidableEq V]

lemma mem_classOf {r : ℕ} {cls : V → ZMod r} {i : ZMod r} {x : V} : x ∈ classOf cls i ↔ cls x = i := by
  simp [classOf]

lemma sum_class_split (cls : V → ZMod 2) (i : ZMod 2) (h : V → ℝ) :
    ∑ x, h x = ∑ x ∈ classOf cls i, h x + ∑ x ∈ classOf cls (i + 1), h x := by
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_univ, mem_union, mem_classOf, true_iff]
    exact zmod_cases i _
  · refine disjoint_left.2 fun x h1 h2 => ?_
    rw [mem_classOf] at h1 h2
    exact zmod_add_ne i (h2.symm.trans h1)

theorem admissible_two {W : V → V → ℝ} {cls : V → ZMod 2} {a B D : ℝ} {nn : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hD : 1 ≤ D) (h0 : ∀ x y, 0 ≤ W x y) (hs : ∀ x y, W x y = W y x) (hr : ∀ x, ∑ y, W x y = 1)
    (hstep : ∀ x y, W x y ≠ 0 → cls y = cls x + 1)
    (hsize : (Fintype.card V : ℝ) ≤ Real.exp ((n : ℝ) ^ D))
    (hgap : ∀ F : V → ℝ, ∃ c : ℝ, (n : ℝ) ^ (-B) * ∑ x, (F x - c) ^ 2 ≤ (∑ x, ∑ y, W x y * (F x - F y) ^ 2) / 2)
    (hfloor : ∀ x y, W x y ≠ 0 → (n : ℝ) ^ (-D) ≤ W x y)
    (hloc : ∀ C : ℕ, nn C ≤ n → ∀ S T : Finset V, (S.card : ℝ) ≤ (n : ℝ) ^ C → (T.card : ℝ) ≤ (n : ℝ) ^ C →
      LocalNormLE W S T ((n : ℝ) ^ (-a))) : Admissible a B D nn n W 2 cls := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsize' : Real.log (Fintype.card V) ≤ (n : ℝ) ^ D := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with h | h
    · rw [← h, Real.log_zero]; positivity
    · exact (Real.log_le_iff_le_exp h).2 hsize
  have hrowi : ∀ i : ZMod 2, ∀ x ∈ classOf cls i, ∀ φ : V → ℝ,
      ∑ y, W x y * φ y = ∑ y ∈ classOf cls (i + 1), W x y * φ y := by
    intro i x hx φ
    refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
    have : W x y = 0 := by
      by_contra hc
      exact hy (mem_classOf.2 ((hstep x y hc).trans (by rw [mem_classOf.1 hx])))
    rw [this, zero_mul]
  have hcard : ∀ i : ZMod 2, ((classOf cls i).card : ℝ) = (classOf cls (i + 1)).card := by
    intro i
    have h1 : ∀ i : ZMod 2, ((classOf cls i).card : ℝ) = ∑ x ∈ classOf cls i, ∑ y ∈ classOf cls (i + 1), W x y := by
      intro i
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun x hx => ?_
      have := hrowi i x hx fun _ => 1
      simp only [mul_one] at this
      rw [← this, hr]; simp
    rw [h1 i, h1 (i + 1), zmod_add_two, sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hs x y
  refine { bisto := ⟨h0, hr, fun y => by rw [← hr y]; exact sum_congr rfl fun x _ => hs x y⟩, diag := ?_,
           size := hsize', r_pos := by norm_num, r_le := ?_, card_eq := ?_, step := hstep, gap := ?_,
           floor := hfloor, localNorm := hloc }
  · intro x
    by_contra hc
    exact zmod_add_ne _ (hstep x x hc).symm
  · refine le_trans (by simpa using hn') ((Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hD))
  · intro i j
    rcases zmod_cases i j with rfl | rfl
    · rfl
    · exact_mod_cast hcard i
  · intro i f g
    set F : V → ℝ := fun v => if cls v = i then f v else g v with hF
    obtain ⟨c, hc⟩ := hgap F
    refine ⟨c, ?_⟩
    have hFf : ∀ x ∈ classOf cls i, F x = f x := fun x hx => if_pos (mem_classOf.1 hx)
    have hFg : ∀ x ∈ classOf cls (i + 1), F x = g x := fun x hx =>
      if_neg fun h => zmod_add_ne i ((mem_classOf.1 hx).symm.trans h)
    have e1 : ∑ x, (F x - c) ^ 2 = ∑ x ∈ classOf cls i, (f x - c) ^ 2 + ∑ y ∈ classOf cls (i + 1), (g y - c) ^ 2 := by
      rw [sum_class_split cls i]
      congr 1
      · exact sum_congr rfl fun x hx => by rw [hFf x hx]
      · exact sum_congr rfl fun x hx => by rw [hFg x hx]
    have e2 : ∑ x, ∑ y, W x y * (F x - F y) ^ 2 =
        2 * ∑ x ∈ classOf cls i, ∑ y ∈ classOf cls (i + 1), W x y * (f x - g y) ^ 2 := by
      rw [sum_class_split cls i, two_mul]
      congr 1
      · refine sum_congr rfl fun x hx => ?_
        rw [hrowi i x hx fun y => (F x - F y) ^ 2]
        exact sum_congr rfl fun y hy => by rw [hFf x hx, hFg y hy]
      · rw [sum_comm (s := classOf cls i)]
        refine sum_congr rfl fun x hx => ?_
        rw [hrowi (i + 1) x hx fun y => (F x - F y) ^ 2, zmod_add_two]
        exact sum_congr rfl fun y hy => by rw [hFf y hy, hFg x hx, hs x y]; ring
    rw [e1, e2] at hc
    linarith

end Two

/-! ## The matrix of the weights -/

/-- Additional data: an embedding in a hypercube, and a bound on the number of vertices. -/
structure Good' {m : ℕ} {Ω : Type} [Fintype Ω] (S : LocalSys m Ω) (R : Ω → Ω → ℝ → Prop) (χ : Ω → ℝ) (n : ℕ) : Prop
    extends Good S R χ n where
  size : (Fintype.card Ω : ℝ) ≤ Real.exp ((n : ℝ) ^ 2)
  code : ∃ (M : ℕ) (c : Ω → Fin M → Bool), Function.Injective c ∧
    ∀ i x, S.s i x ≠ x → Applications.Products.Hamming (α := fun _ : Fin M => Bool) (c x) (c (S.s i x))

/-- `x, y` are joined by a move. -/
def Mv {m : ℕ} {Ω : Type} (S : LocalSys m Ω) (x y : Ω) : Prop := ∃ i, S.s i x = y ∧ y ≠ x

section Matrix

variable {m n : ℕ} {Ω : Type} [Fintype Ω] {S : LocalSys m Ω} {R : Ω → Ω → ℝ → Prop} {χ : Ω → ℝ}

/-- Degeneracy. -/
lemma Good'.degenerate (h : Good' S R χ n) (U : Finset Ω) (hU : U.Nonempty) (A : Ω → Ω → Prop) [DecidableRel A]
    (hA : ∀ x y, A x y → Mv S x y) :
    ∃ v ∈ U, ((U.filter fun y => A v y).card : ℝ) ≤ Real.logb 2 U.card := by
  classical
  obtain ⟨M, c, hc, hm⟩ := h.code
  obtain ⟨w, hw, hwd⟩ := Applications.Products.hamming_degenerate (α := fun _ : Fin M => Bool) (b := 2) (by norm_num)
    (fun i => by simp) (U.image c) (hU.image c)
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  refine ⟨v, hv, ?_⟩
  rw [card_image_of_injective _ hc] at hwd
  norm_num at hwd
  refine le_trans ?_ hwd
  have h1 : (U.filter fun y => A v y).image c ⊆ (U.image c).filter fun y =>
      Applications.Products.Hamming (α := fun _ : Fin M => Bool) (c v) y := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    obtain ⟨i, rfl, hi⟩ := hA v y hy2
    exact mem_filter.2 ⟨mem_image_of_mem c hy1, hm i v hi⟩
  have h2 := card_le_card h1
  rw [card_image_of_injective _ hc] at h2
  exact_mod_cast h2

/-- Everything needed about the matrix on `Ω`. -/
structure EdgeMatrix (S : LocalSys m Ω) (n : ℕ) (a C : ℝ) (b : Ω → ℝ) (W : Ω → Ω → ℝ) : Prop where
  symm : ∀ x y, W x y = W y x
  row : ∀ x, ∑ y, W x y = 1 - b x
  supp : ∀ x y, W x y ≠ 0 ↔ Mv S x y
  close : ∀ x y, Mv S x y → |W x y - S.w0 x y| ≤ C * (n : ℝ) ^ (-a) * S.w0 x y
  nonneg : ∀ x y, 0 ≤ W x y
  ge : ∀ x y, Mv S x y → 1 / (2 * n) ≤ W x y
  le : ∀ x y, W x y ≤ 2 * (n : ℝ) ^ (-a)
  poincare : ∀ F : Ω → ℝ, ∃ c : ℝ, 1 / (n : ℝ) ^ 3 * ∑ x, (F x - c) ^ 2 ≤ ∑ x, ∑ y, W x y * (F x - F y) ^ 2

theorem edgeMatrix_exists (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
    ∀ (m n : ℕ) (Ω : Type) [Fintype Ω] (S : LocalSys m Ω) (R : Ω → Ω → ℝ → Prop) (χ : Ω → ℝ), n₀ ≤ n →
      Good S R χ n → (∀ x, (n : ℝ) ^ a ≤ S.deg x) → ∀ b : Ω → ℝ, (∀ x, |b x| ≤ (n : ℝ) ^ (-7 : ℝ)) →
      ∑ x, χ x * (1 - b x) = 0 → ∃ W, EdgeMatrix S n a C b W := by
  classical
  obtain ⟨C, hC, H⟩ := exists_weights a ha ha1
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-a)) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at hlim
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨C, n₀, hC, fun m n Ω _ S R χ hn hS hdeg b hb hbal => ?_⟩
  obtain ⟨ω, hω1, hω2, hω3⟩ := H m n Ω S R χ hS hdeg b hb hbal
  have hsmall := hn₀ n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS.two_le
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : ∀ x, 1 ≤ S.deg x := fun x => (Real.one_le_rpow (by linarith) ha.le).trans (hdeg x)
  have hw0 : ∀ x y, 1 / (n : ℝ) ≤ S.w0 x y := S.w0_ge hS.hm h1
  have hw1 : ∀ x y, S.w0 x y ≤ (n : ℝ) ^ (-a) := fun x y => by
    have hu : ∀ x, (S.deg x)⁻¹ ≤ (n : ℝ) ^ (-a) := fun x => by
      rw [Real.rpow_neg hn0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hn0 _) (hdeg x)
    unfold LocalSys.w0; linarith [hu x, hu y]
  set W : Ω → Ω → ℝ := fun x y => ∑ i, if S.s i x = y ∧ y ≠ x then ω x y else 0 with hW
  have hWv : ∀ i x, S.s i x ≠ x → W x (S.s i x) = ω x (S.s i x) := by
    intro i x hx
    simp only [hW]
    rw [sum_eq_single i]
    · rw [if_pos ⟨rfl, hx⟩]
    · intro j _ hj
      refine if_neg fun hc => hj ?_
      exact hS.inj j i x hc.1 (by rw [hc.1]; exact hx)
    · simp
  have hWz : ∀ x y, ¬ Mv S x y → W x y = 0 := by
    intro x y h
    exact sum_eq_zero fun i _ => if_neg fun hc => h ⟨i, hc⟩
  have hclose : ∀ x y, Mv S x y → |W x y - S.w0 x y| ≤ C * (n : ℝ) ^ (-a) * S.w0 x y := by
    rintro x _ ⟨i, rfl, hi⟩
    rw [hWv i x hi]; exact hω3 i x hi
  have hbd : ∀ x y, Mv S x y → S.w0 x y / 2 ≤ W x y ∧ W x y ≤ 2 * S.w0 x y := by
    intro x y h
    have h2 := abs_le.1 (hclose x y h)
    have h3 : 0 < S.w0 x y := lt_of_lt_of_le (by positivity) (hw0 x y)
    have h4 := mul_le_mul_of_nonneg_right hsmall h3.le
    constructor <;> linarith [h2.1, h2.2]
  have hge : ∀ x y, Mv S x y → 1 / (2 * n) ≤ W x y := fun x y h => by
    refine le_trans ?_ (hbd x y h).1
    have := hw0 x y
    have e : 1 / (2 * (n : ℝ)) = 1 / n / 2 := by field_simp
    rw [e]; linarith
  have hWsum : ∀ x (φ : Ω → ℝ), ∑ y, W x y * φ y = ∑ i, S.av i x * (ω x (S.s i x) * φ (S.s i x)) := by
    intro x φ
    simp only [hW, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold LocalSys.av
    by_cases hx : S.s i x = x
    · rw [if_pos hx, zero_mul]
      refine sum_eq_zero fun y _ => ?_
      rw [if_neg (by rintro ⟨rfl, h⟩; exact h hx), zero_mul]
    · rw [if_neg hx, one_mul, sum_eq_single (S.s i x)]
      · rw [if_pos ⟨rfl, hx⟩]
      · intro y _ hy
        rw [if_neg (by rintro ⟨rfl, -⟩; exact hy rfl), zero_mul]
      · simp
  refine ⟨W, ?_, ?_, ?_, hclose, ?_, hge, ?_, ?_⟩
  · intro x y
    refine sum_congr rfl fun i _ => ?_
    by_cases h : S.s i x = y ∧ y ≠ x
    · obtain ⟨rfl, h⟩ := h
      rw [if_pos ⟨rfl, h⟩, if_pos ⟨S.invol i x, h.symm⟩, hω1 i x h]
    · rw [if_neg h, if_neg]
      rintro ⟨rfl, h2⟩
      exact h ⟨S.invol i y, h2.symm⟩
  · intro x
    have := hWsum x fun _ => 1
    simp only [mul_one] at this
    rw [this, hω2]
  · intro x y
    constructor
    · intro h; by_contra hc; exact h (hWz x y hc)
    · intro h
      exact (lt_of_lt_of_le (by positivity) (hge x y h)).ne'
  · intro x y
    by_cases h : Mv S x y
    · exact le_trans (by positivity) (hge x y h)
    · rw [hWz x y h]
  · intro x y
    by_cases h : Mv S x y
    · linarith [(hbd x y h).2, hw1 x y]
    · rw [hWz x y h]; positivity
  · intro F
    obtain ⟨c, hc⟩ := hS.contr.poincare F
    refine ⟨c, hc.trans ?_⟩
    have hm0 : (0 : ℝ) < m := by have := hS.hm; have := hS.two_le; exact_mod_cast (by omega : 0 < m)
    have hmn : (n : ℝ) ≤ 2 * m := by have := hS.hm; have := hS.two_le; exact_mod_cast (by omega : n ≤ 2 * m)
    rw [div_le_iff₀ (by linarith), sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [hWsum x fun y => (F x - F y) ^ 2, sum_mul]
    refine sum_le_sum fun i _ => ?_
    unfold LocalSys.av
    by_cases hx : S.s i x = x
    · rw [if_pos hx, hx]; simp
    · rw [if_neg hx, one_mul]
      have h2 := hge x _ ⟨i, rfl, hx⟩
      rw [hWv i x hx] at h2
      have h3 : 1 ≤ ω x (S.s i x) * (4 * m) := by
        have : 1 ≤ 1 / (2 * (n : ℝ)) * (4 * m) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]; linarith
        exact this.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (F x - F (S.s i x)))
      linarith

/-- Local norm of the matrix. -/
lemma EdgeMatrix.localNorm [DecidableEq Ω] {a C : ℝ} {b : Ω → ℝ} {W : Ω → Ω → ℝ} (h : EdgeMatrix S n a C b W)
    (hS : Good' S R χ n) (hb : ∀ x, 0 ≤ b x) {Q : ℝ} (hQ : 2 ≤ Q) (S' T' : Finset Ω)
    (hcard : ((S'.card : ℝ) + T'.card) ≤ Q) :
    LocalNormLE W S' T' (4 * Real.sqrt (2 * (n : ℝ) ^ (-a) * Real.logb 2 Q)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by have := hS.two_le; omega : 0 < n)
  have hlog : 1 ≤ Real.logb 2 Q := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; exact hQ
  refine localNorm_of_degenerate_wt W h.symm (fun x => ?_) h.nonneg (by positivity) h.le (by linarith) S' T'
    (fun x => ?_) fun U hU hne => ?_
  · by_contra hc
    obtain ⟨i, -, h2⟩ := (h.supp x x).1 hc
    exact h2 rfl
  · refine (sum_le_univ_sum_of_nonneg fun y => h.nonneg x y).trans ?_
    rw [h.row]; linarith [hb x]
  · obtain ⟨v, hv, hvd⟩ := hS.degenerate U hne (fun x y => W x y ≠ 0) fun x y => (h.supp x y).1
    refine ⟨v, hv, le_trans (by convert hvd) ?_⟩
    have h1 : (0 : ℝ) < U.card := by exact_mod_cast hne.card_pos
    refine Real.logb_le_logb_of_le one_lt_two h1 (le_trans ?_ hcard)
    exact_mod_cast (card_le_card hU).trans (card_union_le _ _)

end Matrix

end Ruskey
