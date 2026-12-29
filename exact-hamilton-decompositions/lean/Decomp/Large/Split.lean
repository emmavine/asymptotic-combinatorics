module

public import Decomp.Large.Moments
public import Decomp.Reserve.Orient
public import Decomp.Finish.Konig

@[expose] public section

/-!
# Splitting a regular graph into regular graphs of prescribed size which are close to it

* `two_factors`: a `2 h`-regular graph is the disjoint union of `h` graphs which are `2`-regular.
* `halving`: a family of `2`-regular graphs is cut in two halves with nearly equal quadratic forms (`sign_choice` on pairs).
* `splitting`: groups of size in `[D, 2D)`, each close to the whole graph up to `140 √(w / D)`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Matrix Decomp.Thin Decomp.Extract

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Quadratic forms of graphs -/

/-- The adjacency matrix. -/
noncomputable def adjM (H : SimpleGraph V) : Matrix V V ℝ := Matrix.of fun x y => ones H.Adj x y

lemma adjM_symm (H : SimpleGraph V) : (adjM H)ᵀ = adjM H := by
  ext x y
  simp only [transpose_apply, adjM, Matrix.of_apply, ones]
  congr 1; exact propext (H.adj_comm _ _)

lemma qf_eq (A : Matrix V V ℝ) (f : V → ℝ) : qf A f = ∑ x, ∑ y, A x y * (f x * f y) := by
  simp only [qf, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma qf_add (A B : Matrix V V ℝ) (f : V → ℝ) : qf (A + B) f = qf A f + qf B f := by simp only [qf, add_mulVec, dotProduct_add]

lemma qf_sub (A B : Matrix V V ℝ) (f : V → ℝ) : qf (A - B) f = qf A f - qf B f := by simp only [qf, sub_mulVec, dotProduct_sub]

lemma qf_smul (c : ℝ) (A : Matrix V V ℝ) (f : V → ℝ) : qf (c • A) f = c * qf A f := by simp only [qf, smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma qf_sum {ι : Type} (s : Finset ι) (M : ι → Matrix V V ℝ) (f : V → ℝ) : qf (∑ i ∈ s, M i) f = ∑ i ∈ s, qf (M i) f := by
  rw [qf, sum_mulVec, dotProduct_sum]; rfl

/-- The square of a symmetric matrix with small rows. -/
lemma schur {M : Matrix V V ℝ} (hM : Mᵀ = M) {K : ℝ} (hK : ∀ x, ∑ y, |M x y| ≤ K) (f : V → ℝ) : qf (M * M) f ≤ K ^ 2 * ∑ x, f x ^ 2 := by
  have ent : ∀ x y, M x y = M y x := fun x y => by conv_lhs => rw [← hM, transpose_apply]
  have e : qf (M * M) f = ∑ x, (∑ y, M x y * f y) ^ 2 := by
    rw [qf, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hM]
    simp only [dotProduct, mulVec, pow_two]
  rw [e]
  have h1 : ∀ x, (∑ y, M x y * f y) ^ 2 ≤ K * ∑ y, |M x y| * f y ^ 2 := by
    intro x
    have h2 := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (r := fun y => M x y * f y) (f := fun y => |M x y|) (g := fun y => |M x y| * f y ^ 2)
      (fun y _ => abs_nonneg _) (fun y _ => by positivity) (fun y _ => by rw [← mul_assoc, abs_mul_abs_self]; ring)
    exact h2.trans (mul_le_mul_of_nonneg_right (hK x) (sum_nonneg fun y _ => by positivity))
  rcases isEmpty_or_nonempty V with h | ⟨⟨x₀⟩⟩
  · simp
  have K0 : 0 ≤ K := (sum_nonneg fun y _ => abs_nonneg _).trans (hK x₀)
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [← mul_sum, sum_comm, pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ K0
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (sum_congr rfl fun x _ => by rw [ent]).trans_le (hK y)

lemma adjM_row {H : SimpleGraph V} {k : ℕ} (hH : IsRegular H k) (x : V) : ∑ y, |adjM H x y| = k := by
  rw [← hH x]
  refine (sum_congr rfl fun y _ => abs_of_nonneg (ones_nonneg _ _ _)).trans ?_
  exact Reserve.sum_ones_row H.Adj x

/-- The form is bounded by the degree. -/
lemma qf_le_rows {M : Matrix V V ℝ} (hM : Mᵀ = M) {K : ℝ} (hK : ∀ x, ∑ y, |M x y| ≤ K) (f : V → ℝ) : |qf M f| ≤ K * ∑ x, f x ^ 2 := by
  have ent : ∀ x y, M x y = M y x := fun x y => by conv_lhs => rw [← hM, transpose_apply]
  rw [qf_eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => abs_sum_le_sum_abs _ _).trans ?_)
  have h1 : ∑ x, ∑ y, |M x y * (f x * f y)| ≤ ∑ x, ∑ y, (|M x y| * f x ^ 2 / 2 + |M x y| * f y ^ 2 / 2) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [abs_mul, abs_mul]
    have h2 : |f x| * |f y| ≤ f x ^ 2 / 2 + f y ^ 2 / 2 := by rw [← sq_abs (f x), ← sq_abs (f y)]; nlinarith [sq_nonneg (|f x| - |f y|)]
    calc |M x y| * (|f x| * |f y|) ≤ |M x y| * (f x ^ 2 / 2 + f y ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := by ring
  refine h1.trans ?_
  simp only [sum_add_distrib]
  have h3 : ∑ x, ∑ y, |M x y| * f x ^ 2 / 2 ≤ K / 2 * ∑ x, f x ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_div, ← sum_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hK x) (sq_nonneg _)) (by norm_num)
  have h4 : ∑ x, ∑ y, |M x y| * f y ^ 2 / 2 = ∑ x, ∑ y, |M x y| * f x ^ 2 / 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ent]
  rw [h4]; linarith

lemma qf_adj_le {H : SimpleGraph V} {k : ℕ} (hH : IsRegular H k) (f : V → ℝ) : |qf (adjM H) f| ≤ k * ∑ x, f x ^ 2 :=
  qf_le_rows (adjM_symm H) (fun x => (adjM_row hH x).le) f

/-- The walk of `L` is close to the one of `G`, as quadratic forms. -/
def IsNear (G : SimpleGraph V) (d : ℕ) (L : SimpleGraph V) (u : ℕ) (δ : ℝ) : Prop :=
  ∀ f : V → ℝ, |qf (adjM L) f / u - qf (adjM G) f / d| ≤ δ * ∑ x, f x ^ 2

lemma IsNear.trans {G L S : SimpleGraph V} {d u t : ℕ} {δ δ' : ℝ} (h : IsNear G d L u δ) (h' : IsNear L u S t δ') : IsNear G d S t (δ + δ') := by
  intro f
  have := abs_sub_le (qf (adjM S) f / t) (qf (adjM L) f / u) (qf (adjM G) f / d)
  linarith [h f, h' f]

/-! ## Unions of disjoint graphs -/

section Union

variable {ι : Type} [DecidableEq ι]

/-- The union of some graphs. -/
def un (F : ι → SimpleGraph V) (s : Finset ι) : SimpleGraph V where
  Adj x y := ∃ i ∈ s, (F i).Adj x y
  symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  loopless := ⟨fun x ⟨i, _, h⟩ => (F i).loopless.irrefl x h⟩

/-- The graphs have no common edge. -/
def Disj (F : ι → SimpleGraph V) : Prop := ∀ i j x y, (F i).Adj x y → (F j).Adj x y → i = j

lemma adjM_un {F : ι → SimpleGraph V} (hF : Disj F) (s : Finset ι) : adjM (un F s) = ∑ i ∈ s, adjM (F i) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [adjM, Matrix.of_apply]
  by_cases h : (un F s).Adj x y
  · obtain ⟨i, hi, hxy⟩ := h
    rw [ones_of (A := (un F s).Adj) ⟨i, hi, hxy⟩, sum_eq_single i (fun j _ hj => ones_not fun c => hj (hF _ _ x y c hxy)) (fun c => absurd hi c), ones_of hxy]
  · rw [ones_not h]
    exact (sum_eq_zero fun i hi => ones_not fun c => h ⟨i, hi, c⟩).symm

lemma un_regular {F : ι → SimpleGraph V} (hF : Disj F) {r : ι → ℕ} (hr : ∀ i, IsRegular (F i) (r i)) (s : Finset ι) :
    IsRegular (un F s) (∑ i ∈ s, r i) := by
  intro x
  have h1 := Reserve.sum_ones_row (un F s).Adj x
  have h2 : ∀ y, ones (un F s).Adj x y = ∑ i ∈ s, ones (F i).Adj x y := fun y => by
    have := congrFun (congrFun (adjM_un hF s) x) y
    rwa [Matrix.sum_apply] at this
  rw [sum_congr rfl fun y _ => h2 y, sum_comm, sum_congr rfl fun i _ => Reserve.sum_ones_row (F i).Adj x] at h1
  have h3 : ∀ i, {y | (F i).Adj x y}.ncard = r i := fun i => hr i x
  simp only [h3] at h1
  exact_mod_cast h1.symm

end Union

/-- **Two-factors.** -/
theorem two_factors {H : SimpleGraph V} {h : ℕ} (hH : IsRegular H (2 * h)) :
    ∃ F : Fin h → SimpleGraph V, Disj F ∧ (∀ i, IsRegular (F i) 2) ∧ un F univ = H := by
  obtain ⟨Q, hQ⟩ := Reserve.exists_balanced hH
  obtain ⟨M, m1, m2⟩ := konig_fin h Q hQ.out hQ.inn
  have mem : ∀ x y, Q x y → ∃ i, M i x = y := by
    intro x y hxy
    have h1 : Set.range (fun i => M i x) = {y | Q x y} := by
      refine Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact m1 i x) ?_ (Set.toFinite _)
      rw [ncard_range_injective (m2 x), hQ.out, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h2 : y ∈ {y | Q x y} := hxy
    rwa [← h1] at h2
  have minj : ∀ i j x x', M i x = M j x' → x = x' → i = j := fun i j x x' h h' => by subst h'; exact m2 x h
  have msymm : ∀ y, Function.Injective fun i => (M i).symm y := fun y => symm_injective_of M m2 y
  let F : Fin h → SimpleGraph V := fun i =>
    { Adj := fun x y => M i x = y ∨ M i y = x
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        have h1 : M i x = x := h.elim id id
        have h2 := m1 i x
        rw [h1] at h2
        exact hQ.anti _ _ h2 h2⟩ }
  refine ⟨F, ?_, fun i x => ?_, ?_⟩
  · rintro i j x y (h1 | h1) (h2 | h2)
    · exact m2 x (h1.trans h2.symm)
    · exact absurd (h2 ▸ m1 j y) (hQ.anti _ _ (h1 ▸ m1 i x))
    · exact absurd (h2 ▸ m1 j x) (hQ.anti _ _ (h1 ▸ m1 i y))
    · exact m2 y (h1.trans h2.symm)
  · have h1 : (F i).neighborSet x = {M i x, (M i).symm x} := by
      ext y
      change (M i x = y ∨ M i y = x) ↔ y = M i x ∨ y = (M i).symm x
      rw [Equiv.eq_symm_apply, eq_comm (a := y)]
    rw [h1, Set.ncard_pair]
    intro h2
    have h3 := m1 i ((M i).symm x)
    rw [Equiv.apply_symm_apply, ← h2] at h3
    exact hQ.anti _ _ h3 (m1 i x)
  · ext x y
    constructor
    · rintro ⟨i, -, h1 | h1⟩
      · exact h1 ▸ hQ.sub _ _ (m1 i x)
      · exact (h1 ▸ hQ.sub _ _ (m1 i y)).symm
    · intro h1
      have h2 : Q x y ∨ Q y x := by
        have hu : H.neighborSet x = {y | Q x y} ∪ {y | Q y x} := by
          refine (Set.eq_of_subset_of_ncard_le (s := {y | Q x y} ∪ {y | Q y x}) (fun z hz => ?_) ?_ (Set.toFinite _)).symm
          · exact hz.elim (fun h => hQ.sub _ _ h) fun h => (hQ.sub _ _ h).symm
          · rw [Set.ncard_union_eq (Set.disjoint_left.2 fun z h h' => hQ.anti _ _ h h') (Set.toFinite _) (Set.toFinite _), hQ.out, hQ.inn, hH x]; omega
        have : y ∈ H.neighborSet x := h1
        rwa [hu] at this
      rcases h2 with h2 | h2
      · obtain ⟨i, hi⟩ := mem _ _ h2
        exact ⟨i, mem_univ _, .inl hi⟩
      · obtain ⟨i, hi⟩ := mem _ _ h2
        exact ⟨i, mem_univ _, .inr hi⟩

/-! ## Halving -/

section Halving

variable {ι : Type} [DecidableEq ι] {F : ι → SimpleGraph V}

/-- The form of a set of graphs. -/
noncomputable def fq (F : ι → SimpleGraph V) (s : Finset ι) (f : V → ℝ) : ℝ := ∑ i ∈ s, qf (adjM (F i)) f

lemma fq_le (hF : ∀ i, IsRegular (F i) 2) (s : Finset ι) (f : V → ℝ) : |fq F s f| ≤ 2 * #s * ∑ x, f x ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul s _ (2 * ∑ x, f x ^ 2) fun i _ => by simpa using qf_adj_le (hF i) f).trans (le_of_eq ?_))
  rw [nsmul_eq_mul]; ring

theorem halving (hF : ∀ i, IsRegular (F i) 2) {w : ℕ} (hw : 1 ≤ w) (hN : (Fintype.card V : ℝ) ≤ Real.exp w) (s : Finset ι) (hs : 2 ≤ #s) :
    ∃ s₁ s₂, Disjoint s₁ s₂ ∧ s₁ ∪ s₂ = s ∧ #s₂ = #s / 2 ∧ #s₁ = #s - #s / 2 ∧
      ∀ f, |fq F s₁ f - fq F s₂ f| ≤ 19 * √(#s * w) * ∑ x, f x ^ 2 := by
  classical
  set h := #s / 2 with hh
  obtain ⟨e⟩ : Nonempty ({i // i ∈ s} ≃ (Fin h × Bool) ⊕ Fin (#s % 2)) := by
    refine Fintype.card_eq.1 ?_
    simp; omega
  let a : Fin h × Bool ⊕ Fin (#s % 2) → ι := fun z => e.symm z
  have ainj : Function.Injective a := Subtype.val_injective.comp e.symm.injective
  let B : Fin h → Matrix V V ℝ := fun j => adjM (F (a (.inl (j, true)))) - adjM (F (a (.inl (j, false))))
  have hB : ∀ j, (B j)ᵀ = B j := fun j => by simp only [B, transpose_sub, adjM_symm]
  have hrow : ∀ j x, ∑ y, |B j x y| ≤ 4 := by
    intro j x
    refine (sum_le_sum fun y _ => abs_sub _ _).trans ?_
    rw [sum_add_distrib, adjM_row (hF _), adjM_row (hF _)]; norm_num
  obtain ⟨ε, hε⟩ := sign_choice B hB (v := 16 * h) (by positivity) (fun f => by
    refine (sum_le_sum fun j _ => schur (hB j) (hrow j) f).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring) hw hN
  let g₁ : Fin h ⊕ Fin (#s % 2) → Fin h × Bool ⊕ Fin (#s % 2) := Sum.map (fun j => (j, ε j)) id
  let g₂ : Fin h → Fin h × Bool ⊕ Fin (#s % 2) := fun j => .inl (j, !ε j)
  have i1 : Function.Injective (a ∘ g₁) := ainj.comp (Function.Injective.sumMap (fun j j' h => (Prod.ext_iff.1 h).1) Function.injective_id)
  have i2 : Function.Injective (a ∘ g₂) := ainj.comp fun j j' h => (Prod.ext_iff.1 (Sum.inl_injective h)).1
  refine ⟨univ.image (a ∘ g₁), univ.image (a ∘ g₂), ?_, ?_, ?_, ?_, fun f => ?_⟩
  · refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨z, -, rfl⟩ := mem_image.1 h1
    obtain ⟨j, -, hj⟩ := mem_image.1 h2
    have := ainj hj
    rcases z with z | z
    · simp only [g₁, g₂, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, h3⟩ := this
      simp at h3
    · simp [g₁, g₂] at this
  · ext i
    rw [mem_union, mem_image, mem_image]
    constructor
    · rintro (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) <;> exact (e.symm _).2
    · intro hi
      have h1 : a (e ⟨i, hi⟩) = i := by simp [a]
      rcases h2 : e ⟨i, hi⟩ with ⟨j, b⟩ | z
      · rw [h2] at h1
        by_cases c : b = ε j
        · exact .inl ⟨.inl j, mem_univ _, by rw [← h1, c]; rfl⟩
        · exact .inr ⟨j, mem_univ _, by rw [← h1]; simp only [g₂, Function.comp]; congr; cases b <;> cases h3 : ε j <;> simp_all⟩
      · rw [h2] at h1
        exact .inl ⟨.inr z, mem_univ _, by rw [← h1]; rfl⟩
  · rw [card_image_of_injective _ i2, card_univ, Fintype.card_fin]
  · rw [card_image_of_injective _ i1, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · have n0 : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have e1 : fq F (univ.image (a ∘ g₁)) f - fq F (univ.image (a ∘ g₂)) f =
        ∑ j, sgn (ε j) * qf (B j) f + ∑ z : Fin (#s % 2), qf (adjM (F (a (.inr z)))) f := by
      unfold fq
      rw [sum_image i1.injOn, sum_image i2.injOn, Fintype.sum_sum_type]
      have h1 : ∀ j, sgn (ε j) * qf (B j) f = qf (adjM (F (a (.inl (j, ε j))))) f - qf (adjM (F (a (.inl (j, !ε j))))) f := by
        intro j
        simp only [B, qf_sub, sgn]
        cases ε j <;> simp
      rw [sum_congr rfl fun j _ => h1 j, sum_sub_distrib]
      simp only [g₁, g₂, Function.comp, Sum.map_inl, Sum.map_inr, id]
      ring
    have h2 : |∑ z : Fin (#s % 2), qf (adjM (F (a (.inr z)))) f| ≤ 2 * ∑ x, f x ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * ∑ x, f x ^ 2) fun i _ => by simpa using qf_adj_le (hF _) f).trans ?_)
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ((#s % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : #s % 2 ≤ 1)
      nlinarith
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add (hε f) h2).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ n0
    have s2 : (2 : ℝ) ≤ #s := by exact_mod_cast hs
    have w1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have h3 : √(16 * h * w) ≤ √8 * √(#s * w) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have : (h : ℝ) ≤ #s / 2 := by rw [hh]; exact Nat.cast_div_le
      nlinarith
    have h4 : √8 ≤ 2.83 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h5 : √2 ≤ √(#s * w) := Real.sqrt_le_sqrt (by nlinarith)
    have h6 : 1.41 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h7 := Real.sqrt_nonneg (#s * w)
    nlinarith

/-- The groups. -/
theorem exists_groups (hF : ∀ i, IsRegular (F i) 2) {w : ℕ} (hw : 1 ≤ w) (hN : (Fintype.card V : ℝ) ≤ Real.exp w) {D : ℕ} (hD : 1 ≤ D) :
    ∀ (m : ℕ) (s : Finset ι), #s = m → D ≤ m → ∃ Pt : Finset (Finset ι), (∀ t ∈ Pt, ∀ t' ∈ Pt, t ≠ t' → Disjoint t t') ∧ Pt.biUnion id = s ∧
      ∀ t ∈ Pt, D ≤ #t ∧ #t < 2 * D ∧ ∀ f, |fq F t f / #t - fq F s f / m| ≤ 140 * √w * ((√D)⁻¹ - (√m)⁻¹) * ∑ x, f x ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hs hm
    have w1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have D0 : (0 : ℝ) < D := by exact_mod_cast hD
    have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rcases lt_or_ge m (2 * D) with c | c
    · refine ⟨{s}, by simp, by simp, fun t ht => ?_⟩
      rw [mem_singleton.1 ht, hs]
      refine ⟨hm, c, fun f => ?_⟩
      rw [sub_self, abs_zero]
      have : (√m)⁻¹ ≤ (√D)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 D0) (Real.sqrt_le_sqrt (by exact_mod_cast hm))
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sum_nonneg fun _ _ => sq_nonneg _)
    obtain ⟨s₁, s₂, d1, d2, d3, d4, d5⟩ := halving hF hw hN s (by omega)
    rw [hs] at d3 d4 d5
    -- one half
    have half : ∀ s', (s' = s₁ ∨ s' = s₂) → ∀ f, |fq F s' f / #s' - fq F s f / m| ≤ 21 * √w * (√m)⁻¹ * ∑ x, f x ^ 2 := by
      intro s' hs' f
      set n2 := ∑ x, f x ^ 2 with hn2
      have n0 : 0 ≤ n2 := sum_nonneg fun _ _ => sq_nonneg _
      have e1 : fq F s f = fq F s₁ f + fq F s₂ f := by unfold fq; rw [← d2, sum_union d1]
      have r2 : (0 : ℝ) < #s₂ := by exact_mod_cast (by omega : 0 < #s₂)
      have r1 : (#s₂ : ℝ) ≤ #s₁ := by exact_mod_cast (by omega : #s₂ ≤ #s₁)
      have r3 : (#s₁ : ℝ) ≤ #s₂ + 1 := by exact_mod_cast (by omega : #s₁ ≤ #s₂ + 1)
      have r4 : (m : ℝ) = #s₁ + #s₂ := by exact_mod_cast (by omega : m = #s₁ + #s₂)
      have b2 := fq_le hF s₂ f
      rw [← hn2] at b2
      have b1 := d5 f
      rw [← hn2] at b1
      have sm : 1 ≤ √(m * w) := Real.le_sqrt_of_sq_le (by have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
                                                          nlinarith)
      have cross : |#s₂ * fq F s₁ f - #s₁ * fq F s₂ f| ≤ #s₂ * (21 * √(m * w) * n2) := by
        have e : #s₂ * fq F s₁ f - #s₁ * fq F s₂ f = #s₂ * (fq F s₁ f - fq F s₂ f) - (#s₁ - #s₂) * fq F s₂ f := by ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg r2.le, abs_of_nonneg (by linarith : (0 : ℝ) ≤ #s₁ - #s₂)]
        have h1 : (#s₁ - #s₂ : ℝ) * |fq F s₂ f| ≤ 1 * (2 * #s₂ * n2) := mul_le_mul (by linarith) b2 (abs_nonneg _) zero_le_one
        have h2 : #s₂ * |fq F s₁ f - fq F s₂ f| ≤ #s₂ * (19 * √(m * w) * n2) := mul_le_mul_of_nonneg_left b1 r2.le
        have h3 : (#s₂ : ℝ) * n2 * 1 ≤ #s₂ * n2 * √(m * w) := mul_le_mul_of_nonneg_left sm (by positivity)
        nlinarith
      have sq : √(m * w) = m * (√w * (√m)⁻¹) := by
        rw [Real.sqrt_mul m0.le]
        have : √(m : ℝ) * √m = m := Real.mul_self_sqrt m0.le
        have p := Real.sqrt_pos.2 m0
        field_simp
        nlinarith
      have fin : ∀ t : ℝ, #s₂ ≤ t → ∀ z, |z| = |#s₂ * fq F s₁ f - #s₁ * fq F s₂ f| → |z / (t * m)| ≤ 21 * √w * (√m)⁻¹ * n2 := by
        intro t ht z hz
        have t0 : 0 < t := r2.trans_le ht
        rw [abs_div, hz, abs_of_pos (by positivity : 0 < t * m), div_le_iff₀ (by positivity)]
        refine cross.trans ?_
        rw [sq]
        have : 0 ≤ 21 * √w * (√m)⁻¹ * n2 * m := by positivity
        nlinarith
      rcases hs' with rfl | rfl
      · have t0 : (#s' : ℝ) ≠ 0 := (r2.trans_le r1).ne'
        have : fq F s' f / #s' - fq F s f / m = (#s₂ * fq F s' f - #s' * fq F s₂ f) / (#s' * m) := by
          rw [e1]; field_simp; rw [r4]; ring
        rw [this]
        exact fin _ r1 _ rfl
      · have : fq F s' f / #s' - fq F s f / m = (#s₁ * fq F s' f - #s' * fq F s₁ f) / (#s' * m) := by
          rw [e1]; field_simp; rw [r4]; ring
        rw [this]
        exact fin _ le_rfl _ (abs_sub_comm _ _)
    -- the sum of the errors
    have err : ∀ m' : ℕ, D ≤ m' → 4 * m' ≤ 3 * m → 21 * √(w : ℝ) * (√m)⁻¹ + 140 * √w * ((√D)⁻¹ - (√m')⁻¹) ≤ 140 * √w * ((√D)⁻¹ - (√m)⁻¹) := by
      intro m' h1 h2
      have m'0 : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
      have h3 : √(m' : ℝ) ≤ 0.8661 * √m := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt m0.le]
        have : (4 * m' : ℝ) ≤ 3 * m := by exact_mod_cast h2
        nlinarith
      have h4 : (0.8661 * √m)⁻¹ ≤ (√m')⁻¹ := inv_anti₀ (Real.sqrt_pos.2 m'0) h3
      rw [mul_inv] at h4
      have h5 : 0 ≤ (√(m : ℝ))⁻¹ := by positivity
      have h6 : 1.15 * (√(m : ℝ))⁻¹ ≤ (√m')⁻¹ := le_trans (mul_le_mul_of_nonneg_right (by norm_num) h5) h4
      have h7 : 0 ≤ √(w : ℝ) := Real.sqrt_nonneg _
      have h8 := mul_le_mul_of_nonneg_left h6 h7
      nlinarith
    obtain ⟨Pt₁, p1, p2, p3⟩ := ih #s₁ (by omega) s₁ rfl (by omega)
    obtain ⟨Pt₂, q1, q2, q3⟩ := ih #s₂ (by omega) s₂ rfl (by omega)
    have sub1 : ∀ t ∈ Pt₁, t ⊆ s₁ := fun t ht => by rw [← p2]; exact subset_biUnion_of_mem id ht
    have sub2 : ∀ t ∈ Pt₂, t ⊆ s₂ := fun t ht => by rw [← q2]; exact subset_biUnion_of_mem id ht
    refine ⟨Pt₁ ∪ Pt₂, fun t ht t' ht' hne => ?_, ?_, fun t ht => ?_⟩
    · rcases mem_union.1 ht with h | h <;> rcases mem_union.1 ht' with h' | h'
      · exact p1 t h t' h' hne
      · exact disjoint_of_subset_left (sub1 t h) (disjoint_of_subset_right (sub2 t' h') d1)
      · exact disjoint_of_subset_left (sub2 t h) (disjoint_of_subset_right (sub1 t' h') d1.symm)
      · exact q1 t h t' h' hne
    · rw [union_biUnion, p2, q2, d2]
    · have go : ∀ s', (s' = s₁ ∨ s' = s₂) → D ≤ #s' → 4 * #s' ≤ 3 * m → (∀ f, |fq F t f / #t - fq F s' f / #s'| ≤ 140 * √w * ((√D)⁻¹ - (√(#s' : ℝ))⁻¹) * ∑ x, f x ^ 2) →
          ∀ f, |fq F t f / #t - fq F s f / m| ≤ 140 * √w * ((√D)⁻¹ - (√m)⁻¹) * ∑ x, f x ^ 2 := by
        intro s' h1 h2 h3 h4 f
        have n0 : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        refine (abs_sub_le _ (fq F s' f / #s') _).trans ((add_le_add (h4 f) (half s' h1 f)).trans ?_)
        rw [← add_mul, add_comm]
        exact mul_le_mul_of_nonneg_right (err _ h2 h3) n0
      rcases mem_union.1 ht with h | h
      · obtain ⟨a1, a2, a3⟩ := p3 t h
        exact ⟨a1, a2, go s₁ (.inl rfl) (by omega) (by omega) a3⟩
      · obtain ⟨a1, a2, a3⟩ := q3 t h
        exact ⟨a1, a2, go s₂ (.inr rfl) (by omega) (by omega) a3⟩

end Halving

/-- **Splitting** a `2 h`-regular graph into regular graphs of degrees `2 t`, `D ≤ t < 2 D`, which are close to it. -/
theorem splitting {H : SimpleGraph V} {h : ℕ} (hH : IsRegular H (2 * h)) {w : ℕ} (hw : 1 ≤ w) (hN : (Fintype.card V : ℝ) ≤ Real.exp w) {D : ℕ}
    (hD : 1 ≤ D) (hDh : D ≤ h) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (S : κ → SimpleGraph V) (t : κ → ℕ), Disj S ∧ un S univ = H ∧
      ∑ i, t i = h ∧ ∀ i, IsRegular (S i) (2 * t i) ∧ D ≤ t i ∧ t i < 2 * D ∧ IsNear H (2 * h) (S i) (2 * t i) (70 * √(w / D)) := by
  obtain ⟨F, f1, f2, f3⟩ := two_factors hH
  obtain ⟨Pt, p1, p2, p3⟩ := exists_groups f2 hw hN hD h univ (by simp) hDh
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have fqe : ∀ s f, fq F s f = qf (adjM (un F s)) f := fun s f => by rw [adjM_un f1, qf_sum]; rfl
  refine ⟨{t // t ∈ Pt}, inferInstance, inferInstance, fun t => un F t.1, fun t => #t.1, ?_, ?_, ?_, fun t => ?_⟩
  · rintro t t' x y ⟨i, hi, h1⟩ ⟨j, hj, h2⟩
    have hij := f1 i j x y h1 h2
    subst hij
    by_contra c
    exact disjoint_left.1 (p1 t.1 t.2 t'.1 t'.2 fun h => c (Subtype.ext h)) hi hj
  · rw [← f3]
    ext x y
    constructor
    · rintro ⟨t, -, i, hi, h1⟩; exact ⟨i, mem_univ _, h1⟩
    · rintro ⟨i, -, h1⟩
      have : i ∈ Pt.biUnion id := by rw [p2]; exact mem_univ _
      obtain ⟨t, ht, hi⟩ := mem_biUnion.1 this
      exact ⟨⟨t, ht⟩, mem_univ _, i, hi, h1⟩
  · have h1 := card_biUnion (s := Pt) (t := id) fun t ht t' ht' hne => p1 t ht t' ht' hne
    rw [p2, card_univ, Fintype.card_fin] at h1
    exact (sum_coe_sort Pt fun t => #t).trans h1.symm
  · obtain ⟨a1, a2, a3⟩ := p3 t.1 t.2
    refine ⟨?_, a1, a2, fun f => ?_⟩
    · have := un_regular f1 (r := fun _ => 2) f2 t.1
      rwa [sum_const, smul_eq_mul, mul_comm] at this
    · have n0 : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have h1 := a3 f
      rw [fqe, fqe, f3] at h1
      have e : qf (adjM (un F t.1)) f / (2 * #t.1 : ℕ) - qf (adjM H) f / (2 * h : ℕ) = (qf (adjM (un F t.1)) f / #t.1 - qf (adjM H) f / h) / 2 := by
        push_cast; ring
      rw [e, abs_div, abs_two]
      have h2 : 140 * √(w : ℝ) * ((√D)⁻¹ - (√h)⁻¹) * ∑ x, f x ^ 2 ≤ 140 * √(w / D) * ∑ x, f x ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ n0
        rw [Real.sqrt_div (Nat.cast_nonneg w), div_eq_mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      linarith

end Decomp.Large
