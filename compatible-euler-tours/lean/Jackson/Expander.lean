module

public import ArcMarginals.Toolbox.Flow.MaxFlow

/-! # Transport, Cheeger's inequality, and the norm of locally sparse graphs -/

@[expose] public section

namespace Jackson
open Finset MeasureTheory

section Transport
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Real transport with capacities, from the cut condition. -/
theorem transport (c : ι → κ → ℝ) (hc : ∀ i j, 0 ≤ c i j) (p : ι → ℝ) (q : κ → ℝ) (hbal : ∑ i, p i = ∑ j, q j)
    (hcut : ∀ (A : ι → Prop) (B : κ → Prop) [DecidablePred A] [DecidablePred B],
      (∑ i, if A i then p i else 0) - (∑ j, if B j then q j else 0) ≤ ∑ i, ∑ j, if A i ∧ ¬ B j then c i j else 0) :
    ∃ W : ι → κ → ℝ, (∀ i j, 0 ≤ W i j) ∧ (∀ i j, W i j ≤ c i j) ∧ (∀ i, ∑ j, W i j = p i) ∧ ∀ j, ∑ i, W i j = q j := by
  classical
  let Δ : (ι → κ → ℝ) →ₗ[ℝ] (ι ⊕ κ → ℝ) :=
    { toFun := fun W => Sum.elim (fun i => ∑ j, W i j) (fun j => ∑ i, W i j)
      map_add' := fun a b => by funext v; cases v <;> simp [sum_add_distrib]
      map_smul' := fun r a => by funext v; cases v <;> simp [mul_sum] }
  have hKc : IsCompact (Δ '' Set.Icc 0 c) := isCompact_Icc.image (Δ.continuous_of_finiteDimensional)
  have hKconv : Convex ℝ (Δ '' Set.Icc 0 c) := (convex_Icc _ _).linear_image Δ
  by_cases hd : Sum.elim p q ∈ Δ '' Set.Icc 0 c
  · obtain ⟨W, ⟨h0, h1⟩, hW⟩ := hd
    exact ⟨W, fun i j => h0 i j, fun i j => h1 i j, fun i => congrFun hW (Sum.inl i), fun j => congrFun hW (Sum.inr j)⟩
  exfalso
  obtain ⟨f, s, hfK, hfd⟩ := geometric_hahn_banach_closed_point hKconv hKc.isClosed hd
  set a : ι ⊕ κ → ℝ := fun v => f (fun w => if v = w then 1 else 0) with ha
  have hf : ∀ x : ι ⊕ κ → ℝ, f x = ∑ v, x v * a v := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ (f : (ι ⊕ κ → ℝ) →ₗ[ℝ] ℝ) x
    simpa [ha, smul_eq_mul] using this
  let W0 : ι → κ → ℝ := fun i j => if 0 < a (Sum.inl i) + a (Sum.inr j) then c i j else 0
  have h1 := hfK (Δ W0) ⟨W0, ⟨fun i j => by simp only [W0]; split_ifs; exacts [hc i j, le_rfl],
    fun i j => by simp only [W0]; split_ifs; exacts [le_rfl, hc i j]⟩, rfl⟩
  have h2 : f (Δ W0) = ∑ i, ∑ j, c i j * max (a (Sum.inl i) - -a (Sum.inr j)) 0 := by
    rw [hf, Fintype.sum_sum_type]
    change ∑ i, (∑ j, W0 i j) * a (Sum.inl i) + ∑ j, (∑ i, W0 i j) * a (Sum.inr j) = _
    simp only [sum_mul]
    rw [sum_comm (s := (univ : Finset κ)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_add, sub_neg_eq_add]
    simp only [W0]
    split_ifs with h
    · rw [max_eq_left h.le]
    · rw [max_eq_right (not_lt.1 h), zero_mul, mul_zero]
  have h3 : f (Sum.elim p q) = ∑ i, p i * a (Sum.inl i) - ∑ j, q j * -a (Sum.inr j) := by
    rw [hf, Fintype.sum_sum_type]; simp [mul_neg]
  have h4 := Toolbox.Flow.dual_ineq c p q hbal hcut (fun i => a (Sum.inl i)) (fun j => -a (Sum.inr j))
  linarith

end Transport

section Cheeger
variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Weight of the boundary of `S` (rows) and `T` (columns). -/
def bdry (W : Q → Q → ℝ) (S T : Finset Q) : ℝ := ∑ x, ∑ y, if (x ∈ S ∧ y ∉ T) ∨ (x ∉ S ∧ y ∈ T) then W x y else 0

lemma coarea {W : Q → Q → ℝ} {h : ℝ}
    (hW : ∀ S T : Finset Q, S.card + T.card ≤ Fintype.card Q → h * (S.card + T.card) ≤ bdry W S T)
    (a b : Q → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hs : (univ.filter fun x => 0 < a x).card + (univ.filter fun x => 0 < b x).card ≤ Fintype.card Q) :
    h * (∑ x, a x + ∑ y, b y) ≤ ∑ x, ∑ y, W x y * |a x - b y| := by
  obtain ⟨T, hT0, hTa, hTb⟩ : ∃ T : ℝ, 0 ≤ T ∧ (∀ x, a x ≤ T) ∧ ∀ x, b x ≤ T := by
    refine ⟨∑ x, a x + ∑ x, b x, add_nonneg (sum_nonneg fun x _ => ha x) (sum_nonneg fun x _ => hb x), fun x => ?_, fun x => ?_⟩
    · have := single_le_sum (fun x _ => ha x) (mem_univ x); have := sum_nonneg fun x (_ : x ∈ univ) => hb x; linarith
    · have := single_le_sum (fun x _ => hb x) (mem_univ x); have := sum_nonneg fun x (_ : x ∈ univ) => ha x; linarith
  let I : ℝ → ℝ → ℝ := fun z t => if t < z then 1 else 0
  have ii : ∀ z, IntervalIntegrable (I z) volume 0 T := fun z => Toolbox.Flow.integrable_ite_lt z T
  have iv : ∀ z, 0 ≤ z → z ≤ T → ∫ t in (0:ℝ)..T, I z t = z := fun z h1 h2 => Toolbox.Flow.integral_ite_lt h1 h2
  let G : Q → Q → ℝ → ℝ := fun x y t => 2 * I (max (a x) (b y)) t - I (a x) t - I (b y) t
  have iG : ∀ x y, IntervalIntegrable (G x y) volume 0 T := fun x y => (((ii _).const_mul 2).sub (ii _)).sub (ii _)
  have vG : ∀ x y, ∫ t in (0:ℝ)..T, G x y t = |a x - b y| := fun x y => by
    simp only [G]
    rw [intervalIntegral.integral_sub (((ii _).const_mul 2).sub (ii _)) (ii _),
      intervalIntegral.integral_sub ((ii _).const_mul 2) (ii _), intervalIntegral.integral_const_mul,
      iv _ ((ha x).trans (le_max_left _ _)) (max_le (hTa x) (hTb y)), iv _ (ha x) (hTa x), iv _ (hb y) (hTb y)]
    rcases le_total (a x) (b y) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  have is : ∀ (F : Q → ℝ → ℝ), (∀ x, IntervalIntegrable (F x) volume 0 T) →
      IntervalIntegrable (fun t => ∑ x, F x t) volume 0 T := fun F hF => by
    have := IntervalIntegrable.sum univ fun x _ => hF x
    convert this using 1; ext t; simp
  have key : ∫ t in (0:ℝ)..T, h * (∑ x, I (a x) t + ∑ y, I (b y) t) ≤ ∫ t in (0:ℝ)..T, ∑ x, ∑ y, W x y * G x y t := by
    refine intervalIntegral.integral_mono_on hT0
      (((is _ fun x => ii _).add (is _ fun x => ii _)).const_mul h)
      (is _ fun x => is _ fun y => (iG x y).const_mul _) fun t ht => ?_
    have c1 := hW (univ.filter fun x => t < a x) (univ.filter fun y => t < b y) (le_trans (add_le_add
      (card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at *; exact ht.1.trans_lt hx)
      (card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at *; exact ht.1.trans_lt hx)) hs)
    have e1 : ∀ z : Q → ℝ, ∑ x, I (z x) t = ((univ.filter fun x => t < z x).card : ℝ) := fun z => by simp [I]
    rw [e1, e1]
    refine c1.trans (le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_))
    simp only [G, I, mem_filter, mem_univ, true_and, lt_max_iff]
    by_cases h1 : t < a x <;> by_cases h2 : t < b y <;> norm_num [h1, h2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (is _ fun x => ii _)
    (is _ fun x => ii _), intervalIntegral.integral_finsetSum fun x _ => ii _,
    intervalIntegral.integral_finsetSum fun x _ => ii _,
    intervalIntegral.integral_finsetSum fun x _ => is _ fun y => (iG x y).const_mul _] at key
  convert key using 2
  · congr 1
    · exact sum_congr rfl fun x _ => (iv _ (ha x) (hTa x)).symm
    · exact sum_congr rfl fun x _ => (iv _ (hb x) (hTb x)).symm
  · rename_i x _
    rw [intervalIntegral.integral_finsetSum fun y _ => (iG x y).const_mul _]
    exact sum_congr rfl fun y _ => by rw [intervalIntegral.integral_const_mul, vG]

lemma half_gap {W : Q → Q → ℝ} {h : ℝ} (h0 : 0 ≤ h) (nn : ∀ x y, 0 ≤ W x y) (row : ∀ x, ∑ y, W x y = 1)
    (col : ∀ y, ∑ x, W x y = 1)
    (hW : ∀ S T : Finset Q, S.card + T.card ≤ Fintype.card Q → h * (S.card + T.card) ≤ bdry W S T)
    (F G : Q → ℝ) (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (hs : (univ.filter fun x => 0 < F x).card + (univ.filter fun x => 0 < G x).card ≤ Fintype.card Q) :
    h ^ 2 / 2 * (∑ x, F x ^ 2 + ∑ y, G y ^ 2) ≤ ∑ x, ∑ y, W x y * (F x - G y) ^ 2 := by
  set N := ∑ x, F x ^ 2 + ∑ y, G y ^ 2 with hN
  set E := ∑ x, ∑ y, W x y * (F x - G y) ^ 2 with hE
  have N0 : 0 ≤ N := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have E0 : 0 ≤ E := sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (nn x y) (sq_nonneg _)
  have c := coarea hW (fun x => F x ^ 2) (fun x => G x ^ 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (by
    have e : ∀ z : Q → ℝ, (∀ x, 0 ≤ z x) → (univ.filter fun x => 0 < z x ^ 2) = univ.filter fun x => 0 < z x :=
      fun z hz => filter_congr fun x _ => ⟨fun h => lt_of_le_of_ne (hz x) fun e => by rw [← e] at h; simp at h, fun h => by positivity⟩
    rw [e F hF, e G hG]; exact hs)
  have cs : (∑ x, ∑ y, W x y * |F x ^ 2 - G y ^ 2|) ^ 2 ≤ E * (2 * N) := by
    have hb : ∑ x, ∑ y, W x y * (F x + G y) ^ 2 ≤ 2 * N := by
      have : ∑ x, ∑ y, W x y * (F x + G y) ^ 2 ≤ ∑ x, ∑ y, (2 * (W x y * F x ^ 2) + 2 * (W x y * G y ^ 2)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => by nlinarith [nn x y, mul_nonneg (nn x y) (sq_nonneg (F x - G y))]
      refine this.trans (le_of_eq ?_)
      simp only [sum_add_distrib, ← mul_sum]
      rw [sum_comm (f := fun x y => W x y * G y ^ 2)]
      simp only [← sum_mul, row, col, one_mul, hN]; ring
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (Q × Q)) (fun z => √(W z.1 z.2) * |F z.1 - G z.2|)
      (fun z => √(W z.1 z.2) * |F z.1 + G z.2|)
    simp only [Fintype.sum_prod_type, mul_pow, sq_abs, Real.sq_sqrt (nn _ _)] at this
    refine le_trans (le_of_eq ?_) (this.trans (mul_le_mul_of_nonneg_left hb E0))
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have h3 : F x ^ 2 - G y ^ 2 = (F x - G y) * (F x + G y) := by ring
    rw [h3, abs_mul]
    linear_combination (-(|F x - G y| * |F x + G y|)) * Real.mul_self_sqrt (nn x y)
  have hh : (h * N) ^ 2 ≤ E * (2 * N) := (pow_le_pow_left₀ (mul_nonneg h0 N0) c 2).trans cs
  rcases N0.eq_or_lt with h1 | h1
  · rw [← h1]; simpa using E0
  · have : N * (h ^ 2 * N) ≤ N * (2 * E) := by nlinarith
    have := le_of_mul_le_mul_left this h1
    linarith

lemma exists_median {D : Type} [Fintype D] [Nonempty D] (w : D → ℝ) : ∃ m : ℝ,
    2 * (univ.filter fun x => m < w x).card ≤ Fintype.card D ∧ 2 * (univ.filter fun x => w x < m).card ≤ Fintype.card D := by
  classical
  let A : Finset ℝ := (univ.image w).filter fun v => 2 * (univ.filter fun x => v < w x).card ≤ Fintype.card D
  have hA : A.Nonempty := by
    obtain ⟨x, -, hx⟩ := exists_max_image (univ : Finset D) w univ_nonempty
    refine ⟨w x, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), ?_⟩⟩
    rw [filter_eq_empty_iff.2 fun y _ => not_lt.2 (hx y (mem_univ _))]; simp
  refine ⟨A.min' hA, (mem_filter.1 (A.min'_mem hA)).2, ?_⟩
  set m := A.min' hA
  by_contra hc
  have hne : (univ.filter fun x => w x < m).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨x, hx, hmax⟩ := exists_max_image _ w hne
  have hxm := (mem_filter.1 hx).2
  have : w x ∈ A := mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), by
    have h1 : (univ.filter fun y => w x < w y) ⊆ (univ.filter fun y => w y < m)ᶜ := fun y hy => by
      simp only [mem_compl, mem_filter, mem_univ, true_and] at *
      exact fun h => absurd (hmax y (by simpa using h)) (not_le.2 hy)
    have h2 := card_le_card h1
    rw [card_compl] at h2; omega⟩
  exact absurd (A.min'_le _ this) (not_le.2 hxm)

/-- **Cheeger's inequality** for a doubly stochastic matrix, seen as a bipartite graph. -/
theorem cheeger {W : Q → Q → ℝ} {h : ℝ} (h0 : 0 ≤ h) (nn : ∀ x y, 0 ≤ W x y) (row : ∀ x, ∑ y, W x y = 1)
    (col : ∀ y, ∑ x, W x y = 1)
    (hW : ∀ S T : Finset Q, S.card + T.card ≤ Fintype.card Q → h * (S.card + T.card) ≤ bdry W S T)
    (f g : Q → ℝ) : ∃ m : ℝ, h ^ 2 / 2 * (∑ x, (f x - m) ^ 2 + ∑ y, (g y - m) ^ 2) ≤ ∑ x, ∑ y, W x y * (f x - g y) ^ 2 := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨0, by simp⟩
  obtain ⟨m, m1, m2⟩ := exists_median (Sum.elim f g)
  have cs : ∀ p : ℝ → Prop, ∀ [DecidablePred p], (univ.filter fun x : Q ⊕ Q => p (Sum.elim f g x)).card =
      (univ.filter fun x => p (f x)).card + (univ.filter fun x => p (g x)).card := fun p _ => by
    simp only [card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rfl
  rw [cs (fun z => m < z), Fintype.card_sum] at m1
  rw [cs (fun z => z < m), Fintype.card_sum] at m2
  have p1 := half_gap h0 nn row col hW (fun x => max (f x - m) 0) (fun x => max (g x - m) 0) (fun _ => le_max_right _ _)
    (fun _ => le_max_right _ _) (by simp only [lt_max_iff, lt_irrefl, or_false, sub_pos]; omega)
  have p2 := half_gap h0 nn row col hW (fun x => max (m - f x) 0) (fun x => max (m - g x) 0) (fun _ => le_max_right _ _)
    (fun _ => le_max_right _ _) (by simp only [lt_max_iff, lt_irrefl, or_false, sub_pos]; omega)
  refine ⟨m, ?_⟩
  have sq : ∀ z : ℝ, (z - m) ^ 2 = max (z - m) 0 ^ 2 + max (m - z) 0 ^ 2 := fun z => by
    rcases le_total z m with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have e : ∑ x, (f x - m) ^ 2 + ∑ y, (g y - m) ^ 2 =
      (∑ x, max (f x - m) 0 ^ 2 + ∑ y, max (g y - m) 0 ^ 2) + (∑ x, max (m - f x) 0 ^ 2 + ∑ y, max (m - g y) 0 ^ 2) := by
    simp only [sq, sum_add_distrib]; ring
  rw [e, mul_add]
  refine (add_le_add p1 p2).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (nn x y)
  rcases le_total (f x) m with h | h <;> rcases le_total (g y) m with h' | h'
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith

end Cheeger

section Sparse
variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A graph in which any sets `S' ⊆ S`, `T' ⊆ T` span at most `K (|S'| + |T'|)` edges has a small norm on `S × T`. -/
theorem sparse_norm (ω : Q → Q → Prop) [∀ x y, Decidable (ω x y)] (S T : Finset Q) (K d : ℕ)
    (hs : ∀ S' ⊆ S, ∀ T' ⊆ T, ((S' ×ˢ T').filter fun z => ω z.1 z.2).card ≤ K * (S'.card + T'.card))
    (hr : ∀ x, (univ.filter fun y => ω x y).card ≤ d) (hc : ∀ y, (univ.filter fun x => ω x y).card ≤ d)
    (W : Q → Q → ℝ) (w : ℝ) (hW0 : ∀ x y, 0 ≤ W x y) (hWw : ∀ x y, W x y ≤ w) (hWω : ∀ x y, ¬ ω x y → W x y = 0)
    (f g : Q → ℝ) :
    (∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y) ^ 2 ≤ w ^ 2 * (4 * K * d) * (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2 := by
  classical
  let X := (S ×ˢ T).filter fun z => ω z.1 z.2
  let t : X → Finset ((Q ⊕ Q) × Fin K) := fun e => ({Sum.inl e.1.1, Sum.inr e.1.2} : Finset (Q ⊕ Q)) ×ˢ univ
  obtain ⟨φ, φi, φt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (fun Y => by
    let S' := Y.image fun e => e.1.1
    let T' := Y.image fun e => e.1.2
    have h1 : Y.card ≤ K * (S'.card + T'.card) := by
      refine le_trans ?_ (hs S' (fun x hx => ?_) T' (fun x hx => ?_))
      · rw [← card_image_of_injective Y Subtype.val_injective]
        refine card_le_card fun z hz => ?_
        obtain ⟨e, he, rfl⟩ := mem_image.1 hz
        exact mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ he, mem_image_of_mem _ he⟩, (mem_filter.1 e.2).2⟩
      · obtain ⟨e, -, rfl⟩ := mem_image.1 hx
        exact (mem_product.1 (mem_filter.1 e.2).1).1
      · obtain ⟨e, -, rfl⟩ := mem_image.1 hx
        exact (mem_product.1 (mem_filter.1 e.2).1).2
    refine h1.trans ?_
    have h2 : (S'.disjSum T') ×ˢ (univ : Finset (Fin K)) ⊆ Y.biUnion t := fun z hz => by
      obtain ⟨z1, z2⟩ := z
      rw [mem_product] at hz
      rw [mem_biUnion]
      rcases mem_disjSum.1 hz.1 with ⟨x, hx, h⟩ | ⟨x, hx, h⟩ <;> obtain ⟨e, he, rfl⟩ := mem_image.1 hx <;>
        exact ⟨e, he, mem_product.2 ⟨by simp only at h; simp [← h], mem_univ _⟩⟩
    have h3 := card_le_card h2
    rw [card_product, card_disjSum, card_univ, Fintype.card_fin, mul_comm] at h3
    exact h3)
  let X1 := X.attach.filter fun e => (φ e).1 = Sum.inl e.1.1
  let X2 := X.attach.filter fun e => (φ e).1 = Sum.inr e.1.2
  -- fibres
  have f1 : ∀ x, (X1.filter fun e => e.1.1 = x).card ≤ K := fun x => by
    refine le_trans (card_le_card_of_injOn (fun e => (φ e).2) (fun _ _ => mem_univ _) fun e he e' he' h => ?_)
      (by rw [card_univ, Fintype.card_fin])
    simp only [X1, coe_filter, mem_filter, Set.mem_setOf_eq, mem_attach, true_and] at he he'
    exact φi (Prod.ext (by rw [he.1, he'.1, he.2, he'.2]) h)
  have f2 : ∀ y, (X2.filter fun e => e.1.2 = y).card ≤ K := fun y => by
    refine le_trans (card_le_card_of_injOn (fun e => (φ e).2) (fun _ _ => mem_univ _) fun e he e' he' h => ?_)
      (by rw [card_univ, Fintype.card_fin])
    simp only [X2, coe_filter, mem_filter, Set.mem_setOf_eq, mem_attach, true_and] at he he'
    exact φi (Prod.ext (by rw [he.1, he'.1, he.2, he'.2]) h)
  have f3 : ∀ y (Y : Finset X), (Y.filter fun e => e.1.2 = y).card ≤ d := fun y Y => by
    refine le_trans (card_le_card_of_injOn (fun e => e.1.1) (fun e he => ?_) fun e he e' he' h => ?_) (hc y)
    · have := (mem_filter.1 he).2
      simpa [← this] using (mem_filter.1 e.2).2
    · simp only [coe_filter, Set.mem_setOf_eq] at he he'
      exact Subtype.ext (Prod.ext h (he.2.trans he'.2.symm))
  have f4 : ∀ x (Y : Finset X), (Y.filter fun e => e.1.1 = x).card ≤ d := fun x Y => by
    refine le_trans (card_le_card_of_injOn (fun e => e.1.2) (fun e he => ?_) fun e he e' he' h => ?_) (hr x)
    · have := (mem_filter.1 he).2
      simpa [← this] using (mem_filter.1 e.2).2
    · simp only [coe_filter, Set.mem_setOf_eq] at he he'
      exact Subtype.ext (Prod.ext (he.2.trans he'.2.symm) h)
  have m1 : ∀ e : X, e.1.1 ∈ S := fun e => (mem_product.1 (mem_filter.1 e.2).1).1
  have m2 : ∀ e : X, e.1.2 ∈ T := fun e => (mem_product.1 (mem_filter.1 e.2).1).2
  have s1 : ∀ (Y : Finset X) (k : ℕ), (∀ x, (Y.filter fun e => e.1.1 = x).card ≤ k) →
      ∑ e ∈ Y, f e.1.1 ^ 2 ≤ k * ∑ x ∈ S, f x ^ 2 := fun Y k hk => by
    rw [← sum_fiberwise_of_maps_to (t := S) (g := fun e : X => e.1.1) (fun e _ => m1 e), mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sum_congr rfl (g := fun _ => f x ^ 2) fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hk x)) (sq_nonneg _)
  have s2 : ∀ (Y : Finset X) (k : ℕ), (∀ x, (Y.filter fun e => e.1.2 = x).card ≤ k) →
      ∑ e ∈ Y, g e.1.2 ^ 2 ≤ k * ∑ x ∈ T, g x ^ 2 := fun Y k hk => by
    rw [← sum_fiberwise_of_maps_to (t := T) (g := fun e : X => e.1.2) (fun e _ => m2 e), mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sum_congr rfl (g := fun _ => g x ^ 2) fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hk x)) (sq_nonneg _)
  set A := ∑ x ∈ S, f x ^ 2
  set B := ∑ y ∈ T, g y ^ 2
  have A0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have B0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have b1 : (∑ e ∈ X1, |f e.1.1| * |g e.1.2|) ^ 2 ≤ K * d * A * B := by
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    simp only [sq_abs]
    refine (mul_le_mul (s1 X1 K f1) (s2 X1 d fun y => f3 y X1) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have b2 : (∑ e ∈ X2, |f e.1.1| * |g e.1.2|) ^ 2 ≤ K * d * A * B := by
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    simp only [sq_abs]
    refine (mul_le_mul (s1 X2 d fun y => f4 y X2) (s2 X2 K f2) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have h1 : |∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y| ≤ w * (∑ e ∈ X1, |f e.1.1| * |g e.1.2| + ∑ e ∈ X2, |f e.1.1| * |g e.1.2|) := by
    have e1 : ∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y = ∑ e ∈ X.attach, W e.1.1 e.1.2 * f e.1.1 * g e.1.2 := by
      rw [sum_attach X fun z => W z.1 z.2 * f z.1 * g z.2, sum_filter, sum_product]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      split_ifs with h
      · rfl
      · rw [hWω x y h]; ring
    have w0 : 0 ≤ w ∨ X = ∅ := by
      rcases X.eq_empty_or_nonempty with h | ⟨z, -⟩
      · exact Or.inr h
      · exact Or.inl ((hW0 z.1 z.2).trans (hWw _ _))
    rcases w0 with w0 | hX
    swap
    · have : X.attach = ∅ := by rw [hX]; rfl
      rw [e1, this]; simp [X1, X2, this]
    rw [e1]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∑ e ∈ X.attach, |W e.1.1 e.1.2 * f e.1.1 * g e.1.2| ≤ ∑ e ∈ X.attach, w * (|f e.1.1| * |g e.1.2|) :=
      sum_le_sum fun e _ => by
        rw [abs_mul, abs_mul, abs_of_nonneg (hW0 _ _), mul_assoc]
        exact mul_le_mul_of_nonneg_right (hWw _ _) (by positivity)
    refine h2.trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ w0
    have h3 : X.attach ⊆ X1 ∪ X2 := fun e he => by
      have := φt e
      simp only [t, mem_product, mem_insert, mem_singleton, mem_univ, and_true] at this
      simpa [X1, X2] using this
    have h4 : ∀ e : X, 0 ≤ |f e.1.1| * |g e.1.2| := fun e => by positivity
    have h5 := sum_le_sum_of_subset_of_nonneg (f := fun e : X => |f e.1.1| * |g e.1.2|) h3 fun e _ _ => h4 e
    have h6 := sum_union_inter (s₁ := X1) (s₂ := X2) (f := fun e : X => |f e.1.1| * |g e.1.2|)
    have h7 := sum_nonneg (s := X1 ∩ X2) fun e _ => h4 e
    linarith
  set a1 := ∑ e ∈ X1, |f e.1.1| * |g e.1.2|
  set a2 := ∑ e ∈ X2, |f e.1.1| * |g e.1.2|
  calc _ = |∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y| ^ 2 := (sq_abs _).symm
    _ ≤ (w * (a1 + a2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = w ^ 2 * (a1 + a2) ^ 2 := by ring
    _ ≤ w ^ 2 * (4 * (K * d * A * B)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a1 - a2)]) (sq_nonneg _)
    _ = _ := by ring

end Sparse
end Jackson
