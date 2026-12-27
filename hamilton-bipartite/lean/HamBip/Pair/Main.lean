module

public import HamBip.Pair.Circ
public import HamBip.Pair.Lap

/-!
# `OnePair` (Lemma 5.4 of the article)
-/

@[expose] public section

namespace HamBip.Pair

open Finset Equiv Filter
open HamBip.Dec
open LatinSeq (cell Atypical bsize)
open LatinSeq.SmallBlock (cells Tup mem_cells)
open HamiltonDecompositions.Row (lap lrow deg vec)
open scoped Classical Topology

noncomputable section

variable {n k m : ℕ} {π ψ : Fin n → Perm (Fin k)}

/-! ## The Laplacian with real entries -/

/-- The number of arcs from `x` to `y`. -/
def Nw {L : Line π ψ} (B : L.Lab) (x y : Fin k ⊕ Fin k) : ℝ := (univ.filter fun a : Ve n => B.tl a = x ∧ B.hd a = y).card

theorem Nw_nonneg {L : Line π ψ} (B : L.Lab) (x y : Fin k ⊕ Fin k) : 0 ≤ Nw B x y := Nat.cast_nonneg _

theorem lap_eq {L : Line π ψ} (B : L.Lab) (r : Fin k ⊕ Fin k) (pos : ∀ x, deg univ B.tl x ≠ 0) :
    ((lap univ B.tl B.hd r).det : ℝ) = (LA (Nw B) r).det := by
  have h := (Int.castRingHom ℝ).map_det (lap univ B.tl B.hd r)
  rw [eq_intCast] at h
  rw [h]
  congr 1
  ext x w
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  by_cases hx : x = r
  · subst hx
    have e1 : lap univ B.tl B.hd x x w = (Pi.single x 1 : _ → ℤ) w := congrFun (if_pos (.inl rfl)) w
    rw [e1, congrFun (LA_root (Nw B) x) w, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  · have e1 : lap univ B.tl B.hd r x w = lrow univ B.tl B.hd x w := congrFun (if_neg (not_or.2 ⟨hx, pos x⟩)) w
    rw [e1, congrFun (LA_row (Nw B) hx) w]
    unfold lrow
    rw [Finset.sum_apply, Finset.sum_apply, Int.cast_sum, ← sum_fiberwise (univ.filter fun a => B.tl a = x) B.hd]
    refine sum_congr rfl fun y _ => ?_
    have e : ∀ a ∈ (univ.filter fun a => B.tl a = x).filter (fun a => B.hd a = y), ((vec x (B.hd a) w : ℤ) : ℝ) = arc x y w := by
      intro a ha
      rw [(mem_filter.1 ha).2]
      unfold vec arc
      rw [Pi.sub_apply, Pi.sub_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
      push_cast; rfl
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, filter_filter]
    rfl

/-! ## The typical sizes -/

/-- The sizes of the cells and of their intersections, up to a relative error `δ`. -/
structure Ty {L : Line π ψ} (B : L.Lab) (δ : ℝ) : Prop where
  size : ∀ x, |((cells π (B.cV x)).card : ℝ) - n / k| ≤ δ * (n / k)
  crossP : ∀ i j, i ≠ j → |((cells π (B.ca 0 i) ∩ cells π (B.ca 1 j)).card : ℝ) - n / (k * (k - 1))| ≤ δ * (n / (k * (k - 1)))
  crossS : ∀ i j, i ≠ j → |((cells ψ (B.ca 0 i) ∩ cells ψ (B.ca 1 j)).card : ℝ) - n / (k * (k - 1))| ≤ δ * (n / (k * (k - 1)))
  sameP : ∀ i, cells π (B.ca 0 i) ∩ cells π (B.ca 1 i) = ∅
  sameS : ∀ i, cells ψ (B.ca 0 i) ∩ cells ψ (B.ca 1 i) = ∅

theorem Nw_bounds {L : Line π ψ} {B : L.Lab} {δ : ℝ} (T : Ty B δ) (x y : Fin k ⊕ Fin k) :
    |Nw B x y - mod ((n : ℝ) / (k * (k - 1))) x y| ≤ δ * mod ((n : ℝ) / (k * (k - 1))) x y := by
  rcases x with i | i <;> rcases y with j | j
  · have : Nw B (.inl i) (.inl j) = 0 := by
      unfold Nw
      rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      rintro (u | v) - ⟨h1, h2⟩ <;> simp [Line.Lab.tl, Line.Lab.hd] at h1 h2
    rw [this]; simp [mod]
  · have : Nw B (.inl i) (.inr j) = (cells ψ (B.ca 0 i) ∩ cells ψ (B.ca 1 j)).card := by
      unfold Nw
      congr 1
      refine (card_bij (fun v _ => (Sum.inr v : Ve n)) (fun v hv => ?_) (fun _ _ _ _ e => Sum.inr.inj e) fun x hx => ?_).symm
      · obtain ⟨h1, h2⟩ := mem_inter.1 hv
        exact mem_filter.2 ⟨mem_univ _, congrArg Sum.inl ((B.lt_iff 0 (.inr v) i).2 (in_inr.2 h1)), congrArg Sum.inr ((B.lt_iff 1 (.inr v) j).2 (in_inr.2 h2))⟩
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
        rcases x with u | v
        · simp [Line.Lab.tl] at h1
        · exact ⟨v, mem_inter.2 ⟨in_inr.1 ((B.lt_iff 0 (.inr v) i).1 (Sum.inl.inj h1)), in_inr.1 ((B.lt_iff 1 (.inr v) j).1 (Sum.inr.inj h2))⟩, rfl⟩
    rw [this]
    simp only [mod]
    split_ifs with e
    · subst e; rw [T.sameS]; simp
    · exact T.crossS i j e
  · have : Nw B (.inr i) (.inl j) = (cells π (B.ca 0 j) ∩ cells π (B.ca 1 i)).card := by
      unfold Nw
      congr 1
      refine (card_bij (fun v _ => (Sum.inl v : Ve n)) (fun v hv => ?_) (fun _ _ _ _ e => Sum.inl.inj e) fun x hx => ?_).symm
      · obtain ⟨h1, h2⟩ := mem_inter.1 hv
        exact mem_filter.2 ⟨mem_univ _, congrArg Sum.inr ((B.lt_iff 1 (.inl v) i).2 (in_inl.2 h2)), congrArg Sum.inl ((B.lt_iff 0 (.inl v) j).2 (in_inl.2 h1))⟩
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
        rcases x with u | v
        · exact ⟨u, mem_inter.2 ⟨in_inl.1 ((B.lt_iff 0 (.inl u) j).1 (Sum.inl.inj h2)), in_inl.1 ((B.lt_iff 1 (.inl u) i).1 (Sum.inr.inj h1))⟩, rfl⟩
        · simp [Line.Lab.tl] at h1
    rw [this]
    simp only [mod]
    split_ifs with e
    · subst e; rw [T.sameP]; simp
    · exact T.crossP j i (Ne.symm e)
  · have : Nw B (.inr i) (.inr j) = 0 := by
      unfold Nw
      rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      rintro (u | v) - ⟨h1, h2⟩ <;> simp [Line.Lab.tl, Line.Lab.hd] at h1 h2
    rw [this]; simp [mod]

/-- **One pair of lines.** -/
theorem line_prob {L : Line π ψ} {B : L.Lab} {δ : ℝ} (T : Ty B δ) (hc : ∀ c, (cells π c).card = (cells ψ c).card) (hk : 3 ≤ k) (n0 : 0 < n)
    (δ0 : 0 ≤ δ) (δk : 8 * (k * δ) ≤ 1) : |cellP π ψ L.Ham - rowPH n k| ≤ 16 * (k * δ) * rowPH n k := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  have k1 : 0 < (k : ℝ) - 1 := by linarith
  have k0 : (0 : ℝ) < k := by linarith
  have δ1 : δ ≤ 1 / 24 := by nlinarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = n / k := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = n / (k * (k - 1)) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qp : q * (k - 1) = p := by rw [hq, hp]; field_simp
  have sz : ∀ x, (1 - δ) * p ≤ (cells π (B.cV x)).card ∧ ((cells π (B.cV x)).card : ℝ) ≤ (1 + δ) * p := by
    intro x
    have := abs_le.1 (T.size x)
    rw [← hp] at this
    constructor <;> linarith [this.1, this.2]
  have pos : ∀ x, 0 < (cells π (B.cV x)).card := by
    intro x
    have h1 : 0 < (1 - δ) * p := mul_pos (by linarith) p0
    exact_mod_cast h1.trans_le (sz x).1
  have hdeg : ∀ x, deg univ B.tl x ≠ 0 := by
    rintro (j | j)
    · rw [B.deg_tl_l, ← hc]; exact (pos (.inl j)).ne'
    · rw [B.deg_tl_r]; exact (pos (.inr j)).ne'
  obtain ⟨j₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [Line.prob_eq B hc pos (.inr j₀), lap_eq B _ hdeg]
  -- the model
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 / k * (1 - 1 / ((k : ℝ) - 1) ^ 2) ^ (k - 1) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by
    have : 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    rw [hM]; exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have mdl : (LA (mod q) (.inr j₀)).det = p ^ (2 * k - 1) * M := by rw [det_model hk, qp, hM]
  have R : rowPH n k = M / p := by unfold rowPH; rw [hM, hp]; field_simp
  have R0 : 0 ≤ rowPH n k := by rw [R]; positivity
  have cardV : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by rw [Fintype.card_sum, Fintype.card_fin]; ring
  have b := Nw_bounds T
  rw [← hq] at b
  have mn := mod_nonneg (k := k) q0.le
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (LA (Nw B) (.inr j₀)).det := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ x, ((cells π (B.cV x)).card : ℝ) := ⟨_, rfl⟩
  have up : d ≤ (1 + δ) ^ (2 * k - 1) * (p ^ (2 * k - 1) * M) := by
    have := det_LA_le (N := Nw B) (N' := mod q) (c := 1 + δ) (by linarith) (Nw_nonneg B) mn (.inr j₀) fun x _ y => by
      have := (abs_le.1 (b x y)).2; linarith
    rwa [cardV, mdl, ← hd] at this
  have lo : p ^ (2 * k - 1) * M ≤ ((1 - δ)⁻¹) ^ (2 * k - 1) * d := by
    have := det_LA_le (N := mod q) (N' := Nw B) (c := (1 - δ)⁻¹) (inv_nonneg.2 (by linarith)) mn (Nw_nonneg B) (.inr j₀) fun x _ y => by
      have h1 := (abs_le.1 (b x y)).1
      rw [← div_eq_inv_mul, le_div_iff₀ (by linarith)]; linarith
    rwa [cardV, mdl, ← hd] at this
  have Plo : ((1 - δ) * p) ^ (2 * k) ≤ P := by
    rw [hP, ← cardV, ← card_univ, ← prod_const]
    have z : 0 ≤ (1 - δ) * p := mul_nonneg (by linarith) p0.le
    gcongr with x _
    exact (sz x).1
  have Pup : P ≤ ((1 + δ) * p) ^ (2 * k) := by
    rw [hP, ← cardV, ← card_univ, ← prod_const]
    gcongr with x _
    exact (sz x).2
  have P0 : 0 < P := lt_of_lt_of_le (pow_pos (mul_pos (by linarith) p0) _) Plo
  rw [← hd, ← hP]
  have pk : p ^ (2 * k) = p ^ (2 * k - 1) * p := by rw [← pow_succ]; congr 1; omega
  have kδ0 : 0 ≤ (k : ℝ) * δ := by positivity
  -- the upper bound
  have hi : d / P ≤ (1 + 16 * (k * δ)) * rowPH n k := by
    have g1 : (1 + δ) ^ (2 * k) ≤ (1 + 16 * (k * δ)) * (1 - δ) ^ (2 * k) := by
      have a : 1 + δ ≤ (1 + 4 * δ) * (1 - δ) := by nlinarith
      have a2 : (1 + 4 * δ) ^ (2 * k) ≤ 1 + 16 * (k * δ) := by
        have e1 : (1 + 4 * δ) ^ (2 * k) ≤ Real.exp (8 * (k * δ)) := by
          have := pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (4 * δ); linarith : 1 + 4 * δ ≤ Real.exp (4 * δ)) (2 * k)
          rw [← Real.exp_nat_mul] at this
          refine this.trans (le_of_eq ?_)
          congr 1; push_cast; ring
        have e2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := 8 * (k * δ)) (by rw [abs_of_nonneg (by positivity)]; exact δk))).2
        rw [abs_of_nonneg (by positivity : 0 ≤ 8 * (k * δ))] at e2
        linarith
      calc (1 + δ) ^ (2 * k) ≤ ((1 + 4 * δ) * (1 - δ)) ^ (2 * k) := pow_le_pow_left₀ (by linarith) a _
        _ = (1 + 4 * δ) ^ (2 * k) * (1 - δ) ^ (2 * k) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right a2 (pow_nonneg (by linarith) _)
    rw [div_le_iff₀ P0, R]
    have g2 : (1 + δ) ^ (2 * k - 1) ≤ (1 + δ) ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by omega)
    calc d ≤ (1 + δ) ^ (2 * k - 1) * (p ^ (2 * k - 1) * M) := up
      _ ≤ (1 + 16 * (k * δ)) * (1 - δ) ^ (2 * k) * (p ^ (2 * k - 1) * M) := mul_le_mul_of_nonneg_right (g2.trans g1) (by positivity)
      _ = (1 + 16 * (k * δ)) * (M / p) * ((1 - δ) * p) ^ (2 * k) := by rw [mul_pow, pk]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left Plo (by positivity)
  -- the lower bound
  have low : (1 - 16 * (k * δ)) * rowPH n k ≤ d / P := by
    have g1 : (1 - 16 * (k * δ)) * (1 + δ) ^ (2 * k) ≤ (1 - δ) ^ (2 * k) := by
      have a : (1 - 2 * δ) * (1 + δ) ≤ 1 - δ := by nlinarith
      have a2 : 1 - 16 * (k * δ) ≤ (1 - 2 * δ) ^ (2 * k) := by
        have := one_add_mul_le_pow (a := -(2 * δ)) (by linarith) (2 * k)
        push_cast at this
        have e : 1 + -(2 * δ) = 1 - 2 * δ := by ring
        rw [e] at this
        linarith
      calc _ ≤ (1 - 2 * δ) ^ (2 * k) * (1 + δ) ^ (2 * k) := mul_le_mul_of_nonneg_right a2 (by positivity)
        _ = ((1 - 2 * δ) * (1 + δ)) ^ (2 * k) := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) a _
    have d1 : (1 - δ) ^ (2 * k - 1) * (p ^ (2 * k - 1) * M) ≤ d := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos (by linarith) _)] at lo
      linarith
    have g2 : (1 - δ) ^ (2 * k) ≤ (1 - δ) ^ (2 * k - 1) := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    rw [le_div_iff₀ P0, R]
    rcases le_or_gt 0 (1 - 16 * ((k : ℝ) * δ)) with z | z
    · calc _ ≤ (1 - 16 * (k * δ)) * (M / p) * ((1 + δ) * p) ^ (2 * k) := mul_le_mul_of_nonneg_left Pup (mul_nonneg z (by positivity))
        _ = (1 - 16 * (k * δ)) * (1 + δ) ^ (2 * k) * (p ^ (2 * k - 1) * M) := by rw [mul_pow, pk]; field_simp
        _ ≤ (1 - δ) ^ (2 * k - 1) * (p ^ (2 * k - 1) * M) := mul_le_mul_of_nonneg_right (g1.trans g2) (by positivity)
        _ ≤ d := d1
    · have d0 : 0 ≤ d := le_trans (mul_nonneg (pow_nonneg (by linarith) _) (by positivity)) d1
      have : (1 - 16 * ((k : ℝ) * δ)) * (M / p) * P ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg z.le (by positivity)) P0.le
      linarith
  rw [abs_le]
  constructor <;> linarith

/-! ## Rows and columns -/

section lines
variable {π ψ : Fin n → Perm (Fin (2 * m))}

def labR (a : Fin m) : (RL (π := π) (ψ := ψ) a).Lab where
  ca ε j := toLex (ix a ε, j)
  lt ε x := ph π ψ x (ix a ε)
  inj ε i j h := congrArg Prod.snd (toLex.injective h)
  mem ε j := mem_filter.2 ⟨mem_univ _, rfl⟩
  ln_eq ε x := rfl
  surj ε c hc := ⟨(ofLex c).2, ofLex.injective (Prod.ext (mem_filter.1 hc).2.symm rfl)⟩

def labC (d : Fin m) : (CL (π := π) (ψ := ψ) d).Lab where
  ca ε j := toLex (j, ix d ε)
  lt ε x := (ph π ψ x).symm (ix d ε)
  inj ε i j h := congrArg Prod.fst (toLex.injective h)
  mem ε j := mem_filter.2 ⟨mem_univ _, rfl⟩
  ln_eq ε x := rfl
  surj ε c hc := ⟨(ofLex c).1, ofLex.injective (Prod.ext rfl (mem_filter.1 hc).2.symm)⟩

/-- What "typical" means for one family. -/
theorem typ_family {C δ : ℝ} {χ : Fin n → Perm (Fin (2 * m))} (hC : C * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ) (hm : 2 ≤ m) (h : ¬Atypical C χ) :
    (∀ i j, |((cell χ i j).card : ℝ) - n / ((2 * m : ℕ) : ℝ)| ≤ δ * (n / ((2 * m : ℕ) : ℝ))) ∧
    ∀ i i' j j', i ≠ i' → j ≠ j' → |((cell χ i j ∩ cell χ i' j').card : ℝ) - n / (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1))| ≤
      δ * (n / (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1))) := by
  have k1 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) - 1 := by
    have : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * m)
    linarith
  unfold Atypical at h
  push Not at h
  refine ⟨fun i j => (h.1 i j).trans (mul_le_mul_of_nonneg_right hC (by positivity)), fun i i' j j' hi hj =>
    (h.2 i i' j j' hi hj).trans (mul_le_mul_of_nonneg_right hC (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) k1.le)))⟩

theorem ty_row {C δ : ℝ} (hC : C * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ) (hm : 2 ≤ m) (h : Typical C π ψ) (a : Fin m) : Ty (labR (π := π) (ψ := ψ) a) δ := by
  obtain ⟨-, h1, h2⟩ := h
  have p := typ_family hC hm h1
  have s := typ_family hC hm h2
  have same : ∀ (χ : Fin n → Perm (Fin (2 * m))) i, cells χ ((labR (π := π) (ψ := ψ) a).ca 0 i) ∩ cells χ ((labR (π := π) (ψ := ψ) a).ca 1 i) = ∅ := by
    intro χ i
    rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    intro u h0 h1
    exact ix_ne a ((χ u).injective ((mem_cells.1 h0).trans (mem_cells.1 h1).symm))
  exact ⟨fun x => by rcases x with j | j <;> exact p.1 _ _, fun i j ne => p.2 _ _ _ _ (ix_ne a) ne, fun i j ne => s.2 _ _ _ _ (ix_ne a) ne, same π, same ψ⟩

theorem ty_col {C δ : ℝ} (hC : C * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ) (hm : 2 ≤ m) (h : Typical C π ψ) (d : Fin m) : Ty (labC (π := π) (ψ := ψ) d) δ := by
  obtain ⟨-, h1, h2⟩ := h
  have p := typ_family hC hm h1
  have s := typ_family hC hm h2
  have same : ∀ (χ : Fin n → Perm (Fin (2 * m))) i, cells χ ((labC (π := π) (ψ := ψ) d).ca 0 i) ∩ cells χ ((labC (π := π) (ψ := ψ) d).ca 1 i) = ∅ := by
    intro χ i
    rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    intro u h0 h1
    exact ix_ne d ((mem_cells.1 h0).symm.trans (mem_cells.1 h1))
  exact ⟨fun x => by rcases x with j | j <;> exact p.1 _ _, fun i j ne => p.2 _ _ _ _ ne (ix_ne d), fun i j ne => s.2 _ _ _ _ ne (ix_ne d), same π, same ψ⟩

end lines

theorem bsize_le (n : ℕ) : (bsize n : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- **Lemma 5.4.** -/
theorem onePair : OnePair := by
  intro C
  refine ⟨32 * |C|, by positivity, ?_⟩
  have lim : Tendsto (fun n : ℕ => 16 * |C| * (n : ℝ) ^ (-(19 / 200) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (y := 19 / 200) (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul (16 * |C|)
  filter_upwards [lim.eventually (ge_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n small hn m hm hb π ψ h a
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = |C| * (n : ℝ) ^ (-(1 / 10 : ℝ)) := ⟨_, rfl⟩
  have w0 : 0 ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg nR.le _
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hC : C * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ := by rw [hδ]; exact mul_le_mul_of_nonneg_right (le_abs_self C) w0
  have mb : (m : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) := le_trans (by exact_mod_cast hb) (bsize_le n)
  have δk : 8 * (((2 * m : ℕ) : ℝ) * δ) ≤ 1 := by
    refine le_trans ?_ small
    have e : (n : ℝ) ^ (-(19 / 200) : ℝ) = (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by rw [← Real.rpow_add nR]; norm_num
    rw [e, hδ]
    push_cast
    have := mul_le_mul_of_nonneg_right mb (mul_nonneg (abs_nonneg C) w0)
    linarith
  have hc : ∀ c, (cells π c).card = (cells ψ c).card := fun c => h.1 _ _
  have fin : ∀ x : ℝ, |x - rowPH n (2 * m)| ≤ 16 * (((2 * m : ℕ) : ℝ) * δ) * rowPH n (2 * m) →
      |x - rowPH n (2 * m)| ≤ 32 * |C| * m * (n : ℝ) ^ (-(1 / 10 : ℝ)) * rowPH n (2 * m) := by
    intro x hx
    refine hx.trans (le_of_eq ?_)
    rw [hδ]; push_cast; ring
  constructor
  · have r := line_prob (ty_row hC hm h a) hc (by omega) hn δ0 δk
    have e : (RowH a : Tup (cells π) (cells ψ) → Prop) = (RL a).Ham := funext fun g => propext (rowH_iff g a)
    rw [e]; exact fin _ r
  · have r := line_prob (ty_col hC hm h a) hc (by omega) hn δ0 δk
    have e : (ColH a : Tup (cells π) (cells ψ) → Prop) = (CL a).Ham := funext fun g => propext (colH_iff g a)
    rw [e]; exact fin _ r

end

end HamBip.Pair
