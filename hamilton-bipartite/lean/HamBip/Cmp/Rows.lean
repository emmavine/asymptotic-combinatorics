module

public import HamBip.Glue
public import LatinSeq.Comparison.Colour

/-!
# The colours of a list of Hamiltonian pairs

A complete list with `L` pairs is a Latin square: the rows `2 a` and `2 a + 1` are the pair `a`, the last row is the single matching
if `n` is odd. The colour of a row is its half; the colour of an edge is that of its row.

* `marg1`, `marg2`: the values of a uniformly random embedding at one and at two points are uniform;
* `sum_same`: the mean number of ordered pairs of edges with the same colour, exactly; `sum_alone`: the same for the single matching.
-/

@[expose] public section

namespace HamBip.Cmp

open Finset Equiv
open LatinSeq (Bip IsPartial Pat inj IsCopy cherries)
open LatinSeq.Compare (Fac Em)
open scoped Classical

noncomputable section

variable {n t L v w : ℕ}

/-! ## The Latin square of a list -/

/-- A Latin square whose rows `2 a`, `2 a + 1` are the pair `a`. -/
structure Lst (n t L : ℕ) where
  Φ : Fac n
  P : Fin L → Pr n
  h : t + 2 * L = n
  ht : t ≤ 1
  ed : ∀ a x y, edg (P a) x y ↔ (Φ.col x y).val / 2 = a.val

/-- The rows. -/
def sq (h : t + 2 * L = n) (F : Pre n t L) (i : Fin n) : Perm (Fin n) :=
  if h' : i.val / 2 < L then (if i.val % 2 = 0 then (F.2 ⟨i.val / 2, h'⟩).1 else (F.2 ⟨i.val / 2, h'⟩).2)
  else F.1 ⟨i.val - 2 * L, by have := i.isLt; omega⟩

theorem sq_edg (h : t + 2 * L = n) (F : Pre n t L) (i : Fin n) (h' : i.val / 2 < L) (c : Fin n) : edg (F.2 ⟨i.val / 2, h'⟩) c (sq h F i c) := by
  unfold sq
  rw [dif_pos h']
  split_ifs
  exacts [.inl rfl, .inr rfl]

theorem sq_partial (h : t + 2 * L = n) {F : Pre n t L} (hF : Adm F) : IsPartial (sq h F) := by
  obtain ⟨h1, h2, h3⟩ := hF
  have n2 : ∀ i : Fin n, i.val / 2 < L → 2 ≤ n := fun i hi => by omega
  intro i j ij c e
  by_cases hi : i.val / 2 < L <;> by_cases hj : j.val / 2 < L
  · by_cases hh : i.val / 2 = j.val / 2
    · have ap := h2.apart ⟨i.val / 2, hi⟩ (n2 i hi) c
      have ne : i.val ≠ j.val := fun x => ij (Fin.ext x)
      have jj : (⟨j.val / 2, hj⟩ : Fin L) = ⟨i.val / 2, hi⟩ := Fin.ext hh.symm
      unfold sq at e
      rw [dif_pos hi, dif_pos hj, jj] at e
      rcases Nat.mod_two_eq_zero_or_one i.val with a | a <;> rcases Nat.mod_two_eq_zero_or_one j.val with b | b
      · omega
      · rw [if_pos a, if_neg (by omega)] at e; exact ap e
      · rw [if_neg (by omega), if_pos b] at e; exact ap e.symm
      · omega
    · have x := sq_edg h F i hi c
      have y := sq_edg h F j hj c
      rw [← e] at y
      exact h2.2 _ _ (fun q => hh (congrArg Fin.val q)) c _ ⟨x, y⟩
  · have x := sq_edg h F i hi c
    rw [e] at x
    unfold sq at x
    rw [dif_neg hj] at x
    exact h3 _ _ c x
  · have x := sq_edg h F j hj c
    rw [← e] at x
    unfold sq at x
    rw [dif_neg hi] at x
    exact h3 _ _ c x
  · unfold sq at e
    rw [dif_neg hi, dif_neg hj] at e
    refine h1 (fun q => ij (Fin.ext ?_)) c e
    have := congrArg Fin.val q
    simp only at this
    omega

/-- The list as a Latin square. -/
def ofFull (h : t + 2 * L = n) (ht : t ≤ 1) {F : Pre n t L} (hF : Adm F) : Lst n t L where
  Φ := ⟨sq h F, sq_partial h hF⟩
  P := F.2
  h := h
  ht := ht
  ed a x y := by
    set Φ : Fac n := ⟨sq h F, sq_partial h hF⟩ with hΦ
    constructor
    · intro e
      set r : ℕ := if (F.2 a).1 x = y then 0 else 1 with hr
      have r1 : r ≤ 1 := by rw [hr]; split_ifs <;> omega
      have a1 := a.isLt
      set i : Fin n := ⟨2 * a.val + r, by omega⟩ with hi
      have i2 : i.val / 2 = a.val := by simp only [hi]; omega
      have : Φ.col x y = i := by
        rw [Φ.col_iff]
        change sq h F i x = y
        unfold sq
        have hh : i.val / 2 < L := by omega
        have ha : (⟨i.val / 2, hh⟩ : Fin L) = a := Fin.ext i2
        rw [dif_pos hh, ha]
        by_cases h0 : (F.2 a).1 x = y
        · have : r = 0 := by rw [hr, if_pos h0]
          rw [if_pos (by simp only [hi]; omega)]; exact h0
        · have : r = 1 := by rw [hr, if_neg h0]
          rw [if_neg (by simp only [hi]; omega)]; exact e.resolve_left h0
      rw [this]; exact i2
    · intro e
      have hh : (Φ.col x y).val / 2 < L := by rw [e]; exact a.isLt
      have := sq_edg h F (Φ.col x y) hh x
      have q : sq h F (Φ.col x y) x = y := Φ.apply_col x y
      rw [q] at this
      have ha : (⟨(Φ.col x y).val / 2, hh⟩ : Fin L) = a := Fin.ext e
      rwa [ha] at this

variable (Λ : Lst n t L)

/-- The colour of an edge; `L` for the single matching. -/
def Lst.k (x y : Fin n) : ℕ := (Λ.Φ.col x y).val / 2

theorem Lst.k_le (x y : Fin n) : Λ.k x y ≤ L := by
  have := (Λ.Φ.col x y).isLt; have := Λ.h; have := Λ.ht; unfold Lst.k; omega

/-! ## Uniform values of an embedding -/

theorem two_trans {x x' u u' : Fin n} (h : x ≠ x') (h' : u ≠ u') : ∃ π : Perm (Fin n), π x = u ∧ π x' = u' := by
  refine ⟨swap (swap x u x') u' * swap x u, ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_left]
    refine swap_apply_of_ne_of_ne (fun e => ?_) h'
    have := congrArg (swap x u) e
    rw [swap_apply_right, swap_apply_self] at this
    exact h this
  · rw [Perm.mul_apply, swap_apply_left]

/-- The number of the embeddings with two given values. -/
theorem card_two {a b : Fin v} (ab : a ≠ b) {x x' : Fin n} (h : x ≠ x') :
    (univ.filter fun φ : Fin v ↪ Fin n => φ a = x ∧ φ b = x').card * (univ : Finset (Fin n)).offDiag.card = Fintype.card (Fin v ↪ Fin n) := by
  have eq : ∀ q ∈ (univ : Finset (Fin n)).offDiag, (univ.filter fun φ : Fin v ↪ Fin n => φ a = q.1 ∧ φ b = q.2).card =
      (univ.filter fun φ : Fin v ↪ Fin n => φ a = x ∧ φ b = x').card := by
    intro q hq
    obtain ⟨π, h1, h2⟩ := two_trans (mem_offDiag.1 hq).2.2 h
    refine card_bij' (fun φ _ => φ.trans π.toEmbedding) (fun φ _ => φ.trans π.symm.toEmbedding) (fun φ hφ => ?_) (fun φ hφ => ?_) (fun φ _ => ?_) fun φ _ => ?_
    · obtain ⟨-, e1, e2⟩ := mem_filter.1 hφ
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · change π (φ a) = x; rw [e1, h1]
      · change π (φ b) = x'; rw [e2, h2]
    · obtain ⟨-, e1, e2⟩ := mem_filter.1 hφ
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · change π.symm (φ a) = q.1; rw [e1, ← h1, Equiv.symm_apply_apply]
      · change π.symm (φ b) = q.2; rw [e2, ← h2, Equiv.symm_apply_apply]
    · ext c; simp
    · ext c; simp
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin v ↪ Fin n))) (t := (univ : Finset (Fin n)).offDiag) (f := fun φ => (φ a, φ b))
    fun φ _ => mem_coe.2 (mem_offDiag.2 ⟨mem_univ _, mem_univ _, φ.injective.ne ab⟩)
  rw [← card_univ, this, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun q hq => ?_
  rw [← eq q hq]
  exact congrArg card (filter_congr fun φ _ => by rw [Prod.ext_iff])

theorem card_one (a : Fin v) (x : Fin n) : (univ.filter fun φ : Fin v ↪ Fin n => φ a = x).card * n = Fintype.card (Fin v ↪ Fin n) := by
  have eq : ∀ u ∈ (univ : Finset (Fin n)), (univ.filter fun φ : Fin v ↪ Fin n => φ a = u).card = (univ.filter fun φ : Fin v ↪ Fin n => φ a = x).card := by
    intro u _
    refine card_bij' (fun φ _ => φ.trans (swap u x).toEmbedding) (fun φ _ => φ.trans (swap u x).toEmbedding) (fun φ hφ => ?_) (fun φ hφ => ?_) (fun φ _ => ?_) fun φ _ => ?_
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change swap u x (φ a) = x; rw [(mem_filter.1 hφ).2, swap_apply_left]
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change swap u x (φ a) = u; rw [(mem_filter.1 hφ).2, swap_apply_right]
    · ext c; simp
    · ext c; simp
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin v ↪ Fin n))) (t := (univ : Finset (Fin n))) (f := fun φ => φ a) fun φ _ => mem_univ _
  rw [← card_univ, this, sum_congr rfl eq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- `n (n - 1)`. -/
def N2 (n : ℕ) : ℝ := ((univ : Finset (Fin n)).offDiag.card : ℝ)

theorem N2_eq (n : ℕ) : N2 n = n * ((n : ℝ) - 1) := by
  unfold N2
  rw [offDiag_card, card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring

theorem marg2 {a b : Fin v} (ab : a ≠ b) (G : Fin n → Fin n → ℝ) :
    (∑ φ : Fin v ↪ Fin n, G (φ a) (φ b)) * N2 n = Fintype.card (Fin v ↪ Fin n) * ∑ q ∈ (univ : Finset (Fin n)).offDiag, G q.1 q.2 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Fin n)).offDiag) (g := fun φ : Fin v ↪ Fin n => (φ a, φ b))
    fun φ _ => mem_offDiag.2 ⟨mem_univ _, mem_univ _, φ.injective.ne ab⟩, sum_mul, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have e : ∀ φ ∈ univ.filter (fun φ : Fin v ↪ Fin n => (φ a, φ b) = q), G (φ a) (φ b) = G q.1 q.2 := by
    intro φ hφ
    have := (mem_filter.1 hφ).2
    rw [← this]
  have c : (univ.filter fun φ : Fin v ↪ Fin n => (φ a, φ b) = q) = univ.filter fun φ : Fin v ↪ Fin n => φ a = q.1 ∧ φ b = q.2 :=
    filter_congr fun φ _ => by rw [Prod.ext_iff]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, c, ← card_two ab (mem_offDiag.1 hq).2.2]
  unfold N2; push_cast; ring

theorem marg1 (a : Fin v) (G : Fin n → ℝ) : (∑ φ : Fin v ↪ Fin n, G (φ a)) * n = Fintype.card (Fin v ↪ Fin n) * ∑ x, G x := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Fin n))) (g := fun φ : Fin v ↪ Fin n => φ a) fun φ _ => mem_univ _, sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have e : ∀ φ ∈ univ.filter (fun φ : Fin v ↪ Fin n => φ a = x), G (φ a) = G x := fun φ hφ => by rw [(mem_filter.1 hφ).2]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ← card_one a x]
  push_cast; ring

/-! ## The colours of two edges -/

/-- The number of the pairs of rows with the same colour. -/
def Rk (n : ℕ) : ℝ := ∑ r : Fin n, ∑ r' : Fin n, if r.val / 2 = r'.val / 2 then (1 : ℝ) else 0

theorem Rk_eq (h : t + 2 * L = n) (ht : t ≤ 1) : Rk n = 2 * n - t := by
  have fib : ∀ r : Fin n, (∑ r' : Fin n, if r.val / 2 = r'.val / 2 then (1 : ℝ) else 0) = if r.val < 2 * L then 2 else 1 := by
    intro r
    have rn := r.isLt
    rw [sum_boole]
    split_ifs with hr
    · have : (univ.filter fun r' : Fin n => r.val / 2 = r'.val / 2) = {⟨2 * (r.val / 2), by omega⟩, ⟨2 * (r.val / 2) + 1, by omega⟩} := by
        ext r'
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega
      rw [this, card_pair (by simp [Fin.ext_iff])]; norm_num
    · have : (univ.filter fun r' : Fin n => r.val / 2 = r'.val / 2) = {r} := by
        ext r'
        have := r'.isLt
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      rw [this, card_singleton]; norm_num
  unfold Rk
  rw [sum_congr rfl fun r _ => fib r]
  have e : ∀ r : Fin n, (if r.val < 2 * L then (2 : ℝ) else 1) = 2 - if 2 * L ≤ r.val then 1 else 0 := by
    intro r
    by_cases hr : r.val < 2 * L
    · rw [if_pos hr, if_neg (by omega)]; norm_num
    · rw [if_neg hr, if_pos (by omega)]; norm_num
  rw [sum_congr rfl fun r _ => e r, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_boole, nsmul_eq_mul]
  have c : (univ.filter fun r : Fin n => 2 * L ≤ r.val).card = t := by
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ => ?_)
      have := r.isLt; omega
    · refine card_eq_one.2 ⟨⟨2 * L, by omega⟩, ?_⟩
      ext r
      have := r.isLt
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
  rw [c]; ring

/-- `y ↦` the row of `x y`, and `x ↦` the row of `x y`, are bijections. -/
theorem col_bij_right (Φ : Fac n) (x : Fin n) : Function.Bijective fun y => Φ.col x y := by
  refine Finite.injective_iff_bijective.1 fun y y' e => ?_
  have h1 := Φ.apply_col x y
  have h2 := Φ.apply_col x y'
  have e : Φ.col x y = Φ.col x y' := e
  rw [← h1, ← h2, e]

theorem col_bij_left (Φ : Fac n) (y : Fin n) : Function.Bijective fun x => Φ.col x y := by
  refine Finite.injective_iff_bijective.1 fun x x' e => ?_
  have h1 := Φ.apply_col x y
  have h2 := Φ.apply_col x' y
  have e : Φ.col x y = Φ.col x' y := e
  rw [← e] at h2
  exact (Φ.T _).injective (h1.trans h2.symm)

/-- One if the colours are equal. -/
def eqk (a b : ℕ) : ℝ := if a = b then 1 else 0

theorem sum_all (x x' : Fin n) : ∑ y, ∑ y', eqk (Λ.k x y) (Λ.k x' y') = Rk n := by
  have h1 : ∀ r : Fin n, ∑ y', eqk (r.val / 2) (Λ.k x' y') = ∑ r' : Fin n, eqk (r.val / 2) (r'.val / 2) := fun r =>
    (Equiv.ofBijective _ (col_bij_right Λ.Φ x')).sum_comp fun r' : Fin n => eqk (r.val / 2) (r'.val / 2)
  have h2 := (Equiv.ofBijective _ (col_bij_right Λ.Φ x)).sum_comp fun r : Fin n => ∑ r' : Fin n, eqk (r.val / 2) (r'.val / 2)
  exact (sum_congr rfl fun y _ => h1 (Λ.Φ.col x y)).trans h2

theorem sum_off (f : Fin n → Fin n → ℝ) : ∑ q ∈ (univ : Finset (Fin n)).offDiag, f q.1 q.2 = ∑ x, ∑ y, f x y - ∑ x, f x x := by
  have h1 : (univ : Finset (Fin n)).offDiag = univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2 := by ext q; simp
  have h2 : ∀ x, ∑ y, (if x ≠ y then f x y else 0) = ∑ y, f x y - f x x := by
    intro x
    rw [eq_sub_iff_add_eq, ← sum_filter, ← Finset.sum_erase_add univ _ (mem_univ x)]
    congr 1
    exact sum_congr (by ext y; simp [eq_comm]) fun _ _ => rfl
  rw [h1, sum_filter, Fintype.sum_prod_type, sum_congr rfl fun x _ => h2 x, sum_sub_distrib]

/-- Two edges with the same left end. -/
theorem sum_adj_left (x : Fin n) : ∑ q ∈ (univ : Finset (Fin n)).offDiag, eqk (Λ.k x q.1) (Λ.k x q.2) = Rk n - n := by
  rw [sum_off fun y y' => eqk (Λ.k x y) (Λ.k x y'), sum_all]
  simp [eqk]

theorem sum_adj_right (y : Fin n) : ∑ q ∈ (univ : Finset (Fin n)).offDiag, eqk (Λ.k q.1 y) (Λ.k q.2 y) = Rk n - n := by
  rw [sum_off fun x x' => eqk (Λ.k x y) (Λ.k x' y)]
  have : ∑ x, ∑ x', eqk (Λ.k x y) (Λ.k x' y) = Rk n := by
    have h1 : ∀ r : Fin n, ∑ x', eqk (r.val / 2) (Λ.k x' y) = ∑ r' : Fin n, eqk (r.val / 2) (r'.val / 2) := fun r =>
      (Equiv.ofBijective _ (col_bij_left Λ.Φ y)).sum_comp fun r' : Fin n => eqk (r.val / 2) (r'.val / 2)
    have h2 := (Equiv.ofBijective _ (col_bij_left Λ.Φ y)).sum_comp fun r : Fin n => ∑ r' : Fin n, eqk (r.val / 2) (r'.val / 2)
    exact (sum_congr rfl fun x _ => h1 (Λ.Φ.col x y)).trans h2
  rw [this]; simp [eqk]

/-- Two edges without common end. -/
theorem sum_disj : ∑ q ∈ (univ : Finset (Fin n)).offDiag, ∑ r ∈ (univ : Finset (Fin n)).offDiag, eqk (Λ.k q.1 r.1) (Λ.k q.2 r.2) =
    N2 n * Rk n - n * (Rk n - n) := by
  have e : ∀ q ∈ (univ : Finset (Fin n)).offDiag, ∑ r ∈ (univ : Finset (Fin n)).offDiag, eqk (Λ.k q.1 r.1) (Λ.k q.2 r.2) =
      Rk n - ∑ y, eqk (Λ.k q.1 y) (Λ.k q.2 y) := fun q _ => by rw [sum_off fun y y' => eqk (Λ.k q.1 y) (Λ.k q.2 y'), sum_all]
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_comm, sum_congr rfl fun y _ => sum_adj_right Λ y, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rfl

theorem sum_single : ∑ x, ∑ y, eqk (Λ.k x y) L = n * t := by
  have e : ∀ x, ∑ y, eqk (Λ.k x y) L = t := by
    intro x
    have h := Λ.h
    have ht := Λ.ht
    have := (Equiv.ofBijective _ (col_bij_right Λ.Φ x)).sum_comp fun r : Fin n => eqk (r.val / 2) L
    refine (this : ∑ y, eqk (Λ.k x y) L = _).trans ?_
    unfold eqk
    rw [sum_boole]
    congr 1
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ => ?_)
      have := r.isLt; omega
    · refine card_eq_one.2 ⟨⟨2 * L, by omega⟩, ?_⟩
      ext r
      have := r.isLt
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
  rw [sum_congr rfl fun x _ => e x, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The colours of the edges of a copy -/

/-- The colour of the image of an edge. -/
def ck (f : Em v w n) (e : Fin v × Fin w) : ℕ := Λ.k (f.1 e.1) (f.2 e.2)

theorem card_Em : (Fintype.card (Em v w n) : ℝ) = Fintype.card (Fin v ↪ Fin n) * Fintype.card (Fin w ↪ Fin n) := by
  rw [Fintype.card_prod]; push_cast; rfl

/-- Two edges without common vertex. -/
theorem same_disj {a b : Fin v} {c d : Fin w} (ab : a ≠ b) (cd : c ≠ d) :
    (∑ f : Em v w n, eqk (ck Λ f (a, c)) (ck Λ f (b, d))) * (N2 n * N2 n) = Fintype.card (Em v w n) * (N2 n * Rk n - n * (Rk n - n)) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ φ : Fin v ↪ Fin n, (∑ ψ : Fin w ↪ Fin n, eqk (ck Λ (φ, ψ) (a, c)) (ck Λ (φ, ψ) (b, d))) * N2 n =
      Fintype.card (Fin w ↪ Fin n) * ∑ r ∈ (univ : Finset (Fin n)).offDiag, eqk (Λ.k (φ a) r.1) (Λ.k (φ b) r.2) :=
    fun φ => marg2 cd fun y y' => eqk (Λ.k (φ a) y) (Λ.k (φ b) y')
  rw [← mul_assoc, sum_mul, sum_congr rfl fun φ _ => e φ, ← mul_sum, mul_assoc,
    marg2 ab fun x x' => ∑ r ∈ (univ : Finset (Fin n)).offDiag, eqk (Λ.k x r.1) (Λ.k x' r.2), sum_disj, card_Em]
  ring

theorem same_left (a : Fin v) {c d : Fin w} (cd : c ≠ d) :
    (∑ f : Em v w n, eqk (ck Λ f (a, c)) (ck Λ f (a, d))) * N2 n = Fintype.card (Em v w n) * (Rk n - n) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ φ : Fin v ↪ Fin n, (∑ ψ : Fin w ↪ Fin n, eqk (ck Λ (φ, ψ) (a, c)) (ck Λ (φ, ψ) (a, d))) * N2 n =
      Fintype.card (Fin w ↪ Fin n) * (Rk n - n) := fun φ => by
    rw [← sum_adj_left Λ (φ a)]; exact marg2 cd fun y y' => eqk (Λ.k (φ a) y) (Λ.k (φ a) y')
  rw [sum_mul, sum_congr rfl fun φ _ => e φ, sum_const, card_univ, nsmul_eq_mul, card_Em]; ring

theorem same_right {a b : Fin v} (ab : a ≠ b) (c : Fin w) :
    (∑ f : Em v w n, eqk (ck Λ f (a, c)) (ck Λ f (b, c))) * N2 n = Fintype.card (Em v w n) * (Rk n - n) := by
  rw [Fintype.sum_prod_type_right]
  have e : ∀ ψ : Fin w ↪ Fin n, (∑ φ : Fin v ↪ Fin n, eqk (ck Λ (φ, ψ) (a, c)) (ck Λ (φ, ψ) (b, c))) * N2 n =
      Fintype.card (Fin v ↪ Fin n) * (Rk n - n) := fun ψ => by
    rw [← sum_adj_right Λ (ψ c)]; exact marg2 ab fun x x' => eqk (Λ.k x (ψ c)) (Λ.k x' (ψ c))
  rw [sum_mul, sum_congr rfl fun φ _ => e φ, sum_const, card_univ, nsmul_eq_mul, card_Em]; ring

/-- One edge. -/
theorem alone (a : Fin v) (c : Fin w) : (∑ f : Em v w n, eqk (ck Λ f (a, c)) L) * n = Fintype.card (Em v w n) * t := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have : t = 0 := by have := Λ.h; omega
    subst h0; subst this; simp
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [Fintype.sum_prod_type]
  have e : ∀ φ : Fin v ↪ Fin n, (∑ ψ : Fin w ↪ Fin n, eqk (ck Λ (φ, ψ) (a, c)) L) * n =
      Fintype.card (Fin w ↪ Fin n) * ∑ y, eqk (Λ.k (φ a) y) L := fun φ => marg1 c fun y => eqk (Λ.k (φ a) y) L
  have := marg1 (n := n) a fun x => ∑ y, eqk (Λ.k x y) L
  rw [sum_single] at this
  refine mul_right_cancel₀ n0 ?_
  rw [sum_mul, sum_congr rfl fun φ _ => e φ, ← mul_sum, mul_assoc, this, card_Em]; ring

/-! ## All the edges of a pattern -/

variable (H : Pat v w)

/-- The number of ordered pairs of edges with the same colour. -/
def cp (f : Em v w n) : ℕ := (H.offDiag.filter fun q => ck Λ f q.1 = ck Λ f q.2).card
/-- The number of edges in the single matching. -/
def sg1 (f : Em v w n) : ℕ := (H.filter fun e => ck Λ f e = L).card

theorem sum_alone (hn : 0 < n) : ∑ f : Em v w n, (sg1 Λ H f : ℝ) = Fintype.card (Em v w n) * (H.card * t / n) := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∀ f : Em v w n, (sg1 Λ H f : ℝ) = ∑ e ∈ H, eqk (ck Λ f e) L := fun f => by unfold sg1 eqk; rw [sum_boole]
  rw [sum_congr rfl fun f _ => e f, sum_comm]
  have e2 : ∀ e ∈ H, ∑ f : Em v w n, eqk (ck Λ f e) L = Fintype.card (Em v w n) * (t / n) := by
    rintro ⟨a, c⟩ _
    rw [← mul_div_assoc, eq_div_iff n0]; exact alone Λ a c
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul]; ring

/-- The mean number of ordered pairs with the same colour. -/
theorem sum_same (hn : 2 ≤ n) : ∑ f : Em v w n, (cp Λ H f : ℝ) = (Fintype.card (Em v w n) : ℝ) *
    ((LatinSeq.Compare.Dpairs H).card * ((N2 n * Rk n - n * (Rk n - n)) / (N2 n * N2 n)) + 2 * cherries H * ((Rk n - n) / N2 n)) := by
  have N0 : N2 n ≠ 0 := by
    rw [N2_eq]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_ne_zero (by linarith) (by linarith)
  have e : ∀ f : Em v w n, (cp Λ H f : ℝ) = ∑ q ∈ H.offDiag, eqk (ck Λ f q.1) (ck Λ f q.2) := fun f => by unfold cp eqk; rw [sum_boole]
  rw [sum_congr rfl fun f _ => e f, sum_comm]
  set E : ℝ := (Fintype.card (Em v w n) : ℝ) with hE
  have e2 : ∀ q ∈ H.offDiag, ∑ f : Em v w n, eqk (ck Λ f q.1) (ck Λ f q.2) =
      if q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 then E * ((N2 n * Rk n - n * (Rk n - n)) / (N2 n * N2 n)) else E * ((Rk n - n) / N2 n) := by
    rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ hq
    have ne := (mem_offDiag.1 hq).2.2
    dsimp only
    split_ifs with h
    · rw [← mul_div_assoc, eq_div_iff (mul_ne_zero N0 N0)]; exact same_disj Λ h.1 h.2
    · rw [← mul_div_assoc, eq_div_iff N0]
      by_cases ab : a = b
      · subst ab
        exact same_left Λ a fun e => ne (by rw [e])
      · have cd : c = d := by by_contra cd; exact h ⟨ab, cd⟩
        subst cd
        exact same_right Λ ab c
  rw [sum_congr rfl e2, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have c1 : (H.offDiag.filter fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2) = LatinSeq.Compare.Dpairs H := rfl
  have c2 := card_filter_add_card_filter_not (s := H.offDiag) fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2
  have c3 := LatinSeq.Compare.card_Dpairs H
  have c4 : (H.offDiag.card : ℝ) = H.card * ((H.card : ℝ) - 1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  rw [c1] at c2 ⊢
  have c5 : ((H.offDiag.filter fun q => ¬(q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)).card : ℝ) = 2 * cherries H := by
    have : ((LatinSeq.Compare.Dpairs H).card : ℝ) + ((H.offDiag.filter fun q => ¬(q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)).card : ℝ) = H.offDiag.card := by exact_mod_cast c2
    linarith
  rw [c5]; ring

end

end HamBip.Cmp
