module

public import ArcMarginals.Realization.System.RemovalStep
public import ArcMarginals.Realization.Statement

@[expose] public section

/-!
# Before slicing: sizes, pool of contracted arcs, removal of a bounded number of rows and columns
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace Realization.OneClassMain

open Finset Filter Topology Toolbox Realization.Slicing Realization.System

variable {V : Type} [Fintype V] [DecidableEq V]

/-- (H5) forces the type to be larger than any fixed power of `n`. -/
lemma big_card [Nonempty V] {W : V → V → ℝ} (hW : Bistochastic₂ W) {a D : ℝ} {nn : ℕ → ℕ} {n C : ℕ}
    (ha : 0 < a) (hdisp : Dispersed a D 1 nn n W) (hn : 2 ≤ n) (hnn : nn C ≤ n) : n ^ C < Fintype.card V := by
  by_contra h
  rw [not_lt] at h
  have hc : ((univ : Finset V).card : ℝ) ≤ (n : ℝ) ^ C := by rw [card_univ]; exact_mod_cast h
  have key := hdisp.localNorm C hnn univ univ hc hc 1 1
  simp only [Pi.one_apply, mul_one, one_pow, hW.row, sum_const, card_univ, nsmul_eq_mul, one_mul] at key
  have N0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have nR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have lt1 : (n : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg nR (by linarith)
  have p0 : 0 ≤ (n : ℝ) ^ (-a) := Real.rpow_nonneg (by linarith) _
  have lt2 : ((n : ℝ) ^ (-a)) ^ 2 < 1 := pow_lt_one₀ p0 lt1 two_ne_zero
  have := mul_lt_mul_of_pos_right lt2 (mul_pos N0 N0)
  nlinarith

/-- `m` arcs with `2m` distinct ends. -/
lemma exists_arcs {W : V → V → ℝ} (hW : Bistochastic₂ W) (diag : ∀ v, W v v = 0) {Δ : ℕ}
    (col : ∀ y, (univ.filter fun x => W x y ≠ 0).card ≤ Δ) (m : ℕ) (big : 2 * m * (Δ + 1) < Fintype.card V) :
    ∃ x y : Fin m → V, Function.Injective (Sum.elim x y) ∧ ∀ i, W (x i) (y i) ≠ 0 := by
  induction m with
  | zero =>
    refine ⟨finZeroElim, finZeroElim, fun a => ?_, fun i => i.elim0⟩
    rcases a with i | i <;> exact i.elim0
  | succ m ih =>
    have le : 2 * m * (Δ + 1) ≤ 2 * (m + 1) * (Δ + 1) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨x, y, inj, arc⟩ := ih (lt_of_le_of_lt le big)
    set U : Finset V := univ.image (Sum.elim x y) with hU
    have Uc : U.card ≤ 2 * m := by
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_sum, Fintype.card_fin]; omega
    set Bad := U ∪ U.biUnion fun u => univ.filter fun v => W v u ≠ 0 with hBad
    have Bc : Bad.card < Fintype.card V := by
      have h1 := card_union_le U (U.biUnion fun u => univ.filter fun v => W v u ≠ 0)
      have h2 : (U.biUnion fun u => univ.filter fun v => W v u ≠ 0).card ≤ U.card * Δ :=
        card_biUnion_le_card_mul _ _ Δ fun u _ => col u
      have h3 : U.card * (Δ + 1) ≤ 2 * (m + 1) * (Δ + 1) := Nat.mul_le_mul_right _ (by omega)
      have h4 : U.card * (Δ + 1) = U.card * Δ + U.card := by ring
      rw [← hBad] at h1
      omega
    obtain ⟨a, ha⟩ : ∃ a, a ∉ Bad := by
      by_contra h
      push Not at h
      have := card_le_card (show univ ⊆ Bad from fun v _ => h v)
      rw [card_univ] at this
      omega
    rw [hBad, mem_union, not_or] at ha
    obtain ⟨b, hb⟩ : ∃ b, W a b ≠ 0 := by
      by_contra h
      push Not at h
      have := hW.row a
      rw [sum_eq_zero fun v _ => h v] at this
      exact zero_ne_one this
    have bU : b ∉ U := fun h => ha.2 (mem_biUnion.2 ⟨b, h, mem_filter.2 ⟨mem_univ _, hb⟩⟩)
    have ab : a ≠ b := fun h => hb (by rw [h, diag])
    have xU : ∀ i, x i ∈ U := fun i => mem_image.2 ⟨Sum.inl i, mem_univ _, rfl⟩
    have yU : ∀ i, y i ∈ U := fun i => mem_image.2 ⟨Sum.inr i, mem_univ _, rfl⟩
    have ix : Function.Injective x := fun i j h => Sum.inl.inj (inj (a₁ := Sum.inl i) (a₂ := Sum.inl j) h)
    have iy : Function.Injective y := fun i j h => Sum.inr.inj (inj (a₁ := Sum.inr i) (a₂ := Sum.inr j) h)
    have xy : ∀ i j, x i ≠ y j := fun i j h =>
      Sum.inl_ne_inr (inj (a₁ := Sum.inl i) (a₂ := Sum.inr j) h)
    refine ⟨Fin.cons a x, Fin.cons b y, Function.Injective.sumElim ?_ ?_ fun i j => ?_, fun i => ?_⟩
    · exact Fin.cons_injective_iff.2 ⟨fun ⟨i, h⟩ => ha.1 (h ▸ xU i), ix⟩
    · exact Fin.cons_injective_iff.2 ⟨fun ⟨i, h⟩ => bU (h ▸ yU i), iy⟩
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simpa using ab
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact fun h => ha.1 (h ▸ yU j)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact fun h => bU (h ▸ xU i)
        | succ j => simpa using xy i j
    · induction i using Fin.cases with
      | zero => simpa using hb
      | succ i => simpa using arc i

/-- Removal of a boundedly small set of removed rows and columns. -/
theorem remove_few (a B D : ℝ) (ha : 0 < a) (ha1 : a < 1) (hB : 0 ≤ B) (hD : 1 ≤ D) (k : ℕ)
    (nn : ℕ → ℕ) : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ (∀ n, 0 ≤ η n) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α : Type) [Fintype α] [DecidableEq α] (W : α → α → ℝ),
      Bistochastic₂ W → Dispersed a D 1 nn n W → HasBlockGap W univ univ ((n : ℝ) ^ (-B)) →
      Real.log (Fintype.card α) ≤ (n : ℝ) ^ D →
    ∀ Ex En : Finset α, Ex.card ≤ k → En.card = Ex.card →
    ∃ Z : α → α → ℝ, (∀ x y, 0 ≤ Z x y) ∧ (∀ x y, Z x y ≠ 0 → x ∉ Ex ∧ y ∉ En) ∧
      (∀ x, x ∉ Ex → ∑ y, Z x y = 1) ∧ (∀ y, y ∉ En → ∑ x, Z x y = 1) ∧
      (∀ x y, x ∉ Ex → y ∉ En → |Z x y - W x y| ≤ η n * W x y) ∧
      HasBlockGap Z (univ \ Ex) (univ \ En) ((n : ℝ) ^ (-(B + 1))) := by
  classical
  set j : ℕ := ⌈(B + 3 * D + 1) / a⌉₊ with hj
  have aj : B + 3 * D + 1 ≤ a * j := by
    have := Nat.le_ceil ((B + 3 * D + 1) / a)
    rw [← hj, div_le_iff₀ ha] at this
    linarith
  set b : ℕ → ℝ := fun n => (n : ℝ) ^ (-a) with hb
  set F0 : ℕ → ℝ := fun n => k * b n with hF0
  set H' : ℕ → ℝ := fun n => b n ^ j * Real.sqrt (2 * k * (n : ℝ) ^ D) * F0 n with hH'
  set η : ℕ → ℝ := fun n => 2 * ((j : ℝ) * (2 * F0 n) + 6 * (2 : ℝ) ^ (B / D + 2) *
    (n : ℝ) ^ (B + 2 * D) * (2 ^ j * (b n ^ j * Real.sqrt (2 * k * (n : ℝ) ^ D) * (2 * F0 n))))
    with hη
  have b00 : ∀ n, 0 ≤ b n := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have F00 : ∀ n, 0 ≤ F0 n := fun n => mul_nonneg (Nat.cast_nonneg _) (b00 n)
  have η0 : ∀ n, 0 ≤ η n := by
    intro n
    have p1 : 0 ≤ (2 : ℝ) ^ (B / D + 2) := Real.rpow_nonneg two_pos.le _
    have p2 : 0 ≤ (n : ℝ) ^ (B + 2 * D) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have p3 := F00 n
    have p4 := b00 n
    simp only [hη]
    positivity
  have F0t : Tendsto F0 atTop (𝓝 0) := by
    have := tendsto_const_rpow (k : ℝ) (show -a < 0 by linarith)
    exact this.congr fun n => by simp only [hF0, hb]
  have main : ∀ s : ℝ, s ≤ B + 2 * D → Tendsto (fun n : ℕ => (n : ℝ) ^ s * H' n) atTop (𝓝 0) := by
    intro s hs
    set e : ℝ := s + D / 2 - a * j - a with he
    have e0 : e < 0 := by rw [he]; linarith
    refine (tendsto_const_rpow (Real.sqrt (2 * k) * k) e0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have x0 : (0 : ℝ) < n := by exact_mod_cast hn
    have sq : Real.sqrt (2 * k * (n : ℝ) ^ D) = Real.sqrt (2 * k) * (n : ℝ) ^ (D / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ D), ← Real.rpow_mul x0.le,
        mul_one_div]
    have pw : ((n : ℝ) ^ (-a)) ^ j = (n : ℝ) ^ (-a * j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul x0.le]
    have ex : (n : ℝ) ^ e = (n : ℝ) ^ s * (n : ℝ) ^ (-a * j) * (n : ℝ) ^ (D / 2) * (n : ℝ) ^ (-a) := by
      rw [← Real.rpow_add x0, ← Real.rpow_add x0, ← Real.rpow_add x0]
      congr 1; rw [he]; ring
    simp only [hH', hF0, hb]
    rw [ex, sq, pw]
    ring
  have losst : Tendsto (fun n : ℕ => 8 * (j : ℝ) ^ 2 * F0 n + 4 * (n : ℝ) ^ B * H' n) atTop (𝓝 0) := by
    have := (F0t.const_mul (8 * (j : ℝ) ^ 2)).add ((main B (by linarith)).const_mul 4)
    simp only [mul_zero, add_zero] at this
    exact this.congr fun n => by ring
  have ηt : Tendsto η atTop (𝓝 0) := by
    have := ((F0t.const_mul (4 * (j : ℝ))).add
      ((main (B + 2 * D) le_rfl).const_mul (24 * (2 : ℝ) ^ (B / D + 2) * 2 ^ j)))
    simp only [mul_zero, add_zero] at this
    exact this.congr fun n => by simp only [hη, hH']; ring
  set C : ℕ := ⌈D * j⌉₊ with hC
  have ev : ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ nn C ≤ n ∧ F0 n ≤ 1 / 2 ∧
      8 * (j : ℝ) ^ 2 * F0 n + 4 * (n : ℝ) ^ B * H' n ≤ 1 / 2 ∧ η n ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (nn C),
      F0t.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      losst.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      ηt.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨η, ηt, η0, n₀, fun n hn α _ _ W hW hdisp hgapW hsize Ex En cEx cEn => ?_⟩
  obtain ⟨n8, nC, F0h, lossh, ηh⟩ := hn₀ n hn
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have x0 : (0 : ℝ) < n := by linarith
  have loc : ∀ S T : Finset α, S.card ≤ n ^ C → T.card ≤ n ^ C → LocalNormLE W S T (b n) := by
    intro S T hS hT
    have h := hdisp.localNorm C nC S T (by exact_mod_cast hS) (by exact_mod_cast hT)
    rwa [one_mul] at h
  have entry : ∀ x y, W x y ≤ b n := by
    intro x y
    have one_le : 1 ≤ n ^ C := Nat.one_le_pow _ _ (by omega)
    have h := loc {x} {y} (by rwa [card_singleton]) (by rwa [card_singleton]) 1 1
    simp only [sum_singleton, Pi.one_apply, mul_one, one_pow] at h
    exact (abs_le_of_sq_le_sq' h (b00 n)).2
  set d : ℕ := ⌊(n : ℝ) ^ D⌋₊ with hd
  have nD1 : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow x1 (by linarith)
  have d1 : 1 ≤ d := Nat.le_floor (by simpa using nD1)
  have dn : (d : ℝ) ≤ (n : ℝ) ^ D := Nat.floor_le (by linarith)
  have dM : d ^ j ≤ n ^ C := by
    have h : (d : ℝ) ^ j ≤ (n : ℝ) ^ C := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) dn j).trans ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ D), ← Real.rpow_mul x0.le, ← Real.rpow_natCast (n : ℝ) C]
      exact Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
    exact_mod_cast h
  have deg : ∀ z, (univ.filter fun w => symW W s(z, w) ≠ 0).card ≤ d := by
    intro z
    refine Nat.le_floor ?_
    rcases z with x | y
    · have h : (univ.filter fun w => symW W s(Sum.inl x, w) ≠ 0)
          ⊆ (univ.filter fun y => W x y ≠ 0).image Sum.inr := by
        intro w hw
        rcases w with x' | y'
        · simp at hw
        · exact mem_image.2 ⟨y', by simpa using hw, rfl⟩
      exact le_trans (Nat.cast_le.2 ((card_le_card h).trans card_image_le)) (hdisp.row_deg x)
    · have h : (univ.filter fun w => symW W s(Sum.inr y, w) ≠ 0)
          ⊆ (univ.filter fun x => W x y ≠ 0).image Sum.inl := by
        intro w hw
        rcases w with x' | y'
        · exact mem_image.2 ⟨x', by simpa using hw, rfl⟩
        · simp at hw
      exact le_trans (Nat.cast_le.2 ((card_le_card h).trans card_image_le)) (hdisp.col_deg y)
  have locW := local_sym W (Function.Embedding.refl α) (Function.Embedding.refl α) loc
  have gap : HasGap (symW W) ((n : ℝ) ^ (-B)) := by
    intro g
    obtain ⟨m, hm⟩ := hgapW (fun x => g (Sum.inl x)) (fun y => g (Sum.inr y))
    refine ⟨m, ?_⟩
    have d1' : ∀ x, wdeg (symW W) (Sum.inl x) = 1 := fun x => by rw [wdeg_inl]; exact hW.row x
    have d2' : ∀ y, wdeg (symW W) (Sum.inr y) = 1 := fun y => by rw [wdeg_inr]; exact hW.col y
    have Yw : IsWeight (univ : Finset (Sym2 (α ⊕ α))) (symW W) := by
      refine ⟨fun e => ?_, fun e he => absurd (mem_univ e) he⟩
      induction e using Sym2.ind with
      | h u v => rcases u with x | y <;> rcases v with x' | y' <;> simp [hW.nonneg]
    rw [energy_symW W Yw, Fintype.sum_sum_type]
    simp only [d1', d2', one_mul]
    exact hm
  have hsize' : (Fintype.card α : ℝ) + Fintype.card α ≤ 2 * Real.exp ((n : ℝ) ^ D) := by
    have h : (Fintype.card α : ℝ) ≤ Real.exp ((n : ℝ) ^ D) := by
      rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
      · rw [h, Nat.cast_zero]; exact (Real.exp_pos _).le
      · have h' : (0 : ℝ) < Fintype.card α := by exact_mod_cast h
        rw [← Real.exp_log h']
        exact Real.exp_le_exp.2 hsize
    linarith
  have hbal : (univ \ Ex).card = (univ \ En).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), cEn]
  have near : ∀ v : α ⊕ α, ((univ.filter fun r => (Sum.elim (fun x => x ∈ Ex) (fun y => y ∈ En) r) ∧
      r ∈ (nb fun z w => symW W s(z, w))^[j + 1] {v}).card) ≤ 2 * k := by
    intro v
    have h : (univ.filter fun r => (Sum.elim (fun x => x ∈ Ex) (fun y => y ∈ En) r) ∧
        r ∈ (nb fun z w => symW W s(z, w))^[j + 1] {v}) ⊆ Ex.image Sum.inl ∪ En.image Sum.inr := by
      intro r hr
      have h := (mem_filter.1 hr).2.1
      rcases r with x | y
      · exact mem_union_left _ (mem_image_of_mem _ h)
      · exact mem_union_right _ (mem_image_of_mem _ h)
    have h1 := (card_le_card h).trans (card_union_le _ _)
    have i1 : (Ex.image (Sum.inl : α → α ⊕ α)).card ≤ Ex.card := card_image_le
    have i2 : (En.image (Sum.inr : α → α ⊕ α)).card ≤ En.card := card_image_le
    omega
  exact passage W hW Ex En hbal (n := n) (j := j) (d := d) (M := n ^ C) (cD := k) (B := B) (D := D)
    (b := b n) n8 hB hD (b00 n) hsize' deg d1 dn locW dM entry
    (fun x => (card_filter_le _ _).trans (cEn.le.trans cEx))
    (fun y => (card_filter_le _ _).trans cEx) near gap (F0 := F0 n) (H' := H' n) (η := η n) rfl F0h rfl
    lossh le_rfl ηh

end Realization.OneClassMain
