module

public import ArcMarginals.Realization.System.Removal

@[expose] public section

/-!
# The removal step
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace Realization.System

open Finset Filter Topology Toolbox Realization.Slicing

lemma sum_sub {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (g : ι → ℝ)
    (hg : ∀ x, g x ≠ 0 → p x) : ∑ a : {x // p x}, g a = ∑ x, g x := by
  rw [← sum_subtype (univ.filter p) (fun x => by simp) g]
  exact sum_filter_of_ne fun x _ hx => hg x hx

/-- The local norm of the symmetric weight on two sides follows from that of one ambient matrix. -/
lemma local_sym {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (P : ι → ι → ℝ) (u : α ↪ ι) (v : β ↪ ι) {M : ℕ} {b : ℝ}
    (loc : ∀ S T : Finset ι, S.card ≤ M → T.card ≤ M → LocalNormLE P S T b)
    (S T : Finset (α ⊕ β)) (hS : S.card ≤ M) (hT : T.card ≤ M) :
    LocalNormLE (fun a c => symW (fun x y => P (u x) (v y)) s(a, c)) S T b := by
  classical
  intro f g
  have part : ∀ (U : Finset α) (V : Finset β), U.card ≤ M → V.card ≤ M → ∀ (φ : α → ℝ) (ψ : β → ℝ),
      (∑ x ∈ U, ∑ y ∈ V, P (u x) (v y) * φ x * ψ y) ^ 2 ≤
        b ^ 2 * (∑ x ∈ U, φ x ^ 2) * ∑ y ∈ V, ψ y ^ 2 := by
    intro U V hU hV φ ψ
    have h := loc (U.map u) (V.map v) (by rwa [card_map]) (by rwa [card_map])
      (Function.extend u φ 0) (Function.extend v ψ 0)
    simpa only [sum_map, u.injective.extend_apply, v.injective.extend_apply] using h
  have l : ∀ U : Finset (α ⊕ β), U.card ≤ M → U.toLeft.card ≤ M ∧ U.toRight.card ≤ M := by
    intro U hU
    have := card_toLeft_add_card_toRight (u := U)
    exact ⟨by omega, by omega⟩
  have split : ∀ (U : Finset (α ⊕ β)) (h : α ⊕ β → ℝ),
      ∑ z ∈ U, h z = ∑ x ∈ U.toLeft, h (Sum.inl x) + ∑ y ∈ U.toRight, h (Sum.inr y) := by
    intro U h
    conv_lhs => rw [← toLeft_disjSum_toRight (u := U)]
    rw [sum_disjSum]
  set X := ∑ x ∈ S.toLeft, ∑ y ∈ T.toRight, P (u x) (v y) * f (Sum.inl x) * g (Sum.inr y) with hX
  set Y := ∑ x ∈ T.toLeft, ∑ y ∈ S.toRight, P (u x) (v y) * g (Sum.inl x) * f (Sum.inr y) with hY
  have e : ∑ a ∈ S, ∑ c ∈ T, symW (fun x y => P (u x) (v y)) s(a, c) * f a * g c = X + Y := by
    rw [split S]
    congr 1
    · refine sum_congr rfl fun x _ => ?_
      rw [split T]
      simp
    · rw [hY]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [split T]
      simp only [symW_rl, symW_rr, zero_mul, sum_const_zero, add_zero]
      exact sum_congr rfl fun x _ => by ring
  have hXb := part S.toLeft T.toRight (l S hS).1 (l T hT).2 (fun x => f (Sum.inl x))
    (fun y => g (Sum.inr y))
  have hYb := part T.toLeft S.toRight (l T hT).1 (l S hS).2 (fun x => g (Sum.inl x))
    (fun y => f (Sum.inr y))
  rw [← hX] at hXb
  rw [← hY] at hYb
  rw [e, split S (fun z => f z ^ 2), split T (fun z => g z ^ 2)]
  set A := ∑ x ∈ S.toLeft, f (Sum.inl x) ^ 2
  set B := ∑ y ∈ S.toRight, f (Sum.inr y) ^ 2
  set C := ∑ y ∈ T.toRight, g (Sum.inr y) ^ 2
  set D := ∑ x ∈ T.toLeft, g (Sum.inl x) ^ 2
  have A0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have B0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have C0 : 0 ≤ C := sum_nonneg fun _ _ => sq_nonneg _
  have D0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have cross : 2 * (X * Y) ≤ b ^ 2 * (A * D + B * C) := by
    have R0 : 0 ≤ b ^ 2 * (A * D + B * C) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg A0 D0) (mul_nonneg B0 C0))
    refine (abs_le_of_sq_le_sq' ?_ R0).2
    have h1 := mul_le_mul hXb hYb (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg b) A0) C0)
    have h2 := mul_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg b)) (sq_nonneg (A * D - B * C))
    nlinarith [h1, h2]
  have h3 : b ^ 2 * (A + B) * (D + C) = b ^ 2 * A * C + b ^ 2 * D * B + b ^ 2 * (A * D + B * C) := by
    ring
  nlinarith [hXb, hYb, cross, h3]

lemma tendsto_const_rpow (K : ℝ) {e : ℝ} (he : e < 0) :
    Tendsto (fun n : ℕ => K * (n : ℝ) ^ e) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < -e by linarith)).comp tendsto_natCast_atTop_atTop
  simp only [neg_neg] at h
  simpa using h.const_mul K

open Classical in
theorem stepRemoval : StepRemoval := by
  intro a B D cd ha ha1 hB hD hcd
  set j : ℕ := ⌈(B + 3 * D + 1) / a⌉₊ with hj
  have aj : B + 3 * D + 1 ≤ a * j := by
    have := Nat.le_ceil ((B + 3 * D + 1) / a)
    rw [← hj, div_le_iff₀ ha] at this
    linarith
  refine ⟨j + 1, fun k cD hk nn => ?_⟩
  haveI : NeZero k := ⟨by omega⟩
  set b : ℕ → ℝ := fun n => cd * (n : ℝ) ^ (-a) with hb
  set F0 : ℕ → ℝ := fun n => cD * b n with hF0
  set H' : ℕ → ℝ := fun n => b n ^ j * Real.sqrt (2 * cD * (n : ℝ) ^ D) * F0 n with hH'
  set η : ℕ → ℝ := fun n => 2 * ((j : ℝ) * (2 * F0 n) + 6 * (2 : ℝ) ^ (B / D + 2) *
    (n : ℝ) ^ (B + 2 * D) * (2 ^ j * (b n ^ j * Real.sqrt (2 * cD * (n : ℝ) ^ D) * (2 * F0 n))))
    with hη
  have F0t : Tendsto F0 atTop (𝓝 0) := by
    have := tendsto_const_rpow (cD * cd) (show -a < 0 by linarith)
    refine this.congr fun n => ?_
    simp only [hF0, hb]; ring
  -- every product with a polynomial factor of degree at most `B + 2 D` tends to zero
  have main : ∀ s : ℝ, s ≤ B + 2 * D → Tendsto (fun n : ℕ => (n : ℝ) ^ s * H' n) atTop (𝓝 0) := by
    intro s hs
    set e : ℝ := s + D / 2 - a * j - a with he
    have e0 : e < 0 := by rw [he]; linarith
    refine (tendsto_const_rpow (cd ^ j * Real.sqrt (2 * cD) * (cD * cd)) e0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have x0 : (0 : ℝ) < n := by exact_mod_cast hn
    have sq : Real.sqrt (2 * cD * (n : ℝ) ^ D) = Real.sqrt (2 * cD) * (n : ℝ) ^ (D / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ D), ← Real.rpow_mul x0.le,
        mul_one_div]
    have pw : ((n : ℝ) ^ (-a)) ^ j = (n : ℝ) ^ (-a * j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul x0.le]
    have ex : (n : ℝ) ^ e = (n : ℝ) ^ s * (n : ℝ) ^ (-a * j) * (n : ℝ) ^ (D / 2) * (n : ℝ) ^ (-a) := by
      rw [← Real.rpow_add x0, ← Real.rpow_add x0, ← Real.rpow_add x0]
      congr 1; rw [he]; ring
    simp only [hH', hF0, hb]
    rw [ex, sq, mul_pow, pw]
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
  refine ⟨η, ηt, n₀, fun n hn ι _ _ lev P Γ Sd R Wi Rs ball => ?_⟩
  obtain ⟨n8, nC, F0h, lossh, ηh⟩ := hn₀ n hn
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have x0 : (0 : ℝ) < n := by linarith
  have b0 : 0 ≤ b n := mul_nonneg hcd.le (Real.rpow_nonneg x0.le _)
  have Pw := Sd.weights
  have nx : ∀ (x : ι), x ∉ exits (∅ : Finset (ι × ι)) := fun x => by simp [exits]
  have ny : ∀ (y : ι), y ∉ entries (∅ : Finset (ι × ι)) := fun y => by simp [entries]
  have Plev : ∀ x y, P x y ≠ 0 → lev y = lev x + 1 := fun x y h => (Pw.supp x y h).1
  -- local norm on sets of size `n^C`
  have loc : ∀ S T : Finset ι, S.card ≤ n ^ C → T.card ≤ n ^ C → LocalNormLE P S T (b n) := by
    intro S T hS hT
    refine Sd.dispersed.localNorm C nC S T ?_ ?_
    · exact_mod_cast hS
    · exact_mod_cast hT
  have one_le : 1 ≤ n ^ C := Nat.one_le_pow _ _ (by omega)
  have entry : ∀ x y, P x y ≤ b n := by
    intro x y
    have h := loc {x} {y} (by rwa [card_singleton]) (by rwa [card_singleton]) 1 1
    simp only [sum_singleton, Pi.one_apply, mul_one, one_pow] at h
    exact (abs_le_of_sq_le_sq' h b0).2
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
  -- the block of each passage
  have block : ∀ i : ZMod k, ∃ Z : {x // lev x = i} → {y // lev y = i + 1} → ℝ,
      (∀ x y, 0 ≤ Z x y) ∧ (∀ x y, Z x y ≠ 0 → x.1 ∉ exits R ∧ y.1 ∉ entries R) ∧
      (∀ x, x.1 ∉ exits R → ∑ y, Z x y = 1) ∧ (∀ y, y.1 ∉ entries R → ∑ x, Z x y = 1) ∧
      (∀ x y, x.1 ∉ exits R → y.1 ∉ entries R → |Z x y - P x.1 y.1| ≤ η n * P x.1 y.1) ∧
      HasBlockGap Z (univ \ univ.filter fun x => x.1 ∈ exits R)
        (univ \ univ.filter fun y => y.1 ∈ entries R) ((n : ℝ) ^ (-(B + 1))) := by
    intro i
    set W : {x // lev x = i} → {y // lev y = i + 1} → ℝ := fun x y => P x.1 y.1 with hW
    set Ex : Finset {x // lev x = i} := univ.filter fun x => x.1 ∈ exits R with hEx
    set En : Finset {y // lev y = i + 1} := univ.filter fun y => y.1 ∈ entries R with hEn
    have row : ∀ x : {x // lev x = i}, ∑ y, W x y = 1 := fun x => by
      rw [← Pw.row x.1 (nx _)]
      exact sum_sub (fun y => lev y = i + 1) (fun y => P x.1 y) fun y h => by
        rw [Plev _ _ h, x.2]
    have col : ∀ y : {y // lev y = i + 1}, ∑ x, W x y = 1 := fun y => by
      rw [← Pw.col y.1 (ny _)]
      refine sum_sub (fun x => lev x = i) (fun x => P x y.1) fun x h => ?_
      have := Plev _ _ h
      rw [y.2] at this
      exact (add_right_cancel this).symm
    have bi : Bistochastic₂ W := ⟨fun x y => Pw.nonneg _ _, row, col⟩
    have cardαβ : Fintype.card {x // lev x = i} = Fintype.card {y // lev y = i + 1} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact Sd.levels i (i + 1)
    have cardE : Ex.card = En.card := by
      set Ri := R.filter fun p => lev p.1 = i with hRi
      have mem : ∀ p ∈ Ri, p ∈ R ∧ lev p.1 = i := fun p hp => mem_filter.1 hp
      have e1 : Ex.map (Function.Embedding.subtype _) = Ri.image Prod.fst := by
        ext z
        simp only [hEx, hRi, Finset.mem_map, mem_filter, mem_univ, true_and, mem_image, exits,
          Function.Embedding.coe_subtype, Subtype.exists, exists_and_left, exists_prop,
          exists_eq_right_right]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hz⟩
          exact ⟨p, ⟨hp, hz⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hz⟩, rfl⟩
          exact ⟨⟨p, hp, rfl⟩, hz⟩
      have e2 : En.map (Function.Embedding.subtype _) = Ri.image Prod.snd := by
        ext z
        simp only [hEn, hRi, Finset.mem_map, mem_filter, mem_univ, true_and, mem_image, entries,
          Function.Embedding.coe_subtype, Subtype.exists, exists_and_left, exists_prop,
          exists_eq_right_right]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hz⟩
          rw [Wi.step p hp] at hz
          exact ⟨p, ⟨hp, add_right_cancel hz⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hz⟩, rfl⟩
          exact ⟨⟨p, hp, rfl⟩, by rw [Wi.step p hp, hz]⟩
      have c1 : (Ri.image Prod.fst).card = Ri.card := card_image_of_injOn fun p hp q hq h =>
        Prod.ext h ((Wi.matching p (mem p hp).1 q (mem q hq).1).1 h)
      have c2 : (Ri.image Prod.snd).card = Ri.card := card_image_of_injOn fun p hp q hq h =>
        Prod.ext ((Wi.matching p (mem p hp).1 q (mem q hq).1).2 h) h
      rw [← card_map (Function.Embedding.subtype _), e1, c1, ← c2, ← e2, card_map]
    have hbal : (univ \ Ex).card = (univ \ En).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), card_univ,
        card_univ, cardαβ, cardE]
    have size : (Fintype.card {x // lev x = i} : ℝ) + Fintype.card {y // lev y = i + 1} ≤
        2 * Real.exp ((n : ℝ) ^ D) := by
      have h : (Fintype.card ι : ℝ) ≤ Real.exp ((n : ℝ) ^ D) := by
        rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
        · rw [h, Nat.cast_zero]; exact (Real.exp_pos _).le
        · have h' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h
          rw [← Real.exp_log h']
          exact Real.exp_le_exp.2 Sd.size
      have h1 : (Fintype.card {x // lev x = i} : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Fintype.card_subtype_le _
      have h2 : (Fintype.card {y // lev y = i + 1} : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Fintype.card_subtype_le _
      linarith
    set val : {x // lev x = i} ⊕ {y // lev y = i + 1} → ι := Sum.elim Subtype.val Subtype.val with hval
    have adj : ∀ z w, symW W s(z, w) ≠ 0 → val z = val w ∨ Γ.Adj (val z) (val w) := by
      rintro (x | y) (x' | y') h
      · simp at h
      · exact Sd.contains _ _ h
      · exact (Sd.contains _ _ h).imp Eq.symm fun c => c.symm
      · simp at h
    have reach : ∀ (m : ℕ) v r, r ∈ (nb fun z w => symW W s(z, w))^[m] {v} →
        ∃ p : Γ.Walk (val v) (val r), p.length ≤ m := by
      intro m v
      induction m with
      | zero =>
        intro r hr
        rw [Function.iterate_zero_apply, mem_singleton] at hr
        subst hr
        exact ⟨.nil, le_rfl⟩
      | succ m ih =>
        intro r hr
        rw [Function.iterate_succ_apply', mem_nb] at hr
        obtain ⟨z, hz, hne⟩ := hr
        obtain ⟨p, hp⟩ := ih z hz
        rcases adj z r hne with e | e
        · exact ⟨p.copy rfl e, by rw [SimpleGraph.Walk.length_copy]; omega⟩
        · exact ⟨p.concat e, by rw [SimpleGraph.Walk.length_concat]; omega⟩
    have inball : ∀ (z w : ι), w ∈ touchedBy R → (∃ p : Γ.Walk z w, p.length ≤ j + 1) →
        w ∈ inBall Γ (j + 1) z (touchedBy R) := by
      intro z w hw hp
      unfold inBall
      exact mem_filter.2 ⟨hw, hp⟩
    have step1 : ∀ z w : ι, z = w ∨ Γ.Adj z w → ∃ p : Γ.Walk z w, p.length ≤ j + 1 := by
      rintro z w (rfl | h)
      · exact ⟨.nil, by simp⟩
      · exact ⟨.cons h .nil, by simp⟩
    have count : ∀ {κ : Type} (u : κ → ι) (_ : Function.Injective u) (T : Finset κ) (z : ι),
        (∀ t ∈ T, u t ∈ inBall Γ (j + 1) z (touchedBy R)) → T.card ≤ cD := by
      intro κ u hu T z h
      exact (card_le_card_of_injOn u h hu.injOn).trans (ball z)
    have tl : ∀ x, x ∈ exits R → x ∈ touchedBy R := fun x h => mem_union_left _ h
    have tr : ∀ y, y ∈ entries R → y ∈ touchedBy R := fun y h => mem_union_right _ h
    have lossx : ∀ x, ((En.filter fun y => W x y ≠ 0).card) ≤ cD := fun x => by
      refine count Subtype.val Subtype.val_injective _ x.1 fun y hy => ?_
      rw [mem_filter] at hy
      exact inball _ _ (tr _ (mem_filter.1 hy.1).2) (step1 _ _ (Sd.contains _ _ hy.2))
    have lossy : ∀ y, ((Ex.filter fun x => W x y ≠ 0).card) ≤ cD := fun y => by
      refine count Subtype.val Subtype.val_injective _ y.1 fun x hx => ?_
      rw [mem_filter] at hx
      exact inball _ _ (tl _ (mem_filter.1 hx.1).2)
        (step1 _ _ ((Sd.contains _ _ hx.2).imp Eq.symm fun c => c.symm))
    have near : ∀ v, ((univ.filter fun r => (Sum.elim (fun x => x ∈ Ex) (fun y => y ∈ En) r) ∧
        r ∈ (nb fun z w => symW W s(z, w))^[j + 1] {v}).card) ≤ 2 * cD := by
      intro v
      rw [← card_toLeft_add_card_toRight, two_mul]
      refine add_le_add (count Subtype.val Subtype.val_injective _ (val v) fun x hx => ?_)
        (count Subtype.val Subtype.val_injective _ (val v) fun y hy => ?_)
      · rw [mem_toLeft, mem_filter] at hx
        exact inball _ _ (tl _ (mem_filter.1 hx.2.1).2) (reach _ _ _ hx.2.2)
      · rw [mem_toRight, mem_filter] at hy
        exact inball _ _ (tr _ (mem_filter.1 hy.2.1).2) (reach _ _ _ hy.2.2)
    have deg : ∀ z, (univ.filter fun w => symW W s(z, w) ≠ 0).card ≤ d := by
      intro z
      refine Nat.le_floor ?_
      rcases z with x | y
      · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn val ?_ ?_)) (Sd.dispersed.row_deg x.1)
        · intro w hw
          rcases w with x' | y'
          · simp at hw
          · simpa [hval, hW] using hw
        · rintro (a1 | a1) h1 (a2 | a2) h2 e
          · simp at h1
          · simp at h1
          · simp at h2
          · exact congrArg Sum.inr (Subtype.ext e)
      · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn val ?_ ?_)) (Sd.dispersed.col_deg y.1)
        · intro w hw
          rcases w with x' | y'
          · simpa [hval, hW] using hw
          · simp at hw
        · rintro (a1 | a1) h1 (a2 | a2) h2 e
          · exact congrArg Sum.inl (Subtype.ext e)
          · simp at h2
          · simp at h1
          · simp at h1
    have locW := local_sym P (Function.Embedding.subtype fun x => lev x = i)
      (Function.Embedding.subtype fun y => lev y = i + 1) loc
    have gap : HasGap (symW W) ((n : ℝ) ^ (-B)) := by
      intro g
      set f1 : ι → ℝ := fun x => if h : lev x = i then g (Sum.inl ⟨x, h⟩) else 0 with hf1
      set f2 : ι → ℝ := fun y => if h : lev y = i + 1 then g (Sum.inr ⟨y, h⟩) else 0 with hf2
      obtain ⟨m, hm⟩ := Sd.gap i f1 f2
      refine ⟨m, ?_⟩
      have l1 : levelSet lev i \ exits (∅ : Finset (ι × ι)) = levelSet lev i := by simp [exits]
      have l2 : levelSet lev (i + 1) \ entries (∅ : Finset (ι × ι)) = levelSet lev (i + 1) := by
        simp [entries]
      have s1 : ∀ h : ι → ℝ, ∑ x ∈ levelSet lev i, h x = ∑ x : {x // lev x = i}, h x.1 := fun h =>
        sum_subtype _ (fun x => by simp [levelSet]) h
      have s2 : ∀ h : ι → ℝ, ∑ y ∈ levelSet lev (i + 1), h y = ∑ y : {y // lev y = i + 1}, h y.1 :=
        fun h => sum_subtype _ (fun y => by simp [levelSet]) h
      have v1 : ∀ x : {x // lev x = i}, f1 x.1 = g (Sum.inl x) := fun x => dif_pos x.2
      have v2 : ∀ y : {y // lev y = i + 1}, f2 y.1 = g (Sum.inr y) := fun y => dif_pos y.2
      rw [l1, l2] at hm
      simp only [s1, s2, v1, v2] at hm
      have d1' : ∀ x, wdeg (symW W) (Sum.inl x) = 1 := fun x => by rw [wdeg_inl]; exact row x
      have d2' : ∀ y, wdeg (symW W) (Sum.inr y) = 1 := fun y => by rw [wdeg_inr]; exact col y
      have Yw : IsWeight (univ : Finset (Sym2 ({x // lev x = i} ⊕ {y // lev y = i + 1}))) (symW W) := by
        refine ⟨fun e => ?_, fun e he => absurd (mem_univ e) he⟩
        induction e using Sym2.ind with
        | h u v => rcases u with x | y <;> rcases v with x' | y' <;> simp [hW, Pw.nonneg]
      rw [energy_symW W Yw, Fintype.sum_sum_type]
      simp only [d1', d2', one_mul]
      exact hm
    obtain ⟨Z, z0, zs, zr, zc, zb, zg⟩ := passage W bi Ex En hbal (n := n) (j := j) (d := d)
      (M := n ^ C) (cD := cD) (B := B) (D := D) (b := b n) n8 (by linarith) hD b0 size deg d1 dn locW
      dM (fun x y => entry _ _) lossx lossy near gap (F0 := F0 n) (H' := H' n) (η := η n) rfl F0h rfl
      lossh le_rfl ηh
    have mx : ∀ x, x ∈ Ex ↔ x.1 ∈ exits R := fun x => by simp [hEx]
    have my : ∀ y, y ∈ En ↔ y.1 ∈ entries R := fun y => by simp [hEn]
    exact ⟨Z, z0, fun x y h => ⟨mt (mx x).2 (zs x y h).1, mt (my y).2 (zs x y h).2⟩,
      fun x h => zr x (mt (mx x).1 h), fun y h => zc y (mt (my y).1 h),
      fun x y h h' => zb x y (mt (mx x).1 h) (mt (my y).1 h'), zg⟩
  choose Z z0 zs zr zc zb zg using block
  set Ps : ι → ι → ℝ := fun x y =>
    if h : lev y = lev x + 1 then Z (lev x) ⟨x, rfl⟩ ⟨y, h⟩ else 0 with hPs
  have val : ∀ (i : ZMod k) (x : {x // lev x = i}) (y : {y // lev y = i + 1}), Ps x.1 y.1 = Z i x y := by
    rintro i ⟨x, rfl⟩ ⟨y, hy⟩
    exact dif_pos hy
  have Psne : ∀ x y, Ps x y ≠ 0 → lev y = lev x + 1 ∧ x ∉ exits R ∧ y ∉ entries R := by
    intro x y h
    by_cases c : lev y = lev x + 1
    · have e := val (lev x) ⟨x, rfl⟩ ⟨y, c⟩
      rw [e] at h
      exact ⟨c, zs _ _ _ h⟩
    · exact absurd (dif_neg c) h
  refine ⟨Ps, ⟨fun x y => ?_, Psne, fun x hx => ?_, fun y hy => ?_⟩, fun x y => ?_, fun i f g => ?_⟩
  · simp only [hPs]
    split_ifs
    exacts [z0 _ _ _, le_rfl]
  · rw [← sum_sub (fun y => lev y = lev x + 1) (Ps x) fun y h => (Psne _ _ h).1,
      ← zr (lev x) ⟨x, rfl⟩ hx]
    exact sum_congr rfl fun y _ => val (lev x) ⟨x, rfl⟩ y
  · have hy' : lev y = lev y - 1 + 1 := (sub_add_cancel _ _).symm
    rw [← sum_sub (fun x => lev x = lev y - 1) (fun x => Ps x y) fun x h => by
        rw [(Psne _ _ h).1, add_sub_cancel_right], ← zc (lev y - 1) ⟨y, hy'⟩ hy]
    exact sum_congr rfl fun x _ => val (lev y - 1) x ⟨y, hy'⟩
  · have P0 := Pw.nonneg
    by_cases c : lev y = lev x + 1
    · have e := val (lev x) ⟨x, rfl⟩ ⟨y, c⟩
      by_cases f : x ∉ exits R ∧ y ∉ entries R
      · have ef : freeW R P x y = P x y := if_pos f
        rw [e, ef]
        exact zb (lev x) ⟨x, rfl⟩ ⟨y, c⟩ f.1 f.2
      · have ef : freeW R P x y = 0 := if_neg f
        have e0 : Ps x y = 0 := by
          by_contra h
          exact f (Psne _ _ h).2
        simp [ef, e0]
    · have P00 : P x y = 0 := by
        by_contra h
        exact c (Plev _ _ h)
      have ef : freeW R P x y = 0 := by unfold freeW; rw [P00, ite_self]
      have e0 : Ps x y = 0 := dif_neg c
      simp [ef, e0]
  · obtain ⟨m, hm⟩ := zg i (fun x => f x.1) (fun y => g y.1)
    refine ⟨m, ?_⟩
    have l1 : levelSet lev i \ exits R =
        (univ \ univ.filter fun x : {x // lev x = i} => x.1 ∈ exits R).map
          (Function.Embedding.subtype _) := by
      ext z
      simp [levelSet, and_comm]
    have l2 : levelSet lev (i + 1) \ entries R =
        (univ \ univ.filter fun y : {y // lev y = i + 1} => y.1 ∈ entries R).map
          (Function.Embedding.subtype _) := by
      ext z
      simp [levelSet, and_comm]
    rw [l1, l2]
    simp only [sum_map, Function.Embedding.coe_subtype, val]
    exact hm

/-- **`StepSystemAssembly` from the random network only.** -/
theorem stepSystemAssembly_of_network (hNet : StepNetwork) : StepSystemAssembly :=
  stepSystemAssembly_of hNet stepRemoval

theorem stepSystem_of_network (hNet : StepNetwork) (hLand : StepLandmarks) : StepSystem :=
  stepSystem_of hNet stepRemoval hLand

end Realization.System
