module

public import CircularSchedules.Kernel.Family

/-!
# Quadratic multiplicity

Same setting as `orth_bound`, with more transpositions: if `z` is not fixed by `(a b)`, it is fixed by `(a b)(x y)` for some
`x, y`; and `z` is fixed by two more disjoint transpositions. Then an extremal function can be made antisymmetric for two
transpositions and symmetric for two others, and has at least `h(h-1)/2` orthogonal translates.
-/

@[expose] public section

namespace CircularSchedules.Mult
open Finset Equiv

variable {U Y Z : Type*} [Fintype U] [DecidableEq U] [Fintype Y] [Fintype Z] [MulAction (Perm U) Y] [MulAction (Perm U) Z]
variable {k : Y → Z → ℝ} {m : ℝ} {h : ℕ}

lemma choose_two_le {h s : ℕ} (h1 : 2 ≤ s) (h2 : s + 2 ≤ h) : h.choose 2 ≤ h.choose s := by
  have half : ∀ s, 2 ≤ s → 2 * s ≤ h → h.choose 2 ≤ h.choose s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ s hs ih =>
      intro h3
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases c : 2 * s ≤ h
  · exact half s h1 c
  · rw [← Nat.choose_symm (by omega : s ≤ h)]
    exact half (h - s) (by omega) (by omega)

/-- An embedding of `h` pairs with four prescribed pairs. -/
lemma exists_pairs4 (hU : 2 * h ≤ Fintype.card U) (hh : 4 ≤ h) (v : Fin 4 × Bool → U) (hv : Function.Injective v) :
    ∃ e : Fin h × Bool ↪ U, ∀ (i : Fin 4) b, e (Fin.castLE hh i, b) = v (i, b) := by
  classical
  let g : Fin 4 × Bool → Fin h × Bool := fun x => (Fin.castLE hh x.1, x.2)
  have hg : Function.Injective g := fun x y q =>
    Prod.ext (Fin.castLE_injective hh (congrArg Prod.fst q)) (congrArg Prod.snd q : (g x).2 = (g y).2)
  let f : Fin h × Bool → U := Function.extend g v fun _ => v (0, false)
  let s : Finset (Fin h × Bool) := univ.image g
  have fg : ∀ x, f (g x) = v x := fun x => hg.extend_apply _ _ _
  have hs : s.card ≤ 2 * h := by
    have := card_le_univ s
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this; omega
  obtain ⟨t, h1, -, h3⟩ := exists_subsuperset_card_eq (subset_univ (s.image f)) (card_image_le.trans hs)
    (by rw [card_univ]; exact hU)
  have inj : Set.InjOn f s := by
    intro x hx y hy hxy
    obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨y, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rw [fg, fg] at hxy; rw [hv hxy]
  obtain ⟨E, hE⟩ := exists_equiv_extend_of_card_eq (α := Fin h × Bool) (by simp [h3]; ring) h1 inj
  exact ⟨E.toEmbedding.trans (Function.Embedding.subtype _), fun i b =>
    (hE _ (mem_image_of_mem g (mem_univ (i, b)))).trans (fg (i, b))⟩

/-- Making a function symmetric (`s = 1`) or antisymmetric (`s = -1`) for a transposition. -/
lemma sym_step (hk : ∀ (g : Perm U) y z, k (g • y) (g • z) = k y z) (hm : ∀ f, Orth U f → q k f ≤ m * ip f f)
    {f : Z → ℝ} (gf : Good (U := U) k m f) {z : Z} (hz : f z ≠ 0) (s : ℝ) (hs : s = 1 ∨ s = -1) (c d : U)
    (hc : f (swap c d • z) = s * f z) :
    ∃ f' : Z → ℝ, Good (U := U) k m f' ∧ f' z ≠ 0 ∧ act (swap c d) f' = s • f' ∧
      ∀ (g : Perm U) (r : ℝ), g * swap c d = swap c d * g → act g f = r • f → act g f' = r • f' := by
  have two := good_pair hm gf (good_act hk gf (swap c d))
  have val : act (swap c d) f z = s * f z := by unfold act; rw [swap_inv]; exact hc
  have inv : act (swap c d) (act (swap c d) f) = f := by rw [← act_mul, swap_mul_self, act_one]
  have com : ∀ (g : Perm U) (r : ℝ), g * swap c d = swap c d * g → act g f = r • f →
      act g (act (swap c d) f) = r • act (swap c d) f := fun g r h1 h2 => by rw [← act_mul, h1, act_mul, h2, act_smul]
  rcases hs with rfl | rfl
  · refine ⟨f + act (swap c d) f, two.1, ?_, ?_, fun g r h1 h2 => ?_⟩
    · rw [Pi.add_apply, val, one_mul, ← two_mul]; exact mul_ne_zero two_ne_zero hz
    · rw [act_add, inv, one_smul, add_comm]
    · rw [act_add, h2, com g r h1 h2, smul_add]
  · refine ⟨f - act (swap c d) f, two.2, ?_, ?_, fun g r h1 h2 => ?_⟩
    · rw [Pi.sub_apply, val]; intro q; apply hz; linarith
    · rw [act_sub, inv, neg_one_smul, neg_sub]
    · rw [act_sub, h2, com g r h1 h2, smul_sub]

/-- **Quadratic multiplicity.** -/
theorem orth_bound_quad (hk : ∀ (g : Perm U) y z, k (g • y) (g • z) = k y z) (hh : 4 ≤ h) (hU : 2 * h ≤ Fintype.card U)
    (hfix : ∀ (z : Z) (a b : U), a ≠ b → swap a b • z = z ∨ ∃ v : Fin 4 × Bool → U, Function.Injective v ∧
      v (0, false) = a ∧ v (0, true) = b ∧ swap a b • swap (v (1, false)) (v (1, true)) • z = z ∧
      swap (v (2, false)) (v (2, true)) • z = z ∧ swap (v (3, false)) (v (3, true)) • z = z)
    {f : Z → ℝ} (hf : Orth U f) : (h.choose 2 : ℝ) * q k f ≤ (∑ y, ∑ z, k y z ^ 2) * ip f f := by
  have hS : 0 ≤ ∑ y, ∑ z, k y z ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  by_cases h0 : f = 0
  · subst h0; simp [q, ip]
  obtain ⟨m, hm, f₀, f0, hf₀⟩ := exists_extremal (k := k) hf h0
  suffices hmain : (h.choose 2 : ℝ) * m ≤ ∑ y, ∑ z, k y z ^ 2 by
    calc (h.choose 2 : ℝ) * q k f ≤ (h.choose 2 : ℝ) * (m * ip f f) := mul_le_mul_of_nonneg_left (hm f hf) (Nat.cast_nonneg _)
      _ = (h.choose 2 : ℝ) * m * ip f f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmain (ip_self_nonneg f)
  obtain ⟨a, b, hab⟩ : ∃ a b : U, act (swap a b) f₀ ≠ f₀ := by
    by_contra hc
    push Not at hc
    have all : ∀ g : Perm U, act g f₀ = f₀ := fun g => by
      induction g using Equiv.Perm.swap_induction_on with
      | one => exact act_one _
      | swap_mul g x y _ ih => rw [act_mul, ih, hc]
    have := hf₀.orth f₀ fun g z => by
      have := congrFun (all g⁻¹) z
      simpa [act] using this
    exact (ip_self_pos f0).ne' this
  have ab : a ≠ b := by rintro rfl; exact hab (by rw [swap_self]; exact act_one _)
  set f₁ := f₀ - act (swap a b) f₀ with hf₁
  have g₁ : Good (U := U) k m f₁ := (good_pair hm hf₀ (good_act hk hf₀ _)).2
  have n₁ : f₁ ≠ 0 := fun q => hab (sub_eq_zero.1 q).symm
  have a₁ : act (swap a b) f₁ = (-1 : ℝ) • f₁ := by
    rw [hf₁, act_sub, ← act_mul, swap_mul_self, act_one, neg_one_smul, neg_sub]
  have a₁' : ∀ w, f₁ (swap a b • w) = - f₁ w := fun w => by
    have := congrFun a₁ w
    simpa [act] using this
  obtain ⟨z, hz⟩ := Function.ne_iff.1 n₁
  rcases hfix z a b ab with hfx | ⟨v, vi, va, vb, v1, v2, v3⟩
  · have := a₁' z
    rw [hfx] at this
    exact absurd (by linarith : f₁ z = 0) hz
  -- commutation of the four transpositions
  have cm : ∀ i j : Fin 4, i ≠ j → swap (v (i, false)) (v (i, true)) * swap (v (j, false)) (v (j, true)) =
      swap (v (j, false)) (v (j, true)) * swap (v (i, false)) (v (i, true)) := by
    intro i j hij
    have : ∀ x y, v (i, x) ≠ v (j, y) := fun x y q => hij (congrArg Prod.fst (vi q))
    rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne (this _ _).symm (this _ _).symm,
      swap_apply_of_ne_of_ne (this _ _).symm (this _ _).symm]
  have e1 : f₁ (swap (v (1, false)) (v (1, true)) • z) = -1 * f₁ z := by
    have := a₁' (swap (v (1, false)) (v (1, true)) • z)
    rw [v1] at this; linarith
  obtain ⟨f₂, g₂, z₂, s₂, k₂⟩ := sym_step hk hm g₁ hz (-1) (.inr rfl) _ _ e1
  obtain ⟨f₃, g₃, z₃, s₃, k₃⟩ := sym_step hk hm g₂ z₂ 1 (.inl rfl) _ _ (by rw [v2, one_mul])
  obtain ⟨f₄, g₄, z₄, s₄, k₄⟩ := sym_step hk hm g₃ z₃ 1 (.inl rfl) _ _ (by rw [v3, one_mul])
  rw [← va, ← vb] at a₁
  have r0 := k₄ _ _ (cm 0 3 (by decide)) (k₃ _ _ (cm 0 2 (by decide)) (k₂ _ _ (cm 0 1 (by decide)) a₁))
  have r1 := k₄ _ _ (cm 1 3 (by decide)) (k₃ _ _ (cm 1 2 (by decide)) s₂)
  have r2 := k₄ _ _ (cm 2 3 (by decide)) s₃
  have n₄ : f₄ ≠ 0 := fun q => z₄ (by rw [q]; rfl)
  -- signs for all pairs
  obtain ⟨e, he⟩ := exists_pairs4 hU hh v vi
  let I₀ : Finset (Fin h) := univ.image (Fin.castLE hh)
  let ε₀ : Fin h → ℝ := fun i => if (i : ℕ) < 2 then -1 else 1
  have se : ∀ i : Fin 4, sw e (Fin.castLE hh i) = swap (v (i, false)) (v (i, true)) := fun i => by unfold sw; rw [he, he]
  obtain ⟨ε, φ, hε₀, hε, gφ, nφ, pφ⟩ := exists_pattern hk hm e I₀ ε₀ g₄ n₄
    (fun i hi => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hi
      rw [se]
      fin_cases i
      · simpa [ε₀] using r0
      · simpa [ε₀] using r1
      · simpa [ε₀] using r2
      · simpa [ε₀] using s₄)
    (univ \ I₀) disjoint_sdiff (fun i _ => by simp only [ε₀]; split_ifs <;> simp)
  rw [union_sdiff_of_subset (subset_univ _)] at hε pφ
  have val : ∀ i : Fin 4, ε (Fin.castLE hh i) = if (i : ℕ) < 2 then -1 else 1 := fun i =>
    hε₀ _ (mem_image_of_mem _ (mem_univ i))
  let S := univ.filter fun i => ε i = -1
  have inS : ∀ {i}, i ∈ S ↔ ε i = -1 := by simp [S]
  have s2 : 2 ≤ S.card := by
    have : ({Fin.castLE hh 0, Fin.castLE hh 1} : Finset (Fin h)) ⊆ S := by
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact inS.2 (by rw [val]; simp)
      · rw [mem_singleton.1 hi]; exact inS.2 (by rw [val]; simp)
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_pair fun q => absurd (Fin.castLE_injective hh q) (by decide)]
  have s2' : S.card + 2 ≤ h := by
    have : ({Fin.castLE hh 2, Fin.castLE hh 3} : Finset (Fin h)) ⊆ Sᶜ := by
      intro i hi
      rw [mem_compl, inS]
      rcases mem_insert.1 hi with rfl | hi
      · rw [val]; norm_num
      · rw [mem_singleton.1 hi, val]; norm_num
    have h1 := card_le_card this
    rw [card_pair fun q => absurd (Fin.castLE_injective hh q) (by decide), card_compl, Fintype.card_fin] at h1
    have := card_le_univ S
    rw [Fintype.card_fin] at this; omega
  -- one translate for every set of `|S|` pairs
  have perm : ∀ R ∈ powersetCard S.card (univ : Finset (Fin h)), ∃ π : Perm (Fin h), ∀ i, π i ∈ S ↔ i ∈ R := by
    intro R hR
    have hc := (mem_powersetCard.1 hR).2
    let e1 : {i // i ∈ R} ≃ {i // i ∈ S} := Fintype.equivOfCardEq (by simp [hc])
    refine ⟨e1.extendSubtype, fun i => ?_⟩
    by_cases hi : i ∈ R
    · exact ⟨fun _ => hi, fun _ => e1.extendSubtype_mem i hi⟩
    · exact ⟨fun q => absurd q (e1.extendSubtype_not_mem i hi), fun q => absurd q hi⟩
  choose! π hπ using perm
  let F : Finset (Fin h) → Z → ℝ := fun R => act (mv e (π R)⁻¹) φ
  have sF : ∀ R i, act (sw e i) (F R) = ε (π R i) • F R := by
    intro R i
    have : sw e i * mv e (π R)⁻¹ = mv e (π R)⁻¹ * sw e (π R i) := by
      rw [mv_sw, show (π R)⁻¹ (π R i) = i from (π R).symm_apply_apply i]
    simp only [F]
    rw [← act_mul, this, act_mul, pφ _ (mem_univ _), act_smul]
  have orth : ∀ R R' i, ε (π R i) * ε (π R' i) = -1 → ip (F R) (F R') = 0 := by
    intro x y i hxy
    have h1 := ip_act (sw e i) (F x) (F y)
    rw [sF, sF, ip_smul, ip_comm (_ • _), ip_smul, ip_comm (F y)] at h1
    have : ε (π x i) * ε (π y i) * ip (F x) (F y) = ip (F x) (F y) := by linarith
    rw [hxy] at this; linarith
  have b := bessel (k := k) (powersetCard S.card (univ : Finset (Fin h))) F (ip_self_pos nφ) (fun x _ => ip_act _ _ _) (by
    intro R hR R' hR' hne
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ R ↔ i ∈ R') := by
      by_contra hc; push Not at hc; exact hne (ext hc)
    refine orth R R' i ?_
    have h1 := hπ R hR i
    have h2 := hπ R' hR' i
    rw [inS] at h1 h2
    rcases hε (π R i) (mem_univ _) with q1 | q1 <;> rcases hε (π R' i) (mem_univ _) with q2 | q2
    · exact absurd (by rw [← h1, ← h2, q1, q2]) hi
    · rw [q1, q2]; norm_num
    · rw [q1, q2]; norm_num
    · exact absurd (by rw [← h1, ← h2, q1, q2]) hi)
  have vl : ∀ x, q k (F x) = m * ip φ φ := fun x => (good_act hk gφ _).eq.trans (by rw [ip_act])
  rw [sum_congr rfl fun x _ => vl x, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin] at b
  have pν := ip_self_pos nφ
  have m0 : 0 ≤ m := by
    have h1 : 0 ≤ q k φ := sum_nonneg fun _ _ => sq_nonneg _
    rw [gφ.eq] at h1
    exact nonneg_of_mul_nonneg_left h1 pν
  have b' : (h.choose S.card : ℝ) * m ≤ ∑ y, ∑ z, k y z ^ 2 := by
    refine le_of_mul_le_mul_left ?_ pν
    calc _ = (h.choose S.card : ℝ) * (m * ip φ φ) := by ring
      _ ≤ _ := b
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast choose_two_le s2 s2') m0).trans b'

end CircularSchedules.Mult
