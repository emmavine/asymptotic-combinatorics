module

public import CircularSchedules.Kernel.Mult

/-! # Many orthogonal extremal functions -/

@[expose] public section

namespace CircularSchedules.Mult
open Finset Equiv

variable {U Y Z : Type*} [Fintype U] [DecidableEq U] [Fintype Y] [Fintype Z] [MulAction (Perm U) Y] [MulAction (Perm U) Z]
variable {k : Y → Z → ℝ} {m : ℝ} {h : ℕ}

/-- The transposition of the pair `i`. -/
def sw (e : Fin h × Bool ↪ U) (i : Fin h) : Perm U := swap (e (i, false)) (e (i, true))

lemma sw_mul_self (e : Fin h × Bool ↪ U) (i : Fin h) : sw e i * sw e i = 1 := swap_mul_self _ _

/-- The permutation of `U` which moves the pairs. -/
noncomputable def mv (e : Fin h × Bool ↪ U) (π : Perm (Fin h)) : Perm U :=
  Equiv.Perm.viaEmbedding (Equiv.prodCongr π (Equiv.refl Bool) : Perm (Fin h × Bool)) e

lemma mv_apply (e : Fin h × Bool ↪ U) (π : Perm (Fin h)) (i : Fin h) (b : Bool) : mv e π (e (i, b)) = e (π i, b) := by
  unfold mv; rw [Perm.viaEmbedding_apply]; rfl

lemma mv_sw (e : Fin h × Bool ↪ U) (π : Perm (Fin h)) (i : Fin h) : mv e π * sw e i = sw e (π i) * mv e π := by
  unfold sw
  rw [mul_swap_eq_swap_mul, mv_apply, mv_apply]

lemma sw_comm (e : Fin h × Bool ↪ U) {i j : Fin h} (hij : i ≠ j) : sw e i * sw e j = sw e j * sw e i := by
  have : ∀ a b, e (i, a) ≠ e (j, b) := fun a b q => hij (congrArg Prod.fst (e.injective q))
  unfold sw
  rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne (this _ _).symm (this _ _).symm,
    swap_apply_of_ne_of_ne (this _ _).symm (this _ _).symm]

/-- `f` is symmetric (`ε = 1`) or antisymmetric (`ε = -1`) for the transposition of each pair. -/
def Pattern (e : Fin h × Bool ↪ U) (ε : Fin h → ℝ) (I : Finset (Fin h)) (f : Z → ℝ) : Prop :=
  ∀ i ∈ I, act (sw e i) f = ε i • f

/-- From a function with signs on the pairs of `I₀` to a function with signs on all pairs. -/
lemma exists_pattern (hk : ∀ (g : Perm U) y z, k (g • y) (g • z) = k y z)
    (hm : ∀ f, Orth U f → q k f ≤ m * ip f f) (e : Fin h × Bool ↪ U) (I₀ : Finset (Fin h)) (ε₀ : Fin h → ℝ) {f : Z → ℝ}
    (hf : Good (U := U) k m f) (h0 : f ≠ 0) (hp : Pattern e ε₀ I₀ f) (J : Finset (Fin h)) (hJ : Disjoint I₀ J)
    (he : ∀ i ∈ I₀, ε₀ i = 1 ∨ ε₀ i = -1) :
    ∃ ε : Fin h → ℝ, ∃ f' : Z → ℝ, (∀ i ∈ I₀, ε i = ε₀ i) ∧ (∀ i ∈ I₀ ∪ J, ε i = 1 ∨ ε i = -1) ∧
      Good (U := U) k m f' ∧ f' ≠ 0 ∧ Pattern e ε (I₀ ∪ J) f' := by
  induction J using Finset.induction_on with
  | empty => exact ⟨ε₀, f, fun _ _ => rfl, by simpa using he, hf, h0, by simpa using hp⟩
  | insert j J hj ih =>
    obtain ⟨hj0, hJ'⟩ := disjoint_insert_right.1 hJ
    obtain ⟨ε, f', e0, e1, g1, g0, p1⟩ := ih hJ'
    have hjn : j ∉ I₀ ∪ J := by simp [hj0, hj]
    have hg := good_act hk g1 (sw e j)
    have two := good_pair hm g1 hg
    have ne : f' + act (sw e j) f' ≠ 0 ∨ f' - act (sw e j) f' ≠ 0 := by
      by_contra hc
      push Not at hc
      apply g0
      funext z
      have a := congrFun hc.1 z
      have b := congrFun hc.2 z
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at a b ⊢
      linarith
    have inv : act (sw e j) (act (sw e j) f') = f' := by rw [← act_mul, sw_mul_self, act_one]
    have key : ∀ i ∈ I₀ ∪ J, act (sw e i) (act (sw e j) f') = ε i • act (sw e j) f' := by
      intro i hi
      have hij : i ≠ j := fun q => hjn (q ▸ hi)
      rw [← act_mul, sw_comm e hij, act_mul, p1 i hi, act_smul]
    have fin : ∀ (s : ℝ) (F : Z → ℝ), (s = 1 ∨ s = -1) → Good (U := U) k m F → F ≠ 0 → act (sw e j) F = s • F →
        (∀ i ∈ I₀ ∪ J, act (sw e i) F = ε i • F) → ∃ ε : Fin h → ℝ, ∃ f' : Z → ℝ, (∀ i ∈ I₀, ε i = ε₀ i) ∧
          (∀ i ∈ I₀ ∪ insert j J, ε i = 1 ∨ ε i = -1) ∧ Good (U := U) k m f' ∧ f' ≠ 0 ∧ Pattern e ε (I₀ ∪ insert j J) f' := by
      intro s F hs hF hF0 h1 h2
      refine ⟨Function.update ε j s, F, fun i hi => ?_, fun i hi => ?_, hF, hF0, fun i hi => ?_⟩
      · rw [Function.update_of_ne (fun q : i = j => hj0 (q ▸ hi)), e0 i hi]
      · by_cases q : i = j
        · subst q; rwa [Function.update_self]
        · rw [Function.update_of_ne q]
          refine e1 i ?_
          rw [union_insert] at hi
          exact (mem_insert.1 hi).resolve_left q
      · by_cases q : i = j
        · subst q; rw [Function.update_self]; exact h1
        · rw [Function.update_of_ne q]
          refine h2 i ?_
          rw [union_insert] at hi
          exact (mem_insert.1 hi).resolve_left q
    rcases ne with ne | ne
    · refine fin 1 _ (.inl rfl) two.1 ne ?_ fun i hi => ?_
      · rw [act_add, inv, one_smul, add_comm]
      · rw [act_add, p1 i hi, key i hi, smul_add]
    · refine fin (-1) _ (.inr rfl) two.2 ne ?_ fun i hi => ?_
      · rw [act_sub, inv, neg_one_smul, neg_sub]
      · rw [act_sub, p1 i hi, key i hi, smul_sub]

/-- An embedding of `h` pairs with two prescribed pairs. -/
lemma exists_pairs (hU : 2 * h ≤ Fintype.card U) {i₀ i₁ : Fin h} (hi : i₀ ≠ i₁) {a b c d : U} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ e : Fin h × Bool ↪ U, e (i₀, false) = a ∧ e (i₀, true) = b ∧ e (i₁, false) = c ∧ e (i₁, true) = d := by
  classical
  let f : Fin h × Bool → U := fun x => if x.1 = i₀ then (if x.2 then b else a) else (if x.2 then d else c)
  let s : Finset (Fin h × Bool) := {(i₀, false), (i₀, true), (i₁, false), (i₁, true)}
  have hs : s.card ≤ 2 * h := by
    have := card_le_univ s
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this; omega
  obtain ⟨t, h1, -, h3⟩ := exists_subsuperset_card_eq (subset_univ (s.image f)) (card_image_le.trans hs)
    (by rw [card_univ]; exact hU)
  have inj : Set.InjOn f s := by
    intro x hx y hy hxy
    simp only [s, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp_all [f, hi.symm, Ne.symm hab, Ne.symm hcd, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd]
  obtain ⟨g, hg⟩ := exists_equiv_extend_of_card_eq (α := Fin h × Bool) (by simp [h3]; ring) h1 inj
  refine ⟨g.toEmbedding.trans (Function.Embedding.subtype _), ?_, ?_, ?_, ?_⟩
  · exact (hg _ (by simp [s])).trans (by simp [f])
  · exact (hg _ (by simp [s])).trans (by simp [f])
  · exact (hg _ (by simp [s])).trans (by simp [f, hi.symm])
  · exact (hg _ (by simp [s])).trans (by simp [f, hi.symm])

/-- **The kernel is small on the complement of the invariant functions.** -/
theorem orth_bound (hk : ∀ (g : Perm U) y z, k (g • y) (g • z) = k y z) (hh : 2 ≤ h) (hU : 2 * h ≤ Fintype.card U)
    (hfix : ∀ (z : Z) (a b : U), ∃ c d, c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ swap c d • z = z) {f : Z → ℝ}
    (hf : Orth U f) : ((h : ℝ) - 1) * q k f ≤ (∑ y, ∑ z, k y z ^ 2) * ip f f := by
  have hS : 0 ≤ ∑ y, ∑ z, k y z ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hh1 : (0 : ℝ) < (h : ℝ) - 1 := by have : (2 : ℝ) ≤ h := by exact_mod_cast hh
                                         linarith
  by_cases h0 : f = 0
  · subst h0; simp [q, ip]
  obtain ⟨m, hm, f₀, f0, hf₀⟩ := exists_extremal (k := k) hf h0
  suffices hmain : ((h : ℝ) - 1) * m ≤ ∑ y, ∑ z, k y z ^ 2 by
    calc ((h : ℝ) - 1) * q k f ≤ ((h : ℝ) - 1) * (m * ip f f) := mul_le_mul_of_nonneg_left (hm f hf) hh1.le
      _ = ((h : ℝ) - 1) * m * ip f f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmain (ip_self_nonneg f)
  -- a transposition which moves `f₀`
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
  -- antisymmetric for `(a b)`
  set f₁ := f₀ - act (swap a b) f₀ with hf₁
  have g₁ : Good (U := U) k m f₁ := (good_pair hm hf₀ (good_act hk hf₀ _)).2
  have n₁ : f₁ ≠ 0 := fun q => hab (sub_eq_zero.1 q).symm
  have a₁ : act (swap a b) f₁ = (-1 : ℝ) • f₁ := by
    rw [hf₁, act_sub, ← act_mul, swap_mul_self, act_one, neg_one_smul, neg_sub]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 n₁
  obtain ⟨c, d, cd, ac, ad, bc, bd, fix⟩ := hfix z a b
  -- symmetric for `(c d)`
  set f₂ := f₁ + act (swap c d) f₁ with hf₂
  have g₂ : Good (U := U) k m f₂ := (good_pair hm g₁ (good_act hk g₁ _)).1
  have n₂ : f₂ ≠ 0 := fun q => by
    have := congrFun q z
    simp only [hf₂, Pi.add_apply, act, swap_inv, fix, Pi.zero_apply] at this hz
    exact hz (by linarith)
  have s₂ : act (swap c d) f₂ = (1 : ℝ) • f₂ := by
    rw [hf₂, act_add, ← act_mul, swap_mul_self, act_one, one_smul, add_comm]
  have a₂ : act (swap a b) f₂ = (-1 : ℝ) • f₂ := by
    have comm : swap a b * swap c d = swap c d * swap a b := by
      rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne ac.symm bc.symm, swap_apply_of_ne_of_ne ad.symm bd.symm]
    rw [hf₂, act_add, a₁, ← act_mul, comm, act_mul, a₁, act_smul, smul_add]
  -- signs for all pairs
  let i₀ : Fin h := ⟨0, by omega⟩
  let i₁ : Fin h := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_pairs hU hi ab cd ac ad bc bd
  let ε₀ : Fin h → ℝ := fun i => if i = i₀ then -1 else 1
  obtain ⟨ε, φ, hε₀, hε, gφ, nφ, pφ⟩ := exists_pattern hk hm e {i₀, i₁} ε₀ g₂ n₂
    (fun i hi' => by
      rcases mem_insert.1 hi' with rfl | h'
      · simp only [sw, e1, e2, ε₀, if_true]; exact a₂
      · rw [mem_singleton.1 h']; simp only [sw, e3, e4, ε₀, if_neg hi.symm]; exact s₂)
    (univ \ {i₀, i₁}) disjoint_sdiff (fun i _ => by simp only [ε₀]; split_ifs <;> simp)
  rw [union_sdiff_of_subset (subset_univ _)] at hε pφ
  have ε0 : ε i₀ = -1 := by rw [hε₀ _ (by simp)]; simp [ε₀]
  have ε1 : ε i₁ = 1 := by rw [hε₀ _ (by simp)]; simp [ε₀, hi.symm]
  -- the family
  let S := univ.filter fun i => ε i = -1
  let S' := univ.filter fun i => ¬ ε i = -1
  let F : Fin h × Fin h → Z → ℝ := fun x => act (mv e (swap x.1 x.2)) φ
  have sF : ∀ x i, act (sw e i) (F x) = ε (swap x.1 x.2 i) • F x := by
    intro x i
    have : sw e i * mv e (swap x.1 x.2) = mv e (swap x.1 x.2) * sw e (swap x.1 x.2 i) := by
      rw [mv_sw, swap_apply_self]
    simp only [F]
    rw [← act_mul, this, act_mul, pφ _ (mem_univ _), act_smul]
  have orth : ∀ x y i, ε (swap x.1 x.2 i) * ε (swap y.1 y.2 i) = -1 → ip (F x) (F y) = 0 := by
    intro x y i hxy
    have h1 := ip_act (sw e i) (F x) (F y)
    rw [sF, sF, ip_smul, ip_comm (_ • _), ip_smul, ip_comm (F y)] at h1
    have : ε (swap x.1 x.2 i) * ε (swap y.1 y.2 i) * ip (F x) (F y) = ip (F x) (F y) := by linarith
    rw [hxy] at this; linarith
  have b := bessel (k := k) (S ×ˢ S') F (ip_self_pos nφ) (fun x _ => ip_act _ _ _) (by
    rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy hne
    simp only [S, S', mem_product, mem_filter, mem_univ, true_and] at hx hy
    obtain ⟨hi1, hj1⟩ := hx
    obtain ⟨hi2, hj2⟩ := hy
    have pj : ε j = 1 := (hε j (mem_univ _)).resolve_right hj1
    have pj' : ε j' = 1 := (hε j' (mem_univ _)).resolve_right hj2
    by_cases hj : j = j'
    · subst hj
      have hii : i ≠ i' := fun q => hne (by rw [q])
      have hij : i ≠ j := fun q => hj1 (q ▸ hi1)
      refine orth _ _ i ?_
      simp only [swap_apply_left, swap_apply_of_ne_of_ne hii hij]
      rw [pj, hi1]; norm_num
    · have h1 : j ≠ i' := fun q => hj1 (q ▸ hi2)
      refine orth _ _ j ?_
      simp only [swap_apply_right, swap_apply_of_ne_of_ne h1 hj]
      rw [pj, hi1]; norm_num)
  have val : ∀ x, q k (F x) = m * ip φ φ := fun x => (good_act hk gφ _).eq.trans (by rw [ip_act])
  rw [sum_congr rfl fun x _ => val x, sum_const, nsmul_eq_mul, card_product] at b
  have pν := ip_self_pos nφ
  have hcard : S.card + S'.card = h := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have c0 : 1 ≤ S.card := card_pos.2 ⟨i₀, by simp [S, ε0]⟩
  have c1 : 1 ≤ S'.card := card_pos.2 ⟨i₁, by simp [S', ε1]; norm_num⟩
  have m0 : 0 ≤ m := by
    have h1 : 0 ≤ q k φ := sum_nonneg fun _ _ => sq_nonneg _
    rw [gφ.eq] at h1
    exact nonneg_of_mul_nonneg_left h1 pν
  have hc : (h : ℝ) - 1 ≤ ((S.card * S'.card : ℕ) : ℝ) := by
    have : h ≤ S.card * S'.card + 1 := by nlinarith
    have : (h : ℝ) ≤ ((S.card * S'.card : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have b' : ((S.card * S'.card : ℕ) : ℝ) * m ≤ ∑ y, ∑ z, k y z ^ 2 := by
    refine le_of_mul_le_mul_left ?_ pν
    calc _ = ((S.card * S'.card : ℕ) : ℝ) * (m * ip φ φ) := by ring
      _ ≤ _ := b
  exact (mul_le_mul_of_nonneg_right hc m0).trans b'

end CircularSchedules.Mult
