module

public import Resolutions.Statement
public import Resolutions.Upper.Main
public import Resolutions.Final.Main

/-!
# The upper bound for every Steiner triple system (section 2.3 of the article)

The recursion and the numerical estimate are those of `Upper` (`UpperP.entropy`, `UpperP.numeric`). There the blocks have the sum zero;
here only the following is used: three points in each block, one block through two points, and each class covers each point.
-/

@[expose] public section

namespace Resolutions.SteinerP

open Finset
open scoped Classical

variable {α ι : Type} [Fintype α] [Fintype ι] {E : Finset (Finset α)}

/-! ## The numbers of a Steiner triple system -/

theorem block_eq (S : IsSteiner E) {t t' : Finset α} (ht : t ∈ E) (ht' : t' ∈ E) {v w : α} (ne : v ≠ w) (hv : v ∈ t) (hw : w ∈ t)
    (hv' : v ∈ t') (hw' : w ∈ t') : t = t' := (S.2 v w ne).unique ⟨ht, hv, hw⟩ ⟨ht', hv', hw'⟩

/-- Each point is on `(N - 1) / 2` blocks. -/
theorem two_deg (S : IsSteiner E) (v : α) : 2 * deg E v + 1 = Fintype.card α := by
  have cov : (E.filter fun t => v ∈ t).biUnion (fun t => t.erase v) = univ.erase v := by
    ext w
    simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨t, -, h, -⟩; exact h
    · intro h
      obtain ⟨t, ⟨h1, h2, h3⟩, -⟩ := S.2 v w h.symm
      exact ⟨t, ⟨h1, h2⟩, h, h3⟩
  have c : ((E.filter fun t => v ∈ t).biUnion fun t => t.erase v).card = deg E v * 2 := by
    rw [card_biUnion]
    · have : ∀ t ∈ E.filter (fun t => v ∈ t), (t.erase v).card = 2 := fun t ht => by
        obtain ⟨h1, h2⟩ := mem_filter.1 ht
        rw [card_erase_of_mem h2, S.1 t h1]
      rw [sum_congr rfl this, sum_const, smul_eq_mul]; rfl
    · intro t ht t' ht' ne
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨h3, h4⟩ := mem_filter.1 ht'
      refine disjoint_left.2 fun w hw hw' => ne ?_
      obtain ⟨n1, w1⟩ := mem_erase.1 hw
      exact block_eq S h1 h3 n1 w1 h2 (mem_erase.1 hw').2 h4
  rw [cov, card_erase_of_mem (mem_univ v), card_univ] at c
  have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨v⟩
  omega

/-- There are `N (N - 1) / 6` blocks. -/
theorem card_blocks (S : IsSteiner E) : 6 * E.card = Fintype.card α * (Fintype.card α - 1) := by
  have h1 : ∑ v, deg E v = 3 * E.card := by
    unfold deg
    simp only [card_filter]
    rw [sum_comm]
    have h : ∀ t ∈ E, ∑ v, (if v ∈ t then 1 else 0) = 3 := fun t ht => by
      rw [sum_ite_mem, univ_inter, ← card_eq_sum_ones, S.1 t ht]
    rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ v : α, 2 * deg E v = Fintype.card α * (Fintype.card α - 1) := by
    rw [sum_congr rfl fun v _ => show 2 * deg E v = Fintype.card α - 1 by have := two_deg S v; omega, sum_const, card_univ, smul_eq_mul]
  rw [← mul_sum, h1] at h2
  omega

/-! ## The entropy argument -/

/-- The indices which are possible for the hidden block `e`. -/
noncomputable def av (f : {e // e ∈ E} → ι) (T : Finset {e // e ∈ E}) (e : {e // e ∈ E}) : Finset ι :=
  univ.filter fun j => ∀ c ∉ T, f c = j → Disjoint c.1 e.1

/-- The four blocks of `(e, j)`. -/
noncomputable def D (f : {e // e ∈ E} → ι) (p : {e // e ∈ E} × ι) : Finset {e // e ∈ E} :=
  insert p.1 (univ.filter fun c => f c = p.2 ∧ ¬Disjoint c.1 p.1.1)

/-- The pairs `(e, j)`, `j` another class. -/
noncomputable def Q (f : {e // e ∈ E} → ι) : Finset ({e // e ∈ E} × ι) := univ.filter fun p => p.2 ≠ f p.1

noncomputable def HH (f : {e // e ∈ E} → ι) (T : Finset {e // e ∈ E}) : ℝ := ((Q f).filter fun p => D f p ⊆ T).card

/-- Every class covers every point exactly once. -/
abbrev Fam (E : Finset (Finset α)) (f : {e // e ∈ E} → ι) : Prop := IsFamily E (fun _ : ι => (univ : Finset α)) f

theorem fam_disj {f : {e // e ∈ E} → ι} (hf : Fam E f) {c c' : {e // e ∈ E}} (ne : c ≠ c') (h : f c = f c') : Disjoint c.1 c'.1 :=
  disjoint_left.2 fun v hv hv' => ne (((hf (f c) v).1 (mem_univ v)).unique ⟨rfl, hv⟩ ⟨h.symm, hv'⟩)

theorem card_D (S : IsSteiner E) {f : {e // e ∈ E} → ι} (hf : Fam E f) (p : {e // e ∈ E} × ι) (hp : p ∈ Q f) : (D f p).card = 4 := by
  have ne : p.2 ≠ f p.1 := (mem_filter.1 hp).2
  have c3 := S.1 p.1.1 p.1.2
  choose c hc using fun v : {v // v ∈ p.1.1} => ((hf p.2 v.1).1 (mem_univ _)).exists
  have fc := fun v => (hc v).1
  have vc := fun v => (hc v).2
  have notp : ∀ v, c v ≠ p.1 := fun v h => ne ((fc v).symm.trans (congrArg f h))
  have inj : Function.Injective c := by
    intro v w h
    by_contra q
    have vw : v.1 ≠ w.1 := fun e => q (Subtype.ext e)
    exact notp v (Subtype.ext (block_eq S (c v).2 p.1.2 vw (vc v) (h ▸ vc w) v.2 w.2))
  have e : (univ.filter fun c' => f c' = p.2 ∧ ¬Disjoint c'.1 p.1.1) = univ.image c := by
    ext c'
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨a, nd⟩
      obtain ⟨v, v1, v2⟩ := not_disjoint_iff.1 nd
      refine ⟨⟨v, v2⟩, ?_⟩
      by_contra q
      exact disjoint_left.1 (fam_disj hf q ((fc _).trans a.symm)) (vc ⟨v, v2⟩) v1
    · rintro ⟨v, rfl⟩
      exact ⟨fc v, not_disjoint_iff.2 ⟨v.1, vc v, v.2⟩⟩
  unfold D
  rw [e, card_insert_of_notMem, card_image_of_injective _ inj, card_univ, Fintype.card_coe, c3]
  rw [mem_image]
  rintro ⟨v, -, h⟩
  exact notp v h

omit [Fintype α] in
theorem sumN (f : {e // e ∈ E} → ι) (T : Finset {e // e ∈ E}) :
    ∑ e ∈ T, ((av f T e).card : ℝ) ≤ (1 + 3 * ((0 : ℕ) : ℝ)) * T.card + HH f T := by
  have one : ∀ e ∈ T, (av f T e).card ≤ 1 + (((Q f).filter fun p => D f p ⊆ T).filter fun p => p.1 = e).card := by
    intro e he
    have sub : av f T e ⊆ insert (f e) ((((Q f).filter fun p => D f p ⊆ T).filter fun p => p.1 = e).image Prod.snd) := by
      intro j hj
      have hidden := (mem_filter.1 hj).2
      rw [mem_insert]
      by_cases q : j = f e
      · exact Or.inl q
      refine Or.inr (mem_image.2 ⟨(e, j), mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, q⟩, ?_⟩, rfl⟩, rfl⟩)
      intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact he
      obtain ⟨a, nd⟩ := (mem_filter.1 hc).2
      by_contra out
      exact nd (hidden c out a)
    refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
    rw [add_comm]
    exact Nat.add_le_add_left card_image_le _
  have s := sum_le_sum one
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at s
  have fib : ∑ e ∈ T, (((Q f).filter fun p => D f p ⊆ T).filter fun p => p.1 = e).card ≤ ((Q f).filter fun p => D f p ⊆ T).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have t := s.trans (Nat.add_le_add_left fib _)
  have t' : ((∑ e ∈ T, (av f T e).card : ℕ) : ℝ) ≤ ((T.card + ((Q f).filter fun p => D f p ⊆ T).card : ℕ) : ℝ) := by exact_mod_cast t
  unfold HH
  push_cast at t' ⊢
  linarith

theorem sumH (S : IsSteiner E) {f : {e // e ∈ E} → ι} (hf : Fam E f) (T : Finset {e // e ∈ E}) :
    ∑ e ∈ T, HH f (T.erase e) = HH f T * ((T.card : ℝ) - 4) := by
  unfold HH
  have e1 : ∀ e ∈ T, (((Q f).filter fun p => D f p ⊆ T.erase e).card : ℝ) =
      ∑ p ∈ (Q f).filter (fun p => D f p ⊆ T), if e ∉ D f p then (1 : ℝ) else 0 := by
    intro e _
    rw [sum_boole, filter_filter]
    congr 2
    exact filter_congr fun p _ => by rw [subset_erase]
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ p ∈ (Q f).filter (fun p => D f p ⊆ T), ∑ e ∈ T, (if e ∉ D f p then (1 : ℝ) else 0) = (T.card : ℝ) - 4 := by
    intro p hp
    obtain ⟨pQ, sub⟩ := mem_filter.1 hp
    rw [sum_boole, filter_notMem_eq_sdiff, card_sdiff_of_subset sub, card_D S hf p pQ,
      Nat.cast_sub (by rw [← card_D S hf p pQ]; exact card_le_card sub)]
    norm_num
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul]

/-! ## The theorem -/

/-- The number of numbered resolutions, for `(N - 1) / 2` classes. -/
theorem families_le (S : IsSteiner E) (N100 : 100 ≤ Fintype.card α) (hι : 2 * Fintype.card ι + 1 = Fintype.card α)
    (pos : 0 < numFamilies E fun _ : ι => (univ : Finset α)) :
    Real.log (numFamilies E fun _ : ι => (univ : Finset α)) ≤
      E.card * (Real.log (Fintype.card α / 2) - 3) + 300 * (Fintype.card α : ℝ) ^ (2 - 1 / 4 : ℝ) := by
  set Φ := univ.filter fun f : {e // e ∈ E} → ι => Fam E f with hΦ
  have eq : numFamilies E (fun _ : ι => (univ : Finset α)) = Φ.card := by
    unfold numFamilies
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [eq] at pos ⊢
  have six := card_blocks S
  set n := Fintype.card α with hn
  set m := E.card with hm
  have nR : (100 : ℝ) ≤ n := by exact_mod_cast N100
  have m2 : m ≤ n ^ 2 := by
    have : n * (n - 1) ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have m12 : 12 ≤ m := by
    have : 100 * 99 ≤ n * (n - 1) := Nat.mul_le_mul N100 (by omega)
    omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = 1 + 3 * ((0 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = (n : ℝ) / 2 + ((0 : ℕ) : ℝ) := ⟨_, rfl⟩
  have A01 : A0 = 1 := by rw [hA0]; simp
  have M00 : 0 < M0 := by rw [hM0, Nat.cast_zero]; linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, Y = fun k : ℕ => A0 + M0 * ((k : ℝ) / m) ^ 3 := ⟨_, rfl⟩
  have Yp : ∀ k, 0 < Y k := fun k => by
    rw [hY]
    have : 0 ≤ M0 * ((k : ℝ) / m) ^ 3 := by positivity
    change 0 < A0 + M0 * ((k : ℝ) / m) ^ 3
    linarith
  have ιM : (Fintype.card ι : ℝ) ≤ M0 := by
    have : (2 : ℝ) * Fintype.card ι + 1 = n := by exact_mod_cast hι
    rw [hM0, Nat.cast_zero]; linarith
  have main : Real.log Φ.card ≤ UpperP.Bs Y A0 m + UpperP.As Y m * ((m : ℝ) * M0) := by
    have h := UpperP.entropy Y A0 Φ (fun f T e => (av f T e).card) (HH (E := E))
      (fun T e he P PΦ ag f hf => by
        refine card_le_card fun j hj => ?_
        obtain ⟨g, hg, rfl⟩ := mem_image.1 hj
        have fam := (mem_filter.1 (PΦ hg)).2
        refine mem_filter.2 ⟨mem_univ _, fun c hc q => ?_⟩
        exact fam_disj fam (fun h => hc (h ▸ he)) ((ag g hg f hf c hc).trans q))
      (fun f _ T => by rw [hA0]; exact sumN f T) Yp
      (fun f hf T => sumH S (mem_filter.1 hf).2 T)
      m univ (by rw [card_univ, Fintype.card_coe]) Φ Subset.rfl
      (fun f _ g _ x hx => absurd (mem_univ x) hx)
    have P0 : (0 : ℝ) < Φ.card := by exact_mod_cast pos
    have bound : ∀ f ∈ Φ, UpperP.Bs Y A0 m + UpperP.As Y m * HH f univ ≤ UpperP.Bs Y A0 m + UpperP.As Y m * ((m : ℝ) * M0) := by
      intro f _
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (UpperP.As_nonneg Y Yp m m12))
      unfold HH
      have a : ((Q f).filter fun p => D f p ⊆ univ).card ≤ m * Fintype.card ι := by
        refine (card_le_univ _).trans_eq ?_
        rw [Fintype.card_prod, Fintype.card_coe]
      have b : (((Q f).filter fun p => D f p ⊆ univ).card : ℝ) ≤ m * Fintype.card ι := by exact_mod_cast a
      exact b.trans (mul_le_mul_of_nonneg_left ιM m0.le)
    have s := h.trans (sum_le_sum bound)
    rw [sum_const, nsmul_eq_mul] at s
    exact le_of_mul_le_mul_left s P0
  have h2 := UpperP.numeric 0 n m nR (by exact_mod_cast m12) (by exact_mod_cast m2) A0 M0 hA0 hM0 Y hY
  refine main.trans (h2.trans (le_of_eq ?_))
  rw [Nat.cast_zero, mul_zero, add_zero]

/-- **The upper bound for every Steiner triple system.** -/
theorem upperSteiner : TheoremUpperSteiner := by
  refine ⟨300, 100, fun α _ E N100 S => ?_⟩
  have v : α := Classical.choice (Fintype.card_pos_iff.1 (by omega))
  obtain ⟨k, hk⟩ : ∃ k, k = deg E v := ⟨_, rfl⟩
  have deg_k : ∀ w ∈ (univ : Finset α), deg E w = k := fun w _ => by
    have := two_deg S w
    have := two_deg S v
    omega
  have two : 2 * Fintype.card (Fin k) + 1 = Fintype.card α := by rw [Fintype.card_fin, hk]; exact two_deg S v
  have fam := FinalP.card_families (V := univ) (E := E) (D := k) (fun t _ => subset_univ t) ⟨v, mem_univ v⟩ (by convert deg_k)
  have le : numResolutions univ E ≤ numFamilies E fun _ : Fin k => (univ : Finset α) := by
    rw [fam]; exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
  rcases Nat.eq_zero_or_pos (numResolutions univ E) with z | pos
  · rw [z, Nat.cast_zero]; exact (Real.exp_pos _).le
  have h := families_le S N100 two (pos.trans_le le)
  have six : (E.card : ℝ) = (Fintype.card α : ℝ) * (Fintype.card α - 1) / 6 := by
    have h1 : (6 * E.card : ℝ) = Fintype.card α * ((Fintype.card α - 1 : ℕ) : ℝ) := by exact_mod_cast card_blocks S
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
    linarith
  rw [six] at h
  have p : (0 : ℝ) < numFamilies E fun _ : Fin k => (univ : Finset α) := by exact_mod_cast pos.trans_le le
  exact (Nat.cast_le.2 le).trans ((Real.log_le_iff_le_exp p).1 h)

end Resolutions.SteinerP
