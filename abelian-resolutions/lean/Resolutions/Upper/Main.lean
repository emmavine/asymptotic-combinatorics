module

public import Resolutions.Upper.Recursion

/-!
# The upper bound for packings (`UpperPacking`, section 2.3)
-/

@[expose] public section

namespace Resolutions.UpperP

open Finset
open scoped Classical

section

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {K : ℕ} {V : Finset W} {E : Finset (Finset W)}

theorem block_eq (S : ZeroSumSystem K V E) {t t' : Finset W} (ht : t ∈ E) (ht' : t' ∈ E) {v w : W} (ne : v ≠ w)
    (hv : v ∈ t) (hw : w ∈ t) (hv' : v ∈ t') (hw' : w ∈ t') : t = t' := by
  have third : ∀ s ∈ E, v ∈ s → w ∈ s → s = insert v (insert w {-(v + w)}) := by
    intro s hs a b
    obtain ⟨-, c, z⟩ := S.triple s hs
    have wv : w ∈ s.erase v := mem_erase.2 ⟨ne.symm, b⟩
    have one : ((s.erase v).erase w).card = 1 := by
      rw [card_erase_of_mem wv, card_erase_of_mem a, c]
    obtain ⟨u, hu⟩ := card_eq_one.1 one
    have e : s = insert v (insert w {u}) := by
      rw [← hu, insert_erase wv, insert_erase a]
    have um : u ∈ (s.erase v).erase w := hu ▸ mem_singleton_self u
    obtain ⟨uw, um'⟩ := mem_erase.1 um
    have uv := (mem_erase.1 um').1
    have sum : v + (w + u) = 0 := by
      have h := z
      rw [e, sum_insert (by simp [ne, Ne.symm uv]), sum_insert (by simp [Ne.symm uw]), sum_singleton] at h
      exact h
    have : u = -(v + w) := eq_neg_of_add_eq_zero_right (by rw [add_assoc]; exact sum)
    rw [e, this]
  rw [third t ht hv hw, third t' ht' hv' hw']

/-- There are at most `n²` blocks. -/
theorem card_blocks (S : ZeroSumSystem K V E) : E.card ≤ Fintype.card W ^ 2 := by
  have sub : E ⊆ (univ : Finset (W × W)).image fun p => {p.1, p.2, -(p.1 + p.2)} := by
    intro t ht
    obtain ⟨-, c, z⟩ := S.triple t ht
    obtain ⟨a, b, d, ab, ad, bd, e⟩ := card_eq_three.1 c
    refine mem_image.2 ⟨(a, b), mem_univ _, ?_⟩
    have sum : a + b + d = 0 := by
      rw [e, sum_insert (by simp [ab, ad]), sum_insert (by simp [bd]), sum_singleton, ← add_assoc] at z
      exact z
    have : d = -(a + b) := eq_neg_of_add_eq_zero_right sum
    rw [e, this]
  refine (card_le_card sub).trans (card_image_le.trans_eq ?_)
  rw [card_univ, Fintype.card_prod, sq]

variable (V E) in
/-- The indices which are possible for the hidden block `e`. -/
noncomputable def av (f : {e // e ∈ E} → ι) (T : Finset {e // e ∈ E}) (e : {e // e ∈ E}) : Finset ι :=
  univ.filter fun j => ∀ c ∉ T, f c = j → Disjoint c.1 e.1

/-- The four blocks of `(e, j)`. -/
noncomputable def D (f : {e // e ∈ E} → ι) (p : {e // e ∈ E} × ι) : Finset {e // e ∈ E} :=
  insert p.1 (univ.filter fun c => f c = p.2 ∧ ¬Disjoint c.1 p.1.1)

/-- The pairs `(e, j)`, `j` another class which covers the three points of `e`. -/
noncomputable def Q (f : {e // e ∈ E} → ι) : Finset ({e // e ∈ E} × ι) :=
  univ.filter fun p => p.2 ≠ f p.1 ∧ ∀ v ∈ p.1.1, ∃ c, f c = p.2 ∧ v ∈ c.1

noncomputable def HH (f : {e // e ∈ E} → ι) (T : Finset {e // e ∈ E}) : ℝ := ((Q f).filter fun p => D f p ⊆ T).card

theorem card_D (S : ZeroSumSystem K V E) {f : {e // e ∈ E} → ι} (hf : IsPacking K V E f) (p : {e // e ∈ E} × ι)
    (hp : p ∈ Q f) : (D f p).card = 4 := by
  obtain ⟨ne, cov⟩ := (mem_filter.1 hp).2
  have c3 := (S.triple p.1.1 p.1.2).2.1
  choose c fc vc using fun v : {v // v ∈ p.1.1} => cov v.1 v.2
  have notp : ∀ v, c v ≠ p.1 := fun v h => ne ((fc v).symm.trans (congrArg f h))
  have inj : Function.Injective c := by
    intro v w h
    by_contra q
    have vw : v.1 ≠ w.1 := fun e => q (Subtype.ext e)
    refine notp v (Subtype.ext ?_)
    exact block_eq S (c v).2 p.1.2 vw (vc v) (h ▸ vc w) v.2 w.2
  have e : (univ.filter fun c' => f c' = p.2 ∧ ¬Disjoint c'.1 p.1.1) = univ.image c := by
    ext c'
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨a, nd⟩
      obtain ⟨v, v1, v2⟩ := not_disjoint_iff.1 nd
      refine ⟨⟨v, v2⟩, ?_⟩
      by_contra q
      have d := hf.1 (c ⟨v, v2⟩) c' q ((fc _).trans a.symm)
      exact disjoint_left.1 d (vc ⟨v, v2⟩) v1
    · rintro ⟨v, rfl⟩
      exact ⟨fc v, not_disjoint_iff.2 ⟨v.1, vc v, v.2⟩⟩
  unfold D
  rw [e, card_insert_of_notMem, card_image_of_injective _ inj, card_univ, Fintype.card_coe, c3]
  rw [mem_image]
  rintro ⟨v, -, h⟩
  exact notp v h

theorem sumN (S : ZeroSumSystem K V E) {f : {e // e ∈ E} → ι} (hf : IsPacking K V E f) (T : Finset {e // e ∈ E}) :
    ∑ e ∈ T, ((av E f T e).card : ℝ) ≤ (1 + 3 * K) * T.card + HH f T := by
  have one : ∀ e ∈ T, (av E f T e).card ≤
      (1 + 3 * K) + (((Q f).filter fun p => D f p ⊆ T).filter fun p => p.1 = e).card := by
    intro e he
    obtain ⟨sub3, c3, -⟩ := S.triple e.1 e.2
    set miss := e.1.biUnion fun v => univ.filter fun i => ∀ t : {e // e ∈ E}, f t = i → v ∉ t.1 with hm
    have cm : miss.card ≤ 3 * K := by
      refine card_biUnion_le.trans ((sum_le_sum fun v hv => hf.2 v (sub3 hv)).trans ?_)
      rw [sum_const, c3, smul_eq_mul]
    have sub : av E f T e ⊆ insert (f e) (miss ∪
        (((Q f).filter fun p => D f p ⊆ T).filter fun p => p.1 = e).image Prod.snd) := by
      intro j hj
      have hidden := (mem_filter.1 hj).2
      rw [mem_insert]
      by_cases q : j = f e
      · exact Or.inl q
      refine Or.inr (mem_union.2 ?_)
      by_cases m : j ∈ miss
      · exact Or.inl m
      have cov : ∀ v ∈ e.1, ∃ c, f c = j ∧ v ∈ c.1 := by
        intro v hv
        by_contra no
        exact m (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_univ _, fun t ht hvt => no ⟨t, ht, hvt⟩⟩⟩)
      refine Or.inr (mem_image.2 ⟨(e, j), mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, q, cov⟩, ?_⟩,
        rfl⟩, rfl⟩)
      intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact he
      obtain ⟨a, nd⟩ := (mem_filter.1 hc).2
      by_contra out
      exact nd (hidden c out a)
    refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
    have := (card_union_le miss ((((Q f).filter fun p => D f p ⊆ T).filter fun p => p.1 = e).image Prod.snd)).trans
      (Nat.add_le_add cm card_image_le)
    omega
  have s := sum_le_sum one
  rw [sum_add_distrib, sum_const, smul_eq_mul] at s
  have fib : ∑ e ∈ T, (((Q f).filter fun p => D f p ⊆ T).filter fun p => p.1 = e).card ≤
      ((Q f).filter fun p => D f p ⊆ T).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have t := s.trans (Nat.add_le_add_left fib _)
  unfold HH
  have t' : ((∑ e ∈ T, (av E f T e).card : ℕ) : ℝ) ≤
      ((T.card * (1 + 3 * K) + ((Q f).filter fun p => D f p ⊆ T).card : ℕ) : ℝ) := by exact_mod_cast t
  push_cast at t'
  linarith

theorem sumH (S : ZeroSumSystem K V E) {f : {e // e ∈ E} → ι} (hf : IsPacking K V E f) (T : Finset {e // e ∈ E}) :
    ∑ e ∈ T, HH f (T.erase e) = HH f T * ((T.card : ℝ) - 4) := by
  unfold HH
  have e1 : ∀ e ∈ T, (((Q f).filter fun p => D f p ⊆ T.erase e).card : ℝ) =
      ∑ p ∈ (Q f).filter (fun p => D f p ⊆ T), if e ∉ D f p then (1 : ℝ) else 0 := by
    intro e _
    rw [sum_boole, filter_filter]
    congr 2
    exact filter_congr fun p _ => by rw [subset_erase]
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ p ∈ (Q f).filter (fun p => D f p ⊆ T),
      ∑ e ∈ T, (if e ∉ D f p then (1 : ℝ) else 0) = (T.card : ℝ) - 4 := by
    intro p hp
    obtain ⟨pQ, sub⟩ := mem_filter.1 hp
    rw [sum_boole, filter_notMem_eq_sdiff, card_sdiff_of_subset sub, card_D S hf p pQ,
      Nat.cast_sub (by rw [← card_D S hf p pQ]; exact card_le_card sub)]
    norm_num
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul]

end

theorem As_nonneg (Y : ℕ → ℝ) (Yp : ∀ k, 0 < Y k) (m : ℕ) (hm : 12 ≤ m) : 0 ≤ As Y m := by
  have m12 : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have f4 : 0 < ff (m : ℝ) := by
    unfold ff
    have a : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have b : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    have c : (0 : ℝ) < (m : ℝ) - 3 := by linarith
    have d : (0 : ℝ) < m := by linarith
    positivity
  have h : 0 ≤ As Y m * ff m := by
    rw [As_eq Y Yp m]
    refine sum_nonneg fun i hi => div_nonneg ?_ (Yp i).le
    obtain ⟨i1, -⟩ := mem_Icc.1 hi
    rcases lt_or_ge i 4 with q | q
    · have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    · have : (4 : ℝ) ≤ i := by exact_mod_cast q
      have a : (0 : ℝ) ≤ (i : ℝ) - 1 := by linarith
      have b : (0 : ℝ) ≤ (i : ℝ) - 2 := by linarith
      have c : (0 : ℝ) ≤ (i : ℝ) - 3 := by linarith
      exact mul_nonneg (mul_nonneg a b) c
  exact nonneg_of_mul_nonneg_left h f4

/-- The numerical estimate of the bound of the recursion. -/
theorem numeric (K n m : ℕ) (nR : (100 : ℝ) ≤ n) (m12R : (12 : ℝ) ≤ m) (mR : (m : ℝ) ≤ (n : ℝ) ^ 2) (A0 M0 : ℝ)
    (hA0 : A0 = 1 + 3 * K) (hM0 : M0 = (n : ℝ) / 2 + K) (Y : ℕ → ℝ) (hY : Y = fun k : ℕ => A0 + M0 * ((k : ℝ) / m) ^ 3) :
    Bs Y A0 m + As Y m * ((m : ℝ) * M0) ≤ m * (Real.log (n / 2) - 3) + (300 + 700 * K) * (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
  have n0' : (0 : ℝ) < n := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have m0 : (0 : ℝ) < m := by linarith
  have m1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have A01 : 1 ≤ A0 := by rw [hA0]; linarith
  have M00 : 0 < M0 := by rw [hM0]; linarith
  have Yp : ∀ k, 0 < Y k := fun k => by
    simp only [hY]
    have : 0 ≤ M0 * ((k : ℝ) / m) ^ 3 := by positivity
    linarith
  -- the coefficient of `H`
  have f4 : 0 < ff (m : ℝ) := by
    unfold ff
    have a : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have b : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    have c : (0 : ℝ) < (m : ℝ) - 3 := by linarith
    positivity
  have term : ∀ i ∈ Icc 1 m, 0 ≤ ((i : ℝ) - 1) * (i - 2) * (i - 3) / Y i ∧
      ((i : ℝ) - 1) * (i - 2) * (i - 3) / Y i ≤ (m : ℝ) ^ 3 / M0 := by
    intro i hi
    obtain ⟨i1, im⟩ := mem_Icc.1 hi
    have prod : 0 ≤ ((i : ℝ) - 1) * (i - 2) * (i - 3) ∧ ((i : ℝ) - 1) * (i - 2) * (i - 3) ≤ (i : ℝ) ^ 3 := by
      rcases lt_or_ge i 4 with q | q
      · have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
      · have : (4 : ℝ) ≤ i := by exact_mod_cast q
        have a : (0 : ℝ) ≤ (i : ℝ) - 1 := by linarith
        have b : (0 : ℝ) ≤ (i : ℝ) - 2 := by linarith
        have c : (0 : ℝ) ≤ (i : ℝ) - 3 := by linarith
        refine ⟨mul_nonneg (mul_nonneg a b) c, ?_⟩
        rw [pow_succ, sq]
        exact mul_le_mul (mul_le_mul (by linarith) (by linarith) b (by linarith)) (by linarith) c (by positivity)
    refine ⟨div_nonneg prod.1 (Yp i).le, ?_⟩
    rw [div_le_div_iff₀ (Yp i) M00]
    have e : (m : ℝ) ^ 3 * Y i = (m : ℝ) ^ 3 * A0 + M0 * (i : ℝ) ^ 3 := by
      simp only [hY]
      have := m0.ne'
      field_simp
    rw [e]
    have a := mul_le_mul_of_nonneg_right prod.2 M00.le
    have b : (0 : ℝ) ≤ (m : ℝ) ^ 3 * A0 := by positivity
    linarith
  have S4 := As_eq Y Yp m
  have S0 : 0 ≤ As Y m * ff m := S4 ▸ sum_nonneg fun i hi => (term i hi).1
  have As0 : 0 ≤ As Y m := nonneg_of_mul_nonneg_left S0 f4
  have Sle : As Y m * ff m ≤ (m : ℝ) ^ 4 / M0 := by
    rw [S4]
    refine (sum_le_sum fun i hi => (term i hi).2).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  have AH : As Y m * ((m : ℝ) * M0) ≤ (m : ℝ) + 12 := by
    have a : As Y m * ((m : ℝ) * M0) * ff m ≤ (m : ℝ) ^ 5 := by
      have e : As Y m * ((m : ℝ) * M0) * ff m = (As Y m * ff m) * (m * M0) := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_right Sle (by positivity)).trans (le_of_eq ?_)
      have := M00.ne'
      field_simp
    have b : (m : ℝ) ^ 5 ≤ ((m : ℝ) + 12) * ff m := by
      have c : (0 : ℝ) ≤ 6 * (m : ℝ) ^ 3 - 61 * (m : ℝ) ^ 2 + 126 * m - 72 := by
        have d : 0 ≤ (m : ℝ) ^ 2 * (6 * m - 61) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
      have e : ((m : ℝ) + 12) * ff m - (m : ℝ) ^ 5 =
          (m : ℝ) * (6 * (m : ℝ) ^ 3 - 61 * (m : ℝ) ^ 2 + 126 * m - 72) := by
        unfold ff; ring
      have := mul_nonneg m0.le c
      linarith
    exact le_of_mul_le_mul_right (a.trans b) f4
  -- the sum of the logarithms
  have third : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos n0' _
  set w : ℝ := (2 + 6 * K) * m / (n : ℝ) ^ (1 / 3 : ℝ) with hw
  have w0 : 0 ≤ w := by positivity
  have each : ∀ i ∈ Icc 1 m, Real.log (Y i) + A0 / Y i ≤
      Real.log M0 + 3 * (Real.log i - Real.log m) + 4 * w * (1 / i) := by
    intro i hi
    have i0 : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.1 hi).1
    set x : ℝ := w / i with hx
    have x0 : 0 < x := by
      have : 0 < w := by
        rw [hw]; positivity
      positivity
    set z : ℝ := M0 * ((i : ℝ) / m) ^ 3 with hz
    have z0 : 0 < z := by
      have : (0 : ℝ) < (i : ℝ) / m := div_pos i0 m0
      positivity
    have zx : A0 ≤ x ^ 3 * z := by
      have c : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul n0'.le]; norm_num
      have e : x ^ 3 * z = (2 + 6 * K) ^ 3 * (M0 / n) := by
        rw [hx, hz, hw, div_pow, div_pow, mul_pow, c]
        have := m0.ne'
        have := i0.ne'
        have := n0'.ne'
        field_simp
      have h : (1 : ℝ) / 2 ≤ M0 / n := by
        rw [le_div_iff₀ n0', hM0]; linarith
      have g : 2 * A0 ≤ (2 + 6 * (K : ℝ)) ^ 3 := by
        have a : (2 + 6 * (K : ℝ)) = 2 * A0 := by rw [hA0]; ring
        rw [a]
        have := le_self_pow₀ (show (1 : ℝ) ≤ 2 * A0 by linarith) (show 3 ≠ 0 by norm_num)
        exact this
      rw [e]
      have := mul_le_mul g h (by norm_num) (by positivity)
      linarith
    have Ye : Y i = A0 + z := by rw [hz, hY]
    have lz : Real.log z = Real.log M0 + 3 * (Real.log i - Real.log m) := by
      rw [hz, Real.log_mul M00.ne' (pow_pos (div_pos i0 m0) 3).ne', Real.log_pow, Real.log_div i0.ne' m0.ne']
      norm_num
    have l1 : Real.log (Y i) ≤ Real.log z + 3 * x := by
      have a : Y i ≤ z * (1 + x) ^ 3 := by
        have b : (1 + x) ^ 3 = 1 + x ^ 3 + (3 * x + 3 * x ^ 2) := by ring
        have c : (0 : ℝ) ≤ z * (3 * x + 3 * x ^ 2) := by positivity
        rw [Ye, b]
        have d : z * (1 + x ^ 3 + (3 * x + 3 * x ^ 2)) = z + x ^ 3 * z + z * (3 * x + 3 * x ^ 2) := by ring
        linarith
      refine (Real.log_le_log (Yp i) a).trans ?_
      rw [Real.log_mul z0.ne' (by positivity), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by positivity)
      push_cast
      linarith
    have l2 : A0 / Y i ≤ x := by
      rw [div_le_iff₀ (Yp i), Ye]
      have d : x * (A0 + z) = x * A0 + x * z := by ring
      have c : 0 ≤ x * A0 := by positivity
      rcases le_or_gt 1 x with q | q
      · have h1 : A0 ≤ x * A0 := le_mul_of_one_le_left (by linarith) q
        have h2 : 0 ≤ x * z := by positivity
        linarith
      · have a : x ^ 3 ≤ x ^ 1 := pow_le_pow_of_le_one x0.le q.le (by norm_num)
        rw [pow_one] at a
        have b := mul_le_mul_of_nonneg_right a z0.le
        linarith
    have e : 4 * w * (1 / (i : ℝ)) = 4 * x := by rw [hx]; ring
    rw [e, ← lz]
    linarith
  have Bm : Bs Y A0 m ≤ (m : ℝ) * Real.log M0 + 3 * (Real.log m - m + 1) + 4 * w * (1 + Real.log m) - m := by
    rw [Bs_eq]
    have s := sum_le_sum each
    have l : ∑ i ∈ Icc 1 m, (Real.log (Y i) - 1 + A0 / Y i) = ∑ i ∈ Icc 1 m, (Real.log (Y i) + A0 / Y i) - m := by
      have c : (m : ℝ) = ∑ _i ∈ Icc 1 m, (1 : ℝ) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
      conv_rhs => arg 2; rw [c]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have r : ∑ i ∈ Icc 1 m, (Real.log M0 + 3 * (Real.log i - Real.log m) + 4 * w * (1 / i)) =
        m * Real.log M0 + 3 * (∑ i ∈ Icc 1 m, Real.log i - m * Real.log m) + 4 * w * ∑ i ∈ Icc 1 m, (1 : ℝ) / i := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, sum_const,
        Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    rw [l]
    rw [r] at s
    have a := logfact m m1
    have b := mul_le_mul_of_nonneg_left (harm m) (show 0 ≤ 4 * w by positivity)
    linarith
  -- the error
  have pow1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - 1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have l1 : Real.log M0 ≤ Real.log (n / 2) + 2 * K / n := by
    have e : M0 = (n / 2) * (1 + 2 * K / n) := by
      rw [hM0]; field_simp
    have q : (0 : ℝ) ≤ 2 * K / n := by positivity
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * K / n by positivity)
    linarith
  have mK : (m : ℝ) * (2 * K / n) ≤ 2 * K * n := by
    rw [← mul_div_assoc, div_le_iff₀ n0']
    have := mul_le_mul_of_nonneg_right mR (show (0 : ℝ) ≤ 2 * K by positivity)
    linarith
  have lm : Real.log m ≤ 2 * Real.log n := by
    have a := Real.log_le_log m0 mR
    rw [Real.log_pow] at a
    exact_mod_cast a
  have u : Real.log n ≤ 12 * (n : ℝ) ^ (1 / 12 : ℝ) := by
    have a := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos n0' (1 / 12 : ℝ))
    rw [Real.log_rpow n0'] at a
    linarith
  set v : ℝ := (n : ℝ) ^ (1 / 12 : ℝ) with hv
  have v1 : 1 ≤ v := Real.one_le_rpow (by linarith) (by norm_num)
  have wle : w ≤ (2 + 6 * K) * (n : ℝ) ^ (5 / 3 : ℝ) := by
    have q : (n : ℝ) ^ (5 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_add n0', ← Real.rpow_natCast]; norm_num
    have h : (2 + 6 * (K : ℝ)) * m ≤ (2 + 6 * K) * ((n : ℝ) ^ (5 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
      rw [q]
      exact mul_le_mul_of_nonneg_left mR (by positivity)
    have e : (2 + 6 * (K : ℝ)) * ((n : ℝ) ^ (5 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) =
        (2 + 6 * K) * (n : ℝ) ^ (5 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by ring
    rw [hw, div_le_iff₀ third]
    exact h.trans_eq e
  have prod : (n : ℝ) ^ (5 / 3 : ℝ) * v = (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
    rw [hv, ← Real.rpow_add n0']; norm_num
  have vP : v ≤ (n : ℝ) ^ (2 - 1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have nP : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by linarith) (show (1 : ℝ) ≤ 2 - 1 / 4 by norm_num)
    rwa [Real.rpow_one] at this
  set P := (n : ℝ) ^ (2 - 1 / 4 : ℝ) with hP
  have e1 : 4 * w * (1 + Real.log m) ≤ (200 + 600 * K) * P := by
    have a : 1 + Real.log m ≤ 25 * v := by linarith
    have b := mul_le_mul wle a (by have := Real.log_natCast_nonneg m; linarith) (by positivity)
    have c : (2 + 6 * (K : ℝ)) * (n : ℝ) ^ (5 / 3 : ℝ) * (25 * v) = 25 * (2 + 6 * K) * P := by
      rw [← prod]; ring
    rw [c] at b
    have d : 4 * w * (1 + Real.log m) = 4 * (w * (1 + Real.log m)) := by ring
    rw [d]; linarith
  have e2 : 3 * Real.log m + 15 ≤ 87 * P := by linarith
  have e3 : 2 * (K : ℝ) * n ≤ 2 * K * P := mul_le_mul_of_nonneg_left nP (by positivity)
  have q : (m : ℝ) * Real.log M0 ≤ m * Real.log (n / 2) + 2 * K * n := by
    have := mul_le_mul_of_nonneg_left l1 m0.le
    rw [mul_add] at this
    linarith
  have final : (m : ℝ) * (Real.log (n / 2) - 3) + (300 + 700 * K) * P =
      m * Real.log (n / 2) - 3 * m + 300 * P + 700 * K * P := by ring
  have KP : 0 ≤ (K : ℝ) * P := by positivity
  rw [final]
  linarith

theorem upperPacking : UpperPacking := by
  intro K
  refine ⟨300 + 700 * K, 100 * K + 100, fun W _ _ _ ι _ _ V E hn S two num => ?_⟩
  set n := Fintype.card W with hn'
  set Φ := univ.filter fun f : {e // e ∈ E} → ι => IsPacking K V E f with hΦ
  have eq : Nat.card {f : {e // e ∈ E} → ι // IsPacking K V E f} = Φ.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [eq] at num ⊢
  set m := E.card with hm
  have nR : (100 : ℝ) ≤ n := by exact_mod_cast (show 100 ≤ n by omega)
  have n0' : (0 : ℝ) < n := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have m2 : m ≤ n ^ 2 := card_blocks S
  have mR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast m2
  -- enough blocks
  have m12 : 12 ≤ m := by
    have Vne : V.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro q
      have := S.points
      rw [q, compl_empty, card_univ] at this
      omega
    obtain ⟨v, hv⟩ := Vne
    have h := S.degree v hv
    have : deg E v ≤ m := card_filter_le _ _
    omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have m12R : (12 : ℝ) ≤ m := by exact_mod_cast m12
  set A0 : ℝ := 1 + 3 * K with hA0
  have A01 : 1 ≤ A0 := by rw [hA0]; linarith
  set M0 : ℝ := (n : ℝ) / 2 + K with hM0
  have M00 : 0 < M0 := by rw [hM0]; linarith
  set Y : ℕ → ℝ := fun k => A0 + M0 * ((k : ℝ) / m) ^ 3 with hY
  have Yp : ∀ k, 0 < Y k := fun k => by
    simp only [hY]
    have : 0 ≤ M0 * ((k : ℝ) / m) ^ 3 := by positivity
    linarith
  have ιM : (Fintype.card ι : ℝ) ≤ M0 := by
    have : (2 : ℝ) * Fintype.card ι ≤ n + 2 * K := by exact_mod_cast two
    rw [hM0]; linarith
  -- the recursion
  have main : Real.log Φ.card ≤ Bs Y A0 m + As Y m * ((m : ℝ) * M0) := by
    have h := entropy Y A0 Φ (fun f T e => (av E f T e).card) (HH (E := E))
      (fun T e he P PΦ ag f hf => by
        refine card_le_card fun j hj => ?_
        obtain ⟨g, hg, rfl⟩ := mem_image.1 hj
        have pack := (mem_filter.1 (PΦ hg)).2
        refine mem_filter.2 ⟨mem_univ _, fun c hc q => ?_⟩
        have gc : g c = g e := (ag g hg f hf c hc).trans q
        exact pack.1 c e (fun h => hc (h ▸ he)) gc)
      (fun f hf T => sumN S (mem_filter.1 hf).2 T) Yp
      (fun f hf T => sumH S (mem_filter.1 hf).2 T)
      m univ (by rw [card_univ, Fintype.card_coe]) Φ Subset.rfl
      (fun f _ g _ x hx => absurd (mem_univ x) hx)
    have P0 : (0 : ℝ) < Φ.card := by exact_mod_cast num
    have bound : ∀ f ∈ Φ, Bs Y A0 m + As Y m * HH f univ ≤ Bs Y A0 m + As Y m * ((m : ℝ) * M0) := by
      intro f _
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (As_nonneg Y Yp m m12))
      unfold HH
      have a : ((Q f).filter fun p => D f p ⊆ univ).card ≤ m * Fintype.card ι := by
        refine (card_le_univ _).trans_eq ?_
        rw [Fintype.card_prod, Fintype.card_coe]
      have b : (((Q f).filter fun p => D f p ⊆ univ).card : ℝ) ≤ m * Fintype.card ι := by exact_mod_cast a
      exact b.trans (mul_le_mul_of_nonneg_left ιM m0.le)
    have s := h.trans (sum_le_sum bound)
    rw [sum_const, nsmul_eq_mul] at s
    exact le_of_mul_le_mul_left s P0
  have h2 := numeric K n m nR m12R mR A0 M0 hA0 hM0 Y hY
  exact main.trans h2

end Resolutions.UpperP
