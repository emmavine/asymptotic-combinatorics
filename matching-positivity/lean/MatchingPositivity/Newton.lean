module

public import Mathlib

/-! # The Newton norm on functions on `{0, …, n}` -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

/-- normalized Newton coefficient -/
noncomputable def ncoef (n : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * (fwdDiff 1)^[j] f 0

noncomputable def bas (n j i : ℕ) : ℝ := (i.choose j : ℝ) / n.choose j

noncomputable def nnorm (n : ℕ) (R : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), |ncoef n f j| * R ^ j

lemma fwd_eq_sum (f : ℕ → ℝ) (j : ℕ) :
    (fwdDiff 1)^[j] f 0 = ∑ k ∈ range (j + 1), ((-1 : ℝ) ^ (j - k) * j.choose k) * f k := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun k _ => ?_
  simp

lemma ncoef_eq_sum (n : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    ncoef n f j = ∑ k ∈ range (j + 1), ((n.choose j : ℝ) * ((-1 : ℝ) ^ (j - k) * j.choose k)) * f k := by
  rw [ncoef, fwd_eq_sum, mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma ncoef_congr {n : ℕ} {f g : ℕ → ℝ} (h : ∀ i ≤ n, f i = g i) {j : ℕ} (hj : j ≤ n) :
    ncoef n f j = ncoef n g j := by
  rw [ncoef_eq_sum, ncoef_eq_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [h k (by have := mem_range.1 hk; omega)]

lemma nnorm_congr {n : ℕ} {R : ℝ} {f g : ℕ → ℝ} (h : ∀ i ≤ n, f i = g i) :
    nnorm n R f = nnorm n R g :=
  sum_congr rfl fun j hj => by rw [ncoef_congr h (by have := mem_range.1 hj; omega)]

lemma newton (n : ℕ) (f : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    f i = ∑ j ∈ range (n + 1), ncoef n f j * bas n j i := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) f i 0
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h
  rw [h, ← sum_subset (range_mono (Nat.succ_le_succ hi))]
  · refine sum_congr rfl fun j hj => ?_
    have : (n.choose j : ℝ) ≠ 0 := by
      have := Nat.choose_pos (n := n) (k := j) (by have := mem_range.1 hj; omega)
      positivity
    rw [ncoef, bas]; field_simp
  · intro j _ hj
    rw [bas, Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp

lemma ncoef_repr {n : ℕ} {f c : ℕ → ℝ}
    (h : ∀ i ≤ n, f i = ∑ j ∈ range (n + 1), c j * bas n j i) {m : ℕ} (hm : m ≤ n) :
    ncoef n f m = c m := by
  -- strong induction using the triangular shape
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := newton n f hm
    rw [h m hm] at h1
    have h2 : ∑ j ∈ range (n + 1), (c j - ncoef n f j) * bas n j m = 0 := by
      simp only [sub_mul, sum_sub_distrib]; linarith
    rw [sum_eq_single m] at h2
    · have hb : bas n m m ≠ 0 := by
        have := Nat.choose_pos hm
        simp only [bas, Nat.choose_self]; positivity
      have := (mul_eq_zero.1 h2).resolve_right hb
      linarith
    · intro j hj hjm
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · rw [ih j hlt (by omega), sub_self, zero_mul]
      · rw [bas, Nat.choose_eq_zero_of_lt hgt]; simp
    · intro hx; exact absurd (mem_range.2 (by omega)) hx

lemma nnorm_repr {n : ℕ} {R : ℝ} {f c : ℕ → ℝ}
    (h : ∀ i ≤ n, f i = ∑ j ∈ range (n + 1), c j * bas n j i) :
    nnorm n R f = ∑ j ∈ range (n + 1), |c j| * R ^ j :=
  sum_congr rfl fun j hj => by rw [ncoef_repr h (by have := mem_range.1 hj; omega)]

lemma nnorm_nonneg {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (f : ℕ → ℝ) : 0 ≤ nnorm n R f :=
  sum_nonneg fun _ _ => by positivity

lemma ncoef_add (n : ℕ) (f g : ℕ → ℝ) (j : ℕ) :
    ncoef n (fun i => f i + g i) j = ncoef n f j + ncoef n g j := by
  simp only [ncoef_eq_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma ncoef_smul (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (j : ℕ) :
    ncoef n (fun i => a * f i) j = a * ncoef n f j := by
  simp only [ncoef_eq_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma nnorm_smul (n : ℕ) (R a : ℝ) (f : ℕ → ℝ) :
    nnorm n R (fun i => a * f i) = |a| * nnorm n R f := by
  simp only [nnorm, ncoef_smul, abs_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma nnorm_add_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (f g : ℕ → ℝ) :
    nnorm n R (fun i => f i + g i) ≤ nnorm n R f + nnorm n R g := by
  simp only [nnorm, ncoef_add, ← sum_add_distrib, ← add_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

lemma nnorm_sub_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (f g : ℕ → ℝ) :
    nnorm n R (fun i => f i - g i) ≤ nnorm n R f + nnorm n R g := by
  have h := nnorm_add_le (n := n) hR f (fun i => (-1) * g i)
  rw [nnorm_smul] at h
  simpa [sub_eq_add_neg] using h

lemma nnorm_zero (n : ℕ) (R : ℝ) : nnorm n R (fun _ => 0) = 0 := by
  have := nnorm_smul n R 0 (fun _ => 0); simpa using this

lemma nnorm_sum_le {ι : Type*} {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (s : Finset ι) (f : ι → ℕ → ℝ) :
    nnorm n R (fun i => ∑ a ∈ s, f a i) ≤ ∑ a ∈ s, nnorm n R (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nnorm_zero]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (nnorm_add_le hR _ _).trans (by gcongr)

lemma bas_nonneg (n j i : ℕ) : 0 ≤ bas n j i := by unfold bas; positivity

lemma bas_le_one {n i : ℕ} (hi : i ≤ n) (j : ℕ) : bas n j i ≤ 1 := by
  unfold bas
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_choose j hi) (by positivity)

lemma abs_le_nnorm {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (f : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    |f i| ≤ nnorm n R f := by
  rw [newton n f hi]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (bas_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left ((bas_le_one hi j).trans (one_le_pow₀ hR)) (abs_nonneg _)

lemma ncoef_le {n : ℕ} {R : ℝ} (hR : 0 < R) (f : ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    |ncoef n f j| ≤ nnorm n R f / R ^ j := by
  rw [le_div_iff₀ (by positivity)]
  exact single_le_sum (f := fun j => |ncoef n f j| * R ^ j) (fun _ _ => by positivity)
    (mem_range.2 (by omega))

/-- product of binomials: pairs of subsets sorted by their union -/
lemma choose_mul_choose_eq (i a b : ℕ) :
    i.choose a * i.choose b =
      ∑ c ∈ range (a + b + 1), (c.choose a * a.choose (a + b - c)) * i.choose c := by
  have h1 : i.choose a * i.choose b =
      #((powersetCard a (range i)) ×ˢ (powersetCard b (range i))) := by simp
  rw [h1, card_eq_sum_card_fiberwise (f := fun p => #(p.1 ∪ p.2)) (t := range (a + b + 1))]
  · refine sum_congr rfl fun c hc => ?_
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1 ∪ p.2) (t := powersetCard c (range i))]
    · rw [sum_const_nat (m := c.choose a * a.choose (a + b - c)), card_powersetCard, card_range,
        mul_comm]
      intro U hU
      obtain ⟨hUi, hUc⟩ := mem_powersetCard.1 hU
      rw [card_eq_sum_card_fiberwise (f := fun p => p.1) (t := powersetCard a U)]
      · rw [sum_const_nat (m := a.choose (a + b - c)), card_powersetCard, hUc]
        intro A hA
        obtain ⟨hAU, hAc⟩ := mem_powersetCard.1 hA
        rw [← hAc, ← card_powersetCard, hAc]
        refine card_bij' (fun p _ => p.2 ∩ A) (fun X _ => (A, (U \ A) ∪ X)) ?_ ?_ ?_ ?_
        · rintro ⟨A', B⟩ hp
          simp only [mem_filter, mem_product, mem_powersetCard] at hp
          obtain ⟨⟨⟨⟨⟨-, h1⟩, -, h2⟩, h3⟩, h4⟩, rfl⟩ := hp
          rw [mem_powersetCard]
          refine ⟨inter_subset_right, ?_⟩
          have := card_union_add_card_inter A' B
          rw [inter_comm]; dsimp at *; omega
        · intro X hX
          obtain ⟨hXA, hXc⟩ := mem_powersetCard.1 hX
          have hd : Disjoint (U \ A) X := disjoint_of_subset_right hXA sdiff_disjoint
          have hU2 : A ∪ (U \ A ∪ X) = U := by
            ext x; simp only [mem_union, Finset.mem_sdiff]
            have := @hAU x; have := @hXA x; tauto
          simp only [mem_filter, mem_product, mem_powersetCard, hU2]
          have hc' : a ≤ c := hAc ▸ hUc ▸ card_le_card hAU
          have hc2 := mem_range.1 hc
          refine ⟨⟨⟨⟨⟨hAU.trans hUi, hAc⟩, ?_, ?_⟩, hUc⟩, trivial⟩, trivial⟩
          · exact (union_subset sdiff_subset (hXA.trans hAU)).trans hUi
          · rw [card_union_of_disjoint hd, card_sdiff_of_subset hAU, hUc, hAc, hXc]
            have := card_le_card hXA; omega
        · rintro ⟨A', B⟩ hp
          simp only [mem_filter, mem_product, mem_powersetCard] at hp
          obtain ⟨⟨⟨-, -⟩, h4⟩, rfl⟩ := hp
          dsimp at h4 ⊢
          rw [← h4]; congr 1
          ext x; simp only [mem_union, Finset.mem_sdiff, mem_inter]; tauto
        · intro X hX
          obtain ⟨hXA, hXc⟩ := mem_powersetCard.1 hX
          ext x; simp only [mem_union, Finset.mem_sdiff, mem_inter]
          have := @hXA x; tauto
      · rintro ⟨A, B⟩ hp
        simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_powersetCard] at hp
        obtain ⟨⟨⟨⟨-, h1⟩, -, h2⟩, h3⟩, h4⟩ := hp
        exact mem_coe.2 (mem_powersetCard.2 ⟨h4 ▸ subset_union_left, h1⟩)
    · rintro ⟨A, B⟩ hp
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_powersetCard] at hp
      exact mem_coe.2 (mem_powersetCard.2 ⟨union_subset hp.1.1.1 hp.1.2.1, hp.2⟩)
  · rintro ⟨A, B⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp
    have := card_union_le A B
    simp only [coe_range, Set.mem_Iio]; omega

lemma nnorm_bas_mul_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    nnorm n R (fun i => bas n a i * bas n b i) ≤ R ^ (a + b) := by
  have hna : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos ha
  have hnb : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hb
  set q : ℕ → ℝ := fun c => if c ≤ a + b then
    ((c.choose a * a.choose (a + b - c) : ℕ) : ℝ) * n.choose c / (n.choose a * n.choose b) else 0
    with hq
  have key : ∀ i ≤ n, bas n a i * bas n b i = ∑ c ∈ range (n + 1), q c * bas n c i := by
    intro i hi
    have h := choose_mul_choose_eq i a b
    have h' : (i.choose a : ℝ) * i.choose b = ∑ c ∈ range (a + b + 1),
      ((c.choose a * a.choose (a + b - c) : ℕ) : ℝ) * i.choose c := by exact_mod_cast h
    have e1 : bas n a i * bas n b i = ((i.choose a : ℝ) * i.choose b) / (n.choose a * n.choose b) := by
      unfold bas; field_simp
    rw [e1, h', sum_div]
    have s1 : ∑ c ∈ range (a + b + 1), ((c.choose a * a.choose (a + b - c) : ℕ) : ℝ) * i.choose c /
        (n.choose a * n.choose b) = ∑ c ∈ range (a + b + n + 1), if c ≤ a + b ∧ c ≤ n then
          ((c.choose a * a.choose (a + b - c) : ℕ) : ℝ) * i.choose c / (n.choose a * n.choose b)
          else 0 := by
      rw [← sum_subset (range_mono (show a + b + 1 ≤ a + b + n + 1 by omega))]
      · refine sum_congr rfl fun c hc => ?_
        have := mem_range.1 hc
        by_cases hcn : c ≤ n
        · rw [if_pos ⟨by omega, hcn⟩]
        · rw [if_neg (by tauto), Nat.choose_eq_zero_of_lt (show i < c by omega)]; simp
      · intro c _ hc
        rw [if_neg]; simp at hc; omega
    have s2 : ∑ c ∈ range (n + 1), q c * bas n c i = ∑ c ∈ range (a + b + n + 1),
        if c ≤ a + b ∧ c ≤ n then
          ((c.choose a * a.choose (a + b - c) : ℕ) : ℝ) * i.choose c / (n.choose a * n.choose b)
          else 0 := by
      rw [← sum_subset (range_mono (show n + 1 ≤ a + b + n + 1 by omega))]
      · refine sum_congr rfl fun c hc => ?_
        have hcn : c ≤ n := by have := mem_range.1 hc; omega
        have : (0 : ℝ) < n.choose c := by exact_mod_cast Nat.choose_pos hcn
        by_cases h1 : c ≤ a + b
        · rw [if_pos ⟨h1, hcn⟩, hq]; simp only [h1, if_true, bas]; field_simp
        · rw [if_neg (by tauto), hq]; simp [h1]
      · intro c _ hc
        rw [if_neg]; simp at hc; omega
    rw [s1, s2]
  have hq0 : ∀ c, 0 ≤ q c := fun c => by
    simp only [hq]; split_ifs <;> positivity
  rw [nnorm_repr key]
  have h1 : ∑ c ∈ range (n + 1), q c = 1 := by
    have h := key n le_rfl
    have hb1 : ∀ c ∈ range (n + 1), q c * bas n c n = q c := fun c hc => by
      have : (0 : ℝ) < n.choose c := by
        exact_mod_cast Nat.choose_pos (show c ≤ n by have := mem_range.1 hc; omega)
      rw [bas, div_self this.ne', mul_one]
    rw [sum_congr rfl hb1] at h
    rw [← h, bas, bas, div_self hna.ne', div_self hnb.ne', mul_one]
  calc _ ≤ ∑ c ∈ range (n + 1), q c * R ^ (a + b) := by
        refine sum_le_sum fun c _ => ?_
        rw [abs_of_nonneg (hq0 c)]
        by_cases hc : c ≤ a + b
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hc) (hq0 c)
        · simp [hq, hc]
    _ = _ := by rw [← sum_mul, h1, one_mul]

lemma nnorm_mul_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (f g : ℕ → ℝ) :
    nnorm n R (fun i => f i * g i) ≤ nnorm n R f * nnorm n R g := by
  have h0 : 0 ≤ R := by linarith
  have e : ∀ i ≤ n, f i * g i = ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
      (ncoef n f a * ncoef n g b) * (bas n a i * bas n b i) := by
    intro i hi
    rw [newton n f hi, newton n g hi, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [nnorm_congr e]
  refine (nnorm_sum_le h0 _ _).trans ?_
  rw [nnorm, nnorm, sum_mul_sum]
  refine sum_le_sum fun a ha => (nnorm_sum_le h0 _ _).trans (sum_le_sum fun b hb => ?_)
  rw [nnorm_smul, abs_mul]
  have := nnorm_bas_mul_le hR (show a ≤ n by have := mem_range.1 ha; omega)
    (show b ≤ n by have := mem_range.1 hb; omega)
  calc _ ≤ |ncoef n f a| * |ncoef n g b| * R ^ (a + b) := by gcongr
    _ = _ := by rw [pow_add]; ring

lemma nnorm_one {n : ℕ} {R : ℝ} : nnorm n R (fun _ => 1) = 1 := by
  rw [nnorm_repr (c := fun j => if j = 0 then 1 else 0)]
  · simp [apply_ite abs]
  · intro i _; simp [bas]

lemma nnorm_pow_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (f : ℕ → ℝ) (m : ℕ) :
    nnorm n R (fun i => f i ^ m) ≤ nnorm n R f ^ m := by
  induction m with
  | zero => simp [nnorm_one]
  | succ m ih =>
    simp only [pow_succ]
    exact (nnorm_mul_le hR _ _).trans
      (mul_le_mul_of_nonneg_right ih (nnorm_nonneg (by linarith) _))

lemma tendsto_nnorm {n : ℕ} {R : ℝ} {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (h : ∀ i ≤ n, Tendsto (fun m => F m i) atTop (𝓝 (f i))) :
    Tendsto (fun m => nnorm n R (F m)) atTop (𝓝 (nnorm n R f)) := by
  unfold nnorm
  refine tendsto_finsetSum _ fun j hj => Tendsto.mul_const _ (Tendsto.abs ?_)
  simp only [ncoef_eq_sum]
  refine tendsto_finsetSum _ fun k hk => Tendsto.const_mul _ (h k ?_)
  have := mem_range.1 hj; have := mem_range.1 hk; omega

lemma nnorm_tsum_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {g : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {a : ℕ → ℝ} {A : ℝ}
    (h : ∀ i ≤ n, HasSum (fun m => g m i) (f i)) (ha : ∀ m, nnorm n R (g m) ≤ a m)
    (hA : HasSum a A) : nnorm n R f ≤ A := by
  have h1 : Tendsto (fun M => nnorm n R (fun i => ∑ m ∈ range M, g m i)) atTop (𝓝 (nnorm n R f)) :=
    tendsto_nnorm fun i hi => (h i hi).tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' h1 hA.tendsto_sum_nat fun M => ?_
  exact (nnorm_sum_le hR _ _).trans (sum_le_sum fun m _ => ha m)

lemma nnorm_exp_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (f : ℕ → ℝ) :
    nnorm n R (fun i => Real.exp (f i)) ≤ Real.exp (nnorm n R f) := by
  have e := fun x : ℝ => NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  simp only [← Real.exp_eq_exp_ℝ] at e
  refine nnorm_tsum_le (by linarith) (g := fun m i => f i ^ m / m.factorial)
    (fun i _ => e (f i)) (fun m => ?_) (e _)
  have : (fun i => f i ^ m / (m.factorial : ℝ)) = fun i => (m.factorial : ℝ)⁻¹ * f i ^ m := by
    ext i; ring
  rw [this, nnorm_smul, abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (nnorm_pow_le hR f m) (by positivity)

/-- the logarithm of a function close to one -/
lemma nnorm_log_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (v : ℕ → ℝ) (hv : nnorm n R v < 1) :
    nnorm n R (fun i => Real.log (1 + v i)) ≤ nnorm n R v / (1 - nnorm n R v) := by
  set t := nnorm n R v
  have ht : 0 ≤ t := nnorm_nonneg (by linarith) _
  have hs : HasSum (fun m : ℕ => t * t ^ m) (t * (1 - t)⁻¹) :=
    (hasSum_geometric_of_lt_one ht hv).mul_left _
  rw [div_eq_mul_inv]
  refine nnorm_tsum_le (by linarith) (g := fun m i => (-1) * ((-v i) ^ (m + 1) / (m + 1)))
    (fun i hi => ?_) (fun m => ?_) hs
  · have hvi : |-v i| < 1 := by rw [abs_neg]; exact (abs_le_nnorm hR v hi).trans_lt hv
    have := (Real.hasSum_pow_div_log_of_abs_lt_one hvi).mul_left (-1)
    simpa using this
  · have : (fun i => (-1) * ((-v i) ^ (m + 1) / ((m : ℝ) + 1))) =
        fun i => ((-1) ^ m / ((m : ℝ) + 1)) * v i ^ (m + 1) := by
      ext i; rw [neg_pow]; ring
    rw [this, nnorm_smul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < m + 1), ← pow_succ']
    have h1 := nnorm_pow_le hR v (n := n) (m + 1)
    have h2 : (1 : ℝ) / (m + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ m := by positivity
      linarith
    calc _ ≤ 1 * nnorm n R (fun i => v i ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right h2 (nnorm_nonneg (by linarith) _)
      _ ≤ _ := by rw [one_mul]; exact h1

end MatchingPositivity
