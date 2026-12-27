module

public import OneFactorizations.Cumulants.SetFun

@[expose] public section

/-!
# Order of the cumulants of `S ↦ g(s+|S|)/g(s) ρ(S)`
-/

namespace OneFactorizations.Cumulants

open Finset Filter Asymptotics SF

/-- `f N = O(N^(-m))`. -/
def Ord (m : ℕ) (f : ℕ → ℝ) : Prop := f =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ m

lemma inv_pow_bigO {m m' : ℕ} (h : m ≤ m') :
    (fun N : ℕ => ((N : ℝ)⁻¹) ^ m') =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have h0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg h0 _), Real.norm_of_nonneg (pow_nonneg h0 _)]
  exact pow_le_pow_of_le_one h0 h1 h

lemma Ord.mono {m m' f} (h : Ord m' f) (hm : m ≤ m') : Ord m f := h.trans (inv_pow_bigO hm)

lemma Ord.mul {m m' f g} (hf : Ord m f) (hg : Ord m' g) : Ord (m + m') fun N => f N * g N := by
  unfold Ord
  simp only [pow_add]
  exact IsBigO.mul hf hg

lemma Ord.sum {ι : Type*} {s : Finset ι} {m : ℕ} {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Ord m (f i)) :
    Ord m fun N => ∑ i ∈ s, f i N :=
  (IsBigO.sum h).congr_left fun N => Finset.sum_apply N s f

lemma Ord.neg {m f} (h : Ord m f) : Ord m fun N => -f N := h.neg_left

lemma ord_const (c : ℝ) : Ord 0 fun _ => c := by
  unfold Ord
  simp only [pow_zero]
  exact isBigO_const_const c one_ne_zero _

lemma Ord.congr' {m f g} (h : Ord m f) (e : f =ᶠ[atTop] g) : Ord m g :=
  IsBigO.congr' h e EventuallyEq.rfl

variable {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β]

/-- `g_N(n) = ∏_{a<n} N/(N-1-2a)`. -/
noncomputable def gN (N n : ℕ) : ℝ := ∏ a ∈ range n, (N : ℝ) / ((N : ℝ) - 1 - 2 * a)

lemma ev_large (K : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ a ≤ K, (0 : ℝ) < (N : ℝ) - 1 - 2 * a := by
  filter_upwards [eventually_ge_atTop (2 * K + 2)] with N hN a ha
  have h1 : ((2 * K + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (a : ℝ) ≤ K := by exact_mod_cast ha
  push_cast at h1
  linarith

lemma ev_gN_pos (K : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ n ≤ K, 0 < gN N n := by
  filter_upwards [ev_large K, eventually_gt_atTop 0] with N hN h0 n hn
  refine prod_pos fun a ha => ?_
  rw [mem_range] at ha
  exact div_pos (by exact_mod_cast h0) (hN a (by omega))

lemma ord_factor (a : ℕ) : Ord 0 fun N : ℕ => (N : ℝ) / ((N : ℝ) - 1 - 2 * a) := by
  unfold Ord
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (4 * a + 2)] with N hN
  have h1 : ((4 * a + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at h1
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd : (0 : ℝ) < (N : ℝ) - 1 - 2 * a := by linarith
  rw [pow_zero, norm_one, mul_one, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd.le),
    div_le_iff₀ hd]
  linarith

lemma ord_w (s : ℕ) : Ord 1 fun N : ℕ => 2 / ((N : ℝ) - 1 - 2 * s) := by
  unfold Ord
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop (4 * s + 2)] with N hN
  have h1 : ((4 * s + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at h1
  have ha : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hd : (0 : ℝ) < (N : ℝ) - 1 - 2 * s := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  rw [pow_one, Real.norm_of_nonneg (div_nonneg two_pos.le hd.le),
    Real.norm_of_nonneg (inv_nonneg.2 hN0.le), ← div_eq_mul_inv, div_le_div_iff₀ hd hN0]
  linarith

lemma ord_gN (n : ℕ) : Ord 0 fun N => gN N n := by
  induction n with
  | zero => simpa [gN] using ord_const 1
  | succ n ih =>
    have := ih.mul (ord_factor n)
    refine this.congr' (Eventually.of_forall fun N => ?_)
    simp only [gN, prod_range_succ]

lemma ord_gN_inv (n : ℕ) : Ord 0 fun N => (gN N n)⁻¹ := by
  unfold Ord
  refine IsBigO.of_bound 1 ?_
  filter_upwards [ev_large n, eventually_gt_atTop 0] with N hN h0
  have h1 : 1 ≤ gN N n := by
    have h : ∏ _a ∈ range n, (1 : ℝ) ≤ ∏ a ∈ range n, (N : ℝ) / ((N : ℝ) - 1 - 2 * a) := by
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun a ha => ?_
      rw [mem_range] at ha
      have hd := hN a (by omega)
      rw [one_le_div hd]
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      linarith
    rwa [prod_const_one] at h
  rw [pow_zero, norm_one, mul_one, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  exact inv_le_one_of_one_le₀ h1

/-- The set function `S ↦ g(s+|S|)/g(s) ρ(S)`. -/
noncomputable def mf (ρ : Finset α → ℝ) (N s : ℕ) : SF α := fun S => gN N (s + S.card) / gN N s * ρ S

variable {ρ : Finset α → ℝ} {lab : α → β}

variable (lab) in
/-- Number of labels met. -/
def chi (S : Finset α) : ℕ := (S.image lab).card

lemma chi_le_add {S T U : Finset α} (h : S ⊆ T ∪ U) : chi lab S ≤ chi lab T + chi lab U := by
  refine (card_le_card (image_subset_image h)).trans ?_
  rw [image_union]
  exact card_union_le _ _

lemma ev_mf_empty (h0 : ρ ∅ = 1) (s : ℕ) : ∀ᶠ N : ℕ in atTop, mf ρ N s ∅ = 1 := by
  filter_upwards [ev_gN_pos s] with N hN
  simp [mf, h0, (hN s le_rfl).ne']

lemma ord_mf (hρ : ∀ S, |ρ S| ≤ 1) (s : ℕ) (S : Finset α) : Ord 0 fun N => mf ρ N s S := by
  have h1 : Ord 0 fun N => gN N (s + S.card) * (gN N s)⁻¹ := (ord_gN _).mul (ord_gN_inv _)
  have := h1.mul (ord_const (ρ S))
  exact this.congr' (Eventually.of_forall fun N => by simp only [mf, div_eq_mul_inv])

/-- `T ↦ a |T| f(T)`. -/
def wt (a : ℝ) (f : SF α) : SF α := fun T => a * T.card * f T

lemma wt_apply (a : ℝ) (f : SF α) (T : Finset α) : wt a f T = a * T.card * f T := rfl

lemma wt_mul (a : ℝ) (f g : SF α) : f * wt a g = wt a (fun _ => 0) + f * wt a g ∧
    ∀ T, (f * wt a g) T = a * (f * wt 1 g) T := by
  refine ⟨?_, fun T => ?_⟩
  · have : (wt a (fun _ => 0) : SF α) = 0 := SF.ext fun T => mul_zero _
    rw [this, zero_add]
  · rw [SF.mul_apply, SF.mul_apply, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    simp only [wt_apply]; ring

lemma mul_wt_cum {f : SF α} (h : f ∅ = 1) : f * wt 1 (cum f) = wt 1 f := by
  have e1 : ∀ g : SF α, wt 1 g = ∑ d, SF.D d g := by
    intro g
    refine SF.ext fun T => ?_
    have : (∑ d, SF.D d g : SF α) T = ∑ d, SF.D d g T :=
      Finset.sum_apply T univ fun d => (SF.D d g : Finset α → ℝ)
    rw [this, wt_apply]
    simp only [D_apply]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, one_mul]
  rw [e1, e1, mul_sum]
  exact sum_congr rfl fun d _ => mul_D_cum h d

/-- The class of set functions with `f(T) = O(N^(-χ(T ∩ B)))`. -/
def Cls (lab : α → β) (B : Finset α) (f : ℕ → SF α) : Prop :=
  ∀ T, Ord (chi lab (T ∩ B)) fun N => f N T

lemma Cls.mul {B f g} (hf : Cls lab B f) (hg : Cls lab B g) : Cls lab B fun N => f N * g N := by
  intro T
  refine Ord.sum fun U hU => ?_
  refine ((hf U).mul (hg (T \ U))).mono (chi_le_add fun x hx => ?_)
  rw [mem_inter] at hx
  simp only [mem_union, mem_inter, Finset.mem_sdiff]
  by_cases h : x ∈ U
  · exact Or.inl ⟨h, hx.2⟩
  · exact Or.inr ⟨⟨hx.1, h⟩, hx.2⟩

lemma Cls.D {B f} (hf : Cls lab B f) (c : α) : Cls lab B fun N => SF.D c (f N) := by
  intro T
  simp only [D_apply]
  split_ifs
  · exact hf T
  · exact isBigO_zero _ _

lemma Cls.inv {B f} (hf : Cls lab B f) : Cls lab B fun N => SF.inv (f N) := by
  intro T
  induction T using Finset.strongInduction with
  | _ T ih =>
    by_cases h : T = ∅
    · subst h
      simp only [SF.inv_empty]
      exact ord_const 1
    simp only [fun N => (SF.inv_apply (f N) T).trans (if_neg h)]
    refine (Ord.sum fun U hU => ?_).neg
    obtain ⟨h1, h2⟩ := mem_erase.1 hU
    rw [mem_powerset] at h2
    refine ((hf U).mul (ih (T \ U) (sdiff_ssubset h2 (nonempty_iff_ne_empty.2 h1)))).mono
      (chi_le_add fun x hx => ?_)
    rw [mem_inter] at hx
    simp only [mem_union, mem_inter, Finset.mem_sdiff]
    by_cases h : x ∈ U
    · exact Or.inl ⟨h, hx.2⟩
    · exact Or.inr ⟨⟨hx.1, h⟩, hx.2⟩

theorem ord_cum (h0 : ρ ∅ = 1) (hρ : ∀ S, |ρ S| ≤ 1)
    (hmul : ∀ A B : Finset α, Disjoint (A.image lab) (B.image lab) → ρ (A ∪ B) = ρ A * ρ B)
    (S : Finset α) (hS : S.Nonempty) (s : ℕ) :
    Ord (chi lab S - 1) fun N => cum (mf ρ N s) S := by
  induction S using Finset.strongInduction generalizing s with
  | _ S ih =>
    obtain ⟨c, hc⟩ := hS
    set A := S.filter (fun e => lab e = lab c) with hA
    set B := S \ A with hB
    have hcA : c ∈ A := mem_filter.2 ⟨hc, rfl⟩
    have hcB : c ∉ B := fun h => (Finset.mem_sdiff.1 h).2 hcA
    have hBS : B ⊂ S := sdiff_ssubset (filter_subset _ _) ⟨c, hcA⟩
    have hchi : chi lab B = chi lab S - 1 := by
      have e : B.image lab = (S.image lab).erase (lab c) := by
        ext b
        simp only [hB, hA, mem_image, mem_erase, Finset.mem_sdiff, mem_filter, not_and]
        constructor
        · rintro ⟨x, ⟨hx, h⟩, rfl⟩
          exact ⟨h hx, x, hx, rfl⟩
        · rintro ⟨h, x, hx, rfl⟩
          exact ⟨x, ⟨hx, fun _ => h⟩, rfl⟩
      unfold chi
      rw [e, card_erase_of_mem (mem_image_of_mem _ hc)]
    -- the ratios `m_{s+a} / m_s` on the subsets of `B`
    have hR : ∀ s', ∀ V ⊆ B, Ord (chi lab V) fun N => (mf ρ N (s' + 1) * SF.inv (mf ρ N s')) V := by
      intro s' V
      induction V using Finset.strongInduction with
      | _ V ihV =>
        intro hVB
        set X : ℕ → SF α := fun N =>
          wt (2 / ((N : ℝ) - 1 - 2 * s')) (cum (mf ρ N (s' + 1))) with hX
        have hrec : ∀ᶠ N : ℕ in atTop, (mf ρ N (s' + 1) * SF.inv (mf ρ N s')) V =
            (1 : SF α) V + (X N * (mf ρ N (s' + 1) * SF.inv (mf ρ N s'))) V := by
          filter_upwards [ev_mf_empty h0 s', ev_mf_empty h0 (s' + 1),
            ev_large (s' + Fintype.card α), ev_gN_pos (s' + 1 + Fintype.card α)] with N h1 h2 h3 h4
          have hE := mul_wt_cum h2
          have hm : mf ρ N s' = mf ρ N (s' + 1) * (1 - X N) := by
            refine SF.ext fun T => ?_
            have e2 : (mf ρ N (s' + 1) * X N) T = 2 / ((N : ℝ) - 1 - 2 * s') *
                (wt 1 (mf ρ N (s' + 1))) T := by
              simp only [hX]
              rw [(wt_mul _ _ _).2, hE]
            rw [mul_sub, mul_one, SF.sub_apply, e2, wt_apply, one_mul]
            have hT : T.card ≤ Fintype.card α := card_le_univ _
            have d1 := h3 s' (by omega)
            have d2 := h3 (s' + T.card) (by omega)
            have g1 := (h4 s' (by omega)).ne'
            have g2 := (h4 (s' + 1) (by omega)).ne'
            have gs : gN N (s' + 1) = gN N s' * ((N : ℝ) / ((N : ℝ) - 1 - 2 * s')) := by
              simp only [gN, prod_range_succ]
            have gt : gN N (s' + 1 + T.card)
                = gN N (s' + T.card) * ((N : ℝ) / ((N : ℝ) - 1 - 2 * ((s' + T.card : ℕ) : ℝ))) := by
              rw [show s' + 1 + T.card = (s' + T.card) + 1 by omega]
              simp only [gN, prod_range_succ]
            have hN0 : (N : ℝ) ≠ 0 := by
              have : (0 : ℝ) ≤ s' := Nat.cast_nonneg _
              intro h
              rw [h] at d1
              linarith
            simp only [mf]
            rw [gs, gt]
            have d1' := d1.ne'
            have d2' := d2.ne'
            push_cast at d2' ⊢
            field_simp
            ring
          have key : (mf ρ N (s' + 1) * SF.inv (mf ρ N s')) * (1 - X N) = 1 := by
            rw [mul_right_comm, ← hm, mul_inv h1]
          have key2 : mf ρ N (s' + 1) * SF.inv (mf ρ N s')
              = 1 + X N * (mf ρ N (s' + 1) * SF.inv (mf ρ N s')) := by
            linear_combination key
          exact congrFun key2 V
        have hterm : Ord (chi lab V) fun N =>
            (1 : SF α) V + (X N * (mf ρ N (s' + 1) * SF.inv (mf ρ N s'))) V := by
          refine IsBigO.add ?_ (Ord.sum fun T hT => ?_)
          · simp only [SF.one_apply]
            split_ifs with h
            · subst h; exact ord_const 1
            · exact isBigO_zero _ _
          rw [mem_powerset] at hT
          rcases T.eq_empty_or_nonempty with rfl | hTn
          · refine (isBigO_zero (E' := ℝ) _ _).congr_left fun N => ?_
            simp [hX, wt_apply]
          have hTB : T ⊂ S := lt_of_le_of_lt (hT.trans hVB) hBS
          have hX' : Ord (chi lab T) fun N => X N T := by
            have h1 := ((ord_w s').mul (ord_const (T.card : ℝ))).mul (ih T hTB hTn (s' + 1))
            exact h1.mono (by omega)
          refine (hX'.mul (ihV (V \ T) (sdiff_ssubset hT hTn) (sdiff_subset.trans hVB))).mono
            (chi_le_add fun x hx => ?_)
          rw [mem_union, Finset.mem_sdiff]
          by_cases h : x ∈ T
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        exact hterm.congr' (hrec.mono fun N h => h.symm)
    have hQ : ∀ a, ∀ V ⊆ B, Ord (chi lab V) fun N => (mf ρ N (s + a) * SF.inv (mf ρ N s)) V := by
      intro a
      induction a with
      | zero =>
        intro V _
        have h1 : Ord (chi lab V) fun _ => (1 : SF α) V := by
          simp only [SF.one_apply]
          split_ifs with h
          · subst h; exact ord_const 1
          · exact isBigO_zero _ _
        refine h1.congr' ?_
        filter_upwards [ev_mf_empty h0 s] with N h
        rw [add_zero, mul_inv h]
      | succ a iha =>
        intro V hV
        have h1 : Ord (chi lab V) fun N => ((mf ρ N (s + a + 1) * SF.inv (mf ρ N (s + a))) *
            (mf ρ N (s + a) * SF.inv (mf ρ N s))) V := by
          refine Ord.sum fun U hU => ?_
          rw [mem_powerset] at hU
          refine ((hR (s + a) U (hU.trans hV)).mul
            (iha (V \ U) (sdiff_subset.trans hV))).mono (chi_le_add fun x hx => ?_)
          rw [mem_union, Finset.mem_sdiff]
          by_cases h : x ∈ U
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        refine h1.congr' ?_
        filter_upwards [ev_mf_empty h0 (s + a)] with N h
        have e : (mf ρ N (s + a + 1) * SF.inv (mf ρ N (s + a))) *
            (mf ρ N (s + a) * SF.inv (mf ρ N s))
            = mf ρ N (s + (a + 1)) * SF.inv (mf ρ N s) := by
          have := mul_inv h
          rw [show s + (a + 1) = s + a + 1 from rfl]
          linear_combination (mf ρ N (s + a + 1) * SF.inv (mf ρ N s)) * this
        rw [e]
    -- factorization of `m_s`
    set H : ℕ → SF α := fun N T =>
      mf ρ N s (T ∩ A) * (mf ρ N (s + (T ∩ A).card) * SF.inv (mf ρ N s)) (T ∩ B) with hH
    have hHc : Cls lab B H := by
      intro T
      have := (ord_mf hρ s (T ∩ A)).mul (hQ (T ∩ A).card (T ∩ B) inter_subset_right)
      rwa [zero_add] at this
    have hfin : Cls lab B fun N => SF.inv (H N) * SF.D c (H N) := hHc.inv.mul (hHc.D c)
    have hfinS := hfin S
    have e : S ∩ B = B := inter_eq_right.2 sdiff_subset
    rw [e, hchi] at hfinS
    refine hfinS.congr' ?_
    have hev : ∀ᶠ N : ℕ in atTop, (∀ a ≤ Fintype.card α, mf ρ N (s + a) ∅ = 1) ∧
        ∀ n ≤ s + Fintype.card α, 0 < gN N n := by
      refine Eventually.and ?_ (ev_gN_pos _)
      have := (Finset.range (Fintype.card α + 1)).eventually_all.2
        fun a _ => ev_mf_empty (α := α) h0 (s + a)
      filter_upwards [this] with N h a ha
      exact h a (mem_range.2 (by omega))
    filter_upwards [hev] with N ⟨h1, h2⟩
    have hms : mf ρ N s ∅ = 1 := h1 0 (Nat.zero_le _)
    set G : SF α := fun U => if U ⊆ B then mf ρ N s U else 0 with hG
    have hG0 : G ∅ = 1 := by simp [hG, hms]
    have hH0 : H N ∅ = 1 := by
      simp only [hH, empty_inter, card_empty, add_zero, hms, one_mul, mul_inv hms]
      simp [SF.one_apply]
    have hfac : ∀ T ⊆ S, mf ρ N s T = (G * H N) T := by
      intro T hT
      have hTA : T ∩ A ∪ T ∩ B = T := by
        rw [← inter_union_distrib_left, hB, union_sdiff_of_subset (filter_subset _ _),
          inter_eq_left.2 hT]
      have hsum : (G * H N) T = mf ρ N s (T ∩ A) *
          (mf ρ N s * (mf ρ N (s + (T ∩ A).card) * SF.inv (mf ρ N s))) (T ∩ B) := by
        rw [SF.mul_apply, SF.mul_apply (mf ρ N s), mul_sum]
        symm
        refine sum_subset_zero_on_sdiff (powerset_mono.2 inter_subset_left) ?_ ?_
        · intro U hU
          rw [Finset.mem_sdiff, mem_powerset, mem_powerset, subset_inter_iff, not_and] at hU
          simp only [hG]
          rw [if_neg (hU.2 hU.1), zero_mul]
        · intro U hU
          rw [mem_powerset, subset_inter_iff] at hU
          have eA : (T \ U) ∩ A = T ∩ A := by
            ext x
            simp only [mem_inter, Finset.mem_sdiff]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hx =>
              (Finset.mem_sdiff.1 (hU.2 hx)).2 h.2⟩, h.2⟩⟩
          have eB : (T \ U) ∩ B = (T ∩ B) \ U := by
            ext x
            simp only [mem_inter, Finset.mem_sdiff]
            tauto
          simp only [hG, hH, if_pos hU.2, eA, eB]
          ring
      have hprod : mf ρ N s * (mf ρ N (s + (T ∩ A).card) * SF.inv (mf ρ N s))
          = mf ρ N (s + (T ∩ A).card) := by
        have := mul_inv hms
        linear_combination (mf ρ N (s + (T ∩ A).card)) * this
      rw [hsum, hprod]
      have hcard : T.card = (T ∩ A).card + (T ∩ B).card := by
        conv_lhs => rw [← hTA]
        refine card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
          (disjoint_of_subset_right inter_subset_right ?_))
        exact disjoint_sdiff
      have hρT : ρ T = ρ (T ∩ A) * ρ (T ∩ B) := by
        conv_lhs => rw [← hTA]
        refine hmul _ _ (disjoint_left.2 fun b hb hb' => ?_)
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
        obtain ⟨y, hy, hxy⟩ := mem_image.1 hb'
        have h3 := (mem_filter.1 (mem_inter.1 hx).2).2
        have h4 := Finset.mem_sdiff.1 (mem_inter.1 hy).2
        exact h4.2 (mem_filter.2 ⟨h4.1, hxy.trans h3⟩)
      have hg : gN N (s + (T ∩ A).card) ≠ 0 :=
        (h2 _ (Nat.add_le_add_left (card_le_univ _) s)).ne'
      simp only [mf]
      rw [hρT, hcard, ← add_assoc]
      field_simp
    have hF0 : (G * H N) ∅ = 1 := by rw [← hfac ∅ (empty_subset _), hms]
    have hinv : SF.inv (G * H N) = SF.inv G * SF.inv (H N) := by
      symm
      refine inv_unique hF0 ?_
      have a1 := mul_inv hG0
      have a2 := mul_inv hH0
      linear_combination (H N * SF.inv (H N)) * a1 + a2
    have hDG : SF.D c G = 0 := by
      refine SF.ext fun U => ?_
      rw [D_apply]
      split_ifs with h
      · simp only [hG]
        rw [if_neg (fun h' => hcB (h' h))]
        rfl
      · rfl
    have hom : om c (G * H N) = SF.inv (H N) * SF.D c (H N) := by
      rw [om, hinv, D_mul, hDG, zero_mul, zero_add]
      have a1 := mul_inv hG0
      linear_combination (SF.inv (H N) * SF.D c (H N)) * a1
    rw [cum_eq hms hc, om_congr hfac c, hom]

end OneFactorizations.Cumulants
