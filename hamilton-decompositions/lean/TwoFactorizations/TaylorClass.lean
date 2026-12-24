module

public import TwoFactorizations.TaylorCum

/-!
# Set functions with a graded expansion

`Kl δ F`: `F_N(S) = ∑_{U ⊆ S} c_U(N)` with `c_U = O(N^{-(χ(U)-δ)})`. The class `Kl 0` is an algebra, stable by the
logarithm; `Kl 1` is the class of the logarithms of the weights to which `smallCum_prod` applies.
-/

@[expose] public section

namespace TwoFactorizations.Taylor

open Finset Filter Asymptotics
open OneFactorizations.Cumulants

variable {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] {lab : α → β}

/-! ## Expansions over subsets -/

/-- The product of two expansions. -/
def cv (c c' : Finset α → ℝ) (W : Finset α) : ℝ :=
  ∑ p ∈ (W.powerset ×ˢ W.powerset).filter fun p => p.1 ∪ p.2 = W, c p.1 * c' p.2

lemma sum_cv (c c' : Finset α → ℝ) (S : Finset α) :
    (∑ U ∈ S.powerset, c U) * ∑ U ∈ S.powerset, c' U = ∑ W ∈ S.powerset, cv c c' W := by
  rw [sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to (t := S.powerset) (g := fun p => p.1 ∪ p.2)]
  · refine sum_congr rfl fun W hW => ?_
    refine sum_congr (ext fun p => ?_) fun _ _ => rfl
    have hWS := mem_powerset.1 hW
    simp only [mem_filter, mem_product, mem_powerset]
    constructor
    · rintro ⟨_, rfl⟩; exact ⟨⟨subset_union_left, subset_union_right⟩, rfl⟩
    · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨h1.trans hWS, h2.trans hWS⟩, h⟩
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset hp.1 hp.2

/-- The coefficients of a set function. -/
noncomputable def mob (F : Finset α → ℝ) : Finset α → ℝ := fun S => F S - ∑ U ∈ S.ssubsets.attach, mob F U.1
  termination_by S => S.card
  decreasing_by exact card_lt_card (mem_ssubsets.1 U.2)

lemma mob_eq (F : Finset α → ℝ) (S : Finset α) : mob F S = F S - ∑ U ∈ S.ssubsets, mob F U := by
  rw [mob, sum_attach S.ssubsets (mob F)]

lemma sum_mob (F : Finset α → ℝ) (S : Finset α) : F S = ∑ U ∈ S.powerset, mob F U := by
  rw [← add_sum_erase _ _ (mem_powerset_self S), mob_eq F S]
  have : S.powerset.erase S = S.ssubsets := rfl
  rw [this]; ring

lemma mob_local {F : Finset α → ℝ} {p : α → Prop} [DecidablePred p] (h : ∀ S, F S = F (S.filter p)) (S : Finset α)
    (hS : ∃ e ∈ S, ¬p e) : mob F S = 0 := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    obtain ⟨e, he, hpe⟩ := hS
    rw [mob_eq, h S, sum_mob F (S.filter p), sub_eq_zero]
    refine sum_subset (fun U hU => ?_) fun U hU hU' => ih U (mem_ssubsets.1 hU) ?_
    · rw [mem_powerset] at hU
      refine mem_ssubsets.2 ((hU.trans (filter_subset _ _)).ssubset_of_mem_notMem he fun h' => ?_)
      exact hpe (mem_filter.1 (hU h')).2
    · by_contra hc
      push Not at hc
      exact hU' (mem_powerset.2 fun x hx => mem_filter.2 ⟨(mem_ssubsets.1 hU).1 hx, hc x hx⟩)

lemma ord_mob {F : ℕ → Finset α → ℝ} {m : ℕ} (h : ∀ S, Ord m fun N => F N S) (S : Finset α) :
    Ord m fun N => mob (F N) S := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    simp only [mob_eq (F _) S]
    exact IsBigO.sub (h S) (Ord.sum fun U hU => ih U (mem_ssubsets.1 hU))

lemma chi_union_le (U V : Finset α) : chi lab (U ∪ V) ≤ chi lab U + chi lab V := chi_le_add subset_rfl

/-! ## Constant functions of bounded degree -/

variable (lab) in
/-- Set functions of degree at most `m` in the labels. -/
def Deg (m : ℕ) (a : Finset α → ℝ) : Prop :=
  ∃ c : Finset α → ℝ, (∀ U, m < chi lab U → c U = 0) ∧ ∀ S, a S = ∑ U ∈ S.powerset, c U

lemma Deg.mul {m m' : ℕ} {a a' : Finset α → ℝ} (h : Deg lab m a) (h' : Deg lab m' a') :
    Deg lab (m + m') fun S => a S * a' S := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨c', hc', e'⟩ := h'
  refine ⟨cv c c', fun W hW => sum_eq_zero fun p hp => ?_, fun S => by beta_reduce; rw [e, e', sum_cv]⟩
  have hpW := (mem_filter.1 hp).2
  have h1 := chi_union_le (lab := lab) p.1 p.2
  rw [hpW] at h1
  by_cases h2 : m < chi lab p.1
  · rw [hc _ h2, zero_mul]
  · rw [hc' _ (by omega), mul_zero]

lemma Deg.add {m : ℕ} {a a' : Finset α → ℝ} (h : Deg lab m a) (h' : Deg lab m a') :
    Deg lab m fun S => a S + a' S := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨c', hc', e'⟩ := h'
  exact ⟨fun U => c U + c' U, fun W hW => by beta_reduce; rw [hc W hW, hc' W hW, add_zero], fun S => by
    beta_reduce; rw [e, e', sum_add_distrib]⟩

lemma Deg.mono {m m' : ℕ} {a : Finset α → ℝ} (h : Deg lab m a) (hm : m ≤ m') : Deg lab m' a := by
  obtain ⟨c, hc, e⟩ := h
  exact ⟨c, fun U hU => hc U (by omega), e⟩

lemma deg_const (x : ℝ) : Deg lab 0 fun _ => x := by
  refine ⟨fun U => if U = ∅ then x else 0, fun U hU => if_neg ?_, fun S => ?_⟩
  · rintro rfl; simp [chi] at hU
  · rw [sum_ite_eq' S.powerset ∅ fun _ => x, if_pos (empty_mem_powerset S)]

lemma Deg.const_mul {m : ℕ} {a : Finset α → ℝ} (h : Deg lab m a) (x : ℝ) : Deg lab m fun S => x * a S := by
  have := (deg_const (lab := lab) x).mul h
  rwa [zero_add] at this

lemma Deg.sum {ι : Type*} {s : Finset ι} {m : ℕ} {a : ι → Finset α → ℝ} (h : ∀ i ∈ s, Deg lab m (a i)) :
    Deg lab m fun S => ∑ i ∈ s, a i S := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (deg_const (lab := lab) 0).mono (Nat.zero_le m)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- A function which depends only on the elements of one label has degree 1. -/
lemma deg_local {a : Finset α → ℝ} (b : β) (h : ∀ S, a S = a (S.filter fun e => lab e = b)) : Deg lab 1 a := by
  refine ⟨mob a, fun U hU => mob_local h U ?_, sum_mob a⟩
  by_contra hc
  push Not at hc
  have : U.image lab ⊆ {b} := fun x hx => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    rw [mem_singleton]; exact hc e he
  have := card_le_card this
  rw [card_singleton] at this
  unfold chi at hU
  omega

/-- `x (x-1) ⋯ (x-m+1) / m!`. -/
noncomputable def ch (x : ℝ) (m : ℕ) : ℝ := (∏ i ∈ range m, (x - i)) / m.factorial

lemma ch_nat (k m : ℕ) : ch k m = (k.choose m : ℝ) := by
  have h : ∏ i ∈ range m, ((k : ℝ) - i) = (k.descFactorial m : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, ih, Nat.descFactorial_succ]
      rcases Nat.lt_or_ge k m with hk | hk
      · rw [Nat.descFactorial_of_lt hk]; simp
      · push_cast [Nat.cast_sub hk]; ring
  unfold ch
  rw [h, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀]
  exact_mod_cast (Nat.factorial_pos m).ne'

lemma Deg.ch {a : Finset α → ℝ} (h : Deg lab 1 a) (m : ℕ) : Deg lab m fun S => ch (a S) m := by
  have : Deg lab m fun S => ∏ i ∈ range m, (a S - i) := by
    induction m with
    | zero => simpa using deg_const (lab := lab) 1
    | succ m ih =>
      simp only [prod_range_succ, sub_eq_add_neg]
      simp only [sub_eq_add_neg] at ih
      exact ih.mul (h.add ((deg_const _).mono zero_le_one))
  simp only [Taylor.ch, div_eq_inv_mul]
  exact this.const_mul _

/-! ## The graded class -/

variable (lab) in
/-- Graded expansions, with a loss `δ`. -/
def Kl (δ : ℕ) (F : ℕ → Finset α → ℝ) : Prop :=
  ∃ c : Finset α → ℕ → ℝ, (∀ U, Ord (chi lab U - δ) (c U)) ∧ ∀ᶠ N in atTop, ∀ S, F N S = ∑ U ∈ S.powerset, c U N

lemma Kl.congr {δ F F'} (h : Kl lab δ F) (e : ∀ᶠ N in atTop, ∀ S, F' N S = F N S) : Kl lab δ F' := by
  obtain ⟨c, hc, e'⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [e, e'] with N h1 h2 S
  rw [h1, h2]

lemma Kl.mono {δ δ' F} (h : Kl lab δ F) (hd : δ ≤ δ') : Kl lab δ' F := by
  obtain ⟨c, hc, e⟩ := h
  exact ⟨c, fun U => (hc U).mono (by omega), e⟩

lemma Kl.mul {δ δ' F F'} (h : Kl lab δ F) (h' : Kl lab δ' F') : Kl lab (δ + δ') fun N S => F N S * F' N S := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨c', hc', e'⟩ := h'
  refine ⟨fun W N => cv (fun U => c U N) (fun U => c' U N) W, fun W => Ord.sum fun p hp => ?_, ?_⟩
  · refine ((hc p.1).mul (hc' p.2)).mono ?_
    have h1 := chi_union_le (lab := lab) p.1 p.2
    rw [(mem_filter.1 hp).2] at h1
    omega
  · filter_upwards [e, e'] with N h1 h2 S
    rw [h1, h2, sum_cv]

lemma Kl.add {δ F F'} (h : Kl lab δ F) (h' : Kl lab δ F') : Kl lab δ fun N S => F N S + F' N S := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨c', hc', e'⟩ := h'
  refine ⟨fun U N => c U N + c' U N, fun U => IsBigO.add (hc U) (hc' U), ?_⟩
  filter_upwards [e, e'] with N h1 h2 S
  rw [h1, h2, sum_add_distrib]

/-- A function of degree `m` with a scalar `O(N^{-(m-δ)})`. -/
lemma Deg.kl {m δ : ℕ} {a : Finset α → ℝ} (h : Deg lab m a) {g : ℕ → ℝ} (hg : Ord (m - δ) g) :
    Kl lab δ fun N S => g N * a S := by
  obtain ⟨c, hc, e⟩ := h
  refine ⟨fun U N => g N * c U, fun U => ?_, Eventually.of_forall fun N S => by beta_reduce; rw [e, mul_sum]⟩
  by_cases hU : m < chi lab U
  · simp only [hc U hU, mul_zero]; exact isBigO_zero _ _
  · exact (hg.mul (ord_const (c U))).mono (by omega)

lemma kl_zero (δ : ℕ) : Kl lab δ fun _ _ => 0 :=
  ⟨fun _ _ => 0, fun _ => isBigO_zero _ _, Eventually.of_forall fun _ _ => by simp⟩

lemma Kl.sum {ι : Type*} {s : Finset ι} {δ : ℕ} {F : ι → ℕ → Finset α → ℝ} (h : ∀ i ∈ s, Kl lab δ (F i)) :
    Kl lab δ fun N S => ∑ i ∈ s, F i N S := by
  classical
  induction s using Finset.induction with
  | empty => simpa using kl_zero δ
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Kl.mul0 {F F'} (h : Kl lab 0 F) (h' : Kl lab 0 F') : Kl lab 0 fun N S => F N S * F' N S := by
  have h2 := Kl.mul h h'
  rwa [Nat.add_zero] at h2

lemma kl_const (x : ℝ) : Kl lab 0 fun (_ : ℕ) (_ : Finset α) => x := by
  have := (deg_const (lab := lab) 1).kl (δ := 0) (g := fun _ => x) (ord_const x)
  simpa using this

/-- A function which is small at a high order is in the class. -/
lemma kl_of_ord {F : ℕ → Finset α → ℝ} (h : ∀ S, Ord (Fintype.card α) fun N => F N S) : Kl lab 0 F := by
  refine ⟨fun U N => mob (F N) U, fun U => (ord_mob h U).mono ?_, Eventually.of_forall fun N S => sum_mob _ _⟩
  exact (Nat.sub_le _ _).trans (card_image_le.trans (card_le_univ U))

/-- **The logarithm.** -/
lemma Kl.log {F : ℕ → Finset α → ℝ} (h : Kl lab 0 F) (h0 : ∀ᶠ N in atTop, F N ∅ = 1) :
    (∀ᶠ N in atTop, ∀ S, 0 < F N S) ∧ Kl lab 0 fun N S => Real.log (F N S) := by
  set M := Fintype.card α with hM
  obtain ⟨x, hx⟩ : ∃ x : ℕ → Finset α → ℝ, ∀ N S, x N S = 1 + -1 * F N S := ⟨_, fun _ _ => rfl⟩
  have hxK : Kl lab 0 x := ((kl_const 1).add ((kl_const (-1)).mul0 h)).congr (Eventually.of_forall hx)
  have hx1 : ∀ S, Ord 1 fun N => x N S := by
    obtain ⟨c, hc, e⟩ := hxK
    intro S
    have : Ord 1 fun N => ∑ U ∈ S.powerset, c U N := by
      refine Ord.sum fun U _ => ?_
      by_cases hU : U = ∅
      · subst hU
        refine Ord.congr' (f := fun _ => 0) (isBigO_zero _ _) ?_
        filter_upwards [e, h0] with N h1 h2
        have := h1 ∅
        rw [powerset_empty, sum_singleton] at this
        rw [← this, hx, h2]; norm_num
      · refine (hc U).mono ?_
        have : 0 < chi lab U := card_pos.2 ((nonempty_iff_ne_empty.2 hU).image _)
        omega
    refine this.congr' ?_
    filter_upwards [e] with N h1
    exact (h1 S).symm
  have hsmall : ∀ᶠ N in atTop, ∀ S, |x N S| ≤ 1 / 2 := by
    rw [eventually_all]
    intro S
    have h1 : Tendsto (fun N => x N S) atTop (nhds 0) := by
      refine (hx1 S).trans_tendsto ?_
      simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := h1.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h2] with N hN
    rw [dist_zero_right, Real.norm_eq_abs] at hN
    exact hN.le
  have hFx : ∀ N S, F N S = 1 - x N S := fun N S => by rw [hx]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hsmall] with N hN S
    have := (abs_le.1 (hN S)).2
    rw [hFx]; linarith
  -- the Taylor polynomial of the logarithm and the remainder
  have hpow : ∀ i : ℕ, Kl lab 0 fun N S => x N S ^ (i + 1) := by
    intro i
    induction i with
    | zero => simpa using hxK
    | succ i ih => simp only [pow_succ _ (i + 1)]; exact ih.mul0 hxK
  have hpoly : Kl lab 0 fun N S => ∑ i ∈ range M, (-((i : ℝ) + 1)⁻¹) * x N S ^ (i + 1) := by
    exact Kl.sum fun i _ => (kl_const _).mul0 (hpow i)
  have hrem : Kl lab 0 fun N S => Real.log (F N S) - ∑ i ∈ range M, (-((i : ℝ) + 1)⁻¹) * x N S ^ (i + 1) := by
    refine kl_of_ord fun S => ?_
    have h1 : Ord M fun N => 2 * |x N S| ^ (M + 1) := by
      have h2 : ∀ k : ℕ, Ord k fun N => |x N S| ^ k := by
        intro k
        induction k with
        | zero => simpa using ord_const 1
        | succ k ih => simp only [pow_succ]; exact ih.mul (hx1 S).abs_left
      have := (ord_const 2).mul (h2 (M + 1))
      exact this.mono (by omega)
    refine (IsBigO.of_bound 1 ?_).trans h1
    filter_upwards [hsmall] with N hN
    have hN' := hN S
    have h3 := Real.abs_log_sub_add_sum_range_le (x := x N S) (by linarith) M
    have e : Real.log (F N S) - ∑ i ∈ range M, (-((i : ℝ) + 1)⁻¹) * x N S ^ (i + 1) =
        (∑ i ∈ range M, x N S ^ (i + 1) / (i + 1)) + Real.log (1 - x N S) := by
      rw [hFx, sub_eq_add_neg, ← sum_neg_distrib, add_comm]
      congr 1
      exact sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring
    rw [e, Real.norm_eq_abs, one_mul, Real.norm_of_nonneg (by positivity)]
    refine h3.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg (x N S)) (M + 1)]
  refine (hpoly.add hrem).congr (Eventually.of_forall fun N S => ?_)
  ring

/-- **Small cumulants of a weight whose logarithm has a graded expansion**, with forbidden sets. -/
theorem ord_cum_weight {u : ℕ → Finset α → ℝ} (hlog : Kl lab 1 fun N S => Real.log (u N S))
    (hpos : ∀ᶠ N in atTop, ∀ S, 0 < u N S) (h0 : ∀ᶠ N in atTop, u N ∅ = 1) {bad : Finset α → Prop} [DecidablePred bad]
    (hbad : ∀ Y, bad Y → chi lab Y ≤ 1) (hbad0 : ¬bad ∅) {f : ℕ → SF α}
    (hf : ∀ᶠ N in atTop, ∀ S, f N S = if ∃ Y ⊆ S, bad Y then 0 else u N S) (S : Finset α) (hS : S.Nonempty) :
    Ord (chi lab S - 1) fun N => SF.cum (f N) S := by
  obtain ⟨c, hc, e⟩ := hlog
  set t : Finset α → ℕ → ℝ := fun Y N => if bad Y then -1 else Real.exp (c Y N) - 1 with ht
  have ht' : ∀ Y, Y.Nonempty → Ord (chi lab Y - 1) (t Y) := by
    intro Y _
    by_cases hY : bad Y
    · simp only [ht, if_pos hY]
      have := hbad Y hY
      exact (ord_const (-1)).mono (by omega)
    simp only [ht, if_neg hY]
    obtain ⟨C, hC⟩ := ((hc Y).mono (Nat.zero_le _)).bound
    refine IsBigO.trans (IsBigO.of_bound (Real.exp C) ?_) (hc Y)
    filter_upwards [hC] with N hN
    rw [pow_zero, norm_one, mul_one] at hN
    rw [Real.norm_eq_abs] at hN ⊢
    rw [Real.norm_eq_abs]
    have h1 := Real.add_one_le_exp (c Y N)
    have h2 := Real.add_one_le_exp (-c Y N)
    have h3 : Real.exp (c Y N) * Real.exp (-c Y N) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (c Y N) ≤ Real.exp C := Real.exp_le_exp.2 ((le_abs_self _).trans hN)
    have h5 : 1 ≤ Real.exp C := Real.one_le_exp ((abs_nonneg _).trans hN)
    have h6 := Real.exp_pos (c Y N)
    have h7 : Real.exp (c Y N) - 1 ≤ Real.exp (c Y N) * c Y N := by nlinarith
    rw [abs_le]
    constructor
    · have := neg_abs_le (c Y N); nlinarith [abs_nonneg (c Y N)]
    · refine h7.trans ?_
      calc Real.exp (c Y N) * c Y N ≤ Real.exp (c Y N) * |c Y N| := by gcongr; exact le_abs_self _
        _ ≤ Real.exp C * |c Y N| := by gcongr
  refine ((smallCum_prod (lab := lab) t ht').2 S hS).congr' ?_
  filter_upwards [e, hpos, h0, hf] with N h1 h2 h3 h4
  congr 1
  refine SF.ext fun T => ?_
  rw [h4 T]
  have hc0 : c ∅ N = 0 := by
    have := h1 ∅
    rw [h3, Real.log_one, powerset_empty, sum_singleton] at this
    exact this.symm
  split_ifs with hb
  · obtain ⟨Y, hY, hY'⟩ := hb
    have hY0 : Y ≠ ∅ := fun h => hbad0 (h ▸ hY')
    refine prod_eq_zero (mem_erase.2 ⟨hY0, mem_powerset.2 hY⟩) ?_
    simp [ht, hY']
  · push Not at hb
    have : ∀ Y ∈ T.powerset.erase ∅, 1 + t Y N = Real.exp (c Y N) := by
      intro Y hY
      simp only [ht]
      rw [if_neg (hb Y (mem_powerset.1 (mem_of_mem_erase hY)))]; ring
    rw [prod_congr rfl this, ← Real.exp_sum, ← Real.exp_log (h2 T), h1 T,
      ← add_sum_erase _ _ (empty_mem_powerset T), hc0, zero_add]

end TwoFactorizations.Taylor
